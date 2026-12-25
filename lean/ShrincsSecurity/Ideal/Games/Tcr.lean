module

public import ShrincsSecurity.Ideal.Games.Common
public import ShrincsSecurity.Ideal.Range
public import ShrincsSecurity.Notions.Generic.Rows.Collection
public import ShrincsSecurity.Ideal.Pointwise

/-!
# SM-TCR of a `Th`-member in the ideal model

`SHRINCS-Security-Analysis.pdf`, **Definition 4.4** (SM-TCR) with the collection of
**Definition 4.12**, **Lemma 4.1** (classical part) and the classical SM-TCR row of **Table 6**,
in its sharp form `(q₂ + 1)/|N|` (Theorem E.1 at the trivial tweak partition), for the ideal
bundle `idealPr` (Assumption 4.1).

## Statement

`tcr_advantage_le`: for every SM-TCR problem `Th ∈ Th_λ` whose attacked function `Th` reads the
`Th` table of the seed at the encoded tweak and the encoded message list `toList m` (injective,
of length at most `thLen`), and every reduction `B` whose second stage makes at most `q₂`
queries to `Th_λ`, reads the hidden tables only through these queries (`ThObliviousOn`), and
whose first stage challenges only in-range tweaks (`ChalInRange₂`):

`SM_DT_TCR_Advantage B ≤ (q₂ + 1)/|Y|`.

The first stage never sees the seed, so the collection queries cost nothing (`q₁ = 0` in
Lemma 4.1 and in the row). This covers every SM-TCR term of `Ideal.succ_lift_le`: the stateful
`B4SPre`, `B6SPre`, `B7SPre` (attacking `thF`, `thLsf`, `thH` of `Fxmss.Rom`) and the stateless
`Slhdsa.B_tcr*` (attacking `pr.member _ i`, `i ∈ {F, H, Th_k, Th_lsl}`); the message lists are
`tcrList_*` below.

## Proof

1. Split the seed `(k, Th, H_grind, H_msg^sl)` with the `Th` table innermost
   (`prEvent_seed_le_th`) and fix the other three.
2. Replace the second stage by its explicit program at a seed with a constant `Th` table, its
   queries answered at the true seed (`forge_evalDistEq`, from `ThObliviousOn`).
3. The resulting game is, for each `Th` table, exactly the eager form `eagerGame` of the generic
   collection experiment `CollectionLemma.smtcrCollGame` on encoded tweaks and messages, played by
   the translated adversary `advTcr` (`exp_eq_eagerGame`): challenge tweaks are in range, so their
   encodings meet the encoding of no other tweak and the two reservation rules agree.
4. Lazy sampling (`game0_evalDistEq`), then Lemma 4.1 with the sharp row
   (`Rows.SmTcr.collSucc_le`) at `P = Unit`, `q₁ = 0`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity Notions.Generic HiddenSlice CollectionLemma
open SLHDSA (Adrs Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

section Tcr

variable {M : Type} [DecidableEq M] (toList : M → List Yt)
  (th : TweakableHash (Seed vp.params K Yt Dg MB) Adrs M Yt) (p : ℕ)

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- The encoded message of the attacked member. -/
def embTcr (m : M) : ListCode Yt (thLen vp.params) := encL (thLen vp.params) (toList m)

/-- Challenge queries `(T, m)` become generic challenges at `(encA T, m)`. -/
def chalTcr : QueryImpl (SM_DT_TCR_challengeSpec Adrs M Yt)
    (OracleComp (GSpec vp.params Yt (SMTCRSpec (Option AdrsCode) M Yt))) := fun tm =>
  liftM ((GSpec vp.params Yt (SMTCRSpec (Option AdrsCode) M Yt)).query
    (.inr (.inr (.inl (encA tm.1, tm.2)))))

/-- The seed at which the translated second stage runs its program: the visible part and the
`H_grind`, `H_msg^sl` tables, with a constant `Th` table. -/
def seed₀ (k : K) (gr : GrTab vp.params Yt Dg) (hsl : HslTab vp.params Yt MB) :
    Seed vp.params K Yt Dg MB :=
  (k, fun _ => default, gr, hsl)

/-- **The translated SM-TCR adversary** of the generic collection experiment, at the visible
part `k` and the tables `gr`, `hsl`. -/
noncomputable def advTcr {B : SM_DT_TCR_Adversary (Notions.smTcrMemberProblem th (I).collection p)}
    {q₂ : ℕ} (hb : Stage2ThBound I B.forge q₂) (k : K) (gr : GrTab vp.params Yt Dg)
    (hsl : HslTab vp.params Yt MB) :
    HiddenSlice.Adversary Unit (ThDom vp.params Yt) Yt
      (SMTCRSpec (Option AdrsCode) M Yt + CollSpec (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
      B.State (ℕ × M) 0 where
  A1 := simulateQ (stage1Th toList th gr (chalTcr (vp := vp) (Yt := Yt))) B.choose
  A2 st _ := simulateQ (stage2Th gr) (hb.progM st (seed₀ k gr hsl))
  queryBound := isQueryBoundP_stage1Th toList th gr _ (fun _ => by
    simp [chalTcr, isQueryBoundP_query_iff, IsROQuery]) B.choose

/-- The state of the SM-TCR game seen by the generic collection experiment: tweaks encoded, the
collection tweaks in reverse order. -/
def projTcr (s : SM_DT_TCR_State Adrs M) :
    List (Option AdrsCode × M) × List (Option AdrsCode) :=
  (s.1.map fun e => (encA e.1, e.2), (s.2.map encA).reverse)

/-- Every challenge tweak recorded so far is in range. -/
def InvTcr (s : SM_DT_TCR_State Adrs M) : Prop := ∀ e ∈ s.1, InRange e.1

omit [DecidableEq M] in
theorem encA_eq_iff {a b : Adrs} (ha : InRange a) : encA b = encA a ↔ b = a :=
  ⟨fun h => by_contra fun hne => encA_ne_of_inRange ha (Ne.symm hne) h.symm, fun h => h ▸ rfl⟩

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Inhabited Yt] [Fintype Dg] [DecidableEq Dg] [Inhabited Dg]
  [DecidableEq M] in
theorem reserved_iff {s : SM_DT_TCR_State Adrs M} (hs : InvTcr s) (a : Adrs) :
    TweakReserved Prod.fst s.1 a ↔
      (smtcrReservation (T := Option AdrsCode) (M := M) (N := Yt) p).res (projTcr s).1
        (encA a) = true := by
  simp only [TweakReserved, smtcrReservation, projTcr, List.any_map, List.any_eq_true,
    Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, by_contra fun hne => encA_ne_of_inRange (hs e he) hne h⟩

/-- The generic collection experiment of SM-TCR on encoded tweaks and messages. -/
abbrev ifaceTcr : Interface (ThDom vp.params Yt) Yt
    (SMTCRSpec (Option AdrsCode) M Yt + CollSpec (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (List (Option AdrsCode × M) × List (Option AdrsCode)) (ℕ × M) :=
  collInterface (smtcrInterface (embTcr toList) p) (smtcrReservation p)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] in
/-- **The first stage, translated**: on states whose challenge tweaks are in range, one admitted
query of the SM-TCR game is one query of the generic collection experiment with the eager
table. -/
theorem step_tcr
    (heval : ∀ pk a m, th.eval pk a m = pk.th (encA a, encL (thLen vp.params) (toList m)))
    (pk : Seed vp.params K Yt Dg MB) (t : (unifSpec + (SM_DT_TCR_challengeSpec Adrs M Yt +
      collectionSpec (TweakableHashCollection.cons th (I).collection))).Domain)
    (ht : ChalInRange₂ t) (s : SM_DT_TCR_State Adrs M) (hs : InvTcr s) :
    Prod.map id projTcr <$>
        (SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p) pk t).run s =
      (QueryImpl.compose (phase1E (ifaceTcr toList p) pk.th)
        (stage1Th toList th pk.gr (chalTcr (vp := vp) (Yt := Yt))) t).run (projTcr s) := by
  rcases t with n | ⟨a, m⟩ | q
  · simp [SM_DT_TCR_oracles, stage1Th, phase1E, coinImpl_run, QueryImpl.liftTarget]
  · simp [SM_DT_TCR_oracles, stage1Th, chalTcr, phase1E, SM_DT_TCR_challengeOracle,
      collInterface, collChal, smtcrInterface, smtcrChal, fixedSliceImpl]
    have ha : InRange a := ht
    have hA : (∃ x ∈ (projTcr s).2, (smtcrReservation (N := Yt) p).chalRes (encA a, m) x = true) ↔
        a ∈ s.2 := by
      simp only [projTcr, List.mem_reverse, List.mem_map, smtcrReservation, decide_eq_true_eq]
      constructor
      · rintro ⟨x, ⟨l, hl, rfl⟩, h⟩
        rwa [(encA_eq_iff ha).1 h.symm] at hl
      · intro h
        exact ⟨encA a, ⟨a, h, rfl⟩, rfl⟩
    have hB : smtcrRefused p (projTcr s).1 (encA a, m) = true ↔
        p ≤ s.1.length ∨ TweakReserved Prod.fst s.1 a := by
      rw [reserved_iff (Yt := Yt) p hs a]
      simp [smtcrRefused, smtcrReservation, projTcr]
    simp only [hA, hB, TweakFresh, not_and, not_not]
    by_cases h1 : a ∈ s.2
    · simp [h1]
      rfl
    · by_cases h2 : p ≤ s.1.length ∨ TweakReserved Prod.fst s.1 a
      · rcases h2 with h2 | h2 <;> simp [h1, h2]
      · rw [not_or] at h2
        simp [h1, h2, projTcr, embTcr, heval]
  · change _ = (simulateQ (phase1E (ifaceTcr toList p) pk.th) (collQ toList th pk.gr _ q)).run _
    rw [collQ_run toList th heval pk]
    have hR := reserved_iff (Yt := Yt) p hs q.2.1
    by_cases h : TweakReserved Prod.fst s.1 q.2.1
    · simp [SM_DT_TCR_oracles, collectionOracle, h, hR.1 h]
    · have h' : (smtcrReservation (T := Option AdrsCode) (M := M) (N := Yt) p).res (projTcr s).1
          (encA q.2.1) = false := by simpa [hR] using h
      rw [h']
      simp [SM_DT_TCR_oracles, collectionOracle, h, projTcr]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [DecidableEq Yt] [DecidableEq M] in
/-- Admitted queries keep the challenge tweaks in range. -/
theorem inv_tcr (pk : Seed vp.params K Yt Dg MB) (t : (unifSpec + (SM_DT_TCR_challengeSpec Adrs M Yt +
      collectionSpec (TweakableHashCollection.cons th (I).collection))).Domain)
    (ht : ChalInRange₂ t) (s : SM_DT_TCR_State Adrs M) (hs : InvTcr s)
    (y : _) (hy : y ∈ support
      ((SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p) pk t).run s)) :
    InvTcr y.2 := by
  rcases t with n | ⟨a, m⟩ | q
  · simp [SM_DT_TCR_oracles, QueryImpl.liftTarget] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hs
  · have ha : InRange a := ht
    simp only [SM_DT_TCR_oracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      SM_DT_TCR_challengeOracle] at hy
    simp at hy
    split_ifs at hy with h
    · simp at hy; rw [hy]; exact hs
    · simp at hy
      rw [hy]
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hs e he
      · exact ha
  · simp [SM_DT_TCR_oracles, collectionOracle] at hy
    split_ifs at hy with h
    · simp at hy; rw [hy]; exact hs
    · simp at hy; rw [hy]; exact hs

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] in
/-- **The first stage, translated**: the SM-TCR first stage, projected, is the translated first
stage in the generic collection experiment with the eager table. -/
theorem stage1_tcr
    (heval : ∀ pk a m, th.eval pk a m = pk.th (encA a, encL (thLen vp.params) (toList m)))
    (pk : Seed vp.params K Yt Dg MB) {β : Type}
    (oa : OracleComp (unifSpec + (SM_DT_TCR_challengeSpec Adrs M Yt +
      collectionSpec (TweakableHashCollection.cons th (I).collection))) β)
    (hoa : oa.AllQueriesSatisfy ChalInRange₂) :
    Prod.map id projTcr <$>
        (simulateQ (SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p) pk)
          oa).run ([], []) =
      (simulateQ (phase1E (ifaceTcr toList p) pk.th)
        (simulateQ (stage1Th toList th pk.gr (chalTcr (vp := vp) (Yt := Yt))) oa)).run
          ([], []) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_inv _ _ projTcr ChalInRange₂ InvTcr
    (step_tcr toList th p heval pk) (inv_tcr th p pk) oa hoa ([], []) (by simp [InvTcr])

/-- The winning condition of the SM-TCR experiment. -/
def winTcr (pk : Seed vp.params K Yt Dg MB) (Q : List (Adrs × M)) (out : ℕ × M) : Bool :=
  match Q[out.1]? with
  | none => false
  | some (t, mj) => decide (out.2 ≠ mj ∧ th.eval pk t out.2 = th.eval pk t mj)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [Inhabited Dg] in
/-- The winning condition of the generic experiment on the eager table is that of SM-TCR. -/
theorem pred_tcr
    (heval : ∀ pk a m, th.eval pk a m = pk.th (encA a, encL (thLen vp.params) (toList m)))
    (pk : Seed vp.params K Yt Dg MB) (Q : List (Adrs × M)) (out : ℕ × M) :
    simulateQ (fixedSliceImpl pk.th) (smtcrPred (embTcr toList) (projTcr (Q, [])).1 out) =
      pure (winTcr th pk Q out) := by
  obtain ⟨j, m⟩ := out
  simp only [smtcrPred, projTcr, List.getElem?_map, winTcr]
  cases h : Q[j]? with
  | none => simp
  | some e =>
    obtain ⟨t, mj⟩ := e
    by_cases hm : m = mj
    · simp [hm]
    · simp [hm, fixedSliceImpl, embTcr, heval, eq_comm]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] in
/-- The SM-TCR experiment with the public seed drawn first and the winning condition `winTcr`. -/
theorem experiment_eq_tcr (B : SM_DT_TCR_Adversary (Notions.smTcrMemberProblem th (I).collection p)) :
    SM_DT_TCR_Experiment B = (th.seedGen >>= fun pk =>
      (simulateQ (SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p) pk)
        B.choose).run ([], []) >>= fun z => B.forge z.1 pk >>= fun out =>
          pure (winTcr th pk z.2.1 out)) := by
  unfold SM_DT_TCR_Experiment
  refine bind_congr fun pk => bind_congr fun z => bind_congr fun out => ?_
  simp only [winTcr]
  split <;> rename_i h <;> simp [h]

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **SM-TCR of a `Th`-member in the ideal model** (Definition 4.4 with the collection of
Definition 4.12, Lemma 4.1 and the sharp classical row, `q₁ = 0`): if the attacked function reads
the `Th` table at the encoded tweak and an injective encoding `toList` of its messages of length
at most `thLen`, and the reduction's second stage makes at most `q₂` `Th_λ` queries and reads the
hidden tables only through them, and its first stage challenges only in-range tweaks, then
`SM_DT_TCR_Advantage B ≤ (q₂ + 1)/|Y|`. -/
theorem tcr_advantage_le (hinj : Function.Injective toList)
    (hlen : ∀ m, (toList m).length ≤ thLen vp.params)
    (hseed : th.seedGen = $ᵗ (Seed vp.params K Yt Dg MB))
    (heval : ∀ pk a m, th.eval pk a m = pk.th (encA a, encL (thLen vp.params) (toList m)))
    (B : SM_DT_TCR_Adversary (Notions.smTcrMemberProblem th (I).collection p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage B ≤ (q₂ + 1) / Fintype.card Yt := by
  have hemb : Function.Injective (embTcr (vp := vp) toList) := fun m₁ m₂ h =>
    hinj (encL_inj (hlen m₁) (hlen m₂) h)
  unfold SM_DT_TCR_Advantage
  rw [experiment_eq_tcr, hseed, ← prEvent_eq_evalDist_singleton]
  refine prEvent_seed_le_th _ fun k gr hsl => ?_
  have h1 : ($ᵗ (ThTab vp.params Yt) >>= fun th' =>
      (simulateQ (SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p)
        ((k, th', gr, hsl) : Seed vp.params K Yt Dg MB)) B.choose).run ([], []) >>= fun z =>
          B.forge z.1 (k, th', gr, hsl) >>= fun out =>
            pure (winTcr th (k, th', gr, hsl) z.2.1 out)) =ᵈ
      ($ᵗ (ThTab vp.params Yt) >>= fun f => eagerGame (ifaceTcr toList p)
        (advTcr toList th p hb k gr hsl) f) := by
    refine EvalDistEq.bind_right _ fun th' => ?_
    let pk : Seed vp.params K Yt Dg MB := (k, th', gr, hsl)
    refine (EvalDistEq.bind_congr_of_support _ fun z hz =>
      EvalDistEq.bind_left (forge_evalDistEq hb hob (hgood z.1 ?_)
        (pk := pk) (pk' := seed₀ k gr hsl) ⟨rfl, rfl⟩) _).trans (evalDistEq_of_eq ?_)
    · exact support_simulateQ_run'_subset
        (SM_DT_TCR_oracles (Notions.smTcrMemberProblem th (I).collection p) pk) B.choose ([], [])
        (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
    · have hs1 := stage1_tcr toList th p heval pk B.choose hr
      change _ = (do
        let z ← (simulateQ (phase1E (ifaceTcr toList p) pk.th)
          (simulateQ (stage1Th toList th pk.gr (chalTcr (vp := vp) (Yt := Yt))) B.choose)).run
            ([], [])
        let w ← simulateQ (roE pk.th) (simulateQ (stage2Th pk.gr) (hb.progM z.1 (seed₀ k gr hsl)))
        simulateQ (fixedSliceImpl pk.th) (smtcrPred (embTcr toList) z.2.1 w))
      rw [← hs1, bind_map_left]
      refine bind_congr fun z => ?_
      rw [simulateQ_roE_stage2Th k th' gr hsl]
      refine bind_congr fun out => ?_
      exact (pred_tcr toList th heval pk z.2.1 out).symm
  rw [(h1.trans (game0_evalDistEq (ifaceTcr toList p) (advTcr toList th p hb k gr hsl)).symm).prEvent_eq]
  have h := Rows.SmTcr.collSucc_le (P := Unit) hemb p (advTcr toList th p hb k gr hsl)
    (fun st _ => isQueryBoundP_stage2Th gr (hb.queryBound st _))
  simpa using h

end Tcr






/-! ## The SM-TCR terms of Theorem 4.1 -/

section Members

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
theorem thList_injective (i : Primitives.Member) (hi : i ≠ .grind) :
    Function.Injective (thList (vp := vp) (K := K) (Yt := Yt) (Dg := Dg) (MB := MB) (yb := yb) i) := by
  cases i
  · intro x y h
    exact (List.cons.inj h).1
  · intro x y h
    simp only [thList, List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  all_goals first
    | exact absurd rfl hi
    | exact fun x y h => Vector.toList_inj.1 h

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
theorem thList_length_le (i : Primitives.Member) (x : (I).MemberMsg i) :
    (thList i x).length ≤ thLen vp.params := by
  cases i
  · change Yt at x
    exact (show ([x] : List Yt).length ≤ _ by
      simp only [List.length_singleton]; unfold thLen; omega)
  · change Yt × Yt at x
    exact (show ([x.1, x.2] : List Yt).length ≤ _ by
      simp only [List.length_cons, List.length_nil]; unfold thLen; omega)
  · change Vector Yt vp.params.k at x
    exact (show x.toList.length ≤ _ by rw [Vector.length_toList]; unfold thLen; omega)
  · change Vector Yt vp.params.lsl at x
    exact (show x.toList.length ≤ _ by rw [Vector.length_toList]; unfold thLen; omega)
  · change Vector Yt vp.params.lsf at x
    exact (show x.toList.length ≤ _ by rw [Vector.length_toList]; unfold thLen; omega)
  · exact (show ([] : List Yt).length ≤ _ by simp)

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **Stateless SM-TCR terms** (`Slhdsa.B_tcrF_wots`, `B_tcrH_xmss`, `B_tcrThK`, `B_tcrThLsl`,
`B_tcrH_fors`, `B_tcrF_fors`): SM-TCR of a member `Th_i ∈ Th_λ`, `i ≠ H_grind`. -/
theorem tcr_member_advantage_le (i : Primitives.Member) (hi : i ≠ .grind)
    [DecidableEq ((I).MemberMsg i)] {p : ℕ}
    (B : SM_DT_TCR_Adversary (Notions.smTcrMemberProblem
      ((I).member ($ᵗ (Seed vp.params K Yt Dg MB)) i) (I).collection p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage B ≤ (q₂ + 1) / Fintype.card Yt :=
  tcr_advantage_le (thList i) _ p (thList_injective i hi) (thList_length_le i) rfl
    (fun pk a m => memberEval_of_ne_grind i hi pk a m) B hb hob hgood hr

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **Claim 4.5 term** (`B4SPre`): SM-TCR of `F ∈ Th_λ`. -/
theorem tcrF_advantage_le {p : ℕ}
    (B : SM_DT_TCR_Adversary (Fxmss.Rom.probTcrF I p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage B ≤ (q₂ + 1) / Fintype.card Yt :=
  tcr_advantage_le (M := Yt) (thList .F) _ p (thList_injective (vp := vp) (K := K) (Dg := Dg) (MB := MB) (yb := yb) .F (by decide)) (thList_length_le .F) rfl
    (fun _ _ _ => rfl) B hb hob hgood hr

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **Claim 4.8 term** (`B7SPre`): SM-TCR of `H ∈ Th_λ`. -/
theorem tcrH_advantage_le {p : ℕ}
    (B : SM_DT_TCR_Adversary (Fxmss.Rom.probTcrH I p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage B ≤ (q₂ + 1) / Fintype.card Yt :=
  tcr_advantage_le (M := Yt × Yt) (thList .H) _ p (thList_injective (vp := vp) (K := K) (Dg := Dg) (MB := MB) (yb := yb) .H (by decide)) (thList_length_le .H) rfl
    (fun _ _ _ => rfl) B hb hob hgood hr

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **Claim 4.7 term** (`B6SPre`): SM-TCR of `Th_lsf ∈ Th_λ`. -/
theorem tcrLsf_advantage_le {p : ℕ}
    (B : SM_DT_TCR_Adversary (Fxmss.Rom.probTcrLsf I p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage B ≤ (q₂ + 1) / Fintype.card Yt :=
  tcr_advantage_le (M := Vector Yt vp.params.lsf) (thList .thLsf) _ p (thList_injective (vp := vp) (K := K) (Dg := Dg) (MB := MB) (yb := yb) .thLsf (by decide))
    (thList_length_le .thLsf) rfl (fun _ _ _ => rfl) B hb hob hgood hr

end Members

/-! ## Instantiation at the terms of `Ideal.succ_lift_le` -/

section Instances

open scoped Classical
open Shrincs

variable [SampleableType Dg] {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg]
  (enc : MsgEnc Msg)

omit [Fintype Msg] in
/-- The bound applies to the term of `B6SPre` (Claim 4.7) of `Ideal.succ_lift_le`. -/
theorem tcr_B6SPre_le {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) {q₂ : ℕ}
    (hb : Stage2ThBound I (B6SPre I Msg enc (lift enc A).toForger).forge q₂)
    {Good : (B6SPre I Msg enc (lift enc A).toForger).State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support (B6SPre I Msg enc (lift enc A).toForger).choose, Good st)
    (hr : (B6SPre I Msg enc (lift enc A).toForger).choose.AllQueriesSatisfy ChalInRange₂) :
    SM_DT_TCR_Advantage (B6SPre I Msg enc (lift enc A).toForger) ≤
      (q₂ + 1) / Fintype.card Yt :=
  tcrLsf_advantage_le _ hb hob hgood hr

omit [Fintype Msg] [Nontrivial Msg] in
/-- The bound applies to the term of `Slhdsa.B_tcrF_wots` of `Ideal.succ_lift_le`. -/
theorem tcr_B_tcrF_wots_le {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    {q₂ : ℕ}
    (hb : Stage2ThBound I (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)).forge q₂)
    {Good : (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)).State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc
        (lift enc A).toShrincsAdversary)).choose, Good st)
    (hr : (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)).choose.AllQueriesSatisfy
        ChalInRange₂) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      (q₂ + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .F (by decide) _ hb hob hgood hr

end Instances

end ShrincsSecurity.Ideal.Games

end
