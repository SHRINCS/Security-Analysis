module

public import ShrincsSecurity.Ideal.Games.UdPreCore
public import ShrincsSecurity.Ideal.Games.Common
public import ShrincsSecurity.Ideal.Range

/-!
# SM-UD of `F ∈ Th_λ` in the ideal model

`SHRINCS-Security-Analysis.pdf`, Definition 4.6 (SM-UD) for the member `F` of the collection
`Th_λ` (Definition 4.12; Claim 4.4 of the stateful hop chain and the SM-UD terms of the stateless
chain), with the classical row of Table 6 (p. 77), `InSec^{sm-ud}(F; q) ≤ q/|M|`, here with
`M = Y` (`F : Y → Y`), in the ideal model of Section 6.3 (the `Th` table is part of the public
seed, `Ideal/Primitives.lean`).

## Statement

For an adversary `B` of `Fxmss.Rom.probUD I p` — the problem of the reductions `B3SPre γ` and
`Slhdsa.B_ud γ` — given

* `hb : Stage2ThBound I B.distinguish q₂`: the second stage is an explicit program with at most
  `q₂` evaluations of `Th_λ`;
* `hob : ThObliviousOn … Good hb.progM` and `hgood`: the program reads the hidden tables only
  through its evaluations, on the states the first stage produces;
* `hr : B.pick.AllQueriesSatisfy ChalInRange₁`: every challenge tweak is in range, so that `encA`
  separates it from every other tweak;

`ud_advantage_le : SM_DT_UD_Advantage B ≤ q₂/|Y|`.

The collection queries of the first stage cost nothing (Lemma 4.1 with `q₁ = 0`): the first stage
never sees the seed, and the reservation rule keeps its collection queries off the challenge rows.

## Proof

The experiment is the frame game of `Ideal/Games/UdPreCore.lean` at the fixed visible part,
`H_grind` and `H_msg^sl` tables of the seed (`pTrue_seed_le`), after replacing the second stage
by its explicit program at a seed with fixed hidden tables (`forge_evalDistEq`); then
`Frame.ud_le`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity UdPre
open SLHDSA (Adrs Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-! ## The frame of `F ∈ Th_λ` -/

variable (vp K Yt Dg MB yb) in
/-- The collection queries of the member problems of `F`. -/
abbrev CQ : Type :=
  (i : Option Primitives.Member) × Adrs ×
    (TweakableHashCollection.cons (Fxmss.Rom.thF I) (I).collection).Msg i

/-- The `Th`-table column a collection query reads (`none` for `H_grind`). -/
def cRd : CQ vp K Yt Dg MB yb → Option (ListCode Yt (thLen vp.params))
  | ⟨none, _, x⟩ => some (encL (thLen vp.params) [x])
  | ⟨some i, _, x⟩ => if i = .grind then none else some (encL (thLen vp.params) (thList i x))

/-- The value of an `H_grind` evaluation at the grinding table `gr` (`default` for the members
read from the `Th` table). -/
noncomputable def grVal (gr : GrTab vp.params Yt Dg) :
    (i : Primitives.Member) → Adrs → (I).MemberMsg i → Yt
  | .grind, a, x => patchG vp.params K Yt Dg MB yb gr (encA a, x.1) x.2
  | _, _, _ => default

/-- The value of a collection query that does not read the `Th` table. -/
noncomputable def cGv (gr : GrTab vp.params Yt Dg) : CQ vp K Yt Dg MB yb → Yt
  | ⟨none, _, _⟩ => default
  | ⟨some i, a, x⟩ => grVal gr i a x

variable (yb) in
/-- **The frame of `F ∈ Th_λ`** at the grinding table `gr`: rows are encoded addresses, the hidden
input `x` sits in column `encL [x]`, admissible tweaks are the in-range addresses. -/
noncomputable def frameF (gr : GrTab vp.params Yt Dg) :
    Frame Adrs (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt (CQ vp K Yt Dg MB yb) where
  row := encA
  good := InRange
  row_ne := fun h hne => encA_ne_of_inRange h hne
  col x := encL (thLen vp.params) [x]
  qtw q := q.2.1
  rd := cRd
  gv := cGv gr

instance (gr : GrTab vp.params Yt Dg) : DecidablePred (frameF (K := K) (MB := MB) yb gr).good :=
  fun t => inferInstanceAs (Decidable (InRange t))

theorem thLen_pos : 1 ≤ thLen vp.params := by
  unfold thLen; omega

theorem frameF_col_injective (gr : GrTab vp.params Yt Dg) :
    Function.Injective (frameF (K := K) (MB := MB) yb gr).col := by
  intro x y h
  have h' : encL (thLen vp.params) [x] = encL (thLen vp.params) [y] := h
  have hl : [x].length ≤ thLen vp.params := by simpa using thLen_pos
  have hl' : [y].length ≤ thLen vp.params := by simpa using thLen_pos
  simpa using encL_inj hl hl' h'

/-- The collection of the member problems evaluates as the frame reads the table. -/
theorem cons_eval_eq (k : K) (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg)
    (hsl : HslTab vp.params Yt MB) (q : CQ vp K Yt Dg MB yb) :
    (TweakableHashCollection.cons (Fxmss.Rom.thF I) (I).collection).eval q.1 (k, th, gr, hsl)
      q.2.1 q.2.2 = (frameF yb gr).ev th q := by
  rcases q with ⟨_ | i, a, x⟩
  · rfl
  · by_cases hi : i = .grind
    · subst hi
      rfl
    · simp only [TweakableHashCollection.cons_eval_some, Frame.ev, frameF, cRd, hi, ite_false]
      exact memberEval_of_ne_grind i hi _ a x

/-! ## The second stage -/

/-- The `Th`-table point an evaluation of `Th_λ` reads (`none` for `H_grind`). -/
def thPt (q : Slhdsa.ThQuery I) : Option (ThDom vp.params Yt) :=
  if q.1 = .grind then none else some (encA q.2.1, encL (thLen vp.params) (thList q.1 q.2.2))
omit [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg] in
theorem stage2ThImpl_eq (k : K) (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg)
    (hsl : HslTab vp.params Yt MB) :
    stage2ThImpl I (k, th, gr, hsl) =
      O2 (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2) th) := by
  funext q
  rcases q with n | ⟨i, a, x⟩
  · rfl
  · by_cases hi : i = .grind
    · subst hi
      rfl
    · simp only [stage2ThImpl, O2, Frame.evT, thPt, hi, ite_false, Slhdsa.thRealImpl]
      exact congrArg pure (memberEval_of_ne_grind i hi
        ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB) a x)

omit [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg] in
theorem isEval_of_isThQuery (t : (Stage2ThSpec I).Domain) (h : IsEval t) : IsThQuery I t := by
  rcases t with _ | _
  · exact h.elim
  · trivial

/-! ## SM-UD -/

local notation "FF" => frameF (vp := vp) (K := K) (Yt := Yt) (Dg := Dg) (MB := MB) yb

omit [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt] in
/-- The frame's refusal test is the refusal test of a game whose challenge history has the same
tweaks. -/
theorem refused_iff {p : ℕ} {s : St Adrs Yt} (t : Adrs) {Q' : Type} (f : Q' → Adrs)
    (qs : List Q') (hqs : qs.map f = s.1.map Prod.fst) (hlen : qs.length = s.1.length) :
    Frame.Refused p s t ↔ (p ≤ qs.length ∨ ¬ TweakFresh f qs s.2 t) := by
  have hres : TweakReserved f qs t ↔ t ∈ s.1.map Prod.fst := by
    rw [← hqs]
    simp [TweakReserved, List.mem_map]
  simp only [Frame.Refused, TweakFresh, hlen, not_and_or, not_not, hres]

/-- The SM-UD state: challenge tweaks and collection tweaks. -/
def udProj (s : St Adrs Yt) : List Adrs × List Adrs := (s.1.map Prod.fst, s.2)

variable (K MB yb) in
/-- The answer generators of the two SM-UD worlds. -/
noncomputable def udGen (gr : GrTab vp.params Yt Dg) (u₀ : Option AdrsCode → Yt)
    (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt) :
    SM_DT_UD_World → Adrs → ProbComp (Yt × Yt)
  | .real => (FF gr).freshGen th
  | .ideal => (FF gr).simGen u₀

/-- **The SM-UD oracles** are the frame's oracles (fresh hidden inputs for the real world, fresh
answers for the ideal world), read through `udProj`. -/
theorem ud_proj (w : SM_DT_UD_World) (p : ℕ) (k : K)
    (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg) (hsl : HslTab vp.params Yt MB) (u₀ : Option AdrsCode → Yt)
    {σ : Type} (pick : OracleComp (Spec1 Adrs Yt (CQ vp K Yt Dg MB yb)) σ) (s : St Adrs Yt) :
    Prod.map id udProj <$>
        (simulateQ ((FF gr).impl p (udGen K MB yb gr u₀ th w) th) pick).run s =
      (simulateQ (SM_DT_UD_oracles w (Fxmss.Rom.probUD I p) (k, th, gr, hsl)) pick).run
        (udProj s) := by
  refine Notions.Generic.CollectionLemma.map_run_simulateQ_eq_of_allQueriesSatisfy _ _ _
    (fun _ => True) (fun i _ s => ?_) pick (allQueriesSatisfy_true pick) s
  rcases i with n | t | q
  · rw [Frame.impl_inl]
    simp [SM_DT_UD_oracles, udProj]
  · have e : (SM_DT_UD_oracles w (Fxmss.Rom.probUD I p) (k, th, gr, hsl) (.inr (.inl t))) =
        SM_DT_UD_challengeOracle w (Fxmss.Rom.probUD I p) (k, th, gr, hsl) t := rfl
    have hiff := refused_iff (p := p) (s := s) t id (udProj s).1 (by simp [udProj])
      (by simp [udProj])
    rw [Frame.impl_chal, e]
    by_cases h : Frame.Refused p s t
    · rw [ite_eq_left h]
      have := SM_DT_UD_challengeOracle_run_of_refused (world := w)
        (prob := Fxmss.Rom.probUD I p) (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB))
        (t := t) (qsChal := (udProj s).1) (twsColl := (udProj s).2) (hiff.1 h)
      refine Eq.trans ?_ this.symm
      simp
    · have h' := (not_or.1 (mt hiff.2 h))
      rw [ite_eq_right h]
      cases w
      · have := SM_DT_UD_challengeOracle_run_of_fresh_real (prob := Fxmss.Rom.probUD I p)
          (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (t := t)
          (qsChal := (udProj s).1) (twsColl := (udProj s).2) (Nat.lt_of_not_le h'.1)
          (not_not.1 h'.2)
        refine Eq.trans ?_ this.symm
        simp [udGen, Frame.freshGen, udProj, frameF, Fxmss.Rom.thF, TweakableHash.ofFun,
          Primitives.F]
      · have := SM_DT_UD_challengeOracle_run_of_fresh_ideal (prob := Fxmss.Rom.probUD I p)
          (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (t := t)
          (qsChal := (udProj s).1) (twsColl := (udProj s).2) (Nat.lt_of_not_le h'.1)
          (not_not.1 h'.2)
        refine Eq.trans ?_ this.symm
        simp [udGen, Frame.simGen, udProj]
  · have e : (SM_DT_UD_oracles w (Fxmss.Rom.probUD I p) (k, th, gr, hsl) (.inr (.inr q))) =
        collectionOracle id (Fxmss.Rom.probUD I p).thColl (k, th, gr, hsl) q := rfl
    have hiff : (FF gr).qtw q ∈ s.1.map Prod.fst ↔ TweakReserved id (udProj s).1 q.2.1 := by
      simp [udProj, TweakReserved, frameF]
    rw [Frame.impl_coll, e]
    by_cases h : (FF gr).qtw q ∈ s.1.map Prod.fst
    · rw [ite_eq_left h]
      have := collectionOracle_run_of_challenge_clash id (thColl := (Fxmss.Rom.probUD I p).thColl)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (twsColl := (udProj s).2) q
        (hiff.1 h)
      refine Eq.trans ?_ this.symm
      simp
    · rw [ite_eq_right h]
      have := collectionOracle_run_of_fresh id (thColl := (Fxmss.Rom.probUD I p).thColl)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (twsColl := (udProj s).2) q
        (mt hiff.2 h)
      refine Eq.trans ?_ this.symm
      simp only [map_pure, Prod.map, id, udProj, Prod.mk.injEq, pure_inj]
      exact ⟨congrArg some (cons_eval_eq k th gr hsl q).symm, trivial, rfl⟩

/-! ## Probability helpers -/

theorem evalDist_true_eq (mx : ProbComp Bool) : 𝒟[mx] {true} = pTrue mx := by
  rw [pTrue, prEvent_eq_evalDist_decide]
  simp

omit [Inhabited Yt] [Inhabited Dg] in
/-- The public seed sampled with the `Th` table innermost, comparing two games. -/
theorem pTrue_seed_le (F G : Seed vp.params K Yt Dg MB → ProbComp Bool) {ε : ℝ≥0∞}
    (h : ∀ k gr hsl, pTrue ($ᵗ (ThTab vp.params Yt) >>= fun th => F (k, th, gr, hsl)) ≤
      pTrue ($ᵗ (ThTab vp.params Yt) >>= fun th => G (k, th, gr, hsl)) + ε) :
    pTrue ($ᵗ (Seed vp.params K Yt Dg MB) >>= F) ≤
      pTrue ($ᵗ (Seed vp.params K Yt Dg MB) >>= G) + ε := by
  have hs : ∀ H : Seed vp.params K Yt Dg MB → ProbComp Bool,
      ($ᵗ (Seed vp.params K Yt Dg MB) >>= H) =ᵈ
        ($ᵗ K >>= fun k => $ᵗ (GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>= fun r =>
          $ᵗ (ThTab vp.params Yt) >>= fun th => H (k, th, r)) := by
    intro H
    have e : ($ᵗ (Seed vp.params K Yt Dg MB) >>= H) =
        ($ᵗ (K × ThTab vp.params Yt × GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>=
          fun x => H x) := rfl
    rw [e, uniformSample_prod_eq]
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun k => ?_
    rw [uniformSample_prod_eq ((ThTab vp.params Yt))]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [pTrue, (hs F).prEvent_eq, pTrue, (hs G).prEvent_eq]
  refine pTrue_bind_le _ _ _ fun k => pTrue_bind_le _ _ _ fun r => ?_
  exact h k r.1 r.2

/-! ## SM-UD: the main theorem -/

/-- The empty `Th` table. -/
def th₀ : ThTab vp.params Yt := fun _ => default

/-- The empty `H_grind` table. -/
def gr₀ : GrTab vp.params Yt Dg := fun _ _ => default

/-- The seed with the hidden tables replaced by the empty ones. -/
def blank (pk : Seed vp.params K Yt Dg MB) : Seed vp.params K Yt Dg MB := (pk.k, th₀, gr₀, pk.hsl)

omit [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [Inhabited Dg] in
theorem sameVisible_blank (pk : Seed vp.params K Yt Dg MB) : SameVisible pk (blank pk) :=
  ⟨rfl, rfl⟩

/-- **The SM-UD experiment of `F ∈ Th_λ` as a frame game**, at the visible part, `H_grind` and
`H_msg^sl` tables of the seed. -/
theorem ud_exp_eq (w : SM_DT_UD_World) {p q₂ : ℕ} (B : SM_DT_UD_Adversary (Fxmss.Rom.probUD I p))
    (hb : Stage2ThBound I B.distinguish q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM) (hgood : ∀ st ∈ support B.pick, Good st)
    (u₀ : Option AdrsCode → Yt) :
    SM_DT_UD_Experiment w B =ᵈ ($ᵗ (Seed vp.params K Yt Dg MB) >>= fun pk =>
      (simulateQ ((FF pk.gr).impl p (udGen K MB yb pk.gr u₀ pk.th w) pk.th) B.pick).run ([], [])
        >>= fun z => simulateQ (O2 (Frame.evT thPt (fun q => grVal pk.gr q.1 q.2.1 q.2.2) pk.th))
          (hb.progM z.1 (blank pk))) := by
  unfold SM_DT_UD_Experiment
  refine EvalDistEq.bind_right _ fun pk => ?_
  obtain ⟨k, th, gr, hsl⟩ := pk
  have hproj := ud_proj w p k th gr hsl u₀ B.pick ([], [])
  simp only [udProj, List.map_nil] at hproj
  rw [← hproj, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hst : Good z.1 := hgood _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  refine (forge_evalDistEq hb hob hst (sameVisible_blank (k, th, gr, hsl))).trans ?_
  exact evalDistEq_of_eq (congrArg (fun O => simulateQ O (hb.progM z.1 (blank (k, th, gr, hsl))))
    (stage2ThImpl_eq k th gr hsl))

/-- **SM-UD of `F ∈ Th_λ` in the ideal model** (Definition 4.6; Table 6, classical row `q/|M|`,
here `M = Y` and `q = q₂`): for every adversary of `Fxmss.Rom.probUD I p` whose second stage
makes at most `q₂` evaluations of `Th_λ` (and reads the hidden tables only through them) and
whose challenge tweaks are in range, `Adv ≤ q₂/|Y|`. The first stage's collection queries are
free (Lemma 4.1 with `q₁ = 0`). -/
theorem ud_advantage_le {p q₂ : ℕ} (B : SM_DT_UD_Adversary (Fxmss.Rom.probUD I p))
    (hb : Stage2ThBound I B.distinguish q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM) (hgood : ∀ st ∈ support B.pick, Good st)
    (hr : B.pick.AllQueriesSatisfy ChalInRange₁) :
    SM_DT_UD_Advantage B ≤ (q₂ : ℝ≥0∞) / Fintype.card Yt := by
  set u₀ : Option AdrsCode → Yt := fun _ => default
  have hpick : ∀ gr : GrTab vp.params Yt Dg, B.pick.AllQueriesSatisfy (ChalGood (FF gr)) :=
    fun gr => hr.mono fun t h => by
      rcases t with _ | t | _ <;> trivial
  have hq : ∀ (k : K) (hsl : HslTab vp.params Yt MB) st (l : List (Adrs × Yt)),
      (hb.progM st (k, th₀, gr₀, hsl)).IsQueryBoundP (IsEval (Qd := Slhdsa.ThQuery I) (Y := Yt))
        q₂ := fun k hsl st _ =>
    IsQueryBoundP.of_imp isEval_of_isThQuery (hb.queryBound st _)
  have key : ∀ k gr hsl,
      (FF gr).game p (FF gr).freshGen B.pick (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2))
          (fun st _ => hb.progM st (k, th₀, gr₀, hsl)) =
        ($ᵗ (ThTab vp.params Yt) >>= fun th =>
          (simulateQ ((FF gr).impl p (udGen K MB yb gr u₀ th .real) th) B.pick).run ([], [])
            >>= fun z => simulateQ (O2 (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2) th))
              (hb.progM z.1 (blank (k, th, gr, hsl)))) ∧
      (FF gr).game p (fun _ => (FF gr).simGen u₀) B.pick
          (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2))
          (fun st _ => hb.progM st (k, th₀, gr₀, hsl)) =
        ($ᵗ (ThTab vp.params Yt) >>= fun th =>
          (simulateQ ((FF gr).impl p (udGen K MB yb gr u₀ th .ideal) th) B.pick).run ([], [])
            >>= fun z => simulateQ (O2 (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2) th))
              (hb.progM z.1 (blank (k, th, gr, hsl)))) := fun _ _ _ => ⟨rfl, rfl⟩
  unfold SM_DT_UD_Advantage MeasureTheory.Measure.boolDist
  rw [evalDist_true_eq, evalDist_true_eq, ENNReal.div_eq_inv_mul, mul_comm,
    ENNReal.absDiff_le_iff]
  simp only [pTrue]
  rw [((ud_exp_eq .real B hb hob hgood u₀).prEvent_eq _),
    ((ud_exp_eq .ideal B hb hob hgood u₀).prEvent_eq _)]
  constructor
  · refine pTrue_seed_le _ _ fun k gr hsl => ?_
    rw [← (key k gr hsl).1, ← (key k gr hsl).2]
    exact ((FF gr).ud_le p u₀ (frameF_col_injective gr) B.pick (hpick gr) thPt _ _
      (hq k hsl)).1
  · refine pTrue_seed_le _ _ fun k gr hsl => ?_
    rw [← (key k gr hsl).1, ← (key k gr hsl).2]
    exact ((FF gr).ud_le p u₀ (frameF_col_injective gr) B.pick (hpick gr) thPt _ _
      (hq k hsl)).2

end ShrincsSecurity.Ideal.Games
