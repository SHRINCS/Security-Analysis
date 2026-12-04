module

public import ShrincsSecurity.Ideal.Games.Tcr

/-!
# SM-TCR-EXCL of `Th_{2∪lsf}` in the ideal model

`SHRINCS-Security-Analysis.pdf`, **Definition 4.7** (SM-TCR-EXCL) with the collection of
**Definition 4.12**, **Claim 4.9**, **Lemma 4.1** (classical part) and **Theorem E.1** (classical,
sharp form `(q₂ + 1)/|N| + q₁/|P|`), for the ideal bundle `idealPr` (Assumption 4.1).

## Statement

`excl_succ_le`: for every reduction `B` against `Fxmss.Rom.probExcl idealPr p` whose second stage
makes at most `q₂` queries to `Th_λ` and reads the hidden tables only through them
(`ThObliviousOn`), and whose first stage challenges only in-range tweaks (`ChalInRange₂`),

`SMTCRExcl_Succ B ≤ (q₂ + 1)/|Y|`,

provided `l_sf ≠ 2`: `Th_{2∪lsf}` is `H` on pairs and `Th_lsf` on `l_sf`-tuples, both reading the
`Th` table at the encoded message list; the paper selects the member by the message length, and
with `l_sf = 2` a pair and a 2-tuple with the same entries would be distinct messages with the same
image (a trivial collision).

## Proof

As for SM-TCR (`Ideal/Games/Tcr.lean`). The tweak partition `shrincsX` (Claim 4.9) is carried to
the encoded tweaks (`exclX`; `encA` commutes with `partner` on in-range addresses, `encOmega_iff`).
The collection experiment of Definition 4.12 for Definition 4.7 is `CollectionLemma.collInterface`
of the interface `SmTcrExcl.interface` with the partner-reserving reservation `exclReservation`
(`excl_discipline`); Lemma 4.1 (`prEvent_game0_collInterface_le`, `q₁ = 0`) and Theorem E.1
(`SmTcrExcl.succ_le`) give the bound.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity Notions Notions.Generic HiddenSlice CollectionLemma
open SLHDSA (Adrs Bytes)

/-! ## The partition on encoded tweaks -/

section Partition

/-- The address of an address code. -/
def decA (c : AdrsCode) : Adrs :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩

theorem inRange_decA (c : AdrsCode) : InRange (decA c) :=
  ⟨c.1.2, c.2.1.2, c.2.2.1.2, c.2.2.2.1.2, c.2.2.2.2.1.2, c.2.2.2.2.2.2⟩

theorem encA_decA (c : AdrsCode) : encA (decA c) = some c := by
  have h := inRange_decA c
  unfold encA
  simp only [h, ↓reduceDIte]
  rfl

theorem decA_of_encA {a : Adrs} {c : AdrsCode} (h : encA a = some c) : decA c = a := by
  have ha : InRange a := by
    by_contra hna
    simp [encA, hna] at h
  exact encA_inj (inRange_decA c) ha (by rw [encA_decA, h])

theorem inRange_shrincsPartner {a : Adrs} (h : InRange a) :
    InRange (Fxmss.Rom.shrincsX.partner a) := by
  change InRange (Fxmss.Rom.shrincsPartner a)
  unfold Fxmss.Rom.shrincsPartner
  split_ifs
  · exact ⟨h.1, h.2.1, by simp [omega, SfType.toCode], h.2.2.2⟩
  · exact ⟨h.1, h.2.1, by simp [omegaInv, SfType.toCode], h.2.2.2⟩
  · exact h

/-- The class of an encoded tweak (`T₁` for the out-of-range point). -/
def exclCls : Option AdrsCode → TweakClass
  | none => .one
  | some c => Fxmss.Rom.shrincsCls (decA c)

/-- The partner of an encoded tweak (the out-of-range point is its own partner). -/
def exclPartner : Option AdrsCode → Option AdrsCode
  | none => none
  | some c => encA (Fxmss.Rom.shrincsPartner (decA c))

theorem exclPartner_encA {a : Adrs} (ha : InRange a) :
    exclPartner (encA a) = encA (Fxmss.Rom.shrincsX.partner a) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (encA_of_inRange ha)
  rw [hc]
  change encA (Fxmss.Rom.shrincsPartner (decA c)) = _
  rw [decA_of_encA hc]
  rfl

theorem exclCls_encA {a : Adrs} (ha : InRange a) :
    exclCls (encA a) = Fxmss.Rom.shrincsX.cls a := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (encA_of_inRange ha)
  rw [hc]
  change Fxmss.Rom.shrincsCls (decA c) = _
  rw [decA_of_encA hc]
  rfl

/-- **The tweak partition of Claim 4.9 on encoded tweaks.** -/
def exclX : ExclusiveTweaks (Option AdrsCode) where
  cls := exclCls
  partner := exclPartner
  partner_partner t := by
    rcases t with _ | c
    · rfl
    · have h := exclPartner_encA (inRange_decA c)
      rw [encA_decA] at h
      change exclPartner (exclPartner (some c)) = some c
      rw [h, exclPartner_encA (inRange_shrincsPartner (inRange_decA c))]
      rw [Fxmss.Rom.shrincsX.partner_partner, encA_decA]
  cls_partner t := by
    rcases t with _ | c
    · rfl
    · have h := exclPartner_encA (inRange_decA c)
      rw [encA_decA] at h
      change exclCls (exclPartner (some c)) = (exclCls (some c)).swap
      rw [h, exclCls_encA (inRange_shrincsPartner (inRange_decA c))]
      exact Fxmss.Rom.shrincsX.cls_partner _
  partner_of_one t h := by
    rcases t with _ | c
    · rfl
    · have h' := exclPartner_encA (inRange_decA c)
      rw [encA_decA] at h'
      rw [h', Fxmss.Rom.shrincsX.partner_of_one _ h, encA_decA]

/-- For an in-range tweak `T_j`, membership in `Ω(T_j)` is membership of the encodings. -/
theorem encOmega_iff {tj : Adrs} (hj : InRange tj) (t : Adrs) :
    t ∈ Fxmss.Rom.shrincsX.Omega tj ↔ encA t ∈ exclX.Omega (encA tj) := by
  simp only [ExclusiveTweaks.mem_Omega_iff]
  change t = tj ∨ t = Fxmss.Rom.shrincsX.partner tj ↔
    encA t = encA tj ∨ encA t = exclPartner (encA tj)
  rw [exclPartner_encA hj, encA_eq_iff hj,
    encA_eq_iff (inRange_shrincsPartner hj)]

end Partition

/-! ## Definition 4.12 for Definition 4.7: the reservation discipline -/

section Discipline

variable {T M N : Type} [DecidableEq T] [DecidableEq M] [DecidableEq N] [SampleableType N]

/-- The reservation data of SM-TCR-EXCL (Definition 4.12 with Definition 4.7): a challenge at `T`
reserves `Ω(T) = {T, partner T}`; the challenge history reserves the sets of its tweaks. -/
def exclReservation (X : ExclusiveTweaks T) (p : ℕ) :
    Reservation (SmTcrExcl.ChalSpec T M N) (SmTcrExcl.ChalList T M N) T where
  res Q t := Q.any fun e => decide (t ∈ X.Omega e.1.1)
  chalRes d t := decide (t ∈ X.Omega d.1)
  refused Q d := decide (SmTcrExcl.Refused X p Q d.1)
  refuse _ := none
  accepted _ a := a.isSome

omit [SampleableType N] in
/-- SM-TCR-EXCL obeys the reservation discipline of Lemma 4.1. -/
theorem excl_discipline (X : ExclusiveTweaks T) (p : ℕ) :
    Discipline (SmTcrExcl.interface (M := M) (N := N) X p) (exclReservation X p) where
  accepted_refuse _ := rfl
  run_of_refused Q d h := by
    have h' : SmTcrExcl.Refused X p Q d.1 := of_decide_eq_true h
    change (StateT.mk fun Q => if SmTcrExcl.Refused X p Q d.1 then pure (none, Q) else _).run Q = _
    simp only [StateT.run_mk, h', ↓reduceIte]
    rfl
  impl_queries Q d h := by
    have h' : ¬ SmTcrExcl.Refused X p Q d.1 := of_decide_eq_false h
    change ((StateT.mk fun Q => if SmTcrExcl.Refused X p Q d.1 then pure (none, Q) else
      (fun y => (some y, Q ++ [(d, y)])) <$> (liftM ((unifSpec + SliceSpec (T × M) N).query
        (.inr d)) : OracleComp (unifSpec + SliceSpec (T × M) N) N)).run Q).AllQueriesSatisfy _
    simp only [StateT.run_mk, h', ↓reduceIte]
    rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (by
      simp [SliceIn, exclReservation, ExclusiveTweaks.self_mem_Omega]))
      fun _ => allQueriesSatisfy_pure _ _
  impl_support Q d h z hz := by
    have h' : ¬ SmTcrExcl.Refused X p Q d.1 := of_decide_eq_false h
    change z ∈ support ((StateT.mk fun Q => if SmTcrExcl.Refused X p Q d.1 then pure (none, Q) else
      (fun y => (some y, Q ++ [(d, y)])) <$> (liftM ((unifSpec + SliceSpec (T × M) N).query
        (.inr d)) : OracleComp (unifSpec + SliceSpec (T × M) N) N)).run Q) at hz
    simp only [StateT.run_mk, h', ↓reduceIte] at hz
    rw [support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    refine ⟨rfl, funext fun t => ?_⟩
    simp [exclReservation, List.any_append]
  pred_queries Q out := by
    change (SmTcrExcl.win X Q out).AllQueriesSatisfy _
    obtain ⟨j, t, m⟩ := out
    unfold SmTcrExcl.win
    cases he : Q[j]? with
    | none => exact allQueriesSatisfy_pure _ _
    | some e =>
      dsimp only
      split_ifs with hc
      · rw [map_eq_bind_pure_comp]
        refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ?_)
          fun _ => allQueriesSatisfy_pure _ _
        change (Q.any fun e => decide (t ∈ X.Omega e.1.1)) = true
        exact List.any_eq_true.2 ⟨e, List.mem_of_getElem? he, by simpa using hc.1⟩
      · exact allQueriesSatisfy_pure _ _

end Discipline

/-! ## The ideal-model game -/

section Ideal

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The messages of `Th_{2∪lsf}`: pairs and `l_sf`-tuples. -/
abbrev ExclMsg (P : Params) (Yt : Type) : Type := (Yt × Yt) ⊕ Vector Yt P.lsf

/-- The message list read by `Th_{2∪lsf}`. -/
def exclList : ExclMsg vp.params Yt → List Yt
  | .inl lr => [lr.1, lr.2]
  | .inr v => v.toList

/-- The encoded message of `Th_{2∪lsf}`. -/
def embX (m : ExclMsg vp.params Yt) : ListCode Yt (thLen vp.params) :=
  encL (thLen vp.params) (exclList m)

omit [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt] in
theorem exclList_length_le (m : ExclMsg vp.params Yt) :
    (exclList m).length ≤ thLen vp.params := by
  rcases m with lr | v
  · simp [exclList, thLen]
  · simp only [exclList, Vector.length_toList, thLen]
    omega

omit [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] in
/-- With `l_sf ≠ 2` the two members of `Th_{2∪lsf}` read disjoint message lists. -/
theorem embX_injective (hlsf : vp.params.lsf ≠ 2) :
    Function.Injective (embX (vp := vp) (Yt := Yt)) := by
  intro m₁ m₂ h
  have h' := encL_inj (exclList_length_le m₁) (exclList_length_le m₂) h
  rcases m₁ with ⟨a, b⟩ | v <;> rcases m₂ with ⟨c, d⟩ | w
  · simp only [exclList, List.cons.injEq, and_true] at h'
    rw [h'.1, h'.2]
  · have := congrArg List.length h'
    simp [exclList] at this
    exact absurd this.symm hlsf
  · have := congrArg List.length h'
    simp [exclList] at this
    exact absurd this hlsf
  · simp only [exclList] at h'
    rw [Vector.toList_inj.1 h']

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
theorem thExcl_eval (pk : Seed vp.params K Yt Dg MB) (a : Adrs) (m : ExclMsg vp.params Yt) :
    (Fxmss.Rom.thExcl I).eval pk a m = pk.th (encA a, embX m) := by
  rcases m with lr | v <;> rfl

/-- The generic challenge oracle of SM-TCR-EXCL on encoded tweaks and messages. -/
abbrev XSpec (P : Params) (Yt : Type) :=
  SmTcrExcl.ChalSpec (Option AdrsCode) (ListCode Yt (thLen P)) Yt

/-- Challenge queries `(T, m)` become generic challenges at `(encA T, embX m)`. -/
def chalX : QueryImpl (SMTCRExcl_challengeSpec Adrs (ExclMsg vp.params Yt) Yt)
    (OracleComp (GSpec vp.params Yt (XSpec vp.params Yt))) := fun tm =>
  liftM ((GSpec vp.params Yt (XSpec vp.params Yt)).query
    (.inr (.inr (.inl (encA tm.1, embX tm.2)))))

/-- Collection queries of `Th_λ` against the hidden `Th` table (as `collQ`, without an attacked
member). -/
noncomputable def collQX (gr : GrTab vp.params Yt Dg) {ιc : Type} (cs : OracleSpec ιc) :
    QueryImpl (collectionSpec (I).collection) (OracleComp (GSpec vp.params Yt cs))
  | ⟨.grind, a, x⟩ =>
      Option.map (fun _ => patchG vp.params K Yt Dg MB yb gr (encA a, x.1) x.2) <$>
        collQuery (encA a, encL (thLen vp.params) [])
  | ⟨i, a, x⟩ => collQuery (encA a, encL (thLen vp.params) (thList i x))

/-- The first stage of SM-TCR-EXCL against the hidden `Th` table. -/
noncomputable def stage1X (gr : GrTab vp.params Yt Dg) :
    QueryImpl (unifSpec + (SMTCRExcl_challengeSpec Adrs (ExclMsg vp.params Yt) Yt +
      collectionSpec (I).collection)) (OracleComp (GSpec vp.params Yt (XSpec vp.params Yt)))
  | .inl n => liftM ((GSpec vp.params Yt (XSpec vp.params Yt)).query (.inl n))
  | .inr (.inl d) => chalX d
  | .inr (.inr q) => collQX gr _ q

/-- **The translated SM-TCR-EXCL adversary** of the generic collection experiment. -/
noncomputable def advX {p : ℕ} {B : SMTCRExclAdversary (Fxmss.Rom.probExcl I p)} {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) (k : K) (gr : GrTab vp.params Yt Dg)
    (hsl : HslTab vp.params Yt MB) :
    HiddenSlice.Adversary Unit (ThDom vp.params Yt) Yt
      (XSpec vp.params Yt + CollSpec (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
      B.State (ℕ × Option AdrsCode × ListCode Yt (thLen vp.params)) 0 where
  A1 := simulateQ (stage1X gr) B.choose
  A2 st _ := (fun out : ℕ × Adrs × ExclMsg vp.params Yt => (out.1, encA out.2.1, embX out.2.2)) <$>
    simulateQ (stage2Th gr) (hb.progM st (seed₀ k gr hsl))
  queryBound := by
    refine isQueryBoundP_simulateQ_zero (fun t => ?_) B.choose
    rcases t with n | d | ⟨i, a, x⟩
    · simp [stage1X, isQueryBoundP_query_iff, IsROQuery]
    · simp [stage1X, chalX, isQueryBoundP_query_iff, IsROQuery]
    · cases i <;> simp [stage1X, collQX, collQuery, isQueryBoundP_query_iff, IsROQuery,
        isQueryBoundP_map_iff]

/-! ### The first stage -/

section Stage1

variable (p : ℕ)

/-- The generic collection experiment of SM-TCR-EXCL on encoded tweaks and messages. -/
abbrev ifaceX : Interface (ThDom vp.params Yt) Yt
    (XSpec vp.params Yt + CollSpec (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (SmTcrExcl.ChalList (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt ×
      List (Option AdrsCode))
    (ℕ × Option AdrsCode × ListCode Yt (thLen vp.params)) :=
  collInterface (SmTcrExcl.interface exclX p) (exclReservation exclX p)

/-- The state of the SM-TCR-EXCL game seen by the generic experiment on the table `th`: tweaks
and messages encoded, answers recorded, the collection tweaks in reverse order. -/
def projX (th : ThTab vp.params Yt) (s : SMTCRExclState Adrs (ExclMsg vp.params Yt)) :
    SmTcrExcl.ChalList (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt ×
      List (Option AdrsCode) :=
  (s.1.map fun e => ((encA e.1, embX e.2), th (encA e.1, embX e.2)), (s.2.map encA).reverse)

/-- Every challenge tweak recorded so far is in range. -/
def InvX (s : SMTCRExclState Adrs (ExclMsg vp.params Yt)) : Prop := ∀ e ∈ s.1, InRange e.1

omit [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] in
theorem reservedX_iff (th : ThTab vp.params Yt) {s : SMTCRExclState Adrs (ExclMsg vp.params Yt)}
    (hs : InvX s) (a : Adrs) :
    ExclReserved Fxmss.Rom.shrincsX s.1 a ↔
      (exclReservation (M := ListCode Yt (thLen vp.params)) (N := Yt) exclX p).res
        (projX th s).1 (encA a) = true := by
  simp only [ExclReserved, exclReservation, projX, List.any_map, List.any_eq_true,
    Function.comp_apply, decide_eq_true_eq]
  exact exists_congr fun e => and_congr_right fun he => encOmega_iff (hs e he) a

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] in
/-- A translated collection query on the generic experiment with the eager table. -/
theorem collQX_run (pk : Seed vp.params K Yt Dg MB) (q : (collectionSpec (I).collection).Domain)
    (st : SmTcrExcl.ChalList (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt ×
      List (Option AdrsCode)) :
    (simulateQ (phase1E (ifaceX p) pk.th) (collQX (yb := yb) pk.gr _ q)).run st =
      if (exclReservation (M := ListCode Yt (thLen vp.params)) (N := Yt) exclX p).res st.1
          (encA q.2.1) then pure (none, st) else
        pure (some ((I).collection.eval q.1 pk q.2.1 q.2.2), (st.1, encA q.2.1 :: st.2)) := by
  rcases q with ⟨i, a, x⟩
  cases i
  case grind =>
    simp [collQX, collQuery, phase1E, collInterface, collEval, fixedSliceImpl]
    split_ifs <;> rfl
  all_goals simp [collQX, collQuery, phase1E, collInterface, collEval, fixedSliceImpl]
  all_goals split_ifs <;> rfl

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **The first stage, translated**: on states whose challenge tweaks are in range, one accepted
query of the SM-TCR-EXCL game is one query of the generic collection experiment with the eager
table. -/
theorem step_excl (pk : Seed vp.params K Yt Dg MB)
    (t : (unifSpec + (SMTCRExcl_challengeSpec Adrs (ExclMsg vp.params Yt) Yt +
      collectionSpec (I).collection)).Domain)
    (ht : ChalInRange₂ t) (s : SMTCRExclState Adrs (ExclMsg vp.params Yt)) (hs : InvX s) :
    Prod.map id (projX pk.th) <$>
        (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk t).run s =
      (QueryImpl.compose (phase1E (ifaceX p) pk.th) (stage1X pk.gr) t).run (projX pk.th s) := by
  rcases t with n | ⟨a, m⟩ | q
  · simp [SMTCRExcl_oracles, stage1X, phase1E, coinImpl_run, QueryImpl.liftTarget]
  · have ha : InRange a := ht
    simp [SMTCRExcl_oracles, stage1X, chalX, phase1E, SMTCRExcl_challengeOracle,
      collInterface, collChal, SmTcrExcl.interface, SmTcrExcl.chalImpl, fixedSliceImpl]
    have hA : (∃ x ∈ (projX pk.th s).2, (exclReservation (M := ListCode Yt (thLen vp.params))
        (N := Yt) exclX p).chalRes (encA a, embX m) x = true) ↔
        ExclCollectionClash Fxmss.Rom.shrincsX s.2 a := by
      simp only [projX, List.mem_reverse, List.mem_map, exclReservation, decide_eq_true_eq,
        ExclCollectionClash]
      constructor
      · rintro ⟨x, ⟨l, hl, rfl⟩, h⟩
        exact ⟨l, hl, (encOmega_iff ha l).2 h⟩
      · rintro ⟨l, hl, h⟩
        exact ⟨encA l, ⟨l, hl, rfl⟩, (encOmega_iff ha l).1 h⟩
    have hB : SmTcrExcl.Refused exclX p (projX pk.th s).1 (encA a) ↔
        p ≤ s.1.length ∨ ExclReserved Fxmss.Rom.shrincsX s.1 a := by
      simp only [SmTcrExcl.Refused, projX, List.length_map, List.mem_map, ExclReserved]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
        exact ⟨e, he, (Fxmss.Rom.shrincsX.mem_Omega_comm _ _).1 ((encOmega_iff ha e.1).2 h)⟩
      · rintro ⟨e, he, h⟩
        exact ⟨_, ⟨e, he, rfl⟩,
          (encOmega_iff ha e.1).1 ((Fxmss.Rom.shrincsX.mem_Omega_comm _ _).1 h)⟩
    simp only [hA, hB]
    by_cases h1 : ExclCollectionClash Fxmss.Rom.shrincsX s.2 a
    · simp [h1]
      rfl
    · by_cases h2 : p ≤ s.1.length ∨ ExclReserved Fxmss.Rom.shrincsX s.1 a
      · rcases h2 with h2 | h2 <;> simp [h1, h2]
      · rw [not_or] at h2
        simp [h1, h2, projX, thExcl_eval]
  · change _ = (simulateQ (phase1E (ifaceX p) pk.th) (collQX (yb := yb) pk.gr _ q)).run _
    rw [collQX_run p pk]
    have hR := reservedX_iff p pk.th hs q.2.1
    by_cases h : ExclReserved Fxmss.Rom.shrincsX s.1 q.2.1
    · simp [SMTCRExcl_oracles, SMTCRExcl_collectionOracle, h, hR.1 h]
    · have h' : (exclReservation (M := ListCode Yt (thLen vp.params)) (N := Yt) exclX p).res
          (projX pk.th s).1 (encA q.2.1) = false := by
        simpa [hR] using h
      rw [h']
      simp [SMTCRExcl_oracles, SMTCRExcl_collectionOracle, h, projX]

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- Accepted queries keep the challenge tweaks in range. -/
theorem inv_excl (pk : Seed vp.params K Yt Dg MB)
    (t : (unifSpec + (SMTCRExcl_challengeSpec Adrs (ExclMsg vp.params Yt) Yt +
      collectionSpec (I).collection)).Domain)
    (ht : ChalInRange₂ t) (s : SMTCRExclState Adrs (ExclMsg vp.params Yt)) (hs : InvX s)
    (y : _) (hy : y ∈ support ((SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk t).run s)) :
    InvX y.2 := by
  rcases t with n | ⟨a, m⟩ | q
  · simp [SMTCRExcl_oracles, QueryImpl.liftTarget] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hs
  · have ha : InRange a := ht
    simp only [SMTCRExcl_oracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      SMTCRExcl_challengeOracle] at hy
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
  · simp [SMTCRExcl_oracles, SMTCRExcl_collectionOracle] at hy
    split_ifs at hy with h
    · simp at hy; rw [hy]; exact hs
    · simp at hy; rw [hy]; exact hs

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **The first stage, translated.** -/
theorem stage1_excl (pk : Seed vp.params K Yt Dg MB) {β : Type}
    (oa : OracleComp (unifSpec + (SMTCRExcl_challengeSpec Adrs (ExclMsg vp.params Yt) Yt +
      collectionSpec (I).collection)) β)
    (hoa : oa.AllQueriesSatisfy ChalInRange₂) :
    Prod.map id (projX pk.th) <$>
        (simulateQ (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk) oa).run ([], []) =
      (simulateQ (phase1E (ifaceX p) pk.th) (simulateQ (stage1X pk.gr) oa)).run ([], []) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_inv _ _ (projX pk.th) ChalInRange₂ InvX
    (step_excl p pk) (inv_excl p pk) oa hoa ([], []) (by simp [InvX])

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- The winning condition of the generic experiment on the eager table is that of
SM-TCR-EXCL. -/
theorem pred_excl (hlsf : vp.params.lsf ≠ 2) (pk : Seed vp.params K Yt Dg MB)
    (Q : List (Adrs × ExclMsg vp.params Yt)) (hQ : InvX (Q, [])) (out : ℕ × Adrs × ExclMsg vp.params Yt) :
    simulateQ (fixedSliceImpl pk.th) (SmTcrExcl.win exclX (projX pk.th (Q, [])).1
        (out.1, encA out.2.1, embX out.2.2)) =
      pure (SMTCRExcl_IsCollision (Fxmss.Rom.probExcl I p) pk Q out) := by
  obtain ⟨j, t, m⟩ := out
  simp only [SmTcrExcl.win, projX, List.getElem?_map, SMTCRExcl_IsCollision]
  cases h : Q[j]? with
  | none => simp
  | some e =>
    obtain ⟨tj, mj⟩ := e
    have hj : InRange tj := hQ _ (List.mem_of_getElem? h)
    have hm : embX m ≠ embX mj ↔ m ≠ mj := (embX_injective hlsf).ne_iff
    by_cases hc : t ∈ Fxmss.Rom.shrincsX.Omega tj ∧ m ≠ mj
    · have hc' : encA t ∈ exclX.Omega (encA tj) ∧ embX m ≠ embX mj :=
        ⟨(encOmega_iff hj t).1 hc.1, hm.2 hc.2⟩
      simp [hc', hc, fixedSliceImpl, thExcl_eval, eq_comm]
    · have hc' : ¬ (encA t ∈ exclX.Omega (encA tj) ∧ embX m ≠ embX mj) := fun h' =>
        hc ⟨(encOmega_iff hj t).2 h'.1, hm.1 h'.2⟩
      simp only [not_and, not_not] at hc hc'
      have c1 : ¬ (encA t ∈ exclX.Omega (encA tj) ∧ ¬embX m = embX mj) := fun h => h.2 (hc' h.1)
      by_cases ht' : t ∈ Fxmss.Rom.shrincsX.Omega tj
      · simp [ht', hc ht']
      · simp only [ht', false_and, decide_false, Option.map_some]
        split_ifs with hh
        · exact absurd hh c1
        · simp

end Stage1

/-! ### The bound -/

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- **SM-TCR-EXCL of `Th_{2∪lsf}` in the ideal model** (Definition 4.7 with the collection of
Definition 4.12, Claim 4.9, Lemma 4.1 and Theorem E.1, `q₁ = 0`): if `l_sf ≠ 2`, the reduction's
second stage makes at most `q₂` `Th_λ` queries and reads the hidden tables only through them, and
its first stage challenges only in-range tweaks, then `SMTCRExcl_Succ B ≤ (q₂ + 1)/|Y|`. -/
theorem excl_succ_le (hlsf : vp.params.lsf ≠ 2) {p : ℕ}
    (B : SMTCRExclAdversary (Fxmss.Rom.probExcl I p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂) :
    SMTCRExcl_Succ B ≤ (q₂ + 1) / Fintype.card Yt := by
  unfold SMTCRExcl_Succ
  rw [← prEvent_eq_evalDist_singleton]
  change Pr{let b ← ($ᵗ (Seed vp.params K Yt Dg MB) >>= fun pk =>
    (simulateQ (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk) B.choose).run ([], []) >>=
      fun z => B.forge z.1 pk >>= fun out =>
        pure (SMTCRExcl_IsCollision (Fxmss.Rom.probExcl I p) pk z.2.1 out))}[b = true] ≤ _
  refine prEvent_seed_le_th _ fun k gr hsl => ?_
  have h1 : ($ᵗ (ThTab vp.params Yt) >>= fun th =>
      (simulateQ (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p)
        ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) B.choose).run ([], []) >>= fun z =>
          B.forge z.1 (k, th, gr, hsl) >>= fun out =>
            pure (SMTCRExcl_IsCollision (Fxmss.Rom.probExcl I p) (k, th, gr, hsl) z.2.1 out)) =ᵈ
      ($ᵗ (ThTab vp.params Yt) >>= fun f => eagerGame (ifaceX p) (advX hb k gr hsl) f) := by
    refine EvalDistEq.bind_right _ fun th => ?_
    let pk : Seed vp.params K Yt Dg MB := (k, th, gr, hsl)
    refine (EvalDistEq.bind_congr_of_support _ fun z hz =>
      EvalDistEq.bind_left (forge_evalDistEq hb hob (hgood z.1 ?_)
        (pk := pk) (pk' := seed₀ k gr hsl) ⟨rfl, rfl⟩) _).trans (evalDistEq_of_eq ?_)
    · exact support_simulateQ_run'_subset
        (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk) B.choose ([], [])
        (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
    · have hs1 := stage1_excl p pk B.choose hr
      change _ = (do
        let z ← (simulateQ (phase1E (ifaceX p) pk.th)
          (simulateQ (stage1X pk.gr) B.choose)).run ([], [])
        let w ← simulateQ (roE pk.th)
          ((fun out : ℕ × Adrs × ExclMsg vp.params Yt => (out.1, encA out.2.1, embX out.2.2)) <$>
            simulateQ (stage2Th pk.gr) (hb.progM z.1 (seed₀ k gr hsl)))
        simulateQ (fixedSliceImpl pk.th) (SmTcrExcl.win exclX z.2.1 w))
      rw [← hs1, bind_map_left]
      refine bind_congr_of_forall_mem_support _ fun z hz => ?_
      have hinv : InvX z.2 := simulateQ_run_preserves_inv_of_allQueriesSatisfy
        (SMTCRExcl_oracles (Fxmss.Rom.probExcl I p) pk) InvX ChalInRange₂
        (fun t ht s hs y hy => inv_excl p pk t ht s hs y hy) B.choose hr ([], [])
        (by simp [InvX]) z hz
      rw [simulateQ_map, simulateQ_roE_stage2Th k th gr hsl, bind_map_left]
      refine bind_congr fun out => ?_
      exact (pred_excl p hlsf pk z.2.1 hinv out).symm
  rw [(h1.trans (game0_evalDistEq (ifaceX p) (advX hb k gr hsl)).symm).prEvent_eq]
  have h₂ : ∀ st P', ((advX (yb := yb) hb k gr hsl).A2 st P').IsQueryBoundP
      (SmTcrExcl.IsRO₂Query Unit (Option AdrsCode) (ListCode Yt (thLen vp.params))) q₂ := by
    intro st _
    simp only [advX]
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_stage2Th gr (hb.queryBound st _)
  let sa := standAlone (SmTcrExcl.interface exclX p) (exclReservation exclX p)
    (advX (yb := yb) hb k gr hsl)
  let A'' : SmTcrExcl.Adversary Unit (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt
      (B.State × Slice (ThDom vp.params Yt) Yt) 0 q₂ :=
    ⟨sa.A1, sa.A2, sa.queryBound, Rows.standAlone_bound₂ _ _ (advX hb k gr hsl) h₂⟩
  have hc := prEvent_game0_collInterface_le (excl_discipline exclX p) (advX (yb := yb) hb k gr hsl)
  have hs := SmTcrExcl.succ_le exclX p A''
  refine hc.trans ?_
  have e : Pr{let b ← game0 (SmTcrExcl.interface exclX p) sa}[b = true] =
      SmTcrExcl.succ exclX p A'' := rfl
  rw [e]
  refine (add_le_add hs le_rfl).trans (le_of_eq ?_)
  simp

end Ideal

/-! ## Instantiation at the term of `Ideal.succ_lift_le` -/

section Instances

open scoped Classical
open Shrincs

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

omit [Fintype Msg] in
/-- The bound applies to the term of `B8SPre` (Claim 4.9) of `Ideal.succ_lift_le`. -/
theorem excl_B8SPre_le (hlsf : vp.params.lsf ≠ 2) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) {q₂ : ℕ}
    (hb : Stage2ThBound I (B8SPre I Msg enc (lift enc A).toForger).forge q₂)
    {Good : (B8SPre I Msg enc (lift enc A).toForger).State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support (B8SPre I Msg enc (lift enc A).toForger).choose, Good st)
    (hr : (B8SPre I Msg enc (lift enc A).toForger).choose.AllQueriesSatisfy ChalInRange₂) :
    SMTCRExcl_Succ (B8SPre I Msg enc (lift enc A).toForger) ≤ (q₂ + 1) / Fintype.card Yt :=
  excl_succ_le hlsf _ hb hob hgood hr

end Instances

end ShrincsSecurity.Ideal.Games

end
