module

public import ShrincsSecurity.Ideal.Extend.All.Game

/-!
# The signing phase as one stateful handler, and the honest keys until bad

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, the keyed-function terms `ξ/|K|` for an adversary
with keyed access in both stages: the signing phase of the faithful game (honest keyed handler
`kAnsH`) and that of the session-seed game (lazy keyed handler `kAns`) are flattened into one
handler each (`bigA`, as `big` in `Ideal/PrfAccess/Flat.lean`), and agree until a key at an honest
index has been queried (`agreeUntilBad_bigA`); the keys queried are recorded in `KSt` and never
forgotten (`preservesInv_bigA`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) instDecEqRoInAllFlat :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

/-- The joint state of the flattened signing phase: the global tables, the signer state
`(ctr, log)` and the random-oracle cache. -/
abbrev BigStA (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
    (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type) : Type :=
  ASt (vp := vp) K Yt Dg MB Msg × ((ℕ × List Msg) × RCache K Yt Dg MB yb Msg)

/-- **The flattened signing phase**: the handler `h` of the forger's oracles, the lift at `pk`,
the scheme's oracles for `sk` and the random-oracle runtime, as one handler. -/
noncomputable def bigA (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    (h : QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg)))) :
    QueryImpl (A2Spec K Yt Dg MB yb Msg) (StateT (BigStA K Yt Dg MB yb Msg) ProbComp) :=
  ((outerO enc sk).mapStateTBase ((liftL pk).mapStateTBase h)).flattenStateT

omit [DecidableEq Dg] in
/-- **Flattening**: the four layers of the signing phase are one run of `bigA`. -/
theorem run_bigA (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    (h : QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg))))
    {α : Type} (oa : OracleComp (A2Spec K Yt Dg MB yb Msg) α)
    (s : ASt (vp := vp) K Yt Dg MB Msg) (t : ℕ × List Msg) (c : RCache K Yt Dg MB yb Msg) :
    (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      ((simulateQ ((scheme I Msg enc).oracles sk)
        (simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk)
          (simulateQ (liftImpl K Yt Dg MB yb Msg pk) ((simulateQ h oa).run s)))).run t)).run c =
      (fun z : α × BigStA K Yt Dg MB yb Msg => (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$>
        (simulateQ (bigA enc sk pk h) oa).run (s, (t, c)) := by
  rw [← QueryImpl.simulateQ_compose (eraseThImpl I (Shrincs.advSpec I Msg) pk)
      (liftImpl K Yt Dg MB yb Msg pk),
    show eraseThImpl I (Shrincs.advSpec I Msg) pk ∘ₛ liftImpl K Yt Dg MB yb Msg pk = liftL pk
      from rfl, QueryImpl.simulateQ_mapStateTBase_run (liftL pk) h,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  rfl

omit [DecidableEq Dg] in
/-- The experiment after key generation, for a signing phase run through a handler `h` from
the tables `s`, under the random-oracle runtime: a run of `bigA` followed by verification. -/
theorem run_tailA (key : Shrincs.PK I × Shrincs.SK I × ℕ)
    (h : K → QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg))))
    (P : K × Yt × Yt → OracleComp (A2Spec K Yt Dg MB yb Msg) (Msg × Shrincs.Sig I))
    (s : ASt (vp := vp) K Yt Dg MB Msg) (c : RCache K Yt Dg MB yb Msg) :
    (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      (tailA enc (fun pkv => (simulateQ (h pkv.1) (P pkv)).run' s) key)).run c =
      (simulateQ (bigA enc key.2.1 key.1.1 (h key.1.1.k))
          (P (key.1.1.k, key.1.2.1, key.1.2.2))).run (s, ((key.2.2, []), c)) >>= fun z =>
        (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
          (do
            let ok ← (scheme I Msg enc).verify key.1 z.1.1 z.1.2
            return (ok && !(decide (z.1.1 ∈ z.2.2.1.2))))).run z.2.2.2 := by
  rw [tailA, simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  simp only [simulateQ_map, StateT.run_map]
  rw [run_bigA]
  simp only [Functor.map_map, bind_map_left]

/-! ## One step of the flattened phase -/

omit [DecidableEq Dg] in
/-- A step of `bigA` depends on the handler only through its step. -/
theorem bigA_congr (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    {h₁ h₂ : QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg)))}
    {t : (A2Spec K Yt Dg MB yb Msg).Domain} (ht : h₁ t = h₂ t) :
    bigA enc sk pk h₁ t = bigA enc sk pk h₂ t := by
  unfold bigA QueryImpl.flattenStateT QueryImpl.mapStateTBase
  rw [ht]

omit [DecidableEq Dg] in
/-- The tables after a step of `bigA` are the tables after the step of the handler. -/
theorem mem_support_bigA (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    {h : QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg)))}
    (t : (A2Spec K Yt Dg MB yb Msg).Domain) (σ : BigStA K Yt Dg MB yb Msg)
    {z : (A2Spec K Yt Dg MB yb Msg).Range t × BigStA K Yt Dg MB yb Msg}
    (hz : z ∈ support ((bigA enc sk pk h t).run σ)) :
    ∃ a, (a, z.2.1) ∈ support ((h t).run σ.1) := by
  obtain ⟨s, q⟩ := σ
  rw [bigA, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 := mem_support_of_mem_support_simulateQ_run _ _ _ hy
  exact ⟨y.1.1, support_simulateQ_subset _ _ h1⟩

/-! ## The keys only accumulate -/

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] [DecidableEq Msg] in
theorem kAns_ext (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) (s : KSt K Yt MB)
    {z : (KQSpec (vp := vp) K Yt Dg MB).Range t × KSt K Yt MB}
    (hz : z ∈ support ((kAns K Yt Dg MB t).run s)) : KSt.Ext s z.2 := by
  rcases t with x | x
  · simp only [kAns, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  · simp only [kAns, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] [DecidableEq Msg] in
theorem kAnsH_ext (iP iM : K) (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB)
    (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) (s : KSt K Yt MB)
    {z : (KQSpec (vp := vp) K Yt Dg MB).Range t × KSt K Yt MB}
    (hz : z ∈ support ((kAnsH K Yt Dg MB iP iM tP tM t).run s)) : KSt.Ext s z.2 := by
  rcases t with x | x
  · simp only [kAnsH] at hz
    split_ifs at hz
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    · exact kAns_ext _ s hz
  · simp only [kAnsH] at hz
    split_ifs at hz
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩
    · exact kAns_ext _ s hz

omit [Fintype K] [SampleableType K] in
/-- A step of `a2Impl` only adds keys. -/
theorem a2Impl_ext (k : K)
    (kh : (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
      StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t))
    (hkh : ∀ t s z, z ∈ support ((kh t).run s) → KSt.Ext s z.2)
    (t : (A2Spec K Yt Dg MB yb Msg).Domain) (σ : ASt (vp := vp) K Yt Dg MB Msg)
    {z : (A2Spec K Yt Dg MB yb Msg).Range t × ASt (vp := vp) K Yt Dg MB Msg}
    (hz : z ∈ support ((a2Impl K Yt Dg MB yb Msg k kh t).run σ)) : KSt.Ext σ.2 z.2.2 := by
  have hrefl : KSt.Ext σ.2 σ.2 := ⟨fun _ h => h, fun _ h => h⟩
  have hfwd : ∀ (u : (ISpec K Yt Dg MB yb Msg).Domain)
      {w : (ISpec K Yt Dg MB yb Msg).Range u × ASt (vp := vp) K Yt Dg MB Msg},
      w ∈ support ((fwdI K Yt Dg MB yb Msg u).run σ) → KSt.Ext σ.2 w.2.2 := by
    intro u w hw
    simp only [fwdI, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact hrefl
  have hoff : ∀ (u : (GQSpec K Yt Dg MB yb Msg).Domain)
      {w : (GQSpec K Yt Dg MB yb Msg).Range u × ASt (vp := vp) K Yt Dg MB Msg},
      w ∈ support ((fun z => (z.1, (z.2, σ.2))) <$>
        simulateQ (coinLift K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg u).run σ.1)) →
      KSt.Ext σ.2 w.2.2 := by
    intro u w hw
    rw [support_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact hrefl
  rcases t with ((n | m) | u) | (x | x | x)
  · exact hfwd _ hz
  · exact hfwd _ hz
  · simp only [a2Impl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hkh u σ.2 w (support_simulateQ_subset _ _ hw)
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte] at hz
      exact hfwd _ hz
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk] at hz
      exact hoff _ hz
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte] at hz
      exact hfwd _ hz
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk] at hz
      exact hoff _ hz
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte] at hz
      exact hfwd _ hz
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk] at hz
      exact hoff _ hz

/-- The honest-key bad event on the flattened state. -/
def BadA (iP iM : K) (σ : BigStA K Yt Dg MB yb Msg) : Prop := BadK iP iM σ.1.2

theorem preservesInv_bigA (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (k iP iM : K)
    (kh : (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
      StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t))
    (hkh : ∀ t s z, z ∈ support ((kh t).run s) → KSt.Ext s z.2) :
    QueryImpl.PreservesInv (bigA enc sk pk (a2Impl K Yt Dg MB yb Msg k kh))
      (BadA (yb := yb) iP iM) := by
  intro t σ hσ z hz
  obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk t σ hz
  exact badK_of_ext (a2Impl_ext k kh hkh t σ.1 ha) hσ

/-- **The honest and the lazy keyed handlers agree until a key at an honest index is
queried.** -/
theorem agreeUntilBad_bigA (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (k iP iM : K)
    (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) :
    QueryImpl.AgreeUntilBad
      (bigA enc sk pk (a2Impl K Yt Dg MB yb Msg k (kAnsH K Yt Dg MB iP iM tP tM)))
      (bigA enc sk pk (a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB)))
      (BadA (yb := yb) iP iM) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t σ _ => ?_
  rcases t with ((n | m) | (x | x)) | (x | x | x)
  · exact .inl rfl
  · exact .inl rfl
  · by_cases hx : x.1 = iP
    · refine .inr ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk _ σ hz
        simp only [a2Impl, kAnsH, hx, ↓reduceIte, StateT.run_mk, simulateQ_pure, map_pure,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
        rw [BadA, ha.2]
        exact .inl (by simp [KSt.recP])
      · obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk _ σ hz
        simp only [a2Impl, kAns, StateT.run_mk, support_map, Set.mem_image] at ha
        obtain ⟨w, hw, hw'⟩ := ha
        have hw2 := support_simulateQ_subset _ _ hw
        rw [BadA, ← (Prod.mk.inj hw').2]
        split at hw2
        · simp only [support_pure, Set.mem_singleton_iff] at hw2
          rw [hw2]
          exact .inl (by simp [KSt.recP, hx])
        · simp only [support_map, Set.mem_image] at hw2
          obtain ⟨_, _, rfl⟩ := hw2
          exact .inl (by simp [KSt.recP, hx])
    · refine .inl ?_
      rw [bigA_congr enc sk pk (t := .inl (.inr (.inl x)))
        (h₂ := a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB)) (by simp [a2Impl, kAnsH, hx])]
  · by_cases hx : x.1 = iM
    · refine .inr ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk _ σ hz
        simp only [a2Impl, kAnsH, hx, ↓reduceIte, StateT.run_mk, simulateQ_pure, map_pure,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
        rw [BadA, ha.2]
        exact .inr (by simp [KSt.recM])
      · obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk _ σ hz
        simp only [a2Impl, kAns, StateT.run_mk, support_map, Set.mem_image] at ha
        obtain ⟨w, hw, hw'⟩ := ha
        have hw2 := support_simulateQ_subset _ _ hw
        rw [BadA, ← (Prod.mk.inj hw').2]
        split at hw2
        · simp only [support_pure, Set.mem_singleton_iff] at hw2
          rw [hw2]
          exact .inr (by simp [KSt.recM, hx])
        · simp only [support_map, Set.mem_image] at hw2
          obtain ⟨_, _, rfl⟩ := hw2
          exact .inr (by simp [KSt.recM, hx])
    · refine .inl ?_
      rw [bigA_congr enc sk pk (t := .inl (.inr (.inr x)))
        (h₂ := a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB)) (by simp [a2Impl, kAnsH, hx])]
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

end ShrincsSecurity.Ideal

end
