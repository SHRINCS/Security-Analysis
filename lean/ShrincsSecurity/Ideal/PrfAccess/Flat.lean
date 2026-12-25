module

public import ShrincsSecurity.Ideal.PrfAccess.Game
public import ShrincsSecurity.Ideal.PrfAccess.UntilBad

/-!
# The signing phase as one stateful handler

The signing phase of the experiment (`expWith`) runs the forger through four layers: the keyed
handler (`KHandler`, state `KSt`), the lift to `idealPr` (`liftImpl`, `eraseThImpl`), the scheme's
signing oracles (state `(ctr, log)`) and the random-oracle runtime (state: the `H_msg^sf` cache).
`big` flattens them into one handler on `(KSt × (ctr, log)) × cache` over `ProbComp`
(`run_big`), so that two keyed handlers can be compared with the fundamental lemma.
`agreeUntilBad_big`: the true and the lazy keyed handlers agree until a key at an honest index is
recorded.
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
noncomputable local instance (priority := high) : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

/-- The random-oracle cache of `H_msg^sf`. -/
abbrev RCache (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
    (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type) : Type :=
  (Fxmss.Rom.roSpec (idealPr vp.params K Yt Dg MB yb)
    (BMsg (idealPr vp.params K Yt Dg MB yb) Msg)).QueryCache

/-- The joint state of the flattened signing phase: the keyed state, the signer state
`(ctr, log)` and the random-oracle cache. -/
abbrev BigSt (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
    (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type) : Type :=
  KSt K Yt MB × ((ℕ × List Msg) × RCache K Yt Dg MB yb Msg)

/-- The forger's `ISpec` oracles answered at the session seed `pk` in the scheme's oracles. -/
noncomputable def liftL (pk : Seed vp.params K Yt Dg MB) :
    QueryImpl (ISpec K Yt Dg MB yb Msg) (OracleComp (Shrincs.advSpec I Msg)) :=
  eraseThImpl I (Shrincs.advSpec I Msg) pk ∘ₛ liftImpl K Yt Dg MB yb Msg pk

/-- The scheme's oracles for `sk` under the random-oracle runtime, as one handler. -/
noncomputable def outerO (sk : Shrincs.SK I) : QueryImpl (Shrincs.advSpec I Msg)
    (StateT ((ℕ × List Msg) × RCache K Yt Dg MB yb Msg) ProbComp) :=
  ((Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl.mapStateTBase
    ((scheme I Msg enc).oracles sk)).flattenStateT

/-- **The flattened signing phase**: the keyed handler `h`, the lift at `pk`, the scheme's
oracles for `sk` and the random-oracle runtime, as one handler. -/
noncomputable def big (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    (h : QueryImpl (ISpecX K Yt Dg MB yb Msg)
      (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)))) :
    QueryImpl (ISpecX K Yt Dg MB yb Msg) (StateT (BigSt K Yt Dg MB yb Msg) ProbComp) :=
  ((outerO enc sk).mapStateTBase ((liftL pk).mapStateTBase h)).flattenStateT

omit [DecidableEq Dg] in
/-- **Flattening**: the four layers of the signing phase are one run of `big`. -/
theorem run_big (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    (h : QueryImpl (ISpecX K Yt Dg MB yb Msg)
      (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg))))
    {α : Type} (oa : OracleComp (ISpecX K Yt Dg MB yb Msg) α) (s : KSt K Yt MB)
    (t : ℕ × List Msg) (c : RCache K Yt Dg MB yb Msg) :
    (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      ((simulateQ ((scheme I Msg enc).oracles sk)
        (simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk)
          (simulateQ (liftImpl K Yt Dg MB yb Msg pk) ((simulateQ h oa).run s)))).run t)).run c =
      (fun z : α × BigSt K Yt Dg MB yb Msg => (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$>
        (simulateQ (big enc sk pk h) oa).run (s, (t, c)) := by
  rw [← QueryImpl.simulateQ_compose (eraseThImpl I (Shrincs.advSpec I Msg) pk)
      (liftImpl K Yt Dg MB yb Msg pk),
    show eraseThImpl I (Shrincs.advSpec I Msg) pk ∘ₛ liftImpl K Yt Dg MB yb Msg pk = liftL pk
      from rfl, QueryImpl.simulateQ_mapStateTBase_run (liftL pk) h,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  rfl

/-! ## One step of the flattened phase -/

omit [DecidableEq Dg] in
/-- A step of `big` depends on the keyed handler only through its step. -/
theorem big_congr (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    {h₁ h₂ : QueryImpl (ISpecX K Yt Dg MB yb Msg)
      (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)))}
    {t : (ISpecX K Yt Dg MB yb Msg).Domain} (ht : h₁ t = h₂ t) :
    big enc sk pk h₁ t = big enc sk pk h₂ t := by
  unfold big QueryImpl.flattenStateT QueryImpl.mapStateTBase
  rw [ht]

omit [DecidableEq Dg] in
/-- The keyed state after a step of `big` is the keyed state after the step of the keyed
handler. -/
theorem mem_support_big (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB)
    {h : QueryImpl (ISpecX K Yt Dg MB yb Msg)
      (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)))}
    (t : (ISpecX K Yt Dg MB yb Msg).Domain) (σ : BigSt K Yt Dg MB yb Msg)
    {z : (ISpecX K Yt Dg MB yb Msg).Range t × BigSt K Yt Dg MB yb Msg}
    (hz : z ∈ support ((big enc sk pk h t).run σ)) :
    ∃ a, (a, z.2.1) ∈ support ((h t).run σ.1) := by
  obtain ⟨s, q⟩ := σ
  rw [big, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 := mem_support_of_mem_support_simulateQ_run _ _ _ hy
  exact ⟨y.1.1, support_simulateQ_subset _ _ h1⟩

/-- The keys recorded in `s` are recorded in `s'`. -/
def KSt.Ext (s s' : KSt K Yt MB) : Prop :=
  (∀ i ∈ s.logP, i ∈ s'.logP) ∧ (∀ i ∈ s.logM, i ∈ s'.logM)

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg] in
theorem simX_ext (k : K) (t : (ISpecX K Yt Dg MB yb Msg).Domain) (s : KSt K Yt MB)
    {z : (ISpecX K Yt Dg MB yb Msg).Range t × KSt K Yt MB}
    (hz : z ∈ support ((simX K Yt Dg MB yb Msg k t).run s)) : KSt.Ext s z.2 := by
  rcases t with t | x | x
  · simp only [simX, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨fun _ h => h, fun _ h => h⟩
  · simp only [simX, lazyP, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  · simp only [simX, lazyM, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg] in
theorem simXT_ext (iP iM : K) (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) (k : K)
    (t : (ISpecX K Yt Dg MB yb Msg).Domain) (s : KSt K Yt MB)
    {z : (ISpecX K Yt Dg MB yb Msg).Range t × KSt K Yt MB}
    (hz : z ∈ support ((simXT K Yt Dg MB yb Msg iP iM tP tM k t).run s)) : KSt.Ext s z.2 := by
  rcases t with t | x | x
  · exact simX_ext k _ s hz
  · simp only [simXT] at hz
    split_ifs at hz
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    · exact simX_ext k _ s hz
  · simp only [simXT] at hz
    split_ifs at hz
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => List.mem_append_left _ h⟩
    · exact simX_ext k _ s hz

/-- The bad event: a key at an honest index has been queried. -/
def BadK (iP iM : K) (s : KSt K Yt MB) : Prop := iP ∈ s.logP ∨ iM ∈ s.logM

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Inhabited Yt] in
theorem badK_of_ext {iP iM : K} {s s' : KSt K Yt MB} (h : KSt.Ext s s') (hs : BadK iP iM s) :
    BadK iP iM s' :=
  hs.imp (h.1 _) (h.2 _)

omit [DecidableEq Dg] in
theorem preservesInv_big_simX (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (iP iM : K) :
    QueryImpl.PreservesInv (big enc sk pk (simX K Yt Dg MB yb Msg pk.k))
      (fun σ : BigSt K Yt Dg MB yb Msg => BadK iP iM σ.1) := by
  intro t σ hσ z hz
  obtain ⟨a, ha⟩ := mem_support_big enc sk pk t σ hz
  exact badK_of_ext (simX_ext pk.k t σ.1 ha) hσ

omit [DecidableEq Dg] in
theorem preservesInv_big_simXT (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (iP iM : K)
    (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) :
    QueryImpl.PreservesInv (big enc sk pk (simXT K Yt Dg MB yb Msg iP iM tP tM pk.k))
      (fun σ : BigSt K Yt Dg MB yb Msg => BadK iP iM σ.1) := by
  intro t σ hσ z hz
  obtain ⟨a, ha⟩ := mem_support_big enc sk pk t σ hz
  exact badK_of_ext (simXT_ext iP iM tP tM pk.k t σ.1 ha) hσ

omit [DecidableEq Dg] in
/-- **The true and the lazy keyed handlers agree until a key at an honest index is queried.** -/
theorem agreeUntilBad_big (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (iP iM : K)
    (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) :
    QueryImpl.AgreeUntilBad (big enc sk pk (simXT K Yt Dg MB yb Msg iP iM tP tM pk.k))
      (big enc sk pk (simX K Yt Dg MB yb Msg pk.k))
      (fun σ : BigSt K Yt Dg MB yb Msg => BadK iP iM σ.1) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t σ _ => ?_
  rcases t with t | x | x
  · exact .inl rfl
  · by_cases hx : x.1 = iP
    · refine .inr ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨a, ha⟩ := mem_support_big enc sk pk _ σ hz
        simp only [simXT, hx, ite_true, StateT.run_mk, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at ha
        rw [ha.2]
        exact .inl (by simp [KSt.recP])
      · obtain ⟨a, ha⟩ := mem_support_big enc sk pk _ σ hz
        simp only [simX, lazyP, StateT.run_mk] at ha
        split at ha
        · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
          rw [ha.2]
          exact .inl (by simp [KSt.recP, hx])
        · simp only [support_map, Set.mem_image, Prod.mk.injEq] at ha
          obtain ⟨_, _, _, h2⟩ := ha
          rw [← h2]
          exact .inl (by simp [KSt.recP, hx])
    · refine .inl ?_
      rw [big_congr enc sk pk (t := .inr (.inl x))
        (h₂ := simX K Yt Dg MB yb Msg pk.k) (by simp [simXT, hx])]
  · by_cases hx : x.1 = iM
    · refine .inr ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨a, ha⟩ := mem_support_big enc sk pk _ σ hz
        simp only [simXT, hx, ite_true, StateT.run_mk, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at ha
        rw [ha.2]
        exact .inr (by simp [KSt.recM])
      · obtain ⟨a, ha⟩ := mem_support_big enc sk pk _ σ hz
        simp only [simX, lazyM, StateT.run_mk] at ha
        split at ha
        · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
          rw [ha.2]
          exact .inr (by simp [KSt.recM, hx])
        · simp only [support_map, Set.mem_image, Prod.mk.injEq] at ha
          obtain ⟨_, _, _, h2⟩ := ha
          rw [← h2]
          exact .inr (by simp [KSt.recM, hx])
    · refine .inl ?_
      rw [big_congr enc sk pk (t := .inr (.inr x))
        (h₂ := simX K Yt Dg MB yb Msg pk.k) (by simp [simXT, hx])]

end ShrincsSecurity.Ideal

end
