module

public import ShrincsSecurity.Ideal.Extend.All.Flat
public import ShrincsSecurity.Ideal.Extend.Global.Stage1

/-!
# The keys and seeds queried by a forger with global oracles for every function

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, the keyed-function terms `ξ/|K|` and Lemma C.9
(hidden slice), for `A : IdealForgerA`:

* the structure phase, run on lazily sampled global tables (`a1Impl`), records at most `q₁` seeds,
  `prf₁` `PRF` keys and `prfMsg₁` `PRF_msg` keys, and the tables hold no entry at a seed or key
  outside these records (`IdealForgerA.stage1_inv`, with `GSt.Fresh` and `KSt.Fresh`);
* the flattened signing phase of the session-seed game (`bigA` with `a2Impl k kAns`) records at
  most as many keys of each kind as the forger's `PRF`, `PRF_msg` budgets (`bigA_logs_le`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

section Fresh

variable {K Yt : Type} {MB : ℕ}

/-- The keyed tables hold no entry at a key that has not been queried. -/
def KSt.Fresh (s : KSt K Yt MB) : Prop :=
  (∀ i x, s.cacheP (i, x) ≠ none → i ∈ s.logP) ∧ (∀ i x, s.cacheM (i, x) ≠ none → i ∈ s.logM)

theorem KSt.fresh_init : (KSt.init K Yt MB).Fresh :=
  ⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩

theorem KSt.Fresh.recP {s : KSt K Yt MB} (hs : s.Fresh) (k' : K) : (s.recP k').Fresh :=
  ⟨fun i x h => List.mem_append_left _ (hs.1 i x h), hs.2⟩

theorem KSt.Fresh.recM {s : KSt K Yt MB} (hs : s.Fresh) (k' : K) : (s.recM k').Fresh :=
  ⟨hs.1, fun i x h => List.mem_append_left _ (hs.2 i x h)⟩

end Fresh

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) instDecEqRoInAllLogs :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

/-! ## One step of the keyed handler -/

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] in
/-- A `PRF` query records its key and keeps the tables fresh. -/
theorem kAns_inl_step (x : K × K × Adrs) (s : KSt K Yt MB)
    {z : Yt × KSt K Yt MB}
    (hz : z ∈ support ((kAns K Yt Dg MB (vp := vp) (.inl x)).run s)) :
    z.2.logP.length = s.logP.length + 1 ∧ z.2.logM.length = s.logM.length ∧
      (s.Fresh → z.2.Fresh) := by
  simp only [kAns, StateT.run_mk] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simp [KSt.recP], rfl, fun hs => hs.recP _⟩
  · simp only [support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    refine ⟨by simp [KSt.recP, KSt.putP], rfl, fun hs => ⟨fun i y h => ?_, hs.2⟩⟩
    simp only [KSt.recP, KSt.putP] at h ⊢
    by_cases hy : (i, y) = (x.1, (x.2.1, encA x.2.2))
    · rw [List.mem_append, List.mem_singleton]
      exact .inr (congrArg Prod.fst hy)
    · rw [QueryCache.cacheQuery_of_ne _ _ hy] at h
      exact List.mem_append_left _ (hs.1 i y h)

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] in
/-- A `PRF_msg` query records its key and keeps the tables fresh. -/
theorem kAns_inr_step (x : K × PrfMsgInput (Seed vp.params K Yt Dg MB) Yt) (s : KSt K Yt MB)
    {z : Yt × KSt K Yt MB}
    (hz : z ∈ support ((kAns K Yt Dg MB (vp := vp) (.inr x)).run s)) :
    z.2.logP.length = s.logP.length ∧ z.2.logM.length = s.logM.length + 1 ∧
      (s.Fresh → z.2.Fresh) := by
  simp only [kAns, StateT.run_mk] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, by simp [KSt.recM], fun hs => hs.recM _⟩
  · simp only [support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    refine ⟨rfl, by simp [KSt.recM, KSt.putM], fun hs => ⟨hs.1, fun i y h => ?_⟩⟩
    simp only [KSt.recM, KSt.putM] at h ⊢
    by_cases hy : (i, y) = (x.1, encPrfMsg x.2)
    · rw [List.mem_append, List.mem_singleton]
      exact .inr (congrArg Prod.fst hy)
    · rw [QueryCache.cacheQuery_of_ne _ _ hy] at h
      exact List.mem_append_left _ (hs.2 i y h)

/-! ## The structure phase -/

omit [Fintype K] [SampleableType K] in
/-- **The structure phase on the global tables of every function**: a run with at most `a`, `b`,
`c`, `n`, `m` queries to `Th_λ`, `H_msg^sl`, `H_msg^sf`, `PRF`, `PRF_msg` records at most
`a + b + c` seeds, `n` `PRF` keys and `m` `PRF_msg` keys, and keeps the tables fresh. -/
theorem a1Impl_run_inv {α : Type} (oa : OracleComp (A1Spec K Yt Dg MB yb Msg) α) :
    ∀ {a b c n m : ℕ}, oa.IsQueryBoundP (IsA1Th K Yt Dg MB yb Msg) a →
      oa.IsQueryBoundP (IsA1Hsl K Yt Dg MB yb Msg) b →
      oa.IsQueryBoundP (IsA1Sro K Yt Dg MB yb Msg) c →
      oa.IsQueryBoundP (IsA1Prf K Yt Dg MB yb Msg) n →
      oa.IsQueryBoundP (IsA1PrfMsg K Yt Dg MB yb Msg) m →
      ∀ σ : ASt (vp := vp) K Yt Dg MB Msg, σ.1.Fresh → σ.2.Fresh →
      ∀ z ∈ support ((simulateQ (a1Impl K Yt Dg MB yb Msg) oa).run σ),
        z.2.1.log.length ≤ σ.1.log.length + (a + b + c) ∧ z.2.1.Fresh ∧
          z.2.2.logP.length ≤ σ.2.logP.length + n ∧
          z.2.2.logM.length ≤ σ.2.logM.length + m ∧ z.2.2.Fresh := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro a b c n m _ _ _ _ _ σ hσ₁ hσ₂ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simp, hσ₁, by simp, by simp, hσ₂⟩
  | query_bind t mx ih =>
    intro a b c n m ha hb hc hn hm σ hσ₁ hσ₂ z hz
    rw [isQueryBoundP_query_bind_iff] at ha hb hc hn hm
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with k | u | u
    · simp only [a1Impl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      exact ih _ (ha.2 _) (hb.2 _) (hc.2 _) (hn.2 _) (hm.2 _) σ hσ₁ hσ₂ z hz
    · simp only [a1Impl, StateT.run_mk, support_map, Set.mem_image] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      have hstep := stepAt_of_mem_support_gAns u hw
      have hlen : w.2.log.length = σ.1.log.length + 1 := by simp [hstep.1]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih w.1 (ha.2 w.1) (hb.2 w.1) (hc.2 w.1) (hn.2 w.1)
        (hm.2 w.1) (w.2, σ.2) (hstep.fresh hσ₁) hσ₂ z hz
      simp only [IsA1Prf, IsA1PrfMsg, ↓reduceIte] at h3 h4
      refine ⟨?_, h2, h3, h4, h5⟩
      rcases u with x | x | x
      · have := ha.1.resolve_left (by simp [IsA1Th])
        simp only [IsA1Th, IsA1Hsl, IsA1Sro, ↓reduceIte] at h1
        omega
      · have := hb.1.resolve_left (by simp [IsA1Hsl])
        simp only [IsA1Th, IsA1Hsl, IsA1Sro, ↓reduceIte] at h1
        omega
      · have := hc.1.resolve_left (by simp [IsA1Sro])
        simp only [IsA1Th, IsA1Hsl, IsA1Sro, ↓reduceIte] at h1
        omega
    · simp only [a1Impl, StateT.run_mk, support_map, Set.mem_image] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      rcases u with x | x
      · obtain ⟨e1, e2, e3⟩ := kAns_inl_step x σ.2 hw
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih w.1 (ha.2 w.1) (hb.2 w.1) (hc.2 w.1) (hn.2 w.1)
          (hm.2 w.1) (σ.1, w.2) hσ₁ (e3 hσ₂) z hz
        have := hn.1.resolve_left (by simp [IsA1Prf])
        simp only [IsA1Th, IsA1Hsl, IsA1Sro, IsA1Prf, IsA1PrfMsg, ↓reduceIte] at h1 h3 h4
        exact ⟨by omega, h2, by omega, by omega, h5⟩
      · obtain ⟨e1, e2, e3⟩ := kAns_inr_step x σ.2 hw
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih w.1 (ha.2 w.1) (hb.2 w.1) (hc.2 w.1) (hn.2 w.1)
          (hm.2 w.1) (σ.1, w.2) hσ₁ (e3 hσ₂) z hz
        have := hm.1.resolve_left (by simp [IsA1PrfMsg])
        simp only [IsA1Th, IsA1Hsl, IsA1Sro, IsA1Prf, IsA1PrfMsg, ↓reduceIte] at h1 h3 h4
        exact ⟨by omega, h2, by omega, by omega, h5⟩

omit [Fintype K] [SampleableType K] in
/-- **On every execution of the structure phase** at most `q₁` seeds, `prf₁` `PRF` keys and
`prfMsg₁` `PRF_msg` keys are recorded, and the tables hold no entry at any other seed or key. -/
theorem IdealForgerA.stage1_inv {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) {z}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) :
    z.2.1.log.length ≤ A.q₁ ∧ z.2.1.Fresh ∧ z.2.2.logP.length ≤ A.prf₁ ∧
      z.2.2.logM.length ≤ A.prfMsg₁ ∧ z.2.2.Fresh := by
  have h := a1Impl_run_inv (yb := yb) A.chooseShape A.th₁Bound A.hsl₁Bound A.sro₁Bound
    A.prf₁Bound A.prfMsg₁Bound (GSt.init K Yt Dg MB Msg, KSt.init K Yt MB) GSt.fresh_init
    KSt.fresh_init z hz
  simp only [GSt.init, KSt.init, List.length_nil, zero_add] at h
  exact h

/-! ## The signing phase -/

omit [Fintype K] [SampleableType K] in
/-- One step of `a2Impl k kAns` records one key exactly on a keyed query of the corresponding
kind. -/
theorem a2Impl_kAns_logs (k : K) (t : (A2Spec K Yt Dg MB yb Msg).Domain)
    (σ : ASt (vp := vp) K Yt Dg MB Msg)
    {z : (A2Spec K Yt Dg MB yb Msg).Range t × ASt (vp := vp) K Yt Dg MB Msg}
    (hz : z ∈ support ((a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB) t).run σ)) :
    z.2.2.logP.length = σ.2.logP.length + (if IsA2Prf K Yt Dg MB yb Msg t then 1 else 0) ∧
      z.2.2.logM.length =
        σ.2.logM.length + (if IsA2PrfMsg K Yt Dg MB yb Msg t then 1 else 0) := by
  have hfwd : ∀ (u : (ISpec K Yt Dg MB yb Msg).Domain)
      {w : (ISpec K Yt Dg MB yb Msg).Range u × ASt (vp := vp) K Yt Dg MB Msg},
      w ∈ support ((fwdI K Yt Dg MB yb Msg u).run σ) → w.2.2 = σ.2 := by
    intro u w hw
    simp only [fwdI, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hw
    obtain ⟨_, _, rfl⟩ := hw
    rfl
  have hoff : ∀ (u : (GQSpec K Yt Dg MB yb Msg).Domain)
      {w : (GQSpec K Yt Dg MB yb Msg).Range u × ASt (vp := vp) K Yt Dg MB Msg},
      w ∈ support ((fun z => (z.1, (z.2, σ.2))) <$>
        simulateQ (coinLift K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg u).run σ.1)) →
      w.2.2 = σ.2 := by
    intro u w hw
    rw [support_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    rfl
  rcases t with ((n | q) | (x | x)) | (x | x | x)
  · rw [hfwd _ hz]
    simp [IsA2Prf, IsA2PrfMsg]
  · rw [hfwd _ hz]
    simp [IsA2Prf, IsA2PrfMsg]
  · simp only [a2Impl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨e1, e2, -⟩ := kAns_inl_step x σ.2 (support_simulateQ_subset _ _ hw)
    simp [IsA2Prf, IsA2PrfMsg, e1, e2]
  · simp only [a2Impl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨e1, e2, -⟩ := kAns_inr_step x σ.2 (support_simulateQ_subset _ _ hw)
    simp [IsA2Prf, IsA2PrfMsg, e1, e2]
  all_goals
    by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte] at hz
      rw [hfwd _ hz]
      simp [IsA2Prf, IsA2PrfMsg]
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk] at hz
      rw [hoff _ hz]
      simp [IsA2Prf, IsA2PrfMsg]

/-- **The flattened signing phase of the session-seed game records at most as many keys as the
forger's `PRF`, `PRF_msg` budgets.** -/
theorem bigA_logs_le (sk : Shrincs.SK I) (pk : Seed vp.params K Yt Dg MB) (k : K) {α : Type}
    (oa : OracleComp (A2Spec K Yt Dg MB yb Msg) α) {n m : ℕ}
    (hn : oa.IsQueryBoundP (IsA2Prf K Yt Dg MB yb Msg) n)
    (hm : oa.IsQueryBoundP (IsA2PrfMsg K Yt Dg MB yb Msg) m) (σ : BigStA K Yt Dg MB yb Msg) :
    ∀ z ∈ support
      ((simulateQ (bigA enc sk pk (a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB))) oa).run σ),
      z.2.1.2.logP.length ≤ σ.1.2.logP.length + n ∧
        z.2.1.2.logM.length ≤ σ.1.2.logM.length + m := by
  induction oa using OracleComp.inductionOn generalizing n m σ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t mx ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at hn hm
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨a, ha⟩ := mem_support_bigA enc sk pk t σ hp
    obtain ⟨h1, h2⟩ := a2Impl_kAns_logs k t σ.1 ha
    obtain ⟨h3, h4⟩ := ih p.1 (hn.2 p.1) (hm.2 p.1) p.2 z hz
    by_cases ht : IsA2Prf K Yt Dg MB yb Msg t
    · have hn1 := hn.1.resolve_left (not_not.2 ht)
      by_cases ht' : IsA2PrfMsg K Yt Dg MB yb Msg t
      · have hm1 := hm.1.resolve_left (not_not.2 ht')
        simp only [ht, ht', ↓reduceIte] at h1 h2 h3 h4
        exact ⟨by omega, by omega⟩
      · simp only [ht, ht', ↓reduceIte] at h1 h2 h3 h4
        exact ⟨by omega, by omega⟩
    · by_cases ht' : IsA2PrfMsg K Yt Dg MB yb Msg t
      · have hm1 := hm.1.resolve_left (not_not.2 ht')
        simp only [ht, ht', ↓reduceIte] at h1 h2 h3 h4
        exact ⟨by omega, by omega⟩
      · simp only [ht, ht', ↓reduceIte] at h1 h2 h3 h4
        exact ⟨by omega, by omega⟩

end ShrincsSecurity.Ideal

end
