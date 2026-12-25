module

public import ShrincsSecurity.Ideal.Extend.Global.Forger

/-!
# The structure phase on the global tables

`SHRINCS-Security-Analysis.pdf`, Lemma C.9 (hidden slice), classical case, the counting step:
the structure phase of a forger with global oracles (`IdealForgerG`), run on lazily sampled
global tables (`g1Impl`), touches the tables only at the seeds it queries, and queries at most
`q₁ = th₁ + hsl₁ + sro₁` seeds (`stage1_log`): on every execution the final tables satisfy
`GSt.Fresh` (no entry at a seed outside `log`) and `log` has at most `q₁` entries.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}
  [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

/-- The tables hold no entry at a seed that has not been queried. -/
def GSt.Fresh (σ : GSt (vp := vp) K Yt Dg MB Msg) : Prop :=
  ∀ k' : K, k' ∉ σ.log → σ.C k' = none ∧ ∀ x, σ.T (k', x) = none

omit [Inhabited Yt] [Inhabited Dg] [DecidableEq K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem GSt.fresh_init : (GSt.init (vp := vp) K Yt Dg MB Msg).Fresh :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

variable (K Yt Dg MB yb Msg) in
/-- The seed of a seed-carrying query. -/
def gSeed : (GQSpec K Yt Dg MB yb Msg).Domain → K
  | .inl x => x.1
  | .inr (.inl x) => x.1
  | .inr (.inr x) => x.1

/-- A step changing the tables at seed `k'` only and recording `k'`. -/
def GSt.StepAt (k' : K) (σ σ' : GSt (vp := vp) K Yt Dg MB Msg) : Prop :=
  σ'.log = σ.log ++ [k'] ∧ ∀ k'' ≠ k', σ'.C k'' = σ.C k'' ∧ ∀ x, σ'.T (k'', x) = σ.T (k'', x)

omit [Inhabited Yt] [Inhabited Dg] [DecidableEq K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem GSt.StepAt.fresh {k' : K} {σ σ' : GSt (vp := vp) K Yt Dg MB Msg} (h : σ.StepAt k' σ')
    (hσ : σ.Fresh) : σ'.Fresh := by
  intro k'' hk''
  rw [h.1, List.mem_append, not_or, List.mem_singleton] at hk''
  obtain ⟨hC, hT⟩ := h.2 k'' hk''.2
  obtain ⟨hC', hT'⟩ := hσ k'' hk''.1
  exact ⟨hC.trans hC', fun x => (hT x).trans (hT' x)⟩

omit [Inhabited Yt] [Inhabited Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem mem_support_getSlice {k' : K} {σ : GSt (vp := vp) K Yt Dg MB Msg}
    {z : Slice vp.params Yt Dg MB × GSt (vp := vp) K Yt Dg MB Msg}
    (hz : z ∈ support ((getSlice k').run σ)) :
    z.2.log = σ.log ∧ ∀ k'' ≠ k', z.2.C k'' = σ.C k'' ∧ ∀ x, z.2.T (k'', x) = σ.T (k'', x) := by
  simp only [getSlice, StateT.run_mk] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  · simp only [support_map, Set.mem_image] at hz
    obtain ⟨s, -, rfl⟩ := hz
    exact ⟨rfl, fun k'' hk => ⟨Function.update_of_ne hk _ _, fun _ => rfl⟩⟩

set_option synthInstance.maxSize 1024 in
/-- **A step of `gAns` changes the tables at the query's seed only, and records it.** -/
theorem stepAt_of_mem_support_gAns (t : (GQSpec K Yt Dg MB yb Msg).Domain)
    {σ : GSt (vp := vp) K Yt Dg MB Msg}
    {z : (GQSpec K Yt Dg MB yb Msg).Range t × GSt K Yt Dg MB Msg}
    (hz : z ∈ support ((gAns K Yt Dg MB yb Msg t).run σ)) :
    σ.StepAt (gSeed K Yt Dg MB yb Msg t) z.2 := by
  rcases t with x | x | x
  · simp only [gAns, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := mem_support_getSlice hw
    exact ⟨by simp [GSt.note, h1, gSeed], fun k'' hk => h2 k'' hk⟩
  · simp only [gAns, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := mem_support_getSlice hw
    exact ⟨by simp [GSt.note, h1, gSeed], fun k'' hk => h2 k'' hk⟩
  · simp only [gAns, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨v, -, rfl⟩ := hz
      refine ⟨rfl, fun k'' hk => ⟨rfl, fun y => ?_⟩⟩
      simp only [GSt.note, GSt.putT]
      exact Function.update_of_ne (fun h => hk (congrArg Prod.fst h)) _ _

/-- **The structure phase on the global tables**: from fresh tables, at most `a + b + c` seeds
are recorded by a run with at most `a`, `b`, `c` queries to `Th_λ`, `H_msg^sl`, `H_msg^sf`, and
the tables stay fresh. -/
theorem g1Impl_run_log {α : Type} (oa : OracleComp (G1Spec K Yt Dg MB yb Msg) α) :
    ∀ {a b c : ℕ}, oa.IsQueryBoundP (IsG1Th K Yt Dg MB yb Msg) a →
      oa.IsQueryBoundP (IsG1Hsl K Yt Dg MB yb Msg) b →
      oa.IsQueryBoundP (IsG1Sro K Yt Dg MB yb Msg) c →
      ∀ σ : GSt (vp := vp) K Yt Dg MB Msg, σ.Fresh →
      ∀ z ∈ support ((simulateQ (g1Impl K Yt Dg MB yb Msg) oa).run σ),
        z.2.log.length ≤ σ.log.length + (a + b + c) ∧ z.2.Fresh := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro a b c _ _ _ σ hσ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simp, hσ⟩
  | query_bind t mx ih =>
    intro a b c ha hb hc σ hσ z hz
    rw [isQueryBoundP_query_bind_iff] at ha hb hc
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | u
    · simp only [g1Impl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      exact ih _ (ha.2 _) (hb.2 _) (hc.2 _) σ hσ z hz
    · have hstep := stepAt_of_mem_support_gAns u hp
      have hlen : p.2.log.length = σ.log.length + 1 := by simp [hstep.1]
      obtain ⟨h1, h2⟩ := ih p.1 (ha.2 p.1) (hb.2 p.1) (hc.2 p.1) p.2 (hstep.fresh hσ) z hz
      refine ⟨?_, h2⟩
      rcases u with x | x | x
      · have := ha.1.resolve_left (by simp [IsG1Th])
        simp only [IsG1Th, IsG1Hsl, IsG1Sro, ↓reduceIte] at h1
        omega
      · have := hb.1.resolve_left (by simp [IsG1Hsl])
        simp only [IsG1Th, IsG1Hsl, IsG1Sro, ↓reduceIte] at h1
        omega
      · have := hc.1.resolve_left (by simp [IsG1Sro])
        simp only [IsG1Th, IsG1Hsl, IsG1Sro, ↓reduceIte] at h1
        omega

/-- **On every execution of the structure phase** at most `q₁` seeds are recorded and the
tables hold no entry at any other seed. -/
theorem IdealForgerG.stage1_log {qs qsl qh L ξ : ℕ}
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) {z}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) : z.2.log.length ≤ A.q₁ ∧ z.2.Fresh := by
  have h := g1Impl_run_log (yb := yb) A.chooseShape A.th₁Bound A.hsl₁Bound A.sro₁Bound
    (GSt.init K Yt Dg MB Msg) GSt.fresh_init z hz
  simp only [GSt.init, List.length_nil, zero_add] at h
  exact h

end ShrincsSecurity.Ideal

end
