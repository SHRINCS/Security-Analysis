module

public import ShrincsSecurity.Ideal.Extend.All.Defs
public import ShrincsSecurity.Ideal.Extend.SlCap

/-!
# Forgers with global oracles for every function

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 in the classical ideal model of Assumption 4.1
(Section 6.3). `IdealForgerA` is an ideal-model forger that may evaluate every named function at
inputs of its choice in both stages:

* the seed-carrying functions `Th_λ` (with `H_grind`), `H_msg^sl`, `H_msg^sf` at any seed;
* `PRF` at any key index, any seed and any address, `PRF_msg` at any key index and any input;
* in the signing phase also the signing oracle (at most `q_s^sl` stateless queries).

**Budgets.** Each per-function budget is split statically between the stages: the structure phase
makes at most `th₁, hsl₁, prf₁, prfMsg₁ ≤ ξ` and `sro₁ ≤ q_h` queries to `Th_λ`, `H_msg^sl`, `PRF`,
`PRF_msg`, `H_msg^sf`; the signing phase at most the rest (`ξ − th₁`, …, `q_h − sro₁`), at any
seeds and keys. Signing: `q_s`, at most `q_s^sl` stateless. `q₁ = th₁ + hsl₁ + sro₁` counts the
structure phase's seed-carrying queries.

**The reduction** `IdealForgerA.toIdeal`: an `IdealForger` (session-seed oracles only, no oracle in
the structure phase, no keyed oracle) that runs the structure phase on its own lazily sampled global
tables (`a1Impl`) and the signing phase through `a2Impl k kAns`: keyed queries from its own lazy
tables, seed-carrying queries at the session's `k` forwarded to the session oracles, at other seeds
from its tables. Its budgets are those of the signing phase.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}

local notation "I" => idealPr vp.params K Yt Dg MB yb

variable (K Yt Dg MB yb Msg) in
/-- **An ideal-model forger with global oracles for every function** (see the module docstring
for the budgets). -/
structure IdealForgerA (qs qsl qh L ξ : ℕ) where
  /-- State passed from the structure phase to the signing phase. -/
  State : Type
  /-- The structure phase. -/
  chooseShape : OracleComp (A1Spec K Yt Dg MB yb Msg) (Structure × State)
  /-- The signing phase on `(k, PK.sl, PK.sf)`. -/
  forge : State → Structure → K × Yt × Yt →
    OracleComp (A2Spec K Yt Dg MB yb Msg) (Msg × Shrincs.Sig I)
  /-- The structure phase's `Th_λ` budget. -/
  th₁ : ℕ
  /-- The structure phase's `H_msg^sl` budget. -/
  hsl₁ : ℕ
  /-- The structure phase's `H_msg^sf` budget. -/
  sro₁ : ℕ
  /-- The structure phase's `PRF` budget. -/
  prf₁ : ℕ
  /-- The structure phase's `PRF_msg` budget. -/
  prfMsg₁ : ℕ
  th₁Bound : chooseShape.IsQueryBoundP (IsA1Th K Yt Dg MB yb Msg) th₁
  hsl₁Bound : chooseShape.IsQueryBoundP (IsA1Hsl K Yt Dg MB yb Msg) hsl₁
  sro₁Bound : chooseShape.IsQueryBoundP (IsA1Sro K Yt Dg MB yb Msg) sro₁
  prf₁Bound : chooseShape.IsQueryBoundP (IsA1Prf K Yt Dg MB yb Msg) prf₁
  prfMsg₁Bound : chooseShape.IsQueryBoundP (IsA1PrfMsg K Yt Dg MB yb Msg) prfMsg₁
  th₁_le : th₁ ≤ ξ
  hsl₁_le : hsl₁ ≤ ξ
  sro₁_le : sro₁ ≤ qh
  prf₁_le : prf₁ ≤ ξ
  prfMsg₁_le : prfMsg₁ ≤ ξ
  signBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2Sign K Yt Dg MB yb Msg) qs
  slSignBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2SlSign K Yt Dg MB yb Msg) qsl
  sroBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2Sro K Yt Dg MB yb Msg) (qh - sro₁)
  thBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2Th K Yt Dg MB yb Msg) (ξ - th₁)
  hslBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2Hsl K Yt Dg MB yb Msg) (ξ - hsl₁)
  prfBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsA2Prf K Yt Dg MB yb Msg) (ξ - prf₁)
  prfMsgBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (IsA2PrfMsg K Yt Dg MB yb Msg) (ξ - prfMsg₁)
  anchors_le : ∀ z ∈ support chooseShape, z.1.TreeValid vp.params.hsf → z.1.anchors.card ≤ L
  tag_lt : ∀ z ∈ support chooseShape, z.1.tag < 2 ^ 32

/-- The number of seed-carrying queries of the structure phase. -/
def IdealForgerA.q₁ {qs qsl qh L ξ : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) : ℕ :=
  A.th₁ + A.hsl₁ + A.sro₁

theorem IdealForgerA.q₁_le {qs qsl qh L ξ : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    A.q₁ ≤ 2 * ξ + qh := by
  have := A.th₁_le; have := A.hsl₁_le; have := A.sro₁_le
  unfold IdealForgerA.q₁; omega

/-! ## Query counts of the reduction's signing phase -/

section Steps

variable [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

omit [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
/-- The coins of `ISpec` are no `q`-query when `q` ignores coins. -/
theorem simulateQ_coinLift_bound (q : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (hcoin : ∀ n, ¬ q (.inl (.inl (.inl n)))) {α : Type} (oa : ProbComp α) :
    (simulateQ (coinLift K Yt Dg MB yb Msg) oa).IsQueryBoundP q 0 :=
  isQueryBoundP_simulateQ_of_step (coinLift K Yt Dg MB yb Msg) (fun _ => False) q
    (fun n => by
      simp only [coinLift, ite_false]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h (hcoin n))
    (by simp)

omit [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem fwdI_bound {σ : Type} (q : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (t : (ISpec K Yt Dg MB yb Msg).Domain) (s : σ) {n : ℕ} (hn : q t → 0 < n) :
    ((fwdI K Yt Dg MB yb Msg (σ := σ) t).run s).IsQueryBoundP q n := by
  simp only [fwdI, StateT.run_lift]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
  by_cases h : q t
  · exact .inr (hn h)
  · exact .inl h

/-- **One step of `a2Impl` makes at most one `q`-query, and only on a `p`-query**, when coins
are no `q`-queries and every forwarded `q`-query comes from a `p`-query. -/
theorem a2Impl_step (k : K)
    (kh : (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
      StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t))
    (q : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (p : (A2Spec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (hcoin : ∀ n, ¬ q (.inl (.inl (.inl n))))
    (hsign : ∀ m, q (.inl (.inr m)) → p (.inl (.inl (.inr m))))
    (hth : ∀ x : K × Slhdsa.ThQuery I, q (.inr (.inl x.2)) → p (.inr (.inl x)))
    (hhsl : ∀ x : K × (Yt × Yt × List Byte), q (.inr (.inr x.2)) → p (.inr (.inr (.inl x))))
    (hsro : ∀ x : K × SRoIn Yt Msg, q (.inl (.inl (.inr x.2))) → p (.inr (.inr (.inr x))))
    (t : (A2Spec K Yt Dg MB yb Msg).Domain) (s : ASt (vp := vp) K Yt Dg MB Msg) :
    ((a2Impl K Yt Dg MB yb Msg k kh t).run s).IsQueryBoundP q (if p t then 1 else 0) := by
  have hc : ∀ {α : Type} (oa : ProbComp α) {β : Type} (f : α → β),
      (f <$> simulateQ (coinLift K Yt Dg MB yb Msg) oa).IsQueryBoundP q (if p t then 1 else 0) :=
    fun oa _ f => by
      rw [isQueryBoundP_map_iff]
      exact (simulateQ_coinLift_bound q hcoin oa).mono (Nat.zero_le _)
  rcases t with ((n | m) | u) | (x | x | x)
  · exact fwdI_bound q _ s fun h => absurd h (hcoin n)
  · exact fwdI_bound q _ s fun h => by simp [hsign m h]
  · exact hc _ _
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte]
      exact fwdI_bound q _ s fun h => by simp [hth x h]
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk]
      exact hc _ _
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte]
      exact fwdI_bound q _ s fun h => by simp [hhsl x h]
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk]
      exact hc _ _
  · by_cases hx : x.1 = k
    · simp only [a2Impl, hx, ↓reduceIte]
      exact fwdI_bound q _ s fun h => by simp [hsro x h]
    · simp only [a2Impl, hx, ↓reduceIte, StateT.run_mk]
      exact hc _ _

end Steps

/-! ## The reduction -/

section Reduction

variable [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

variable (K Yt Dg MB yb Msg) in
/-- The structure phase on lazily sampled global tables of every function. -/
noncomputable def IdealForgerA.stage1 {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    ProbComp ((Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg) :=
  (simulateQ (a1Impl K Yt Dg MB yb Msg) A.chooseShape).run
    (GSt.init K Yt Dg MB Msg, KSt.init K Yt MB)

theorem IdealForgerA.mem_support_stage1 {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) {z}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) : z.1 ∈ support A.chooseShape :=
  mem_support_of_mem_support_simulateQ_run _ _ _ hz

variable (K Yt Dg MB yb Msg) in
/-- The signing phase of the reduction, from the tables `σ`. -/
noncomputable def IdealForgerA.forgeR {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) (st : A.State) (S : Structure)
    (σ : ASt (vp := vp) K Yt Dg MB Msg) (pk : K × Yt × Yt) :
    OracleComp (ISpec K Yt Dg MB yb Msg) (Msg × Shrincs.Sig I) :=
  (simulateQ (a2Impl K Yt Dg MB yb Msg pk.1 (kAns K Yt Dg MB)) (A.forge st S pk)).run' σ

variable (K Yt Dg MB yb Msg) in
/-- **The reduction to a session-seed ideal forger.** -/
noncomputable def IdealForgerA.toIdeal {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    IdealForger K Yt Dg MB yb Msg qs qh L ξ where
  State := A.State × ASt (vp := vp) K Yt Dg MB Msg
  chooseShape := (fun z => (z.1.1, (z.1.2, z.2))) <$> A.stage1 K Yt Dg MB yb Msg
  forge st S pk := A.forgeR K Yt Dg MB yb Msg st.1 S st.2 pk
  signBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.signBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ _ => trivial) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim)) _
  sroBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.sroBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ _ => trivial)) _).mono (Nat.sub_le _ _)
  thBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.thBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ _ => trivial)
        (fun _ h => h.elim) (fun _ h => h.elim)) _).mono (Nat.sub_le _ _)
  hslBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.hslBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ => trivial) (fun _ h => h.elim)) _).mono (Nat.sub_le _ _)
  anchors_le z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.anchors_le _ (A.mem_support_stage1 hw)
  tag_lt z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.tag_lt _ (A.mem_support_stage1 hw)

/-- The reduction keeps the stateless signing cap. -/
theorem IdealForgerA.toIdeal_slSignBound {qs qsl qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    ∀ st S pk, ((A.toIdeal K Yt Dg MB yb Msg).forge st S pk).IsQueryBoundP
      (IsSlSignQ K Yt Dg MB yb Msg) qsl := fun st S pk => by
  change (A.forgeR K Yt Dg MB yb Msg st.1 S st.2 pk).IsQueryBoundP _ qsl
  rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
  exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.slSignBound _ _ _)
    (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h) (fun _ h => h.elim)
      (fun _ h => h.elim) (fun _ h => h.elim)) _

end Reduction

end ShrincsSecurity.Ideal

end
