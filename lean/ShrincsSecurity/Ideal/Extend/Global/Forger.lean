module

public import ShrincsSecurity.Ideal.Extend.Global.Defs
public import ShrincsSecurity.Ideal.Extend.SlCap

/-!
# Forgers with global oracles in both stages

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 in the classical ideal model of Assumption 4.1
(Section 6.3): `IdealForgerG` is an ideal-model forger whose oracles for the seed-carrying
functions (`Th_λ` with `H_grind`, `H_msg^sl`, `H_msg^sf`) take the seed as an argument and may be
queried at any seed, in the structure phase (`chooseShape`, before key generation) and in the
signing phase (`forge`). It also has the signing oracle, at most `q_s^sl` of whose queries are
stateless, and `PRF`, `PRF_msg` at keys of its choice (as `IdealForgerX`).

**Budgets.** The structure phase makes at most `th₁`, `hsl₁`, `sro₁` queries to `Th_λ`,
`H_msg^sl`, `H_msg^sf`; these count towards the same per-function budgets as the signing phase's
queries: the signing phase makes at most `ξ − th₁`, `ξ − hsl₁`, `q_h − sro₁` queries to them (at
any seeds), with `th₁, hsl₁ ≤ ξ` and `sro₁ ≤ q_h`. Signing: `q_s` queries, at most `q_s^sl` of
them stateless; `PRF`, `PRF_msg`: `ξ` each. The structure phase makes
`q₁ = th₁ + hsl₁ + sro₁ ≤ 2ξ + q_h` seed-carrying queries (`IdealForgerG.q₁`).

**The reduction** `IdealForgerG.toXS`: an `IdealForgerXS` (session-seed oracles only, no oracle in
the structure phase) that runs the structure phase on its own lazily sampled global tables
(`g1Impl`) and the signing phase through `gImpl k`: a query at the session's visible seed `k` is
forwarded to the session oracle, a query at any other seed is answered from the same global
tables. Its budgets are those of the signing phase (`toXS` keeps `q_s, q_s^sl, q_h, ξ`).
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
/-- **An ideal-model forger with global oracles** (see the module docstring for the budgets). -/
structure IdealForgerG (qs qsl qh L ξ : ℕ) where
  /-- State passed from the structure phase to the signing phase. -/
  State : Type
  /-- The structure phase, with the seed-carrying functions at seeds of the forger's choice. -/
  chooseShape : OracleComp (G1Spec K Yt Dg MB yb Msg) (Structure × State)
  /-- The signing phase on `(k, PK.sl, PK.sf)`. -/
  forge : State → Structure → K × Yt × Yt →
    OracleComp (G2Spec K Yt Dg MB yb Msg) (Msg × Shrincs.Sig I)
  /-- The structure phase's `Th_λ` budget. -/
  th₁ : ℕ
  /-- The structure phase's `H_msg^sl` budget. -/
  hsl₁ : ℕ
  /-- The structure phase's `H_msg^sf` budget. -/
  sro₁ : ℕ
  th₁Bound : chooseShape.IsQueryBoundP (IsG1Th K Yt Dg MB yb Msg) th₁
  hsl₁Bound : chooseShape.IsQueryBoundP (IsG1Hsl K Yt Dg MB yb Msg) hsl₁
  sro₁Bound : chooseShape.IsQueryBoundP (IsG1Sro K Yt Dg MB yb Msg) sro₁
  th₁_le : th₁ ≤ ξ
  hsl₁_le : hsl₁ ≤ ξ
  sro₁_le : sro₁ ≤ qh
  signBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2Sign K Yt Dg MB yb Msg) qs
  slSignBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2SlSign K Yt Dg MB yb Msg) qsl
  sroBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2Sro K Yt Dg MB yb Msg) (qh - sro₁)
  thBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2Th K Yt Dg MB yb Msg) (ξ - th₁)
  hslBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2Hsl K Yt Dg MB yb Msg) (ξ - hsl₁)
  prfBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2Prf K Yt Dg MB yb Msg) ξ
  prfMsgBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsG2PrfMsg K Yt Dg MB yb Msg) ξ
  anchors_le : ∀ z ∈ support chooseShape, z.1.TreeValid vp.params.hsf → z.1.anchors.card ≤ L
  tag_lt : ∀ z ∈ support chooseShape, z.1.tag < 2 ^ 32

/-- The number of seed-carrying queries of the structure phase. -/
def IdealForgerG.q₁ {qs qsl qh L ξ : ℕ} (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) : ℕ :=
  A.th₁ + A.hsl₁ + A.sro₁

/-- The structure phase makes at most `2ξ + q_h` seed-carrying queries. -/
theorem IdealForgerG.q₁_le {qs qsl qh L ξ : ℕ} (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    A.q₁ ≤ 2 * ξ + qh := by
  have := A.th₁_le; have := A.hsl₁_le; have := A.sro₁_le
  unfold IdealForgerG.q₁; omega

/-! ## Query counts of the reduction's signing phase -/

section Steps

variable [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

omit [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
/-- The coins of `ISpecX` are no `q`-query when `q` ignores coins. -/
theorem simulateQ_coinLiftX_bound (q : (ISpecX K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (hcoin : ∀ n, ¬ q (.inl (.inl (.inl (.inl n))))) {α : Type} (oa : ProbComp α) :
    (simulateQ (coinLiftX K Yt Dg MB yb Msg) oa).IsQueryBoundP q 0 :=
  isQueryBoundP_simulateQ_of_step (coinLiftX K Yt Dg MB yb Msg) (fun _ => False) q
    (fun n => by
      simp only [coinLiftX, ite_false]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h (hcoin n))
    (by simp)

omit [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem fwdX_bound {σ : Type} (q : (ISpecX K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (t : (ISpecX K Yt Dg MB yb Msg).Domain) (s : σ) {n : ℕ} (hn : q t → 0 < n) :
    ((fwdX K Yt Dg MB yb Msg (σ := σ) t).run s).IsQueryBoundP q n := by
  simp only [fwdX, StateT.run_lift]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
  by_cases h : q t
  · exact .inr (hn h)
  · exact .inl h

/-- **One step of `gImpl` makes at most one `q`-query, and only on a `p`-query**, when coins are
no `q`-queries and every forwarded `q`-query comes from a `p`-query. -/
theorem gImpl_step (k : K) (q : (ISpecX K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred q]
    (p : (G2Spec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (hcoin : ∀ n, ¬ q (.inl (.inl (.inl (.inl n)))))
    (hsign : ∀ m, q (.inl (.inl (.inr m))) → p (.inl (.inl (.inr m))))
    (hprf : ∀ x, q (.inr (.inl x)) → p (.inl (.inr (.inl x))))
    (hprfm : ∀ x, q (.inr (.inr x)) → p (.inl (.inr (.inr x))))
    (hth : ∀ x : K × Slhdsa.ThQuery I, q (.inl (.inr (.inl x.2))) → p (.inr (.inl x)))
    (hhsl : ∀ x : K × (Yt × Yt × List Byte), q (.inl (.inr (.inr x.2))) →
      p (.inr (.inr (.inl x))))
    (hsro : ∀ x : K × SRoIn Yt Msg, q (.inl (.inl (.inl (.inr x.2)))) →
      p (.inr (.inr (.inr x))))
    (t : (G2Spec K Yt Dg MB yb Msg).Domain) (s : GSt (vp := vp) K Yt Dg MB Msg) :
    ((gImpl K Yt Dg MB yb Msg k t).run s).IsQueryBoundP q (if p t then 1 else 0) := by
  have hoff : ∀ u s', ((offX K Yt Dg MB yb Msg u).run s').IsQueryBoundP q
      (if p t then 1 else 0) := fun u s' =>
    (simulateQ_coinLiftX_bound q hcoin _).mono (Nat.zero_le _)
  rcases t with ((n | m) | (x | x)) | (x | x | x)
  · exact fwdX_bound q _ s fun h => absurd h (hcoin n)
  · exact fwdX_bound q _ s fun h => by simp [hsign m h]
  · exact fwdX_bound q _ s fun h => by simp [hprf x h]
  · exact fwdX_bound q _ s fun h => by simp [hprfm x h]
  · by_cases hx : x.1 = k
    · simp only [gImpl, hx, ↓reduceIte]
      exact fwdX_bound q _ s fun h => by simp [hth x h]
    · simp only [gImpl, hx, ↓reduceIte]
      exact hoff _ _
  · by_cases hx : x.1 = k
    · simp only [gImpl, hx, ↓reduceIte]
      exact fwdX_bound q _ s fun h => by simp [hhsl x h]
    · simp only [gImpl, hx, ↓reduceIte]
      exact hoff _ _
  · by_cases hx : x.1 = k
    · simp only [gImpl, hx, ↓reduceIte]
      exact fwdX_bound q _ s fun h => by simp [hsro x h]
    · simp only [gImpl, hx, ↓reduceIte]
      exact hoff _ _

end Steps

/-! ## The reduction -/

section Reduction

variable [Fintype K] [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

variable (K Yt Dg MB yb Msg) in
/-- The structure phase of the reduction: the forger's structure phase on lazily sampled global
tables. -/
noncomputable def IdealForgerG.stage1 {qs qsl qh L ξ : ℕ}
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    ProbComp ((Structure × A.State) × GSt (vp := vp) K Yt Dg MB Msg) :=
  (simulateQ (g1Impl K Yt Dg MB yb Msg) A.chooseShape).run (GSt.init K Yt Dg MB Msg)

omit [Fintype K] in
theorem IdealForgerG.mem_support_stage1 {qs qsl qh L ξ : ℕ}
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) {z}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) : z.1 ∈ support A.chooseShape :=
  mem_support_of_mem_support_simulateQ_run _ _ _ hz

variable (K Yt Dg MB yb Msg) in
/-- **The reduction to a session-seed forger**: the structure phase on lazily sampled global
tables, the signing phase through `gImpl k` (`k` the session's visible seed) on the same
tables. -/
noncomputable def IdealForgerG.toXS {qs qsl qh L ξ : ℕ}
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    IdealForgerXS K Yt Dg MB yb Msg qs qsl qh L ξ where
  State := A.State × GSt (vp := vp) K Yt Dg MB Msg
  chooseShape := (fun z => (z.1.1, (z.1.2, z.2))) <$> A.stage1 K Yt Dg MB yb Msg
  forge st S pk := (simulateQ (gImpl K Yt Dg MB yb Msg pk.1) (A.forge st.1 S pk)).run' st.2
  signBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.signBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ _ => trivial) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)) _
  sroBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.sroBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ => trivial)) _).mono
      (Nat.sub_le _ _)
  thBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.thBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ _ => trivial) (fun _ h => h.elim) (fun _ h => h.elim)) _).mono
      (Nat.sub_le _ _)
  hslBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.hslBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ => trivial) (fun _ h => h.elim)) _).mono
      (Nat.sub_le _ _)
  prfBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.prfBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ _ => trivial)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)) _
  prfMsgBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.prfMsgBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ => trivial) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)) _
  anchors_le z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.anchors_le _ (A.mem_support_stage1 hw)
  tag_lt z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.tag_lt _ (A.mem_support_stage1 hw)
  slSignBound st S pk := by
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.slSignBound _ _ _)
      (gImpl_step pk.1 _ _ (fun _ h => h) (fun _ h => h) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)) _

end Reduction

end ShrincsSecurity.Ideal

end
