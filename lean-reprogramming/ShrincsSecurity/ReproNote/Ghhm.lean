module

public import ShrincsSecurity.ReproNote.Fourier

/-!
# Reprogramming note, Section 4: the tighter adaptive reprogramming theorem

Source: `Reprogramming-note/paper/sections/ghhm.tex`, version of 2026-12-08.

* **Definition `def:ghhm`** (`Adv`, `MsgDist`, `gameProb`, `pMax`). The adversary has `r + 1`
  stages sharing a quantum state; stage `i` makes `q i` queries to the oracle
  `|x, y⟩ ↦ |x, y + H x⟩` (`Fourier.stageA`). Stages `0, …, r-1` end with a classical message
  `d ∈ M` (measured as `msg : Reg → M`), which describes the distribution `P.p d` on `X × X'`;
  the game samples `(x, x') ← P.p d` and `y' ←$ Y`, sets `H₁ := H₁[x ↦ y']`, and runs the next
  stage on `(x, x')` (the continuation `cont d (x, x')`). The last stage ends with the
  measurement of a bit (`accept`). Game `b` lets the adversary query `H_b` (`H₀ = H` throughout).
  `pMax b j` is `p^{j+1}_{max,b}`, the expectation in game `b` of `max_u p^{j+1}(u)`, with
  `p^{j+1}(u)` the marginal on `X` of the distribution described by the `(j+1)`-th message.
  `qhat q j = q₀ + ⋯ + q_j` is `q̂_{j+1}`.
* **Theorem `thm:ghhm`** (`thm_ghhm`): for `e ∈ {1, 1/2}`,
  `|Pr[G₀]^e - Pr[G₁]^e| ≤ √(∑ q̂ⱼ p^j_{max,0}) + √(∑ q̂ⱼ p^j_{max,1}) ≤ 2 √(∑ q̂ⱼ p^j_max)`.
* **Corollary `cor:ghhm-pointwise`** (`cor_ghhm_pointwise`).

## Route (DEVIATIONS.md §8)

The note proves the theorem by applying the O2H lemma to an algorithm `D` that runs the whole
game and queries an in-place oracle at the reprogrammings. Lean proves it directly in the
Fourier picture of `lem:fourier`: the overlap of the final states of the two games drops at the
`j`-th reprogramming by at most the average over the sampled point `x` of
`‖Π_x^⊥ w₀‖ ‖Π_x^⊥ w₁‖` (`Π_x^⊥`: table entry at `x` non-zero), which sparsity and
Cauchy–Schwarz bound by `√(q̂ⱼ p^j_{max,0}) √(q̂ⱼ p^j_{max,1})`. This gives the fidelity bound
`thm_ghhm_fidelity` (`1 - √Σ₀ √Σ₁ ≤ √p₀ √p₁ + √(1-p₀) √(1-p₁)`), from which the note's bound
follows; `thm_ghhm_sharp` records the sharper consequence `√(2 √Σ₀ √Σ₁)`, which the note does
not state.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Ghhm

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier

variable (X Y E M X' : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- An adversary `(A₀, …, A_r)` of Definition `def:ghhm`, with `r` reprogrammings and `q i`
queries in stage `i`. -/
inductive Adv : (r : ℕ) → (Fin (r + 1) → ℕ) → Type _ where
  /-- The last stage: `m` queries, then the measurement of the output bit. -/
  | done (m : ℕ) (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (accept : Reg X Y E → Bool) : Adv 0 ![m]
  /-- A stage with `m` queries ending with the message `msg`, and the following stages, which
  receive the message and the sampled point `(x, x')`. -/
  | call {r : ℕ} {q : Fin (r + 1) → ℕ} (m : ℕ)
      (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (msg : Reg X Y E → M) (cont : M → X × X' → Adv r q) : Adv (r + 1) (Fin.cons m q)

/-- The distributions described by the messages: `p d` is a distribution on `X × X'`. -/
structure MsgDist (M X X' : Type*) [Fintype X] [Fintype X'] where
  p : M → X × X' → ℝ
  p_nonneg : ∀ d xx, 0 ≤ p d xx
  sum_p : ∀ d, ∑ xx, p d xx = 1

variable {X Y E M X'}

/-- The marginal `p_d(u)` on `X` of the distribution described by `d`. -/
noncomputable def MsgDist.marg (P : MsgDist M X X') (d : M) (u : X) : ℝ :=
  ∑ x' : X', P.p d (u, x')

/-- `max_u p_d(u)`. -/
noncomputable def MsgDist.maxMarg [Nonempty X] (P : MsgDist M X X') (d : M) : ℝ :=
  univ.sup' univ_nonempty (P.marg d)

/-- Measure the message with outcome `d`. -/
def projMsg (msg : Reg X Y E → M) (d : M) (ψ : Reg X Y E → ℂ) : Reg X Y E → ℂ :=
  fun r => if msg r = d then ψ r else 0

/-- Probability that game `b` outputs `1`, from the current function `H` (the one the adversary
queries: `H_b`) and the (unnormalised) state `ψ`. -/
noncomputable def gameProbFrom (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | _, _, .done m stage accept, H, ψ =>
      ∑ r : Reg X Y E, if accept r then ‖stageA H m stage ψ r‖ ^ 2 else 0
  | _, _, .call m stage msg cont, H, ψ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gameProbFrom b P (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d (stageA H m stage ψ)))

/-- **`Pr[1 ← G_b^{ghhm}(A)]`**: `H ←$ (X → Y)`, initial state `init`. -/
noncomputable def gameProb (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gameProbFrom b P A H init

/-- The expectation, in game `b` from `H` and `ψ`, of `f` applied to the `(j+1)`-th message
(unnormalised: weighted by the probability of each branch). -/
noncomputable def msgExpFrom (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q → (X → Y) → (Reg X Y E → ℂ) → ℕ → ℝ
  | _, _, .done _ _ _, _, _, _ => 0
  | _, _, .call m stage msg _, H, ψ, 0 =>
      ∑ d : M, normSq (projMsg msg d (stageA H m stage ψ)) * f d
  | _, _, .call m stage msg cont, H, ψ, j + 1 =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        msgExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d (stageA H m stage ψ)) j)

/-- **`p^{j+1}_{max,b}`** `= E_{G_b}[max_u p^{j+1}(u)]`. -/
noncomputable def pMax [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, msgExpFrom b P P.maxMarg A H init j

/-- `∑_j q̂ⱼ p^j_{max,b}`. -/
noncomputable def sigma [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) : ℝ :=
  ∑ j : Fin r, (qhat q j : ℝ) * pMax b P A init j

/-! ## Auxiliary material for the proofs

Copies of the (private) Fourier machinery of `ReproNote/Fourier.lean`, the Fourier support
bookkeeping of `ReproQrom` for the table domain `X`, and the game-level facts (linearity,
total probability, homogeneity) for `gameProbFrom` and `msgExpFrom`. -/

section Aux

open Quantum

/-! ### Weighted Cauchy–Schwarz -/

private lemma dsum_wcs {α β : Type*} [Fintype α] [Fintype β] (p a b : α → β → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) :
    ∑ i, ∑ j, p i j * (Real.sqrt (a i j) * Real.sqrt (b i j)) ≤
      Real.sqrt (∑ i, ∑ j, p i j * a i j) * Real.sqrt (∑ i, ∑ j, p i j * b i j) := by
  have h1 : ∀ i j, p i j * (Real.sqrt (a i j) * Real.sqrt (b i j)) =
      Real.sqrt (p i j * a i j) * Real.sqrt (p i j * b i j) := by
    intro i j
    rw [Real.sqrt_mul (hp i j), Real.sqrt_mul (hp i j)]
    have hs := Real.mul_self_sqrt (hp i j)
    calc p i j * (Real.sqrt (a i j) * Real.sqrt (b i j))
        = (Real.sqrt (p i j) * Real.sqrt (p i j)) * (Real.sqrt (a i j) * Real.sqrt (b i j)) := by
          rw [hs]
      _ = _ := by ring
  simp_rw [h1]
  simp only [← Fintype.sum_prod_type']
  exact sum_sqrt_mul_sqrt_le univ (fun z _ => mul_nonneg (hp _ _) (ha _ _))
    (fun z _ => mul_nonneg (hp _ _) (hb _ _))

/-! ### The Fourier–Parseval identity of reprogramming (copied from `Fourier`) -/

private def IsQF (Q : (Reg X Y E → ℂ) → ℝ) : Prop :=
  ∀ f : Y → Reg X Y E → ℂ,
    ∑ χ : AddChar Y ℂ, Q (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ h : Y, Q (f h)

omit [Fintype X] [DecidableEq X] [Fintype Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] in
private lemma linear_sum {ι : Type*} (T : (Reg X Y E → ℂ) → (ι → ℂ))
    (hT_add : ∀ u v, T (fun r => u r + v r) = fun i => T u i + T v i)
    (hT_smul : ∀ (c : ℂ) u, T (fun r => c * u r) = fun i => c * T u i)
    (s : Finset Y) (g : Y → Reg X Y E → ℂ) :
    T (fun r => ∑ a ∈ s, g a r) = fun i => ∑ a ∈ s, T (g a) i := by
  induction s using Finset.induction_on with
  | empty =>
      have hz : T (fun _ => 0) = fun _ => 0 := by simpa using hT_smul 0 (fun _ => 0)
      simpa using hz
  | insert a s ha ih =>
      funext i
      have h1 : (fun r => ∑ x ∈ insert a s, g x r) = fun r => g a r + ∑ x ∈ s, g x r := by
        funext r; exact sum_insert ha
      rw [h1, hT_add, ih, sum_insert ha]

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
private lemma isQF_normSq_linear {ι : Type*} [Fintype ι]
    (L : (Reg X Y E → ℂ) → (ι → ℂ))
    (hL_add : ∀ u v, L (fun r => u r + v r) = fun i => L u i + L v i)
    (hL_smul : ∀ (c : ℂ) u, L (fun r => c * u r) = fun i => c * L u i) :
    IsQF (fun ψ => normSq (L ψ)) := by
  intro f
  have hlin : ∀ χ : AddChar Y ℂ,
      L (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
        fun i => ∑ h : Y, (fEntry χ h * cellAmp Y) * L (f h) i := by
    intro χ
    have h1 : (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
        fun r => ∑ h : Y, (fEntry χ h * cellAmp Y) * f h r := by
      funext r; refine sum_congr rfl fun h _ => by ring
    rw [h1, linear_sum L hL_add hL_smul]
    funext i
    refine sum_congr rfl fun h _ => congrFun (hL_smul (fEntry χ h * cellAmp Y) (f h)) i
  have hcomplex :
      ((∑ χ : AddChar Y ℂ,
          normSq (L (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r))) : ℝ) : ℂ) =
      (((Fintype.card Y : ℝ)⁻¹ * ∑ h : Y, normSq (L (f h)) : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, ← cInner_self, hlin, cInner]
    rw [sum_comm]
    trans ∑ i : ι, ∑ h₁ : Y, ∑ h₂ : Y,
        (∑ χ : AddChar Y ℂ, star (fEntry χ h₁) * fEntry χ h₂) *
        (cellAmp Y * cellAmp Y * (star (L (f h₁) i) * L (f h₂) i))
    · refine sum_congr rfl fun i _ => ?_
      simp_rw [star_sum, star_mul', star_cellAmp, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun h₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun h₂ _ => ?_
      refine sum_congr rfl fun χ _ => by ring
    · simp_rw [sum_fourier_conj_mul]
      have hsum_i : ∀ i : ι,
          ∑ h₁ : Y, ∑ h₂ : Y,
            (if h₁ = h₂ then (1 : ℂ) else 0) *
            (cellAmp Y * cellAmp Y * (star (L (f h₁) i) * L (f h₂) i)) =
          (Fintype.card Y : ℂ)⁻¹ * ∑ h : Y, star (L (f h) i) * L (f h) i := by
        intro i
        rw [mul_sum]
        refine sum_congr rfl fun h₁ _ => ?_
        rw [sum_eq_single h₁]
        · simp [cellAmp_mul_self]
        · intro h₂ _ hne; simp [Ne.symm hne]
        · intro h; exact (h (mem_univ _)).elim
      simp_rw [hsum_i, ← mul_sum]
      rw [sum_comm]
  exact Complex.ofReal_injective hcomplex

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma isQF_add {Q₁ Q₂ : (Reg X Y E → ℂ) → ℝ} (h₁ : IsQF Q₁) (h₂ : IsQF Q₂) :
    IsQF (fun ψ => Q₁ ψ + Q₂ ψ) := by
  intro f
  rw [sum_add_distrib, h₁ f, h₂ f, sum_add_distrib, mul_add]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma isQF_const_mul {Q : (Reg X Y E → ℂ) → ℝ} (c : ℝ) (h : IsQF Q) :
    IsQF (fun ψ => c * Q ψ) := by
  intro f
  rw [← mul_sum, h f, ← mul_sum]
  ring

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma isQF_sum {κ : Type*} (s : Finset κ) {Q : κ → (Reg X Y E → ℂ) → ℝ}
    (h : ∀ a ∈ s, IsQF (Q a)) :
    IsQF (fun ψ => ∑ a ∈ s, Q a ψ) := by
  intro f
  rw [sum_comm]
  have h1 : ∑ a ∈ s, ∑ χ : AddChar Y ℂ,
        Q a (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
      ∑ a ∈ s, (Fintype.card Y : ℝ)⁻¹ * ∑ h : Y, Q a (f h) :=
    sum_congr rfl fun a ha => h a ha f
  rw [h1, ← mul_sum, sum_comm]

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
private lemma isQF_comp_linear {Q : (Reg X Y E → ℂ) → ℝ} (hQ : IsQF Q)
    (T : (Reg X Y E → ℂ) → (Reg X Y E → ℂ))
    (hT_add : ∀ u v, T (fun r => u r + v r) = fun r => T u r + T v r)
    (hT_smul : ∀ (c : ℂ) u, T (fun r => c * u r) = fun r => c * T u r) :
    IsQF (fun ψ => Q (T ψ)) := by
  intro f
  have hT_arg : ∀ χ : AddChar Y ℂ,
      T (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
        fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * T (f h) r) := by
    intro χ
    rw [linear_sum T hT_add hT_smul]
    funext r
    refine sum_congr rfl fun h _ => ?_
    rw [hT_smul, hT_smul]
  simp_rw [hT_arg]
  exact hQ (fun h => T (f h))

/-! ### Stages and message projections -/

private lemma stageA_add (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (u v : Reg X Y E → ℂ),
      stageA H m U (fun r => u r + v r) = fun r => stageA H m U u r + stageA H m U v r
  | 0, U, u, v => by
      funext r; simp only [stageA, mulVec, dotProduct, mul_add, sum_add_distrib]
  | m + 1, U, u, v => by
      simp only [stageA]
      rw [stageA_add H m]
      funext r
      simp only [mulVec, dotProduct, queryA, mul_add, sum_add_distrib]

private lemma stageA_smul (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (c : ℂ)
      (u : Reg X Y E → ℂ),
      stageA H m U (fun r => c * u r) = fun r => c * stageA H m U u r
  | 0, U, c, u => by
      funext r
      simp only [stageA, mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun r' _ => by ring
  | m + 1, U, c, u => by
      simp only [stageA]
      rw [stageA_smul H m]
      funext r
      simp only [mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun r' _ => ?_
      simp only [queryA]
      ring

/-- The index bijection of one query. -/
private def qEquiv (H : X → Y) : Reg X Y E ≃ Reg X Y E where
  toFun r := ((r.1.1, r.1.2 - H r.1.1), r.2)
  invFun r := ((r.1.1, r.1.2 + H r.1.1), r.2)
  left_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp
  right_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp

private lemma cInner_stageA (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (u v : Reg X Y E → ℂ),
      cInner (stageA H m U u) (stageA H m U v) = cInner u v
  | 0, U, u, v => cInner_unitary_mulVec (U 0) u v
  | m + 1, U, u, v => by
      simp only [stageA]
      rw [cInner_unitary_mulVec]
      exact (cInner_comp_equiv (qEquiv H) _ _).trans (cInner_stageA H m _ u v)

private lemma normSq_stageA (H : X → Y) (m : ℕ)
    (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (u : Reg X Y E → ℂ) :
    normSq (stageA H m U u) = normSq u := by
  rw [← cInner_self_re, cInner_stageA, cInner_self_re]

private lemma stageA_zero (H : X → Y) (m : ℕ)
    (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) :
    stageA H m U (0 : Reg X Y E → ℂ) = 0 := by
  have h := stageA_smul H m U 0 0
  simp only [zero_mul] at h
  exact h

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_add (msg : Reg X Y E → M) (d : M) (u v : Reg X Y E → ℂ) :
    projMsg msg d (fun r => u r + v r) = fun r => projMsg msg d u r + projMsg msg d v r := by
  funext r; unfold projMsg; split_ifs <;> simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_smul (msg : Reg X Y E → M) (d : M) (c : ℂ) (u : Reg X Y E → ℂ) :
    projMsg msg d (fun r => c * u r) = fun r => c * projMsg msg d u r := by
  funext r; unfold projMsg; split_ifs <;> simp

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
private lemma sum_normSq_projMsg (msg : Reg X Y E → M) (ψ : Reg X Y E → ℂ) :
    ∑ d : M, normSq (projMsg msg d ψ) = normSq ψ := by
  simp only [normSq, projMsg]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (msg r)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
private lemma normSq_smul (c : ℂ) (u : Reg X Y E → ℂ) :
    normSq (fun r => c * u r) = ‖c‖ ^ 2 * normSq u := by
  simp only [normSq, norm_mul, mul_pow, mul_sum]

/-! ### Joint states and their Fourier transform (copied from `Fourier`) -/

/-- Coordinatewise Fourier transform of the table register of a joint state. -/
private noncomputable def ftJ (v : Reg X Y E × (X → Y) → ℂ) : FState X Y E → ℂ :=
  fun p => ∑ H : X → Y, (∏ u : X, fEntry (p.2 u) (H u)) * v (p.1, H)

private lemma sum_prodX_fourier_conj_mul (H₁ H₂ : X → Y) :
    ∑ D : X → AddChar Y ℂ,
        star (∏ u : X, fEntry (D u) (H₁ u)) * (∏ u : X, fEntry (D u) (H₂ u)) =
      if H₁ = H₂ then 1 else 0 := by
  simp_rw [star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : X => AddChar Y ℂ)
    (f := fun u χ => star (fEntry χ (H₁ u)) * fEntry χ (H₂ u))]
  simp_rw [sum_fourier_conj_mul]
  by_cases hEq : H₁ = H₂
  · subst hEq; simp
  · rw [ite_eq_right hEq]
    have hex : ∃ u, H₁ u ≠ H₂ u := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    obtain ⟨u, hu⟩ := hex
    exact prod_eq_zero (mem_univ u) (ite_eq_right hu)

omit [DecidableEq E] in
/-- `ftJ` preserves inner products. -/
private lemma cInner_ftJ (u v : Reg X Y E × (X → Y) → ℂ) :
    cInner (ftJ u) (ftJ v) = cInner u v := by
  unfold cInner
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [ftJ, star_sum, star_mul']
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  trans ∑ H₁ : X → Y, ∑ H₂ : X → Y,
      (∑ D : X → AddChar Y ℂ,
        star (∏ u : X, fEntry (D u) (H₁ u)) * (∏ u : X, fEntry (D u) (H₂ u))) *
      (star (u (r, H₁)) * v (r, H₂))
  · refine sum_congr rfl fun H₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun H₂ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun D _ => by ring
  · simp_rw [sum_prodX_fourier_conj_mul]
    refine sum_congr rfl fun H₁ _ => ?_
    rw [sum_eq_single H₁]
    · simp
    · intro H₂ _ hne; simp [Ne.symm hne]
    · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq E] in
private lemma normSq_ftJ (u : Reg X Y E × (X → Y) → ℂ) : normSq (ftJ u) = normSq u := by
  rw [← cInner_self_re, cInner_ftJ, cInner_self_re]

private lemma ftJ_unitary (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) :
    unitaryB U (ftJ v) = ftJ (fun p => U.1.mulVec (fun r => v (r, p.2)) p.1) := by
  funext p
  simp only [ftJ, unitaryB, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => sum_congr rfl fun H _ => by ring

omit [DecidableEq Y] in
private lemma prod_fEntry_update_mul (D : X → AddChar Y ℂ) (x : X) (χ : AddChar Y ℂ)
    (H : X → Y) :
    ∏ u : X, fEntry (Function.update D x (D x * χ) u) (H u) =
      χ (H x) * ∏ u : X, fEntry (D u) (H u) := by
  rw [← mul_prod_erase univ _ (mem_univ x),
    ← mul_prod_erase univ (fun u => fEntry (D u) (H u)) (mem_univ x)]
  have hrest : ∏ u ∈ univ.erase x, fEntry (Function.update D x (D x * χ) u) (H u) =
      ∏ u ∈ univ.erase x, fEntry (D u) (H u) :=
    prod_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]
  rw [hrest, Function.update_self]
  simp only [fEntry, fourierMatrix_apply, FunLike.coe_mul, Pi.mul_apply]
  ring

omit [Fintype X] [DecidableEq X] in
private lemma sum_fourier_shift (g : Y → ℂ) (a y₀ : Y) :
    ∑ χ : AddChar Y ℂ, star (fEntry χ y₀) * ∑ y : Y, fEntry χ y * (χ a * g y) =
      g (y₀ - a) := by
  have h1 : ∀ χ : AddChar Y ℂ,
      ∑ y : Y, fEntry χ y * (χ a * g y) = ∑ y : Y, fEntry χ y * g (y - a) := by
    intro χ
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun y => fEntry χ y * g (y - a))]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, fEntry, fourierMatrix_apply,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  trans ∑ y : Y, (∑ χ : AddChar Y ℂ, star (fEntry χ y₀) * fEntry χ y) * g (y - a)
  · refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun χ _ => by ring
  · simp_rw [sum_fourier_conj_mul]
    simp

omit [Fintype E] [DecidableEq E] in
private lemma ftJ_query (v : Reg X Y E × (X → Y) → ℂ) :
    fpoQuery (ftJ v) = ftJ (fun p => queryA p.2 (fun r => v (r, p.2)) p.1) := by
  funext ⟨⟨⟨x, y₀⟩, e⟩, D⟩
  simp only [fpoQuery, ftJ, queryA, prod_fEntry_update_mul]
  have hB : ∀ H : X → Y,
      v (((x, y₀ - H x), e), H) =
        ∑ χ : AddChar Y ℂ, star (fEntry χ y₀) *
          ∑ y : Y, fEntry χ y * (χ (H x) * v (((x, y), e), H)) :=
    fun H => (sum_fourier_shift (fun y => v (((x, y), e), H)) (H x) y₀).symm
  simp_rw [hB, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun H _ => by ring

/-- The joint stage, on joint states. -/
private noncomputable def jSt (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => stageA p.2 m U (fun r => v (r, p.2)) p.1

private theorem ftJ_stage :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (v : Reg X Y E × (X → Y) → ℂ), stageB m U (ftJ v) = ftJ (jSt m U v)
  | 0, U, v => ftJ_unitary (U 0) v
  | m + 1, U, v => by
      simp only [stageB]
      rw [ftJ_stage m, ftJ_query, ftJ_unitary]
      rfl

private lemma cInner_jSt (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    (u v : Reg X Y E × (X → Y) → ℂ) :
    cInner (jSt m U u) (jSt m U v) = cInner u v := by
  unfold cInner
  conv_lhs => rw [Fintype.sum_prod_type_right]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun H _ =>
    cInner_stageA H m U (fun r => u (r, H)) (fun r => v (r, H))

/-- A computational-basis projection on the register of the adversary, on joint states. -/
private def jPr {α : Type*} [DecidableEq α] (f : Reg X Y E → α) (a : α)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => if f p.1 = a then v p else 0

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
private lemma sum_cInner_jPr {α : Type*} [Fintype α] [DecidableEq α] (f : Reg X Y E → α)
    (u v : Reg X Y E × (X → Y) → ℂ) :
    ∑ a : α, cInner (jPr f a u) (jPr f a v) = cInner u v := by
  simp only [cInner, jPr]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (f p.1)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftJ_jPr {α : Type*} [DecidableEq α] (f : Reg X Y E → α) (a : α)
    (v : Reg X Y E × (X → Y) → ℂ) (p : FState X Y E) :
    ftJ (jPr f a v) p = if f p.1 = a then ftJ v p else 0 := by
  unfold ftJ jPr
  by_cases h : f p.1 = a <;> simp [h]

/-- The branch of a reprogramming at `x` in which the fresh register holds `χ`. -/
private noncomputable def branch (x : X) (χ : AddChar Y ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => ∑ h : Y, fEntry χ h * (cellAmp Y * v (p.1, Function.update p.2 x h))

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftJ_branch (x : X) (χ : AddChar Y ℂ) (v : Reg X Y E × (X → Y) → ℂ) :
    resetBranch x χ (ftJ v) = ftJ (branch x χ v) := by
  funext ⟨r, D⟩
  unfold ftJ branch resetBranch
  dsimp only
  simp_rw [mul_sum]
  let e : ((X → Y) × Y) ≃ ((X → Y) × Y) :=
    { toFun := fun p => (Function.update p.1 x p.2, p.1 x)
      invFun := fun q => (Function.update q.1 x q.2, q.1 x)
      left_inv := fun ⟨H, h⟩ => by
        ext z'
        · by_cases hz : z' = x <;> simp [hz]
        · simp
      right_inv := fun ⟨H, h⟩ => by
        ext z'
        · by_cases hz : z' = x <;> simp [hz]
        · simp }
  let g : ((X → Y) × Y) → ℂ := fun p =>
    (∏ z' : X, fEntry (D z') (p.1 z')) *
      (fEntry χ p.2 * (cellAmp Y * v (r, Function.update p.1 x p.2)))
  change _ = ∑ H : X → Y, ∑ h : Y, g (H, h)
  rw [← Fintype.sum_prod_type g, ← Equiv.sum_comp e g, Fintype.sum_prod_type]
  dsimp only [g, e]
  have hterm : ∀ (H' : X → Y) (y' : Y),
      (∏ z' : X, fEntry (D z') ((Function.update H' x y') z')) *
        (fEntry χ (H' x) *
          (cellAmp Y * v (r, Function.update (Function.update H' x y') x (H' x)))) =
      (fEntry (D x) y' * cellAmp Y) *
        ((∏ z' : X, fEntry ((Function.update D x χ) z') (H' z')) * v (r, H')) := by
    intro H' y'
    have hupd : Function.update (Function.update H' x y') x (H' x) = H' := by
      funext z'; by_cases hz : z' = x <;> simp [hz]
    rw [hupd, ← mul_prod_erase univ _ (mem_univ x),
      ← mul_prod_erase univ (fun z' => fEntry ((Function.update D x χ) z') (H' z'))
        (mem_univ x)]
    have hrest :
        ∏ z' ∈ univ.erase x, fEntry (D z') ((Function.update H' x y') z') =
        ∏ z' ∈ univ.erase x, fEntry ((Function.update D x χ) z') (H' z') := by
      refine prod_congr rfl fun z' hz' => ?_
      have hne : z' ≠ x := (mem_erase.mp hz').1
      simp [hne]
    rw [hrest]
    simp only [Function.update_self]
    ring
  symm
  trans ∑ H' : X → Y, ∑ y' : Y,
      (fEntry (D x) y' * cellAmp Y) *
        ((∏ z' : X, fEntry ((Function.update D x χ) z') (H' z')) * v (r, H'))
  · refine sum_congr rfl fun H' _ => sum_congr rfl fun y' _ => hterm H' y'
  · have hinner : ∀ H' : X → Y,
        ∑ y' : Y, (fEntry (D x) y' * cellAmp Y) *
          ((∏ z' : X, fEntry ((Function.update D x χ) z') (H' z')) * v (r, H')) =
        (if D x = 0 then (1 : ℂ) else 0) *
          ((∏ z' : X, fEntry ((Function.update D x χ) z') (H' z')) * v (r, H')) := by
      intro H'
      rw [← sum_mul, sum_fourier_mul_cellAmp]
    simp_rw [hinner]
    by_cases hDx : D x = 0 <;> simp [hDx]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- For `χ = 0` the branch is the projection `Π_x` onto `D x = 0`. -/
private lemma ftJ_branch_zero (x : X) (v : Reg X Y E × (X → Y) → ℂ) (p : FState X Y E) :
    ftJ (branch x 0 v) p = if p.2 x = 0 then ftJ v p else 0 := by
  rw [← ftJ_branch]
  unfold resetBranch
  by_cases h : p.2 x = 0
  · simp only [h, ↓reduceIte]
    rw [← h, Function.update_eq_self]
  · simp [h]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- The Parseval identity of a reprogramming, for any family of quadratic forms. -/
private lemma sum_branch (Q : (X → Y) → (Reg X Y E → ℂ) → ℝ) (hQ : ∀ H, IsQF (Q H)) (x : X)
    (v : Reg X Y E × (X → Y) → ℂ) :
    ∑ χ : AddChar Y ℂ, ∑ H : X → Y, Q H (fun r => branch x χ v (r, H)) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∑ H : X → Y,
        Q (Function.update H x y) (fun r => v (r, H)) := by
  rw [sum_comm]
  have hH : ∀ H : X → Y,
      ∑ χ : AddChar Y ℂ, Q H (fun r => branch x χ v (r, H)) =
        (Fintype.card Y : ℝ)⁻¹ * ∑ h : Y, Q H (fun r => v (r, Function.update H x h)) :=
    fun H => hQ H (fun h r => v (r, Function.update H x h))
  simp_rw [hH, ← mul_sum]
  congr 1
  let e : ((X → Y) × Y) ≃ ((X → Y) × Y) :=
    { toFun := fun p => (Function.update p.1 x p.2, p.1 x)
      invFun := fun q => (Function.update q.1 x q.2, q.1 x)
      left_inv := fun ⟨H, h⟩ => by
        ext z'
        · by_cases hz : z' = x <;> simp [hz]
        · simp
      right_inv := fun ⟨H, h⟩ => by
        ext z'
        · by_cases hz : z' = x <;> simp [hz]
        · simp }
  let g : ((X → Y) × Y) → ℝ := fun p => Q p.1 (fun r => v (r, Function.update p.1 x p.2))
  change ∑ H : X → Y, ∑ h : Y, g (H, h) = _
  rw [← Fintype.sum_prod_type g, ← Equiv.sum_comp e g, Fintype.sum_prod_type, sum_comm]
  dsimp only [g, e]
  refine sum_congr rfl fun y' _ => sum_congr rfl fun H' _ => ?_
  have hupd : Function.update (Function.update H' x y') x (H' x) = H' := by
    funext z'; by_cases hz : z' = x <;> simp [hz]
  simp [hupd]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- Keeping only the `χ = 0` branch of a reprogramming lowers a nonnegative quadratic form. -/
private lemma sum_branch_zero_le (Q : (X → Y) → (Reg X Y E → ℂ) → ℝ) (hQ : ∀ H, IsQF (Q H))
    (hQ0 : ∀ H ψ, 0 ≤ Q H ψ) (x : X) (v : Reg X Y E × (X → Y) → ℂ) :
    ∑ H : X → Y, Q H (fun r => branch x 0 v (r, H)) ≤
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∑ H : X → Y,
        Q (Function.update H x y) (fun r => v (r, H)) := by
  rw [← sum_branch Q hQ x v]
  exact single_le_sum (f := fun χ => ∑ H, Q H (fun r => branch x χ v (r, H)))
    (fun χ _ => sum_nonneg fun H _ => hQ0 H _) (mem_univ (0 : AddChar Y ℂ))

/-! ### Fourier support -/

/-- Every component of `w` has at most `k` non-zero table entries. -/
private def SuppLe (k : ℕ) (w : FState X Y E → ℂ) : Prop :=
  ∀ r D, w (r, D) ≠ 0 → (univ.filter fun x : X => D x ≠ 0).card ≤ k

private lemma suppLe_unitaryB {k : ℕ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    {w : FState X Y E → ℂ} (hw : SuppLe k w) : SuppLe k (unitaryB U w) := by
  intro r D hne
  by_contra hgt
  have hzero : ∀ r', w (r', D) = 0 := fun r' => by
    by_contra hne'
    exact hgt (hw r' D hne')
  exact hne (by simp [unitaryB, mulVec, dotProduct, hzero])

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppLe_fpoQuery {k : ℕ} {w : FState X Y E → ℂ} (hw : SuppLe k w) :
    SuppLe (k + 1) (fpoQuery w) := by
  intro r D hne
  unfold fpoQuery at hne
  obtain ⟨χ, -, h1⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y, -, h2⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
  have h3 := hw _ _ (right_ne_zero_of_mul h2)
  refine le_trans (card_le_card ?_) ((card_insert_le r.1.1 _).trans (Nat.add_le_add_right h3 1))
  intro z hz
  rw [mem_filter] at hz
  by_cases hzx : z = r.1.1
  · subst hzx; exact mem_insert_self _ _
  · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [Function.update_of_ne hzx]
    exact hz.2

private theorem suppLe_stageB :
    ∀ {k : ℕ} (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      {w : FState X Y E → ℂ}, SuppLe k w → SuppLe (k + m) (stageB m U w)
  | _, 0, U, _, hw => suppLe_unitaryB (U 0) hw
  | k, m + 1, U, _, hw => by
      simp only [stageB]
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      exact suppLe_unitaryB _ (suppLe_fpoQuery (suppLe_stageB m _ hw))

private lemma suppLe_jSt {k : ℕ} (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppLe k (ftJ v)) : SuppLe (k + m) (ftJ (jSt m U v)) := by
  rw [← ftJ_stage]
  exact suppLe_stageB m U hv

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppLe_jPr {k : ℕ} {α : Type*} [DecidableEq α] (f : Reg X Y E → α) (a : α)
    {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppLe k (ftJ v)) : SuppLe k (ftJ (jPr f a v)) := by
  intro r D hne
  rw [ftJ_jPr] at hne
  split_ifs at hne with h
  · exact hv r D hne
  · exact absurd rfl hne

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppLe_branch_zero {k : ℕ} (x : X) {v : Reg X Y E × (X → Y) → ℂ}
    (hv : SuppLe k (ftJ v)) : SuppLe k (ftJ (branch x 0 v)) := by
  intro r D hne
  rw [ftJ_branch_zero] at hne
  split_ifs at hne with h
  · exact hv r D hne
  · exact absurd rfl hne

/-- The components of `w` whose table entry at `x` is non-zero (`Π_x^⊥ w`). -/
private noncomputable def perp (x : X) (w : FState X Y E → ℂ) : FState X Y E → ℂ :=
  fun p => if p.2 x = 0 then 0 else w p

omit [DecidableEq E] in
/-- The drop of the overlap at a reprogramming at `x`, when game 1 keeps the `χ = 0` branch. -/
private lemma re_cInner_sub_branch_zero_le (x : X) (u v : Reg X Y E × (X → Y) → ℂ) :
    (cInner u v).re - (cInner u (branch x 0 v)).re ≤
      Real.sqrt (normSq (perp x (ftJ u))) * Real.sqrt (normSq (perp x (ftJ v))) := by
  have h : (cInner u v).re - (cInner u (branch x 0 v)).re =
      (cInner (perp x (ftJ u)) (perp x (ftJ v))).re := by
    rw [← cInner_ftJ u v, ← cInner_ftJ u (branch x 0 v), ← Complex.sub_re]
    congr 1
    simp only [cInner, ← sum_sub_distrib, perp, ftJ_branch_zero]
    refine sum_congr rfl fun p _ => ?_
    by_cases h0 : p.2 x = 0 <;> simp [h0]
  rw [h]
  exact re_cInner_le_sqrt_mul_sqrt _ _

/-! ### The initial state -/

/-- The initial joint state: uniform table, adversary state `init`. -/
private noncomputable def initJ (init : Reg X Y E → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => cellAmp Y ^ Fintype.card X * init p.1

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftJ_initJ (init : Reg X Y E → ℂ) (p : FState X Y E) :
    ftJ (initJ init) p = if p.2 = 0 then init p.1 else 0 := by
  rcases p with ⟨r, D⟩
  unfold ftJ initJ
  dsimp only
  have h1 : ∀ H : X → Y,
      (∏ u : X, fEntry (D u) (H u)) * (cellAmp Y ^ Fintype.card X * init r) =
      (∏ u : X, fEntry (D u) (H u) * cellAmp Y) * init r := by
    intro H
    rw [prod_mul_distrib, prod_const, card_univ]
    ring
  simp_rw [h1, ← sum_mul]
  rw [← Fintype.prod_sum (κ := fun _ : X => Y) (f := fun u y => fEntry (D u) y * cellAmp Y)]
  simp_rw [sum_fourier_mul_cellAmp]
  by_cases hD : D = 0
  · subst hD; simp
  · rw [ite_eq_right hD]
    have hex : ∃ u, D u ≠ 0 := by
      by_contra hall; push Not at hall; exact hD (funext hall)
    obtain ⟨u, hu⟩ := hex
    rw [prod_eq_zero (mem_univ u) (ite_eq_right hu), zero_mul]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppLe_initJ (init : Reg X Y E → ℂ) : SuppLe 0 (ftJ (initJ init)) := by
  intro r D hne
  rw [ftJ_initJ] at hne
  have hD : D = 0 := by
    by_contra h
    exact hne (ite_eq_right h)
  subst hD
  simp

omit [DecidableEq Y] [AddCommGroup Y] in
private lemma norm_cellAmp_pow_sq :
    ‖cellAmp Y ^ Fintype.card X‖ ^ 2 = (Fintype.card (X → Y) : ℝ)⁻¹ := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Fintype.card_fun, Nat.cast_pow, ← inv_pow]
  congr 1
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

end Aux

/-! ### Game-level facts -/

section Game

/-- `gameProbFrom`, with the outcome `out` of the final measurement as a parameter. -/
private noncomputable def gpo (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | _, _, .done m stage accept, H, ψ =>
      ∑ s : Reg X Y E, if accept s = out then ‖stageA H m stage ψ s‖ ^ 2 else 0
  | _, _, .call m stage msg cont, H, ψ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gpo b out P (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d (stageA H m stage ψ)))

private lemma gpo_true (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ), gpo b true P A H ψ = gameProbFrom b P A H ψ
  | _, _, .done m stage accept, H, ψ => by simp only [gpo, gameProbFrom]
  | _, _, .call m stage msg cont, H, ψ => by simp only [gpo, gameProbFrom, gpo_true]

private lemma gpo_nonneg (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ), 0 ≤ gpo b out P A H ψ
  | _, _, .done _ _ _, _, _ => by
      simp only [gpo]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  | _, _, .call _ _ _ cont, _, _ => by
      simp only [gpo]
      exact sum_nonneg fun d _ => sum_nonneg fun xx _ => mul_nonneg (P.p_nonneg d xx)
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => gpo_nonneg b out P (cont d xx) _ _))

private lemma gpo_true_add_false (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ), gpo b true P A H ψ + gpo b false P A H ψ = normSq ψ
  | _, _, .done m stage accept, H, ψ => by
      simp only [gpo, ← sum_add_distrib]
      have hterm : ∀ s : Reg X Y E,
          (if accept s = true then ‖stageA H m stage ψ s‖ ^ 2 else 0) +
          (if accept s = false then ‖stageA H m stage ψ s‖ ^ 2 else 0) =
          ‖stageA H m stage ψ s‖ ^ 2 := fun s => by cases accept s <;> simp
      simp_rw [hterm]
      exact normSq_stageA H m stage ψ
  | _, _, .call m stage msg cont, H, ψ => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [gpo, ← sum_add_distrib, ← mul_add, gpo_true_add_false]
      simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul,
        P.sum_p, one_mul]
      rw [sum_normSq_projMsg, normSq_stageA]

private lemma gpo_smul (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y) (c : ℂ)
      (ψ : Reg X Y E → ℂ), gpo b out P A H (fun s => c * ψ s) = ‖c‖ ^ 2 * gpo b out P A H ψ
  | _, _, .done m stage accept, H, c, ψ => by
      simp only [gpo, stageA_smul, mul_sum]
      refine sum_congr rfl fun s _ => by split_ifs <;> simp [mul_pow]
  | _, _, .call m stage msg cont, H, c, ψ => by
      simp only [gpo, stageA_smul, projMsg_smul, gpo_smul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_congr rfl fun y' _ => ?_
      ring

private lemma isQF_gpo (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y),
      IsQF (gpo b out P A H)
  | _, _, .done m stage accept, H => by
      let L : (Reg X Y E → ℂ) → Reg X Y E → ℂ :=
        fun ψ s => if accept s = out then stageA H m stage ψ s else 0
      have hEq : gpo b out P (.done m stage accept) H = fun ψ => normSq (L ψ) := by
        funext ψ
        simp only [gpo, normSq, L]
        refine sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hEq]
      exact isQF_normSq_linear L
        (fun u v => by funext s; simp only [L, stageA_add]; split_ifs <;> simp)
        (fun c u => by funext s; simp only [L, stageA_smul]; split_ifs <;> simp)
  | _, _, .call m stage msg cont, H => by
      have hinner : IsQF (fun ψ' => ∑ d : M, ∑ xx : X × X',
          P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
            gpo b out P (cont d xx) (if b then Function.update H xx.1 y' else H)
              (projMsg msg d ψ'))) :=
        isQF_sum univ fun d _ => isQF_sum univ fun xx _ => isQF_const_mul _ (isQF_const_mul _
          (isQF_sum univ fun y' _ => isQF_comp_linear (isQF_gpo b out P (cont d xx) _) _
            (projMsg_add msg d) (projMsg_smul msg d)))
      exact isQF_comp_linear hinner (stageA H m stage) (stageA_add H m stage)
        (stageA_smul H m stage)

private lemma msgExp_nonneg (b : Bool) (P : MsgDist M X X') {f : M → ℝ} (hf : ∀ d, 0 ≤ f d) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), 0 ≤ msgExpFrom b P f A H ψ j
  | _, _, .done _ _ _, _, _, _ => by simp only [msgExpFrom, le_refl]
  | _, _, .call _ _ _ _, _, _, 0 => by
      simp only [msgExpFrom]
      exact sum_nonneg fun d _ => mul_nonneg (normSq_nonneg _) (hf d)
  | _, _, .call _ _ _ cont, _, _, j + 1 => by
      simp only [msgExpFrom]
      exact sum_nonneg fun d _ => sum_nonneg fun xx _ => mul_nonneg (P.p_nonneg d xx)
        (mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => msgExp_nonneg b P hf (cont d xx) _ _ j))

private lemma msgExp_smul (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y) (c : ℂ)
      (ψ : Reg X Y E → ℂ) (j : ℕ),
      msgExpFrom b P f A H (fun s => c * ψ s) j = ‖c‖ ^ 2 * msgExpFrom b P f A H ψ j
  | _, _, .done _ _ _, _, _, _, _ => by simp only [msgExpFrom, mul_zero]
  | _, _, .call m stage msg cont, H, c, ψ, 0 => by
      simp only [msgExpFrom, stageA_smul, projMsg_smul, normSq_smul, mul_sum]
      refine sum_congr rfl fun d _ => by ring
  | _, _, .call m stage msg cont, H, c, ψ, j + 1 => by
      simp only [msgExpFrom, stageA_smul, projMsg_smul, msgExp_smul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_congr rfl fun y' _ => ?_
      ring

private lemma isQF_msgExp (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y) (j : ℕ),
      IsQF (fun ψ => msgExpFrom b P f A H ψ j)
  | _, _, .done _ _ _, _, _ => by
      intro g
      simp only [msgExpFrom, sum_const_zero, mul_zero]
  | _, _, .call m stage msg cont, H, 0 => by
      have hEq : (fun ψ => msgExpFrom b P f (.call m stage msg cont) H ψ 0) =
          fun ψ => (fun ψ' => ∑ d : M, f d * normSq (projMsg msg d ψ')) (stageA H m stage ψ) := by
        funext ψ
        simp only [msgExpFrom]
        exact sum_congr rfl fun d _ => mul_comm _ _
      rw [hEq]
      refine isQF_comp_linear (Q := fun ψ' => ∑ d : M, f d * normSq (projMsg msg d ψ')) ?_
        (stageA H m stage) (stageA_add H m stage) (stageA_smul H m stage)
      exact isQF_sum univ fun d _ => isQF_const_mul _
        (isQF_normSq_linear (projMsg msg d) (projMsg_add msg d) (projMsg_smul msg d))
  | _, _, .call m stage msg cont, H, j + 1 => by
      have hinner : IsQF (fun ψ' => ∑ d : M, ∑ xx : X × X',
          P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
            msgExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
              (projMsg msg d ψ') j)) :=
        isQF_sum univ fun d _ => isQF_sum univ fun xx _ => isQF_const_mul _ (isQF_const_mul _
          (isQF_sum univ fun y' _ => isQF_comp_linear (isQF_msgExp b P f (cont d xx) _ j) _
            (projMsg_add msg d) (projMsg_smul msg d)))
      exact isQF_comp_linear hinner (stageA H m stage) (stageA_add H m stage)
        (stageA_smul H m stage)

/-- If `f ≤ pm` then the expectation of `f` is at most `pm` times the weight of the state. -/
private lemma msgExp_le (b : Bool) (P : MsgDist M X X') {f : M → ℝ} {pm : ℝ}
    (hf : ∀ d, f d ≤ pm) (hpm : 0 ≤ pm) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), msgExpFrom b P f A H ψ j ≤ pm * normSq ψ
  | _, _, .done _ _ _, _, ψ, _ => by
      simp only [msgExpFrom]
      exact mul_nonneg hpm (normSq_nonneg ψ)
  | _, _, .call m stage msg _, H, ψ, 0 => by
      simp only [msgExpFrom]
      rw [← normSq_stageA H m stage ψ, ← sum_normSq_projMsg msg, mul_sum]
      exact sum_le_sum fun d _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hf d) (normSq_nonneg _)
  | _, _, .call m stage msg cont, H, ψ, j + 1 => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [msgExpFrom]
      rw [← normSq_stageA H m stage ψ, ← sum_normSq_projMsg msg, mul_sum]
      refine sum_le_sum fun d _ => ?_
      calc ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
              msgExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
                (projMsg msg d (stageA H m stage ψ)) j)
          ≤ ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ _y' : Y,
              pm * normSq (projMsg msg d (stageA H m stage ψ))) := by
            refine sum_le_sum fun xx _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg d xx)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum fun y' _ => msgExp_le b P hf hpm (cont d xx) _ _ j
        _ = pm * normSq (projMsg msg d (stageA H m stage ψ)) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul,
              P.sum_p, one_mul]

private lemma msgExp_empty [IsEmpty M] (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), msgExpFrom b P f A H ψ j = 0
  | _, _, .done _ _ _, _, _, _ => by simp only [msgExpFrom]
  | _, _, .call _ _ _ _, _, _, 0 => by simp only [msgExpFrom, univ_eq_empty, sum_empty]
  | _, _, .call _ _ _ _, _, _, _ + 1 => by simp only [msgExpFrom, univ_eq_empty, sum_empty]

end Game

variable [Nonempty X] {r : ℕ} {q : Fin (r + 1) → ℕ}

/-! ### The fidelity induction -/

section Fidelity

omit [DecidableEq X] [Fintype M] [DecidableEq M] [Nonempty X] in
private lemma marg_nonneg (P : MsgDist M X X') (d : M) (x : X) : 0 ≤ P.marg d x :=
  sum_nonneg fun x' _ => P.p_nonneg d (x, x')

omit [DecidableEq X] [Fintype M] [DecidableEq M] in
private lemma maxMarg_nonneg (P : MsgDist M X X') (d : M) : 0 ≤ P.maxMarg d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (marg_nonneg P d x).trans (le_sup' (P.marg d) (mem_univ x))

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] in
/-- Union bound: the average over `x ← P.p d` of `‖Π_x^⊥ w‖²` is at most
`k · max_u p_d(u) · ‖w‖²` when every component of `w` has at most `k` non-zero entries. -/
private lemma sum_p_normSq_perp_le (P : MsgDist M X X') (d : M) {k : ℕ}
    {w : FState X Y E → ℂ} (hw : SuppLe k w) :
    ∑ xx : X × X', P.p d xx * normSq (perp xx.1 w) ≤ k * P.maxMarg d * normSq w := by
  have h1 : ∑ xx : X × X', P.p d xx * normSq (perp xx.1 w) =
      ∑ x : X, P.marg d x * normSq (perp x w) := by
    rw [Fintype.sum_prod_type]
    simp only [MsgDist.marg, sum_mul]
  rw [h1]
  unfold normSq perp
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  by_cases hwp : w p = 0
  · simp [hwp]
  · have hS := hw p.1 p.2 hwp
    have h2 : ∑ x : X, P.marg d x * ‖if p.2 x = 0 then (0 : ℂ) else w p‖ ^ 2 =
        (∑ x ∈ univ.filter (fun x : X => p.2 x ≠ 0), P.marg d x) * ‖w p‖ ^ 2 := by
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun x _ => by by_cases h : p.2 x = 0 <;> simp [h]
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ∑ x ∈ univ.filter (fun x : X => p.2 x ≠ 0), P.marg d x
        ≤ ∑ _x ∈ univ.filter (fun x : X => p.2 x ≠ 0), P.maxMarg d :=
          sum_le_sum fun x _ => le_sup' (P.marg d) (mem_univ x)
      _ = (univ.filter (fun x : X => p.2 x ≠ 0)).card * P.maxMarg d := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ k * P.maxMarg d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (maxMarg_nonneg P d)

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] [Nonempty X] in
private lemma normSq_joint (w : Reg X Y E × (X → Y) → ℂ) :
    normSq w = ∑ H : X → Y, normSq (fun s => w (s, H)) := by
  unfold normSq
  rw [Fintype.sum_prod_type_right]

/-- Game `b` from the joint state `w` (table in a register), outcome `out`. -/
private noncomputable def G (b out : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (w : Reg X Y E × (X → Y) → ℂ) : ℝ :=
  ∑ H : X → Y, gpo b out P A H (fun s => w (s, H))

/-- The expectation of `max_u p^{j+1}(u)` in game `b` from the joint state `w`. -/
private noncomputable def Ex (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) : ℝ :=
  ∑ H : X → Y, msgExpFrom b P P.maxMarg A H (fun s => w (s, H)) j

/-- **Main induction.** The overlap of the two games' joint states, minus the accumulated
drops `∑ⱼ (k + q̂ⱼ) √E₀ⱼ √E₁ⱼ`, is at most the Bernoulli fidelity of the two outputs. -/
private theorem fid_from (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (k : ℕ)
      {u v : Reg X Y E × (X → Y) → ℂ}, SuppLe k (ftJ u) → SuppLe k (ftJ v) →
      (cInner u v).re - ∑ j : Fin r, ((k + qhat q j : ℕ) : ℝ) *
          (Real.sqrt (Ex false P A u j) * Real.sqrt (Ex true P A v j)) ≤
        Real.sqrt (G false true P A u) * Real.sqrt (G true true P A v) +
          Real.sqrt (G false false P A u) * Real.sqrt (G true false P A v)
  | _, _, .done m stage accept, k, u, v, _, _ => by
      simp only [univ_eq_empty, sum_empty, sub_zero]
      have hG : ∀ (b out : Bool) (w : Reg X Y E × (X → Y) → ℂ),
          G b out P (.done m stage accept) w = normSq (jPr accept out (jSt m stage w)) := by
        intro b out w
        rw [normSq_joint]
        simp only [G, gpo, normSq, jPr, jSt]
        refine sum_congr rfl fun H _ => sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hG, hG, hG, hG]
      have hinner : (cInner u v).re =
          (cInner (jPr accept true (jSt m stage u)) (jPr accept true (jSt m stage v))).re +
          (cInner (jPr accept false (jSt m stage u)) (jPr accept false (jSt m stage v))).re := by
        rw [← cInner_jSt m stage u v]
        have hsp := sum_cInner_jPr accept (jSt m stage u) (jSt m stage v)
        rw [Fintype.sum_bool] at hsp
        simpa only [Complex.add_re] using (congrArg Complex.re hsp).symm
      rw [hinner]
      exact add_le_add (re_cInner_le_sqrt_mul_sqrt _ _) (re_cInner_le_sqrt_mul_sqrt _ _)
  | _, _, .call (r := r') (q := q') m stage msg cont, k, u, v, hu, hv => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hmm : ∀ d, 0 ≤ P.maxMarg d := maxMarg_nonneg P
      let ud : M → Reg X Y E × (X → Y) → ℂ := fun d => jPr msg d (jSt m stage u)
      let vd : M → Reg X Y E × (X → Y) → ℂ := fun d => jPr msg d (jSt m stage v)
      have hud : ∀ d, SuppLe (k + m) (ftJ (ud d)) :=
        fun d => suppLe_jPr _ _ (suppLe_jSt m stage hu)
      have hvd : ∀ d, SuppLe (k + m) (ftJ (vd d)) :=
        fun d => suppLe_jPr _ _ (suppLe_jSt m stage hv)
      let a : M → X × X' → ℝ := fun d xx => normSq (perp xx.1 (ftJ (ud d)))
      let a' : M → X × X' → ℝ := fun d xx => normSq (perp xx.1 (ftJ (vd d)))
      let c : Fin r' → ℝ := fun j => ((k + m + qhat q' j : ℕ) : ℝ)
      let E0 : Fin r' → M → X × X' → ℝ := fun j d xx => Ex false P (cont d xx) (ud d) j
      let E1 : Fin r' → M → X × X' → ℝ := fun j d xx =>
        (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, ∑ H : X → Y, msgExpFrom true P P.maxMarg (cont d xx)
          (Function.update H xx.1 y') (fun s => vd d (s, H)) j
      let G0 : Bool → M → X × X' → ℝ := fun out d xx => G false out P (cont d xx) (ud d)
      let G1 : Bool → M → X × X' → ℝ := fun out d xx =>
        (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, ∑ H : X → Y,
          gpo true out P (cont d xx) (Function.update H xx.1 y') (fun s => vd d (s, H))
      have ha : ∀ d xx, 0 ≤ a d xx := fun _ _ => normSq_nonneg _
      have ha' : ∀ d xx, 0 ≤ a' d xx := fun _ _ => normSq_nonneg _
      have hc : ∀ j, 0 ≤ c j := fun _ => Nat.cast_nonneg _
      have hE0 : ∀ j d xx, 0 ≤ E0 j d xx :=
        fun _ _ _ => sum_nonneg fun _ _ => msgExp_nonneg false P hmm _ _ _ _
      have hE1 : ∀ j d xx, 0 ≤ E1 j d xx := fun _ _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => msgExp_nonneg true P hmm _ _ _ _)
      have hG0 : ∀ out d xx, 0 ≤ G0 out d xx :=
        fun _ _ _ => sum_nonneg fun _ _ => gpo_nonneg _ _ _ _ _ _
      have hG1 : ∀ out d xx, 0 ≤ G1 out d xx := fun _ _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => gpo_nonneg _ _ _ _ _ _)
      -- The step for one message `d` and one sampled point `xx`.
      have hstep : ∀ d xx, (cInner (ud d) (vd d)).re ≤
          Real.sqrt (a d xx) * Real.sqrt (a' d xx) +
          ∑ j, c j * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) +
          (Real.sqrt (G0 true d xx) * Real.sqrt (G1 true d xx) +
            Real.sqrt (G0 false d xx) * Real.sqrt (G1 false d xx)) := by
        intro d xx
        have hdrop : (cInner (ud d) (vd d)).re - (cInner (ud d) (branch xx.1 0 (vd d))).re ≤
            Real.sqrt (a d xx) * Real.sqrt (a' d xx) :=
          re_cInner_sub_branch_zero_le xx.1 (ud d) (vd d)
        have hih : (cInner (ud d) (branch xx.1 0 (vd d))).re - ∑ j : Fin r', c j *
              (Real.sqrt (E0 j d xx) *
                Real.sqrt (Ex true P (cont d xx) (branch xx.1 0 (vd d)) j)) ≤
            Real.sqrt (G0 true d xx) *
                Real.sqrt (G true true P (cont d xx) (branch xx.1 0 (vd d))) +
              Real.sqrt (G0 false d xx) *
                Real.sqrt (G true false P (cont d xx) (branch xx.1 0 (vd d))) :=
          fid_from P (cont d xx) (k + m) (hud d) (suppLe_branch_zero xx.1 (hvd d))
        have hmE : ∀ j : Fin r', Ex true P (cont d xx) (branch xx.1 0 (vd d)) j ≤ E1 j d xx :=
          fun j => sum_branch_zero_le (fun H ψ => msgExpFrom true P P.maxMarg (cont d xx) H ψ j)
            (fun H => isQF_msgExp true P _ (cont d xx) H j)
            (fun H ψ => msgExp_nonneg true P hmm _ H ψ j) xx.1 (vd d)
        have hmG : ∀ out, G true out P (cont d xx) (branch xx.1 0 (vd d)) ≤ G1 out d xx :=
          fun out => sum_branch_zero_le (fun H ψ => gpo true out P (cont d xx) H ψ)
            (fun H => isQF_gpo true out P (cont d xx) H)
            (fun H ψ => gpo_nonneg true out P _ H ψ) xx.1 (vd d)
        have h1 : ∑ j : Fin r', c j * (Real.sqrt (E0 j d xx) *
              Real.sqrt (Ex true P (cont d xx) (branch xx.1 0 (vd d)) j)) ≤
            ∑ j, c j * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hmE j)) (Real.sqrt_nonneg _)) (hc j)
        have h2 : Real.sqrt (G0 true d xx) *
                Real.sqrt (G true true P (cont d xx) (branch xx.1 0 (vd d))) +
              Real.sqrt (G0 false d xx) *
                Real.sqrt (G true false P (cont d xx) (branch xx.1 0 (vd d))) ≤
            Real.sqrt (G0 true d xx) * Real.sqrt (G1 true d xx) +
              Real.sqrt (G0 false d xx) * Real.sqrt (G1 false d xx) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmG true)) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmG false)) (Real.sqrt_nonneg _))
        linarith
      -- Average over the sampled point and sum over the messages.
      have hsum := sum_le_sum fun d (_ : d ∈ univ) => sum_le_sum fun xx (_ : xx ∈ univ) =>
        mul_le_mul_of_nonneg_left (hstep d xx) (P.p_nonneg d xx)
      have hL : ∑ d : M, ∑ xx : X × X', P.p d xx * (cInner (ud d) (vd d)).re =
          (cInner u v).re := by
        rw [sum_congr rfl fun d _ => by rw [← sum_mul, P.sum_p, one_mul],
          ← cInner_jSt m stage u v, ← sum_cInner_jPr msg, Complex.re_sum]
      have hmid : ∑ d : M, ∑ xx : X × X', P.p d xx *
            ∑ j, c j * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) =
          ∑ j, c j * ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) := by
        simp only [mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun d _ => sum_congr rfl fun xx _ => by ring
      have hR : ∑ d : M, ∑ xx : X × X', P.p d xx * (Real.sqrt (a d xx) * Real.sqrt (a' d xx) +
            ∑ j, c j * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) +
            (Real.sqrt (G0 true d xx) * Real.sqrt (G1 true d xx) +
              Real.sqrt (G0 false d xx) * Real.sqrt (G1 false d xx))) =
          ∑ d : M, ∑ xx : X × X', P.p d xx * (Real.sqrt (a d xx) * Real.sqrt (a' d xx)) +
          ∑ j, c j * ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) +
          (∑ d : M, ∑ xx : X × X', P.p d xx *
              (Real.sqrt (G0 true d xx) * Real.sqrt (G1 true d xx)) +
            ∑ d : M, ∑ xx : X × X', P.p d xx *
              (Real.sqrt (G0 false d xx) * Real.sqrt (G1 false d xx))) := by
        rw [← hmid]
        simp only [mul_add, sum_add_distrib]
      -- The four identities linking the branch quantities to the current stage.
      have hA : ∀ (b : Bool) (w : Reg X Y E × (X → Y) → ℂ), SuppLe k (ftJ w) →
          ∑ d : M, ∑ xx : X × X', P.p d xx * normSq (perp xx.1 (ftJ (jPr msg d (jSt m stage w))))
            ≤ ((k + m : ℕ) : ℝ) * Ex b P (.call m stage msg cont) w 0 := by
        intro b w hw
        calc ∑ d : M, ∑ xx : X × X', P.p d xx *
                normSq (perp xx.1 (ftJ (jPr msg d (jSt m stage w))))
            ≤ ∑ d : M, ((k + m : ℕ) : ℝ) * P.maxMarg d *
                normSq (ftJ (jPr msg d (jSt m stage w))) :=
              sum_le_sum fun d _ =>
                sum_p_normSq_perp_le P d (suppLe_jPr _ _ (suppLe_jSt m stage hw))
          _ = ((k + m : ℕ) : ℝ) * Ex b P (.call m stage msg cont) w 0 := by
              simp only [Ex, msgExpFrom, normSq_ftJ, normSq_joint, mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun H _ => sum_congr rfl fun d _ => ?_
              change _ * normSq (projMsg msg d (stageA H m stage fun s => w (s, H))) = _
              ring
      have hE0sum : ∀ j : Fin r', ∑ d : M, ∑ xx : X × X', P.p d xx * E0 j d xx =
          Ex false P (.call m stage msg cont) u (j + 1) := by
        intro j
        simp only [E0, Ex, msgExpFrom, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul, inv_mul_cancel_left₀ hY, mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hE1sum : ∀ j : Fin r', ∑ d : M, ∑ xx : X × X', P.p d xx * E1 j d xx =
          Ex true P (.call m stage msg cont) v (j + 1) := by
        intro j
        simp only [E1, Ex, msgExpFrom, ↓reduceIte, mul_sum]
        refine (sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_comm).trans ?_
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hG0sum : ∀ out : Bool, ∑ d : M, ∑ xx : X × X', P.p d xx * G0 out d xx =
          G false out P (.call m stage msg cont) u := by
        intro out
        simp only [G0, G, gpo, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul, inv_mul_cancel_left₀ hY, mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hG1sum : ∀ out : Bool, ∑ d : M, ∑ xx : X × X', P.p d xx * G1 out d xx =
          G true out P (.call m stage msg cont) v := by
        intro out
        simp only [G1, G, gpo, ↓reduceIte, mul_sum]
        refine (sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_comm).trans ?_
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      -- Cauchy–Schwarz over `(d, xx)` for each of the four terms.
      have hT1 : ∑ d : M, ∑ xx : X × X', P.p d xx * (Real.sqrt (a d xx) * Real.sqrt (a' d xx)) ≤
          ((k + m : ℕ) : ℝ) * (Real.sqrt (Ex false P (.call m stage msg cont) u 0) *
            Real.sqrt (Ex true P (.call m stage msg cont) v 0)) := by
        refine (dsum_wcs P.p a a' P.p_nonneg ha ha').trans ?_
        have hc0 : (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_nonneg _
        calc Real.sqrt (∑ d : M, ∑ xx : X × X', P.p d xx * a d xx) *
              Real.sqrt (∑ d : M, ∑ xx : X × X', P.p d xx * a' d xx)
            ≤ Real.sqrt (((k + m : ℕ) : ℝ) * Ex false P (.call m stage msg cont) u 0) *
                Real.sqrt (((k + m : ℕ) : ℝ) * Ex true P (.call m stage msg cont) v 0) :=
              mul_le_mul (Real.sqrt_le_sqrt (hA false u hu)) (Real.sqrt_le_sqrt (hA true v hv))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by
              rw [Real.sqrt_mul hc0, Real.sqrt_mul hc0]
              rw [show ∀ x y z : ℝ, x * y * (x * z) = (x * x) * (y * z) from
                fun x y z => by ring, Real.mul_self_sqrt hc0]
      have hT2 : ∑ j, c j * ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) ≤
          ∑ j : Fin r', c j * (Real.sqrt (Ex false P (.call m stage msg cont) u (j + 1)) *
            Real.sqrt (Ex true P (.call m stage msg cont) v (j + 1))) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
        have h := dsum_wcs P.p (E0 j) (E1 j) P.p_nonneg (hE0 j) (hE1 j)
        rwa [hE0sum j, hE1sum j] at h
      have hT3 : ∀ out : Bool, ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (G0 out d xx) * Real.sqrt (G1 out d xx)) ≤
          Real.sqrt (G false out P (.call m stage msg cont) u) *
            Real.sqrt (G true out P (.call m stage msg cont) v) := by
        intro out
        have h := dsum_wcs P.p (G0 out) (G1 out) P.p_nonneg (hG0 out) (hG1 out)
        rwa [hG0sum out, hG1sum out] at h
      have key : (cInner u v).re ≤
          ((k + m : ℕ) : ℝ) * (Real.sqrt (Ex false P (.call m stage msg cont) u 0) *
            Real.sqrt (Ex true P (.call m stage msg cont) v 0)) +
          ∑ j : Fin r', c j * (Real.sqrt (Ex false P (.call m stage msg cont) u (j + 1)) *
            Real.sqrt (Ex true P (.call m stage msg cont) v (j + 1))) +
          (Real.sqrt (G false true P (.call m stage msg cont) u) *
              Real.sqrt (G true true P (.call m stage msg cont) v) +
            Real.sqrt (G false false P (.call m stage msg cont) u) *
              Real.sqrt (G true false P (.call m stage msg cont) v)) := by
        rw [← hL]
        refine hsum.trans ?_
        rw [hR]
        linarith [hT1, hT2, hT3 true, hT3 false]
      have key' : (cInner u v).re ≤
          ((k + m : ℕ) : ℝ) * (Real.sqrt (Ex false P (.call m stage msg cont) u 0) *
            Real.sqrt (Ex true P (.call m stage msg cont) v 0)) +
          ∑ j : Fin r', ((k + m + qhat q' j : ℕ) : ℝ) *
            (Real.sqrt (Ex false P (.call m stage msg cont) u (j + 1)) *
              Real.sqrt (Ex true P (.call m stage msg cont) v (j + 1))) +
          (Real.sqrt (G false true P (.call m stage msg cont) u) *
              Real.sqrt (G true true P (.call m stage msg cont) v) +
            Real.sqrt (G false false P (.call m stage msg cont) u) *
              Real.sqrt (G true false P (.call m stage msg cont) v)) := key
      rw [Fin.sum_univ_succ]
      simp only [qhat_cons_zero, qhat_cons_succ, Fin.val_zero, Fin.val_succ, ← Nat.add_assoc]
      linarith [key']

/-! ### Normalisation -/

omit [Nonempty X] in
private lemma gameProb_add_false (b : Bool) (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    gameProb b P A init + (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpo b false P A H init =
      1 := by
  unfold gameProb
  rw [← mul_add, ← sum_add_distrib]
  simp_rw [← gpo_true, gpo_true_add_false, hinit, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Nonempty X] in
private lemma gameProb_mem_Icc (b : Bool) (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    gameProb b P A init ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ gameProb b P A init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => by
      rw [← gpo_true]; exact gpo_nonneg b true P A H init)
  have h1 : 0 ≤ (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpo b false P A H init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => gpo_nonneg b false P A H init)
  exact ⟨h0, by linarith [gameProb_add_false b P A hinit]⟩

private lemma pMax_nonneg (b : Bool) (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) (j : Fin r) : 0 ≤ pMax b P A init j :=
  mul_nonneg (by positivity)
    (sum_nonneg fun H _ => msgExp_nonneg b P (maxMarg_nonneg P) A H init j)

omit [DecidableEq Y] [DecidableEq E] [Nonempty X] in
private lemma normSq_initJ {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    normSq (initJ (X := X) init) = 1 := by
  rw [normSq_joint]
  simp only [initJ, normSq_smul, norm_cellAmp_pow_sq, hinit, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Nonempty X] in
private lemma G_initJ (b out : Bool) (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) :
    G b out P A (initJ init) =
      (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpo b out P A H init := by
  simp only [G, initJ, gpo_smul, norm_cellAmp_pow_sq, mul_sum]

private lemma Ex_initJ (b : Bool) (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) (j : Fin r) :
    Ex b P A (initJ init) j = pMax b P A init j := by
  simp only [Ex, pMax, initJ, msgExp_smul, norm_cellAmp_pow_sq, mul_sum]

end Fidelity

/-- **Route lemma (fidelity form, not in the note).** `1 - √Σ₀ √Σ₁ ≤ √p₀ √p₁ + √(1-p₀) √(1-p₁)`, with
`p_b = Pr[G_b]` and `Σ_b = ∑ q̂ⱼ p^j_{max,b}`. -/
theorem thm_ghhm_fidelity (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    1 - Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init) ≤
      Real.sqrt (gameProb false P A init) * Real.sqrt (gameProb true P A init) +
        Real.sqrt (1 - gameProb false P A init) * Real.sqrt (1 - gameProb true P A init) := by
  have hfid := fid_from P A 0 (suppLe_initJ init) (suppLe_initJ init)
  rw [cInner_self_re, normSq_initJ hinit] at hfid
  simp only [G_initJ, Ex_initJ, zero_add] at hfid
  have hT : ∀ b, (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpo b true P A H init =
      gameProb b P A init := fun b => by simp only [gpo_true, gameProb]
  have hF : ∀ b, (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpo b false P A H init =
      1 - gameProb b P A init := fun b => by linarith [gameProb_add_false b P A hinit]
  rw [hT, hT, hF, hF] at hfid
  have hdrop : ∑ j : Fin r, ((qhat q j : ℕ) : ℝ) *
        (Real.sqrt (pMax false P A init j) * Real.sqrt (pMax true P A init j)) ≤
      Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init) := by
    have h := sum_sqrt_mul_sqrt_le univ
      (f := fun j : Fin r => (qhat q j : ℝ) * pMax false P A init j)
      (g := fun j : Fin r => (qhat q j : ℝ) * pMax true P A init j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pMax_nonneg false P A init j))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pMax_nonneg true P A init j))
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h
    have hq0 : (0 : ℝ) ≤ (qhat q j : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_mul hq0, Real.sqrt_mul hq0,
      show ∀ x y z : ℝ, x * y * (x * z) = (x * x) * (y * z) from fun x y z => by ring,
      Real.mul_self_sqrt hq0]
  linarith

/-- **Theorem `thm:ghhm` (tighter adaptive reprogramming)**, for `e = 1/2` and `e = 1`:
`|Pr[G₀]^e - Pr[G₁]^e| ≤ √Σ₀ + √Σ₁ ≤ 2 √(∑ⱼ q̂ⱼ p^j_max)` with
`p^j_max = max (p^j_{max,0}, p^j_{max,1})`. -/
theorem thm_ghhm (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (gameProb false P A init) - Real.sqrt (gameProb true P A init)| ≤
        Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init) ∧
      |gameProb false P A init - gameProb true P A init| ≤
        Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init)) ∧
    Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init) ≤
      2 * Real.sqrt (∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)) := by
  obtain ⟨h1, h2⟩ := abs_sqrt_sub_and_abs_sub_le_of_fidelity (gameProb_mem_Icc false P A hinit)
    (gameProb_mem_Icc true P A hinit) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (thm_ghhm_fidelity P A hinit)
  have hs0 := Real.sqrt_nonneg (sigma false P A init)
  have hs1 := Real.sqrt_nonneg (sigma true P A init)
  have hle : Real.sqrt (2 * (Real.sqrt (sigma false P A init) *
      Real.sqrt (sigma true P A init))) ≤
      Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init) := by
    calc Real.sqrt (2 * (Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init)))
        ≤ Real.sqrt ((Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt (sigma false P A init) -
            Real.sqrt (sigma true P A init))])
      _ = _ := Real.sqrt_sq (add_nonneg hs0 hs1)
  have hS : ∀ b, sigma b P A init ≤ ∑ j : Fin r,
      (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j) := by
    intro b
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h3 := Real.sqrt_le_sqrt (hS false)
  have h4 := Real.sqrt_le_sqrt (hS true)
  exact ⟨⟨h1.trans hle, h2.trans hle⟩, by linarith⟩

/-- The sharper consequence of the route (not in the note): for `e ∈ {1/2, 1}`,
`|Pr[G₀]^e - Pr[G₁]^e| ≤ √(2 √Σ₀ √Σ₁)`. -/
theorem thm_ghhm_sharp (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (gameProb false P A init) - Real.sqrt (gameProb true P A init)| ≤
        Real.sqrt (2 * (Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init))) ∧
      |gameProb false P A init - gameProb true P A init| ≤
        Real.sqrt (2 * (Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init))) := by
  have hε : 0 ≤ Real.sqrt (sigma false P A init) * Real.sqrt (sigma true P A init) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact abs_sqrt_sub_and_abs_sub_le_of_fidelity (gameProb_mem_Icc false P A hinit)
    (gameProb_mem_Icc true P A hinit) hε (thm_ghhm_fidelity P A hinit)

/-- **Corollary `cor:ghhm-pointwise`.** If `q̂ⱼ ≤ q₀` for every `j` and `max_u p_d(u) ≤ pm` for
every message `d`, the bound of `thm:ghhm` is at most `2 √(r q₀ pm)`. -/
theorem cor_ghhm_pointwise (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) {q₀ : ℕ} {pm : ℝ}
    (hq : ∀ j, qhat q j ≤ q₀) (hp : ∀ d, P.maxMarg d ≤ pm) :
    2 * Real.sqrt (∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)) ≤
      2 * Real.sqrt (r * q₀ * pm) := by
  by_cases hM : Nonempty M
  · obtain ⟨d₀⟩ := hM
    have hpm : 0 ≤ pm := (maxMarg_nonneg P d₀).trans (hp d₀)
    have hpMax : ∀ b j, pMax b P A init j ≤ pm := by
      intro b j
      have hle : ∀ H : X → Y, msgExpFrom b P P.maxMarg A H init j ≤ pm := fun H => by
        have h := msgExp_le b P hp hpm A H init j
        rwa [hinit, mul_one] at h
      have hN : (Fintype.card (X → Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      calc pMax b P A init j
          ≤ (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ _H : X → Y, pm :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun H _ => hle H) (by positivity)
        _ = pm := by
            rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]
    have hsum : ∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j) ≤ r * q₀ * pm := by
      calc ∑ j : Fin r, (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)
          ≤ ∑ _j : Fin r, (q₀ : ℝ) * pm :=
            sum_le_sum fun j _ => mul_le_mul (by exact_mod_cast hq j)
              (max_le (hpMax false j) (hpMax true j))
              (le_max_of_le_left (pMax_nonneg false P A init j)) (Nat.cast_nonneg _)
        _ = r * q₀ * pm := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have h := Real.sqrt_le_sqrt hsum
    linarith
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have h0 : ∀ b j, pMax b P A init j = 0 := fun b j => by
      simp only [pMax, msgExp_empty, sum_const_zero, mul_zero]
    simp only [h0, max_self, mul_zero, sum_const_zero, Real.sqrt_zero]
    positivity

end ShrincsSecurity.ReproNote.Ghhm
