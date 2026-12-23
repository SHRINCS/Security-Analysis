module

public import ShrincsSecurity.ReproNote.Repro

/-!
# Reprogramming note, Section 6: reads at other inputs are free

Source: `Reprogramming-note/paper/sections/reads.tex` (Definition `def:repro-ret`, Lemma
`lem:repro-reads`), version of 2026-12-08 14:52 (the section is being edited; marked RED;
statements re-audited against the text of 17:44).

* **Definition `def:repro-ret`** (`RAdv`, `retProbFrom`, `retProb`). The experiment `Repro_b` of
  `def:repro`, except that `Reprogram(x₂)` samples `(x₁, y) ←$ X₁ × Y`, sets
  `O₁ := O₁[(x₁, x₂) ↦ y]` and returns `(x₁, O_b(x₁, x₂))`, with `O_b` evaluated after the
  reprogramming (so the returned value is `y` in `Repro₁` and `O₀(x₁, x₂)` in `Repro₀`). The
  algorithm is a finite program tree in the standard query model, as `Variable.VAdv`, whose calls
  measure the input `x₂` (`msg`) and continue on `(x₂, x₁, returned value)`; every branch makes
  exactly `R` calls.
* **The count** (`RAdv.KBound A 0 [] qh`): on every path, for the `(j+1)`-th call,
  `k_j = #queries before it + #earlier calls on the same input ≤ qh j`. Paths range over the
  inputs `msg ρ` of all basis states `ρ` and over all randomizers and returned values.
* **Lemma `lem:repro-reads`** (`lem_repro_reads`): for `e ∈ {1, 1/2}`
  `|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`, and
  `Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 ∑ⱼ q̂ⱼ / |X₁|`, also with the experiments exchanged.
  `lem_repro_reads_sharp` (constant `√2`) is not in the note.

## Scope and route (DEVIATIONS.md §8.5)

Bounded-length algorithms and the count on every path, as in §8.4; hence the note's hypothesis
`|X₂| ≥ R`, used only for the completing calls of the truncated algorithm, is not needed. The
note's proof runs the games `G₀`–`G₃` of `thm:ghhm` with return queries and the O2H lemma, with
the count `claim:reads-count` (non-zero table entries outside the points of earlier calls are at
most the real queries). Lean reruns the overlap argument of `Variable.lem_ghhm_variable` with
that count: a returned value is a computational-basis read of the table at the point of the
call, which in the Fourier picture changes only the entry at that point.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Reads

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm

variable (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- An algorithm of the experiment `Repro_b^ret` with `r` calls to `Reprogram` still to make. -/
inductive RAdv : ℕ → Type _ where
  /-- Apply a unitary to the register. -/
  | unitary {r : ℕ} (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) (next : RAdv r) : RAdv r
  /-- Make one query `|x, y⟩ ↦ |x, y + O_b(x)⟩`. -/
  | query {r : ℕ} (next : RAdv r) : RAdv r
  /-- Measure the predicate `f` in the computational basis and continue on the outcome. -/
  | meas {r : ℕ} (f : Reg (X₁ × X₂) Y E → Bool) (cont : Bool → RAdv r) : RAdv r
  /-- Call `Reprogram` on the input `msg` (measured); continue on the input `x₂`, the randomizer
  `x₁` and the returned value. -/
  | call {r : ℕ} (msg : Reg (X₁ × X₂) Y E → X₂) (cont : X₂ → X₁ → Y → RAdv r) : RAdv (r + 1)
  /-- Measure the output bit. -/
  | done (accept : Reg (X₁ × X₂) Y E → Bool) : RAdv 0

variable {X₁ X₂ Y E} [AddCommGroup Y]

/-- Probability that `Repro_b^ret` outputs `1`, from the current oracle `H` (the one the algorithm
queries: `O_b`) and the (unnormalised) state `ψ`. -/
noncomputable def retProbFrom (b : Bool) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => retProbFrom b next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => retProbFrom b next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, retProbFrom b (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : X₂, (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ : X₁, (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        retProbFrom b
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d)))
          (if b then Function.update H (x₁, d) y' else H)
          (projMsg msg d ψ)
  | _, .done accept, _, ψ => ∑ r : Reg (X₁ × X₂) Y E, if accept r then ‖ψ r‖ ^ 2 else 0

/-- **`Pr[1 ← Repro_b^ret(A)]`** (Definition `def:repro-ret`), initial state `init`. -/
noncomputable def retProb (b : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (init : Reg (X₁ × X₂) Y E → ℂ) : ℝ :=
  (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, retProbFrom b A H init

/-- On every path, with `k` queries issued so far and the inputs `prev` of the earlier calls, the
count `k_j` (queries before the call plus earlier calls on the same input) of the `(j+1)`-th of
the remaining calls is at most `qh j`. -/
def RAdv.KBound : ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → ℕ → List X₂ → (Fin r → ℕ) → Prop
  | _, .unitary _ next, k, prev, qh => next.KBound k prev qh
  | _, .query next, k, prev, qh => next.KBound (k + 1) prev qh
  | _, .meas _ cont, k, prev, qh => ∀ o, (cont o).KBound k prev qh
  | _, .call msg cont, k, prev, qh =>
      ∀ ρ, k + prev.count (msg ρ) ≤ qh 0 ∧
        ∀ x₁ y, (cont (msg ρ) x₁ y).KBound k (msg ρ :: prev) (Fin.tail qh)
  | _, .done _, _, _, _ => True

/-! ## Proof machinery

The generic part (joint states, their Fourier transform, the Parseval identity of a
reprogramming) is copied from `Variable`, where it is private. New here: the read projection
`rd` (a computational-basis read of one table coordinate) and the refined sparsity invariant
`SuppOut` of `claim:reads-count`. -/

section Aux

open Quantum

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Weighted Cauchy–Schwarz -/

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [AddCommGroup Y] in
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

/-! ### The Fourier–Parseval identity of reprogramming -/

private def IsQF (Q : (Reg X Y E → ℂ) → ℝ) : Prop :=
  ∀ f : Y → Reg X Y E → ℂ,
    ∑ χ : AddChar Y ℂ, Q (fun r => ∑ h : Y, fEntry χ h * (cellAmp Y * f h r)) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ h : Y, Q (f h)

omit [Fintype Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] [Fintype X] [DecidableEq X] in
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

omit [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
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

omit [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
private lemma isQF_const_mul {Q : (Reg X Y E → ℂ) → ℝ} (c : ℝ) (h : IsQF Q) :
    IsQF (fun ψ => c * Q ψ) := by
  intro f
  rw [← mul_sum, h f, ← mul_sum]
  ring

omit [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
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

omit [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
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

/-- The index bijection of one query. -/
private def qEquiv (H : X → Y) : Reg X Y E ≃ Reg X Y E where
  toFun r := ((r.1.1, r.1.2 - H r.1.1), r.2)
  invFun r := ((r.1.1, r.1.2 + H r.1.1), r.2)
  left_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp
  right_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] [Fintype X]
  [DecidableEq X] in
private lemma projMsg_add {M : Type*} [DecidableEq M] (msg : Reg X Y E → M) (d : M)
    (u v : Reg X Y E → ℂ) :
    projMsg msg d (fun r => u r + v r) = fun r => projMsg msg d u r + projMsg msg d v r := by
  funext r; unfold projMsg; split_ifs <;> simp

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] [Fintype X]
  [DecidableEq X] in
private lemma projMsg_smul {M : Type*} [DecidableEq M] (msg : Reg X Y E → M) (d : M) (c : ℂ)
    (u : Reg X Y E → ℂ) :
    projMsg msg d (fun r => c * u r) = fun r => c * projMsg msg d u r := by
  funext r; unfold projMsg; split_ifs <;> simp

omit [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] [DecidableEq X] in
private lemma sum_normSq_projMsg {M : Type*} [Fintype M] [DecidableEq M]
    (msg : Reg X Y E → M) (ψ : Reg X Y E → ℂ) :
    ∑ d : M, normSq (projMsg msg d ψ) = normSq ψ := by
  simp only [normSq, projMsg]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (msg r)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] [DecidableEq X] in
private lemma normSq_smul (c : ℂ) (u : Reg X Y E → ℂ) :
    normSq (fun r => c * u r) = ‖c‖ ^ 2 * normSq u := by
  simp only [normSq, norm_mul, mul_pow, mul_sum]

/-! ### Joint states and their Fourier transform -/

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

/-- A computational-basis projection on the register of the algorithm, on joint states. -/
private def jPr {α : Type*} [DecidableEq α] (f : Reg X Y E → α) (a : α)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => if f p.1 = a then v p else 0

omit [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] in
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

omit [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] in
private lemma sum_normSq_jPr {α : Type*} [Fintype α] [DecidableEq α] (f : Reg X Y E → α)
    (w : Reg X Y E × (X → Y) → ℂ) :
    ∑ a : α, normSq (jPr f a w) = normSq w := by
  rw [← cInner_self_re, ← sum_cInner_jPr f w w, Complex.re_sum]
  simp only [cInner_self_re]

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

omit [DecidableEq E] in
private lemma normSq_branch_zero_le (x : X) (v : Reg X Y E × (X → Y) → ℂ) :
    normSq (branch x 0 v) ≤ normSq v := by
  rw [← normSq_ftJ, ← normSq_ftJ v]
  unfold normSq
  refine sum_le_sum fun p _ => ?_
  rw [ftJ_branch_zero]
  split_ifs
  · exact le_rfl
  · simp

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

/-! ### The read of one table coordinate -/

/-- The computational-basis read of the table coordinate `x` with outcome `y`. -/
private def rd (x : X) (y : Y) (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => if p.2 x = y then v p else 0

omit [DecidableEq E] [AddCommGroup Y] in
private lemma sum_cInner_rd (x : X) (u v : Reg X Y E × (X → Y) → ℂ) :
    ∑ y : Y, cInner (rd x y u) (rd x y v) = cInner u v := by
  simp only [cInner, rd]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (p.2 x)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq E] [AddCommGroup Y] in
private lemma sum_normSq_rd (x : X) (w : Reg X Y E × (X → Y) → ℂ) :
    ∑ y : Y, normSq (rd x y w) = normSq w := by
  rw [← cInner_self_re, ← sum_cInner_rd x w w, Complex.re_sum]
  simp only [cInner_self_re]

omit [Fintype E] [DecidableEq E] in
/-- In the Fourier picture the read at `x` mixes only the entry at `x`. -/
private lemma ftJ_rd (x : X) (y : Y) (v : Reg X Y E × (X → Y) → ℂ) (p : FState X Y E) :
    ftJ (rd x y v) p = ∑ χ : AddChar Y ℂ, star (fEntry χ y) *
      (cellAmp Y * ftJ v (p.1, Function.update p.2 x (p.2 x * χ))) := by
  rcases p with ⟨r, D⟩
  simp only [ftJ, rd, prod_fEntry_update_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  have h := sum_fourier_conj_mul y (H x)
  calc (∏ u : X, fEntry (D u) (H u)) * (if H x = y then v (r, H) else 0)
      = (∑ χ : AddChar Y ℂ, star (fEntry χ y) * fEntry χ (H x)) *
          ((∏ u : X, fEntry (D u) (H u)) * v (r, H)) := by
        rw [h]
        by_cases hy : H x = y
        · simp [hy]
        · simp [hy, Ne.symm hy]
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun χ _ => ?_
        simp only [fEntry, fourierMatrix_apply]
        ring

omit [Fintype E] [DecidableEq E] [AddCommGroup Y] in
/-- Summing a family of functionals over the outcomes of the read at `x`. -/
private lemma sum_rd_eq (x : X) (Q : Y → (X → Y) → (Reg X Y E → ℂ) → ℝ)
    (hQ : ∀ y H, Q y H (fun _ => 0) = 0) (w : Reg X Y E × (X → Y) → ℂ) :
    ∑ y : Y, ∑ H : X → Y, Q y H (fun s => rd x y w (s, H)) =
      ∑ H : X → Y, Q (H x) H (fun s => w (s, H)) := by
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_eq_single (H x)]
  · simp [rd]
  · intro y _ hne
    have h0 : (fun s => rd x y w (s, H)) = fun _ => 0 := by
      funext s; simp [rd, Ne.symm hne]
    rw [h0, hQ]
  · intro h; exact (h (mem_univ _)).elim

/-! ### The refined sparsity invariant (`claim:reads-count`) -/

/-- Every component of `w` has at most `k` non-zero table entries at points outside `L`. -/
private def SuppOut (k : ℕ) (L : List X) (w : FState X Y E → ℂ) : Prop :=
  ∀ r D, w (r, D) ≠ 0 → (univ.filter fun x : X => D x ≠ 0 ∧ x ∉ L).card ≤ k

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppOut_cons {k : ℕ} {L : List X} (a : X) {w : FState X Y E → ℂ}
    (hw : SuppOut k L w) : SuppOut k (a :: L) w := by
  intro r D hne
  refine le_trans (card_le_card ?_) (hw r D hne)
  intro x hx
  simp only [mem_filter, mem_univ, true_and, List.mem_cons, not_or] at hx ⊢
  exact ⟨hx.1, hx.2.2⟩

private lemma suppOut_unitaryB {k : ℕ} {L : List X} (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    {w : FState X Y E → ℂ} (hw : SuppOut k L w) : SuppOut k L (unitaryB U w) := by
  intro r D hne
  by_contra hgt
  have hzero : ∀ r', w (r', D) = 0 := fun r' => by
    by_contra hne'
    exact hgt (hw r' D hne')
  exact hne (by simp [unitaryB, mulVec, dotProduct, hzero])

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppOut_fpoQuery {k : ℕ} {L : List X} {w : FState X Y E → ℂ}
    (hw : SuppOut k L w) : SuppOut (k + 1) L (fpoQuery w) := by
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
  · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_, hz.2.2⟩)
    rw [Function.update_of_ne hzx]
    exact hz.2.1

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppOut_jPr {k : ℕ} {L : List X} {α : Type*} [DecidableEq α]
    (f : Reg X Y E → α) (a : α) {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppOut k L (ftJ v)) :
    SuppOut k L (ftJ (jPr f a v)) := by
  intro r D hne
  rw [ftJ_jPr] at hne
  split_ifs at hne with h
  · exact hv r D hne
  · exact absurd rfl hne

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma suppOut_branch_zero {k : ℕ} {L : List X} (x : X) {v : Reg X Y E × (X → Y) → ℂ}
    (hv : SuppOut k L (ftJ v)) : SuppOut k L (ftJ (branch x 0 v)) := by
  intro r D hne
  rw [ftJ_branch_zero] at hne
  split_ifs at hne with h
  · exact hv r D hne
  · exact absurd rfl hne

omit [Fintype E] [DecidableEq E] in
/-- A read at a point of `L` keeps the count outside `L`. -/
private lemma suppOut_rd {k : ℕ} {L : List X} {x : X} (hx : x ∈ L) (y : Y)
    {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppOut k L (ftJ v)) :
    SuppOut k L (ftJ (rd x y v)) := by
  intro r D hne
  rw [ftJ_rd] at hne
  obtain ⟨χ, -, h1⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h3 := hv _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul h1))
  refine le_trans (card_le_card ?_) h3
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  have hzx : z ≠ x := fun h => hz.2 (h ▸ hx)
  rw [Function.update_of_ne hzx]
  exact hz

/-! ### The initial state -/

/-- The initial joint state: uniform table, algorithm state `init`. -/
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
private lemma suppOut_initJ (init : Reg X Y E → ℂ) :
    SuppOut 0 ([] : List X) (ftJ (initJ init)) := by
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

omit [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] in
private lemma normSq_joint (w : Reg X Y E × (X → Y) → ℂ) :
    normSq w = ∑ H : X → Y, normSq (fun s => w (s, H)) := by
  unfold normSq
  rw [Fintype.sum_prod_type_right]

omit [DecidableEq Y] [DecidableEq E] in
private lemma normSq_initJ {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    normSq (initJ (X := X) init) = 1 := by
  rw [normSq_joint]
  simp only [initJ, normSq_smul, norm_cellAmp_pow_sq, hinit, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-! ### Unitaries and queries on states and joint states -/

omit [AddCommGroup Y] in
private lemma mulVec_add' (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (u v : Reg X Y E → ℂ) :
    U.1.mulVec (fun r => u r + v r) = fun r => U.1.mulVec u r + U.1.mulVec v r := by
  funext r; simp only [mulVec, dotProduct, mul_add, sum_add_distrib]

omit [AddCommGroup Y] in
private lemma mulVec_smul' (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (c : ℂ)
    (u : Reg X Y E → ℂ) : U.1.mulVec (fun r => c * u r) = fun r => c * U.1.mulVec u r := by
  funext r
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun r' _ => by ring

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
private lemma queryA_add' (H : X → Y) (u v : Reg X Y E → ℂ) :
    queryA H (fun r => u r + v r) = fun r => queryA H u r + queryA H v r := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
private lemma queryA_smul' (H : X → Y) (c : ℂ) (u : Reg X Y E → ℂ) :
    queryA H (fun r => c * u r) = fun r => c * queryA H u r := rfl

omit [DecidableEq Y] [DecidableEq E] [DecidableEq X] in
private lemma cInner_queryA (H : X → Y) (u v : Reg X Y E → ℂ) :
    cInner (queryA H u) (queryA H v) = cInner u v :=
  cInner_comp_equiv (qEquiv H) u v

omit [DecidableEq Y] [DecidableEq E] [DecidableEq X] in
private lemma normSq_queryA (H : X → Y) (u : Reg X Y E → ℂ) :
    normSq (queryA H u) = normSq u := by
  rw [← cInner_self_re, cInner_queryA, cInner_self_re]

/-- A unitary on the register of the algorithm, on joint states. -/
private noncomputable def jU (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => U.1.mulVec (fun r => v (r, p.2)) p.1

/-- One query, on joint states. -/
private def jQ (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => queryA p.2 (fun r => v (r, p.2)) p.1

omit [AddCommGroup Y] in
private lemma cInner_jU (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (u v : Reg X Y E × (X → Y) → ℂ) : cInner (jU U u) (jU U v) = cInner u v := by
  unfold cInner
  conv_lhs => rw [Fintype.sum_prod_type_right]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun H _ =>
    cInner_unitary_mulVec U (fun r => u (r, H)) (fun r => v (r, H))

omit [DecidableEq Y] [DecidableEq E] in
private lemma cInner_jQ (u v : Reg X Y E × (X → Y) → ℂ) :
    cInner (jQ u) (jQ v) = cInner u v := by
  unfold cInner
  conv_lhs => rw [Fintype.sum_prod_type_right]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun H _ => cInner_queryA H (fun r => u (r, H)) (fun r => v (r, H))

omit [AddCommGroup Y] in
private lemma normSq_jU (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (u : Reg X Y E × (X → Y) → ℂ) : normSq (jU U u) = normSq u := by
  rw [← cInner_self_re, cInner_jU, cInner_self_re]

omit [DecidableEq Y] [DecidableEq E] in
private lemma normSq_jQ (u : Reg X Y E × (X → Y) → ℂ) : normSq (jQ u) = normSq u := by
  rw [← cInner_self_re, cInner_jQ, cInner_self_re]

private lemma suppOut_jU {k : ℕ} {L : List X} (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppOut k L (ftJ v)) : SuppOut k L (ftJ (jU U v)) := by
  have h := suppOut_unitaryB U hv
  rw [ftJ_unitary] at h
  exact h

omit [Fintype E] [DecidableEq E] in
private lemma suppOut_jQ {k : ℕ} {L : List X} {v : Reg X Y E × (X → Y) → ℂ}
    (hv : SuppOut k L (ftJ v)) : SuppOut (k + 1) L (ftJ (jQ v)) := by
  have h := suppOut_fpoQuery hv
  rw [ftJ_query] at h
  exact h

end Aux

/-! ## The games with the table in a register -/

section Game

/-- `retProbFrom`, with the outcome `out` of the final measurement as a parameter. -/
private noncomputable def gpoR (b out : Bool) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => gpoR b out next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => gpoR b out next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, gpoR b out (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : X₂, (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ : X₁, (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gpoR b out
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d)))
          (if b then Function.update H (x₁, d) y' else H)
          (projMsg msg d ψ)
  | _, .done accept, _, ψ =>
      ∑ s : Reg (X₁ × X₂) Y E, if accept s = out then ‖ψ s‖ ^ 2 else 0

private lemma gpoR_true (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      gpoR b true A H ψ = retProbFrom b A H ψ
  | _, .unitary U next, H, ψ => by simp only [gpoR, retProbFrom, gpoR_true]
  | _, .query next, H, ψ => by simp only [gpoR, retProbFrom, gpoR_true]
  | _, .meas f cont, H, ψ => by simp only [gpoR, retProbFrom, gpoR_true]
  | _, .call msg cont, H, ψ => by simp only [gpoR, retProbFrom, gpoR_true]
  | _, .done accept, H, ψ => by simp only [gpoR, retProbFrom]

private lemma gpoR_nonneg (b out : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      0 ≤ gpoR b out A H ψ
  | _, .unitary U next, H, ψ => by
      simp only [gpoR]; exact gpoR_nonneg b out next _ _
  | _, .query next, H, ψ => by
      simp only [gpoR]; exact gpoR_nonneg b out next _ _
  | _, .meas f cont, H, ψ => by
      simp only [gpoR]; exact sum_nonneg fun o _ => gpoR_nonneg b out (cont o) _ _
  | _, .call _ cont, _, _ => by
      simp only [gpoR]
      exact sum_nonneg fun d _ => mul_nonneg (by positivity) (sum_nonneg fun x₁ _ =>
        mul_nonneg (by positivity) (sum_nonneg fun _ _ => gpoR_nonneg b out _ _ _))
  | _, .done _, _, _ => by
      simp only [gpoR]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma gpoR_smul (b out : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (c : ℂ) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      gpoR b out A H (fun s => c * ψ s) = ‖c‖ ^ 2 * gpoR b out A H ψ
  | _, .unitary U next, H, c, ψ => by
      simp only [gpoR, mulVec_smul', gpoR_smul]
  | _, .query next, H, c, ψ => by
      simp only [gpoR, queryA_smul', gpoR_smul]
  | _, .meas f cont, H, c, ψ => by
      simp only [gpoR, mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [← gpoR_smul b out (cont o)]
      congr 1
      funext s
      split_ifs <;> simp
  | _, .call msg cont, H, c, ψ => by
      simp only [gpoR, projMsg_smul, gpoR_smul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun x₁ _ => sum_congr rfl fun y' _ => ?_
      ring
  | _, .done accept, H, c, ψ => by
      simp only [gpoR, mul_sum]
      refine sum_congr rfl fun s _ => by split_ifs <;> simp [mul_pow]

private lemma gpoR_zero (b out : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) :
    gpoR b out A H (fun _ => 0) = 0 := by
  have h := gpoR_smul b out A H 0 (fun _ => 0)
  simpa using h

private lemma isQF_gpoR (b out : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y), IsQF (gpoR b out A H)
  | _, .unitary U next, H => by
      have hEq : gpoR b out (.unitary U next) H =
          fun ψ => gpoR b out next H (U.1.mulVec ψ) := by
        funext ψ; simp only [gpoR]
      rw [hEq]
      exact isQF_comp_linear (isQF_gpoR b out next H) _ (mulVec_add' U) (mulVec_smul' U)
  | _, .query next, H => by
      have hEq : gpoR b out (.query next) H = fun ψ => gpoR b out next H (queryA H ψ) := by
        funext ψ; simp only [gpoR]
      rw [hEq]
      exact isQF_comp_linear (isQF_gpoR b out next H) _ (queryA_add' H) (queryA_smul' H)
  | _, .meas f cont, H => by
      have hEq : gpoR b out (.meas f cont) H =
          fun ψ => ∑ o ∈ univ, gpoR b out (cont o) H (projMsg f o ψ) := by
        funext ψ; simp only [gpoR]; rfl
      rw [hEq]
      exact isQF_sum univ fun o _ => isQF_comp_linear (isQF_gpoR b out (cont o) H) _
        (projMsg_add f o) (projMsg_smul f o)
  | _, .call msg cont, H => by
      have hEq : gpoR b out (.call msg cont) H = fun ψ' => ∑ d ∈ univ,
          (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ ∈ univ, (Fintype.card Y : ℝ)⁻¹ * ∑ y' ∈ univ,
            gpoR b out (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d)))
              (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ') := by
        funext ψ; simp only [gpoR]
      rw [hEq]
      exact isQF_sum univ fun d _ => isQF_const_mul _ (isQF_sum univ fun x₁ _ =>
        isQF_const_mul _ (isQF_sum univ fun y' _ =>
          isQF_comp_linear (isQF_gpoR b out _ _) _ (projMsg_add msg d) (projMsg_smul msg d)))
  | _, .done accept, H => by
      let L : (Reg (X₁ × X₂) Y E → ℂ) → Reg (X₁ × X₂) Y E → ℂ :=
        fun ψ s => if accept s = out then ψ s else 0
      have hEq : gpoR b out (.done accept) H = fun ψ => normSq (L ψ) := by
        funext ψ
        simp only [gpoR, normSq, L]
        refine sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hEq]
      exact isQF_normSq_linear L
        (fun u v => by funext s; simp only [L]; split_ifs <;> simp)
        (fun c u => by funext s; simp only [L]; split_ifs <;> simp)

/-- Game `b` from the joint state `w` (table in a register), outcome `out`. -/
private noncomputable def G (b out : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) : ℝ :=
  ∑ H : X₁ × X₂ → Y, gpoR b out A H (fun s => w (s, H))

private lemma G_nonneg (b out : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) : 0 ≤ G b out A w :=
  sum_nonneg fun _ _ => gpoR_nonneg _ _ _ _ _

private lemma G_unitary (b out : Bool) {r : ℕ} (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ)
    (next : RAdv X₁ X₂ Y E r) (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) :
    G b out (.unitary U next) w = G b out next (jU U w) := by
  simp only [G, gpoR]; rfl

private lemma G_query (b out : Bool) {r : ℕ} (next : RAdv X₁ X₂ Y E r)
    (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) :
    G b out (.query next) w = G b out next (jQ w) := by
  simp only [G, gpoR]; rfl

private lemma G_meas (b out : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → Bool)
    (cont : Bool → RAdv X₁ X₂ Y E r) (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) :
    G b out (.meas f cont) w = ∑ o : Bool, G b out (cont o) (jPr f o w) := by
  simp only [G, gpoR]; exact sum_comm

private lemma G_done (b out : Bool) (accept : Reg (X₁ × X₂) Y E → Bool)
    (w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ) :
    G b out (.done accept) w = normSq (jPr accept out w) := by
  rw [normSq_joint]
  simp only [G, gpoR, normSq, jPr]
  refine sum_congr rfl fun H _ => sum_congr rfl fun s _ => by split_ifs <;> simp

private lemma G_initJ (b out : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    G b out A (initJ init) =
      (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, gpoR b out A H init := by
  simp only [G, initJ, gpoR_smul, norm_cellAmp_pow_sq, mul_sum]

/-! ### The count -/

omit [Fintype X₂] in
/-- The randomizers `x₁` with `(x₁, d)` a point of `L` are at most the entries `d` of `L`. -/
private lemma card_mem_le (L : List (X₁ × X₂)) (d : X₂) :
    (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L).card ≤ (L.map Prod.snd).count d := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.map_cons, List.count_cons]
      by_cases ha : a.2 = d
      · have hsub : (univ.filter fun x₁ : X₁ => (x₁, d) ∈ a :: L) ⊆
            insert a.1 (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L) := by
          intro x₁ hx
          simp only [mem_filter, mem_univ, true_and, List.mem_cons] at hx
          rcases hx with h | h
          · rw [← h]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
        refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
        simp only [ha, beq_self_eq_true, ↓reduceIte]
        omega
      · have heq : (univ.filter fun x₁ : X₁ => (x₁, d) ∈ a :: L) =
            univ.filter fun x₁ : X₁ => (x₁, d) ∈ L := by
          refine filter_congr fun x₁ _ => ?_
          simp only [List.mem_cons, or_iff_right_iff_imp]
          intro h
          exact absurd (congrArg Prod.snd h).symm ha
        rw [heq]
        have hb : (a.2 == d) = false := by simpa using ha
        simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih

omit [Fintype Y] [DecidableEq Y] in
/-- The count of one component at the input `d`: the non-zero entries at points `(x₁, d)` are
outside `L` (at most `k`) or points of `L` (at most the entries `d` of `L`). -/
private lemma card_filter_snd_le {k : ℕ} {L : List (X₁ × X₂)} {D : X₁ × X₂ → AddChar Y ℂ}
    (hD : (univ.filter fun x : X₁ × X₂ => D x ≠ 0 ∧ x ∉ L).card ≤ k) (d : X₂) :
    (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0).card ≤ k + (L.map Prod.snd).count d := by
  calc (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0).card
      ≤ (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0 ∧ (x₁, d) ∉ L).card +
          (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro x₁ hx
        simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
        by_cases h : (x₁, d) ∈ L
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
    _ ≤ k + (L.map Prod.snd).count d := by
        refine Nat.add_le_add (le_trans ?_ hD) (card_mem_le L d)
        refine card_le_card_of_injOn (fun x₁ => (x₁, d)) ?_ ?_
        · intro x₁ hx
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
          exact hx
        · intro a _ b _ h
          exact congrArg Prod.fst h

omit [DecidableEq E] in
/-- Union bound at a call: the average over `x₁` of `‖Π^⊥_{(x₁, d)} w_d‖²`, summed over the
inputs `d`, is at most `q / |X₁| · ‖w‖²` when every input `d = msg ρ` has count `≤ q`. -/
private lemma sum_perp_le (msg : Reg (X₁ × X₂) Y E → X₂) {k q : ℕ} {L : List (X₁ × X₂)}
    {w : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ} (hw : SuppOut k L (ftJ w))
    (hk : ∀ ρ, k + (L.map Prod.snd).count (msg ρ) ≤ q) :
    ∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ * normSq (perp (x₁, d) (ftJ (jPr msg d w))) ≤
      (q : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq w := by
  have hn : (0 : ℝ) ≤ (Fintype.card X₁ : ℝ)⁻¹ := by positivity
  have hd : ∀ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
      normSq (perp (x₁, d) (ftJ (jPr msg d w))) ≤
        (q : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq (ftJ (jPr msg d w)) := by
    intro d
    unfold normSq perp
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun p _ => ?_
    by_cases hwp : ftJ (jPr msg d w) p = 0
    · simp [hwp]
    · have hmsg : msg p.1 = d := by
        by_contra h
        exact hwp (by rw [ftJ_jPr, ite_eq_right h])
      have hw' : ftJ w p ≠ 0 := by rwa [ftJ_jPr, ite_eq_left hmsg] at hwp
      have hcnt : ((univ.filter fun x₁ : X₁ => p.2 (x₁, d) ≠ 0).card : ℝ) ≤ q := by
        have h1 := card_filter_snd_le (hw p.1 p.2 hw') d
        have h2 := hk p.1
        rw [hmsg] at h2
        exact_mod_cast h1.trans h2
      have h2 : ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
          ‖if p.2 (x₁, d) = 0 then (0 : ℂ) else ftJ (jPr msg d w) p‖ ^ 2 =
          (Fintype.card X₁ : ℝ)⁻¹ * (((univ.filter fun x₁ : X₁ => p.2 (x₁, d) ≠ 0).card : ℝ) *
            ‖ftJ (jPr msg d w) p‖ ^ 2) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, mul_sum, sum_filter]
        refine sum_congr rfl fun x₁ _ => by by_cases h : p.2 (x₁, d) = 0 <;> simp [h]
      rw [h2]
      calc _ ≤ (Fintype.card X₁ : ℝ)⁻¹ * ((q : ℝ) * ‖ftJ (jPr msg d w) p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)) hn
        _ = _ := by ring
  calc _ ≤ ∑ d : X₂, (q : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq (ftJ (jPr msg d w)) :=
        sum_le_sum fun d _ => hd d
    _ = (q : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq w := by
        simp only [normSq_ftJ]
        rw [← mul_sum, sum_normSq_jPr]

end Game

variable [Nonempty X₁] [Nonempty X₂] {R : ℕ}

/-! ## The overlap induction -/

omit [Nonempty X₂] in
/-- **Main induction.** On a node with `k` queries issued so far and the points `L` of the
earlier calls on the path (so that `L.map Prod.snd` is the list of earlier inputs), the overlap of
the two games' joint states, minus `∑ⱼ q̂ⱼ / |X₁| · ‖u‖ ‖v‖`, is at most the Bernoulli fidelity of
the two outputs. -/
private theorem fidR :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (k : ℕ) (L : List (X₁ × X₂)) (qh : Fin r → ℕ),
      A.KBound k (L.map Prod.snd) qh →
      ∀ {u v : Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ}, SuppOut k L (ftJ u) →
        SuppOut k L (ftJ v) →
      (cInner u v).re - (∑ j, (qh j : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
          (Real.sqrt (normSq u) * Real.sqrt (normSq v)) ≤
        Real.sqrt (G false true A u) * Real.sqrt (G true true A v) +
          Real.sqrt (G false false A u) * Real.sqrt (G true false A v)
  | _, .unitary U next, k, L, qh, hq, u, v, hu, hv => by
      have h := fidR next k L qh hq (suppOut_jU U hu) (suppOut_jU U hv)
      rw [cInner_jU, normSq_jU, normSq_jU] at h
      simp only [G_unitary]
      exact h
  | _, .query next, k, L, qh, hq, u, v, hu, hv => by
      have h := fidR next (k + 1) L qh hq (suppOut_jQ hu) (suppOut_jQ hv)
      rw [cInner_jQ, normSq_jQ, normSq_jQ] at h
      simp only [G_query]
      exact h
  | _, .meas f cont, k, L, qh, hq, u, v, hu, hv => by
      have hS0 : (0 : ℝ) ≤ (∑ j, (qh j : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ := by positivity
      have ih : ∀ o, (cInner (jPr f o u) (jPr f o v)).re -
            (∑ j, (qh j : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
              (Real.sqrt (normSq (jPr f o u)) * Real.sqrt (normSq (jPr f o v))) ≤
          Real.sqrt (G false true (cont o) (jPr f o u)) *
              Real.sqrt (G true true (cont o) (jPr f o v)) +
            Real.sqrt (G false false (cont o) (jPr f o u)) *
              Real.sqrt (G true false (cont o) (jPr f o v)) :=
        fun o => fidR (cont o) k L qh (hq o) (suppOut_jPr f o hu) (suppOut_jPr f o hv)
      have hcs : ∀ a c : Bool → ℝ, (∀ o, 0 ≤ a o) → (∀ o, 0 ≤ c o) →
          ∑ o, Real.sqrt (a o) * Real.sqrt (c o) ≤
            Real.sqrt (∑ o, a o) * Real.sqrt (∑ o, c o) :=
        fun a c ha hc => sum_sqrt_mul_sqrt_le univ (fun o _ => ha o) (fun o _ => hc o)
      have hinner : (cInner u v).re = ∑ o, (cInner (jPr f o u) (jPr f o v)).re := by
        rw [← sum_cInner_jPr f u v, Complex.re_sum]
      have h1 : ∑ o, Real.sqrt (normSq (jPr f o u)) * Real.sqrt (normSq (jPr f o v)) ≤
          Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
        have h := hcs (fun o => normSq (jPr f o u)) (fun o => normSq (jPr f o v))
          (fun _ => normSq_nonneg _) (fun _ => normSq_nonneg _)
        rwa [sum_normSq_jPr, sum_normSq_jPr] at h
      have h2 : ∑ o, (Real.sqrt (G false true (cont o) (jPr f o u)) *
              Real.sqrt (G true true (cont o) (jPr f o v)) +
            Real.sqrt (G false false (cont o) (jPr f o u)) *
              Real.sqrt (G true false (cont o) (jPr f o v))) ≤
          Real.sqrt (∑ o, G false true (cont o) (jPr f o u)) *
              Real.sqrt (∑ o, G true true (cont o) (jPr f o v)) +
            Real.sqrt (∑ o, G false false (cont o) (jPr f o u)) *
              Real.sqrt (∑ o, G true false (cont o) (jPr f o v)) := by
        rw [sum_add_distrib]
        exact add_le_add
          (hcs _ _ (fun o => G_nonneg _ _ _ _) (fun o => G_nonneg _ _ _ _))
          (hcs _ _ (fun o => G_nonneg _ _ _ _) (fun o => G_nonneg _ _ _ _))
      have h3 := sum_le_sum fun o (_ : o ∈ univ) => ih o
      rw [sum_sub_distrib, ← hinner, ← mul_sum] at h3
      have h4 := mul_le_mul_of_nonneg_left h1 hS0
      simp only [G_meas]
      linarith
  | _, .call (r := r') msg cont, k, L, qh, hq, u, v, hu, hv => by
      have hq' : ∀ ρ, k + (L.map Prod.snd).count (msg ρ) ≤ qh 0 ∧
          ∀ x₁ y, (cont (msg ρ) x₁ y).KBound k (msg ρ :: L.map Prod.snd) (Fin.tail qh) := hq
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hX : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hn0 : (0 : ℝ) ≤ (Fintype.card X₁ : ℝ)⁻¹ := by positivity
      have hsum_n : ∀ c : ℝ, ∑ _x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ * c = c := fun c => by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hX, one_mul]
      have hS' : (0 : ℝ) ≤ ∑ j : Fin r', (qh j.succ : ℝ) :=
        sum_nonneg fun _ _ => Nat.cast_nonneg _
      let a : X₂ → X₁ → ℝ := fun d x₁ => normSq (perp (x₁, d) (ftJ (jPr msg d u)))
      let a' : X₂ → X₁ → ℝ := fun d x₁ => normSq (perp (x₁, d) (ftJ (jPr msg d v)))
      let G0 : Bool → X₂ → X₁ → ℝ := fun out d x₁ =>
        ∑ y : Y, G false out (cont d x₁ y) (rd (x₁, d) y (jPr msg d u))
      let G1 : Bool → X₂ → X₁ → ℝ := fun out d x₁ =>
        (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, ∑ H : X₁ × X₂ → Y,
          gpoR true out (cont d x₁ y') (Function.update H (x₁, d) y')
            (projMsg msg d (fun s => v (s, H)))
      have ha : ∀ d x₁, 0 ≤ a d x₁ := fun _ _ => normSq_nonneg _
      have ha' : ∀ d x₁, 0 ≤ a' d x₁ := fun _ _ => normSq_nonneg _
      have hG0 : ∀ out d x₁, 0 ≤ G0 out d x₁ := fun _ _ _ =>
        sum_nonneg fun _ _ => G_nonneg _ _ _ _
      have hG1 : ∀ out d x₁, 0 ≤ G1 out d x₁ := fun _ _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => gpoR_nonneg _ _ _ _ _)
      -- The step for one input `d` and one randomizer `x₁`.
      have hstep : ∀ d x₁, (cInner (jPr msg d u) (jPr msg d v)).re ≤
          Real.sqrt (a d x₁) * Real.sqrt (a' d x₁) +
          (∑ j : Fin r', (qh j.succ : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (normSq (jPr msg d u)) * Real.sqrt (normSq (jPr msg d v))) +
          (Real.sqrt (G0 true d x₁) * Real.sqrt (G1 true d x₁) +
            Real.sqrt (G0 false d x₁) * Real.sqrt (G1 false d x₁)) := by
        intro d x₁
        by_cases hd : ∃ ρ, msg ρ = d
        swap
        · have hz : cInner (jPr msg d u) (jPr msg d v) = 0 := by
            refine sum_eq_zero fun p _ => ?_
            have hp : msg p.1 ≠ d := fun h => hd ⟨p.1, h⟩
            simp [jPr, hp]
          rw [hz, Complex.zero_re]
          positivity
        obtain ⟨ρ, rfl⟩ := hd
        have hcont := (hq' ρ).2 x₁
        let x : X₁ × X₂ := (x₁, msg ρ)
        have hxL : x ∈ x :: L := List.mem_cons_self
        let bv := branch x 0 (jPr msg (msg ρ) v)
        let uy : Y → Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ := fun y =>
          rd x y (jPr msg (msg ρ) u)
        let vy : Y → Reg (X₁ × X₂) Y E × (X₁ × X₂ → Y) → ℂ := fun y => rd x y bv
        have hdrop : (cInner (jPr msg (msg ρ) u) (jPr msg (msg ρ) v)).re -
            (cInner (jPr msg (msg ρ) u) bv).re ≤
            Real.sqrt (a (msg ρ) x₁) * Real.sqrt (a' (msg ρ) x₁) :=
          re_cInner_sub_branch_zero_le x _ _
        have hsplit : (cInner (jPr msg (msg ρ) u) bv).re = ∑ y, (cInner (uy y) (vy y)).re := by
          rw [← Complex.re_sum]
          exact congrArg Complex.re (sum_cInner_rd x _ _).symm
        have ih : ∀ y, (cInner (uy y) (vy y)).re -
              (∑ j : Fin r', (qh j.succ : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
                (Real.sqrt (normSq (uy y)) * Real.sqrt (normSq (vy y))) ≤
            Real.sqrt (G false true (cont (msg ρ) x₁ y) (uy y)) *
                Real.sqrt (G true true (cont (msg ρ) x₁ y) (vy y)) +
              Real.sqrt (G false false (cont (msg ρ) x₁ y) (uy y)) *
                Real.sqrt (G true false (cont (msg ρ) x₁ y) (vy y)) := fun y =>
          fidR (cont (msg ρ) x₁ y) k (x :: L) (Fin.tail qh) (hcont y)
            (suppOut_rd hxL y (suppOut_cons x (suppOut_jPr msg _ hu)))
            (suppOut_rd hxL y (suppOut_cons x (suppOut_branch_zero x (suppOut_jPr msg _ hv))))
        have h1 : ∑ y, Real.sqrt (normSq (uy y)) * Real.sqrt (normSq (vy y)) ≤
            Real.sqrt (normSq (jPr msg (msg ρ) u)) * Real.sqrt (normSq (jPr msg (msg ρ) v)) := by
          refine (sum_sqrt_mul_sqrt_le univ (fun y _ => normSq_nonneg _)
            (fun y _ => normSq_nonneg _)).trans ?_
          rw [sum_normSq_rd x, sum_normSq_rd x]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (normSq_branch_zero_le x _))
            (Real.sqrt_nonneg _)
        have hG1le : ∀ out, ∑ y, G true out (cont (msg ρ) x₁ y) (vy y) ≤ G1 out (msg ρ) x₁ := by
          intro out
          have e1 : ∑ y, G true out (cont (msg ρ) x₁ y) (vy y) = ∑ H : X₁ × X₂ → Y,
              gpoR true out (cont (msg ρ) x₁ (H x)) H (fun s => bv (s, H)) :=
            sum_rd_eq x (fun y H ψ => gpoR true out (cont (msg ρ) x₁ y) H ψ)
              (fun _ _ => gpoR_zero _ _ _ _) bv
          rw [e1]
          refine (sum_branch_zero_le (fun H ψ => gpoR true out (cont (msg ρ) x₁ (H x)) H ψ)
            (fun H => isQF_gpoR true out _ H) (fun H ψ => gpoR_nonneg _ _ _ H ψ) x
            (jPr msg (msg ρ) v)).trans (le_of_eq ?_)
          simp only [x, Function.update_self]
          rfl
        have h2 : ∀ out, ∑ y, Real.sqrt (G false out (cont (msg ρ) x₁ y) (uy y)) *
              Real.sqrt (G true out (cont (msg ρ) x₁ y) (vy y)) ≤
            Real.sqrt (G0 out (msg ρ) x₁) * Real.sqrt (G1 out (msg ρ) x₁) := by
          intro out
          refine (sum_sqrt_mul_sqrt_le univ (fun y _ => G_nonneg _ _ _ _)
            (fun y _ => G_nonneg _ _ _ _)).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hG1le out)) (Real.sqrt_nonneg _)
        have h3 := sum_le_sum fun y (_ : y ∈ univ) => ih y
        rw [sum_sub_distrib, ← mul_sum, ← hsplit, sum_add_distrib] at h3
        have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hS' hn0)
        linarith [h2 true, h2 false]
      -- Average over the randomizer and sum over the inputs.
      have hsum := sum_le_sum fun d (_ : d ∈ univ) => sum_le_sum fun x₁ (_ : x₁ ∈ univ) =>
        mul_le_mul_of_nonneg_left (hstep d x₁) hn0
      have hL : ∑ d : X₂, ∑ x₁ : X₁,
          (Fintype.card X₁ : ℝ)⁻¹ * (cInner (jPr msg d u) (jPr msg d v)).re =
          (cInner u v).re := by
        simp only [hsum_n]
        rw [← Complex.re_sum, sum_cInner_jPr]
      have hsplitR : ∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (a d x₁) * Real.sqrt (a' d x₁) +
              (∑ j : Fin r', (qh j.succ : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
                (Real.sqrt (normSq (jPr msg d u)) * Real.sqrt (normSq (jPr msg d v))) +
              (Real.sqrt (G0 true d x₁) * Real.sqrt (G1 true d x₁) +
                Real.sqrt (G0 false d x₁) * Real.sqrt (G1 false d x₁))) =
          ∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
              (Real.sqrt (a d x₁) * Real.sqrt (a' d x₁)) +
            (∑ j : Fin r', (qh j.succ : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
              ∑ d : X₂, Real.sqrt (normSq (jPr msg d u)) * Real.sqrt (normSq (jPr msg d v)) +
            (∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
                (Real.sqrt (G0 true d x₁) * Real.sqrt (G1 true d x₁)) +
              ∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
                (Real.sqrt (G0 false d x₁) * Real.sqrt (G1 false d x₁))) := by
        simp only [mul_add, sum_add_distrib, hsum_n, mul_sum]
      -- The identities linking the branch quantities to the current node.
      have hG0sum : ∀ out : Bool, ∑ d : X₂, ∑ x₁ : X₁,
          (Fintype.card X₁ : ℝ)⁻¹ * G0 out d x₁ = G false out (.call msg cont) u := by
        intro out
        have hG0' : ∀ d x₁, G0 out d x₁ = ∑ H : X₁ × X₂ → Y,
            gpoR false out (cont d x₁ (H (x₁, d))) H (projMsg msg d (fun s => u (s, H))) :=
          fun d x₁ => sum_rd_eq (x₁, d) (fun y H ψ => gpoR false out (cont d x₁ y) H ψ)
            (fun _ _ => gpoR_zero _ _ _ _) (jPr msg d u)
        simp only [hG0', G, gpoR, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul, inv_mul_cancel_left₀ hY, mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hG1sum : ∀ out : Bool, ∑ d : X₂, ∑ x₁ : X₁,
          (Fintype.card X₁ : ℝ)⁻¹ * G1 out d x₁ = G true out (.call msg cont) v := by
        intro out
        simp only [G1, G, gpoR, ↓reduceIte, Function.update_self, mul_sum]
        refine (sum_congr rfl fun d _ => sum_congr rfl fun x₁ _ => sum_comm).trans ?_
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      -- Cauchy–Schwarz over `(d, x₁)` for each term.
      have hT1 : ∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (a d x₁) * Real.sqrt (a' d x₁)) ≤
          (qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (normSq u) * Real.sqrt (normSq v)) := by
        refine (dsum_wcs (fun _ _ => (Fintype.card X₁ : ℝ)⁻¹) a a' (fun _ _ => hn0) ha
          ha').trans ?_
        have hc0 : (0 : ℝ) ≤ (qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ := by positivity
        calc Real.sqrt (∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ * a d x₁) *
              Real.sqrt (∑ d : X₂, ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ * a' d x₁)
            ≤ Real.sqrt ((qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq u) *
                Real.sqrt ((qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ * normSq v) :=
              mul_le_mul (Real.sqrt_le_sqrt (sum_perp_le msg hu fun ρ => (hq' ρ).1))
                (Real.sqrt_le_sqrt (sum_perp_le msg hv fun ρ => (hq' ρ).1))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ *
                (Real.sqrt (normSq u) * Real.sqrt (normSq v)) := by
              rw [Real.sqrt_mul hc0, Real.sqrt_mul hc0]
              rw [show ∀ x y z : ℝ, x * y * (x * z) = (x * x) * (y * z) from
                fun x y z => by ring, Real.mul_self_sqrt hc0]
      have hT2 : ∑ d : X₂, Real.sqrt (normSq (jPr msg d u)) * Real.sqrt (normSq (jPr msg d v)) ≤
          Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
        have h := sum_sqrt_mul_sqrt_le univ (f := fun d => normSq (jPr msg d u))
          (g := fun d => normSq (jPr msg d v)) (fun _ _ => normSq_nonneg _)
          (fun _ _ => normSq_nonneg _)
        rwa [sum_normSq_jPr, sum_normSq_jPr] at h
      have hT3 : ∀ out : Bool, ∑ d : X₂, ∑ x₁ : X₁,
            (Fintype.card X₁ : ℝ)⁻¹ * (Real.sqrt (G0 out d x₁) * Real.sqrt (G1 out d x₁)) ≤
          Real.sqrt (G false out (.call msg cont) u) *
            Real.sqrt (G true out (.call msg cont) v) := by
        intro out
        have h := dsum_wcs (fun _ _ => (Fintype.card X₁ : ℝ)⁻¹) (G0 out) (G1 out)
          (fun _ _ => hn0) (hG0 out) (hG1 out)
        rwa [hG0sum out, hG1sum out] at h
      have hT2' := mul_le_mul_of_nonneg_left hT2 (mul_nonneg hS' hn0)
      have key : (cInner u v).re ≤
          (qh 0 : ℝ) * (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (normSq u) * Real.sqrt (normSq v)) +
          (∑ j : Fin r', (qh j.succ : ℝ)) * (Fintype.card X₁ : ℝ)⁻¹ *
            (Real.sqrt (normSq u) * Real.sqrt (normSq v)) +
          (Real.sqrt (G false true (.call msg cont) u) *
              Real.sqrt (G true true (.call msg cont) v) +
            Real.sqrt (G false false (.call msg cont) u) *
              Real.sqrt (G true false (.call msg cont) v)) := by
        rw [← hL]
        refine hsum.trans ?_
        rw [hsplitR]
        linarith [hT1, hT2', hT3 true, hT3 false]
      rw [Fin.sum_univ_succ]
      linarith [key]
  | _, .done accept, k, L, qh, _, u, v, _, _ => by
      simp only [univ_eq_empty, sum_empty, zero_mul, sub_zero]
      rw [G_done, G_done, G_done, G_done]
      have hinner : (cInner u v).re =
          (cInner (jPr accept true u) (jPr accept true v)).re +
          (cInner (jPr accept false u) (jPr accept false v)).re := by
        have hsp := sum_cInner_jPr accept u v
        rw [Fintype.sum_bool] at hsp
        simpa only [Complex.add_re] using (congrArg Complex.re hsp).symm
      rw [hinner]
      exact add_le_add (re_cInner_le_sqrt_mul_sqrt _ _) (re_cInner_le_sqrt_mul_sqrt _ _)

/-! ## Normalisation -/

omit [Nonempty X₂] in
private lemma gpoR_true_add_false (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      gpoR b true A H ψ + gpoR b false A H ψ = normSq ψ
  | _, .unitary U next, H, ψ => by
      simp only [gpoR]
      rw [gpoR_true_add_false b next, normSq_unitary_mulVec]
  | _, .query next, H, ψ => by
      simp only [gpoR]
      rw [gpoR_true_add_false b next, normSq_queryA]
  | _, .meas f cont, H, ψ => by
      simp only [gpoR, ← sum_add_distrib, gpoR_true_add_false]
      exact sum_normSq_projMsg f ψ
  | _, .call msg cont, H, ψ => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hX : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [gpoR, ← sum_add_distrib, ← mul_add, gpoR_true_add_false]
      simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY,
        inv_mul_cancel_left₀ hX]
      exact sum_normSq_projMsg msg ψ
  | _, .done accept, H, ψ => by
      simp only [gpoR, ← sum_add_distrib, normSq]
      refine sum_congr rfl fun s _ => by cases accept s <;> simp

omit [Nonempty X₂] in
private lemma retProb_add_false (b : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    retProb b A init +
        (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, gpoR b false A H init = 1 := by
  unfold retProb
  rw [← mul_add, ← sum_add_distrib]
  simp_rw [← gpoR_true, gpoR_true_add_false, hinit, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Nonempty X₂] in
/-- `Pr[Repro_b^ret] ∈ [0, 1]` from a unit initial state. -/
private lemma retProb_mem_Icc (b : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    retProb b A init ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ retProb b A init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => by
      rw [← gpoR_true]; exact gpoR_nonneg b true A H init)
  have h1 : 0 ≤ (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, gpoR b false A H init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => gpoR_nonneg b false A H init)
  exact ⟨h0, by linarith [retProb_add_false b A hinit]⟩

omit [Nonempty X₂] in
/-- **Route lemma (fidelity form).** `1 - ∑ⱼ q̂ⱼ / |X₁| ≤ √p₀ √p₁ + √(1-p₀) √(1-p₁)`. -/
private theorem retProb_fidelity {r : ℕ} (A : RAdv X₁ X₂ Y E r) {qh : Fin r → ℕ}
    (hk : A.KBound 0 [] qh) {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    1 - (∑ j, (qh j : ℝ)) / Fintype.card X₁ ≤
      Real.sqrt (retProb false A init) * Real.sqrt (retProb true A init) +
        Real.sqrt (1 - retProb false A init) * Real.sqrt (1 - retProb true A init) := by
  have hfid := fidR A 0 [] qh hk (suppOut_initJ init) (suppOut_initJ init)
  rw [cInner_self_re, normSq_initJ hinit, Real.sqrt_one, mul_one, mul_one] at hfid
  simp only [G_initJ] at hfid
  have hT : ∀ b, (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, gpoR b true A H init =
      retProb b A init := fun b => by simp only [gpoR_true, retProb]
  have hF : ∀ b, (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, gpoR b false A H init =
      1 - retProb b A init := fun b => by linarith [retProb_add_false b A hinit]
  rw [hT, hT, hF, hF] at hfid
  rw [div_eq_mul_inv]
  exact hfid

omit [Nonempty X₂] in
/-- **Lemma `lem:repro-reads` (reads at other inputs are free).** If `k_j ≤ q̂ⱼ` on every path,
then for `e ∈ {1/2, 1}` `|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`, and
`Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 ∑ⱼ q̂ⱼ / |X₁|`, also with the experiments exchanged. -/
theorem lem_repro_reads (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    retProb false A init ≤
        2 * retProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      retProb true A init ≤
        2 * retProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have hS0 : 0 ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by positivity
  have hp₀ := retProb_mem_Icc false A hinit
  have hp₁ := retProb_mem_Icc true A hinit
  obtain ⟨h1, h2⟩ := abs_sqrt_sub_and_abs_sub_le_of_fidelity hp₀ hp₁ hS0
    (retProb_fidelity A hk hinit)
  have hle : Real.sqrt (2 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ≤
      2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
    rw [Real.sqrt_mul zero_le_two]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h2sq := Real.sq_sqrt (zero_le_two (α := ℝ))
    nlinarith [Real.sqrt_nonneg 2]
  have hA := h1.trans hle
  have hsq : 2 * (2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ^ 2 =
      8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
    rw [mul_pow, Real.sq_sqrt hS0]
    ring
  refine ⟨⟨hA, h2.trans hle⟩, ?_, ?_⟩
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₀.1 hp₁.1 hA
    linarith
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₁.1 hp₀.1
      ((abs_sub_comm _ _).trans_le hA)
    linarith

omit [Nonempty X₂] in
/-- The sharper form (not in the note): constant `√2` instead of `2`. -/
theorem lem_repro_reads_sharp (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have hS0 : 0 ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by positivity
  rw [← Real.sqrt_mul zero_le_two]
  exact abs_sqrt_sub_and_abs_sub_le_of_fidelity (retProb_mem_Icc false A hinit)
    (retProb_mem_Icc true A hinit) hS0 (retProb_fidelity A hk hinit)

end ShrincsSecurity.ReproNote.Reads
