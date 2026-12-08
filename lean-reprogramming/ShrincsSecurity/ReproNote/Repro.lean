module

public import ShrincsSecurity.ReproNote.Variable

/-!
# Reprogramming note, Section 5: the lemma for hash-based signatures

Source: `Reprogramming-note/paper/sections/application.tex` (Definition `def:repro`, Lemma
`lem:repro`, Corollary `cor:repro-half`, Remark `rem:padding`), version of 2026-12-08.

* **Definition `def:repro`** (`reproDist`, `ReproAdv`, `reproProb`). `O₀ ←$ (X₁ × X₂ → Y)`; the
  algorithm has quantum access to `O_b` and classical access to `Reprogram(x₂)`, which samples
  `(x₁, y) ←$ X₁ × Y`, sets `O₁ := O₁[(x₁, x₂) ↦ y]` and returns `x₁`. This is the game of
  `def:ghhm` (in the variable-query form `Variable.VAdv`) with domain `X₁ × X₂`, messages
  `x₂ ∈ X₂`, empty side information, and the message `x₂` describing the uniform distribution on
  `X₁ × {x₂}` (`reproDist`); the continuation receives the point `(x₁, x₂)`. Every branch makes
  exactly `R` calls (the note's padding convention).
* **Lemma `lem:repro`** (`lem_repro`, `lem_repro_of_le`): `|Pr[Repro₀]^e - Pr[Repro₁]^e| ≤
  2 √(∑ⱼ q̂ⱼ / |X₁|)` for `e ∈ {1, 1/2}`, with `q̂ⱼ` a bound on the queries before the `j`-th call
  on every path; `≤ 2 √(R q / |X₁|)` when every `q̂ⱼ ≤ q`. `lem_repro_sharp` (constant `√2`) is
  not in the note.
* **Corollary `cor:repro-half`** (`cor_repro_half`): `Pr[Repro₀] ≤ 2 Pr[Repro₁] + 8 ∑ⱼ q̂ⱼ/|X₁|`,
  and the same with the experiments exchanged.
* **Remark `rem:padding`**, the counts (`rem_padding`, `rem_padding_after`): `q̂ⱼ ≤ q + j - 1`
  gives `∑ⱼ q̂ⱼ ≤ R q + R(R-1)/2`, and `q̂ⱼ ≤ q + j` gives `R q + R(R+1)/2` (Lean indexes calls
  from `0`, so the hypotheses read `qh j ≤ q + j` and `qh j ≤ q + j + 1`).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Repro

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable

variable (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂]
  [DecidableEq X₂] [Nonempty X₂] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E]

/-- `Reprogram(x₂)` as a message distribution: the uniform distribution on `X₁ × {x₂}`. -/
noncomputable def reproDist : MsgDist X₂ (X₁ × X₂) Unit where
  p d xx := if xx.1.2 = d then (Fintype.card X₁ : ℝ)⁻¹ else 0
  p_nonneg d xx := by
    split_ifs <;> positivity
  sum_p d := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp

/-- An algorithm of the experiment `Repro_b` making `R` calls to `Reprogram`. -/
abbrev ReproAdv (R : ℕ) := VAdv (X₁ × X₂) Y E X₂ Unit R

variable {X₁ X₂ Y E}

/-- **`Pr[1 ← Repro_b(A)]`** (Definition `def:repro`), initial state `init`. -/
noncomputable def reproProb (b : Bool) {R : ℕ} (A : ReproAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) : ℝ :=
  vProb b (reproDist X₁ X₂) A init

variable {R : ℕ}

omit [DecidableEq X₁] in
/-- `max_u p_{x₂}(u) ≤ 1/|X₁|` for the distribution described by `Reprogram(x₂)`. -/
private lemma maxMarg_reproDist_le (d : X₂) :
    (reproDist X₁ X₂).maxMarg d ≤ (Fintype.card X₁ : ℝ)⁻¹ := by
  refine Finset.sup'_le _ _ fun u _ => ?_
  simp only [MsgDist.marg, reproDist, Finset.univ_unique, Finset.sum_singleton]
  split_ifs
  · exact le_rfl
  · positivity

/-- `Σ_b ≤ ∑ⱼ q̂ⱼ / |X₁|` for `Repro_b`. -/
private lemma vSigma_repro_le (b : Bool) (A : ReproAdv X₁ X₂ Y E R) (qh : Fin R → ℕ)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    vSigma b (reproDist X₁ X₂) A init qh ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (vpMax_le b _ A hinit (by positivity) maxMarg_reproDist_le j) (Nat.cast_nonneg _)

private lemma sum_max_repro_le (A : ReproAdv X₁ X₂ Y E R) (qh : Fin R → ℕ)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    ∑ j : Fin R, (qh j : ℝ) * max (vpMax false (reproDist X₁ X₂) A init j)
        (vpMax true (reproDist X₁ X₂) A init j) ≤
      (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (max_le (vpMax_le false _ A hinit (by positivity) maxMarg_reproDist_le j)
      (vpMax_le true _ A hinit (by positivity) maxMarg_reproDist_le j)) (Nat.cast_nonneg _)

/-- `∑_{j < R} j = R (R - 1) / 2` in `ℝ`. -/
private lemma sum_fin_val_real (R : ℕ) : ∑ j : Fin R, (j : ℝ) = R * (R - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) R]
  induction R with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- **Lemma `lem:repro` (tighter adaptive reprogramming for hash-based signatures).** If at most
`qh j` queries are issued before the `(j+1)`-th call on every path, then for `e ∈ {1/2, 1}`
`|Pr[Repro₀]^e - Pr[Repro₁]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`. -/
theorem lem_repro (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hq : A.QBound 0 qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := lem_ghhm_variable (reproDist X₁ X₂) A hq hinit
  have h4 := Real.sqrt_le_sqrt (sum_max_repro_le A qh hinit)
  unfold reproProb
  constructor <;> linarith

/-- **Lemma `lem:repro`, "in particular".** If at most `q` queries precede every call, the bound
is at most `2 √(R q / |X₁|)`. -/
theorem lem_repro_of_le (A : ReproAdv X₁ X₂ Y E R) {q : ℕ} (hq : A.QBound 0 (fun _ => q))
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) := by
  have h := lem_repro A hq hinit
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- The sharper form (not in the note): constant `√2` instead of `2`. -/
theorem lem_repro_sharp (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hq : A.QBound 0 qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have hS : ∀ b, vSigma b (reproDist X₁ X₂) A init qh ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ :=
    fun b => vSigma_repro_le b A qh hinit
  have hS0 : 0 ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by positivity
  have hle : Real.sqrt (2 * (Real.sqrt (vSigma false (reproDist X₁ X₂) A init qh) *
      Real.sqrt (vSigma true (reproDist X₁ X₂) A init qh))) ≤
      Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    calc Real.sqrt (vSigma false (reproDist X₁ X₂) A init qh) *
          Real.sqrt (vSigma true (reproDist X₁ X₂) A init qh)
        ≤ Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) *
            Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) :=
          mul_le_mul (Real.sqrt_le_sqrt (hS false)) (Real.sqrt_le_sqrt (hS true))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (∑ j, (qh j : ℝ)) / Fintype.card X₁ := Real.mul_self_sqrt hS0
  obtain ⟨h1, h2⟩ := lem_ghhm_variable_sharp (reproDist X₁ X₂) A hq hinit
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **Corollary `cor:repro-half`.** `Pr[Repro₀] ≤ 2 Pr[Repro₁] + 8 ∑ⱼ q̂ⱼ / |X₁|`, and the same with
the two experiments exchanged. -/
theorem cor_repro_half (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hq : A.QBound 0 qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    reproProb false A init ≤
        2 * reproProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      reproProb true A init ≤
        2 * reproProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have hS0 : 0 ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by positivity
  have hp₀ := (vProb_mem_Icc false (reproDist X₁ X₂) A hinit).1
  have hp₁ := (vProb_mem_Icc true (reproDist X₁ X₂) A hinit).1
  have h := (lem_repro A hq hinit).1
  have hsq : 2 * (2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ^ 2 =
      8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
    rw [mul_pow, Real.sq_sqrt hS0]
    ring
  constructor
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₀ hp₁ h
    unfold reproProb
    linarith
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₁ hp₀
      ((abs_sub_comm _ _).trans_le h)
    unfold reproProb
    linarith

/-- **Remark `rem:padding`, the summation** (the derivation of the count and the output
invariance argument of the remark are in `Padding.lean`: `padding_count`, `padding_order`).
`q̂ⱼ ≤ q + j - 1` for every call `j ∈ [R]` (here
`qh j ≤ q + j` for `j : Fin R`) gives `∑ⱼ q̂ⱼ ≤ R q + R(R-1)/2`. -/
theorem rem_padding {qh : Fin R → ℕ} {q : ℕ} (h : ∀ j : Fin R, qh j ≤ q + j) :
    (∑ j, (qh j : ℝ)) ≤ R * q + R * (R - 1) / 2 := by
  calc (∑ j, (qh j : ℝ)) ≤ ∑ j : Fin R, ((q : ℝ) + (j : ℝ)) :=
        Finset.sum_le_sum fun j _ => by exact_mod_cast h j
    _ = R * q + R * (R - 1) / 2 := by
        rw [Finset.sum_add_distrib, sum_fin_val_real, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **Remark `rem:padding`, added calls after the verification query.** `q̂ⱼ ≤ q + j` (here
`qh j ≤ q + j + 1`) gives `∑ⱼ q̂ⱼ ≤ R q + R(R+1)/2`. -/
theorem rem_padding_after {qh : Fin R → ℕ} {q : ℕ} (h : ∀ j : Fin R, qh j ≤ q + j + 1) :
    (∑ j, (qh j : ℝ)) ≤ R * q + R * (R + 1) / 2 := by
  calc (∑ j, (qh j : ℝ)) ≤ ∑ j : Fin R, ((q : ℝ) + (j : ℝ) + 1) :=
        Finset.sum_le_sum fun j _ => by exact_mod_cast h j
    _ = R * q + R * (R + 1) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fin_val_real, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring

end ShrincsSecurity.ReproNote.Repro
