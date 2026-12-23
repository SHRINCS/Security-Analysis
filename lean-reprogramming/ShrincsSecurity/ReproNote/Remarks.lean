module

public import ShrincsSecurity.ReproNote.ReadsCor

/-!
# Reprogramming note: the comparisons and the remaining remarks

Source: `Reprogramming-note/paper/sections/` (version of 2026-12-08).

* **Introduction, Table `tab:compare`** (`half_of_sqrt_bound`, `tab_compare_K`): a bound
  `|√p₀ - √p₁| ≤ c √S` gives `p₀ ≤ 2p₁ + 2c² S`; for `c = 2√2, 4, 2` the constants `K = 16, 32, 8`.
* **Section 3, Remark `rem:o2h-compare`** (`o2h_compare_split`, `o2h_compare_two_q`):
  `√(2q(ω₀ + ω₁)) ≤ √(2qω₀) + √(2qω₁)`, and `√(4qω₀) + √(4qω₁) = √2 (√(2qω₀) + √(2qω₁))`.
* **Section 4, comparison with [GHHM21]** (`ghhm_compare_iff`, `ghhm_compare_ge_four`,
  `ghhm_compare_le_three`): with `u = √(q p_max) > 0`, the bound `2√r u` is smaller than
  `r(u + u²/2)` exactly when `r(1 + u/2)² > 4`, so always for `r ≥ 4`, by a factor of at least
  `√r/2`; for `1 ≤ r ≤ 3` the bound of [GHHM21] is the smaller one whenever either is below `1`.
* **Section 5, after `cor:repro-half`** (`hop_chain`, `half_form_better_iff`,
  `half_form_better_imp`): a sequence of game hops with one hop of the form
  `Succⁱ ≤ 2 Succⁱ⁺¹ + K` gives `Succ⁰ ≤ T_before + K + 2 T_after`; with `x = √(S/|X₁|)` the form
  `T_before + 8x² + 2T_after` is smaller than `T_before + 2x + T_after` exactly when
  `8x² + T_after < 2x`, which requires `x < 1/4` and `T_after < 1/8`.
* **Section 6** (`tight_e_one`, `tight_e_one_le`, `attempts_vs_single`, `attempts_t_one`,
  `attempts_s_one`, `kBound_same_input`): the `e = 1` sentence of `rem:reads-tight`, the
  arithmetic of the paragraph after `cor:reads-attempts`, and the count of `rem:reads-limits` when
  all inputs coincide.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Remarks

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.ReadsCor

/-! ## Introduction, Table `tab:compare` -/

/-- The form with square roots of probabilities gives an additive bound with constant `2c²`. -/
theorem half_of_sqrt_bound {p₀ p₁ c S : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (h : |Real.sqrt p₀ - Real.sqrt p₁| ≤ c * Real.sqrt S) :
    p₀ ≤ 2 * p₁ + 2 * c ^ 2 * S := by
  have h1 := (abs_le.1 h).2
  have a := Real.sq_sqrt hp₀
  have b := Real.sq_sqrt hp₁
  have d := Real.sq_sqrt hS
  have a0 := Real.sqrt_nonneg p₀
  have hcs : 0 ≤ c * Real.sqrt S := mul_nonneg hc (Real.sqrt_nonneg S)
  have h2 : Real.sqrt p₀ ≤ Real.sqrt p₁ + c * Real.sqrt S := by linarith
  have h3 : p₀ ≤ (Real.sqrt p₁ + c * Real.sqrt S) ^ 2 := by
    rw [← a]
    exact pow_le_pow_left₀ a0 h2 2
  nlinarith [sq_nonneg (Real.sqrt p₁ - c * Real.sqrt S)]

/-- The constants `K` of Table `tab:compare`: `2 (2√2)² = 16`, `2 · 4² = 32`, `2 · 2² = 8`. -/
theorem tab_compare_K :
    2 * (2 * Real.sqrt 2) ^ 2 = (16 : ℝ) ∧ 2 * (4 : ℝ) ^ 2 = 32 ∧ 2 * (2 : ℝ) ^ 2 = 8 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ## Section 3, Remark `rem:o2h-compare` -/

/-- Splitting the square root of [LGXZ, Theorem 4]: `√(2q(ω₀+ω₁)) ≤ √(2qω₀) + √(2qω₁)`. -/
theorem o2h_compare_split {q ω₀ ω₁ : ℝ} (hq : 0 ≤ q) (h₀ : 0 ≤ ω₀) (h₁ : 0 ≤ ω₁) :
    Real.sqrt (2 * q * (ω₀ + ω₁)) ≤ Real.sqrt (2 * q * ω₀) + Real.sqrt (2 * q * ω₁) := by
  have h0 : 0 ≤ 2 * q * ω₀ := by positivity
  have h1 : 0 ≤ 2 * q * ω₁ := by positivity
  rw [mul_add, Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sqrt_nonneg (2 * q * ω₀),
    Real.sqrt_nonneg (2 * q * ω₁)]

/-- The reduction with `2q` queries gives `√(4qω₀) + √(4qω₁) = √2 (√(2qω₀) + √(2qω₁))`. -/
theorem o2h_compare_two_q {q ω₀ ω₁ : ℝ} (hq : 0 ≤ q) (h₀ : 0 ≤ ω₀) (h₁ : 0 ≤ ω₁) :
    Real.sqrt (4 * q * ω₀) + Real.sqrt (4 * q * ω₁) =
      Real.sqrt 2 * (Real.sqrt (2 * q * ω₀) + Real.sqrt (2 * q * ω₁)) := by
  rw [show 4 * q * ω₀ = 2 * (2 * q * ω₀) by ring, show 4 * q * ω₁ = 2 * (2 * q * ω₁) by ring,
    Real.sqrt_mul' 2 (mul_nonneg (mul_nonneg zero_le_two hq) h₀),
    Real.sqrt_mul' 2 (mul_nonneg (mul_nonneg zero_le_two hq) h₁), mul_add]

/-! ## Section 4, comparison with [GHHM21] -/

/-- With `u > 0`: `2√r u < r(u + u²/2)` iff `r(1 + u/2)² > 4`. -/
theorem ghhm_compare_iff {r : ℕ} {u : ℝ} (hu : 0 < u) :
    2 * Real.sqrt r * u < r * (u + u ^ 2 / 2) ↔ 4 < r * (1 + u / 2) ^ 2 := by
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hr : (r : ℝ) = Real.sqrt r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg r)).symm
  set s := Real.sqrt r
  rw [hr]
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · have e1 : s ^ 2 * (u + u ^ 2 / 2) = (s * u) * (s * (1 + u / 2)) := by ring
    have e2 : s ^ 2 * (1 + u / 2) ^ 2 = (s * (1 + u / 2)) ^ 2 := by ring
    have hsu : 0 < s * u := mul_pos h0 hu
    have hw : 0 ≤ s * (1 + u / 2) := by positivity
    rw [e1, e2, show 2 * s * u = (s * u) * 2 by ring, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sq_lt_sq₀ (by norm_num) hw]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hsu.le, fun h => mul_lt_mul_of_pos_left h hsu⟩

/-- For `r ≥ 4` the new bound is smaller, by a factor of at least `√r/2`. -/
theorem ghhm_compare_ge_four {r : ℕ} {u : ℝ} (hr : 4 ≤ r) (hu : 0 < u) :
    2 * Real.sqrt r * u < r * (u + u ^ 2 / 2) ∧
      Real.sqrt r / 2 * (2 * Real.sqrt r * u) ≤ r * (u + u ^ 2 / 2) := by
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  constructor
  · rw [ghhm_compare_iff hu]
    nlinarith [mul_nonneg (sub_nonneg.2 hr4) (sq_nonneg (1 + u / 2))]
  · calc Real.sqrt r / 2 * (2 * Real.sqrt r * u) = Real.sqrt r ^ 2 * u := by ring
      _ = r * u := by rw [hs2]
      _ ≤ r * (u + u ^ 2 / 2) := by nlinarith [sq_nonneg u]

/-- For `1 ≤ r ≤ 3` the bound of [GHHM21] is the smaller one whenever either bound is below `1`. -/
theorem ghhm_compare_le_three {r : ℕ} {u : ℝ} (hr₁ : 1 ≤ r) (hr₃ : r ≤ 3) (hu : 0 < u)
    (h : 2 * Real.sqrt r * u < 1 ∨ r * (u + u ^ 2 / 2) < 1) :
    r * (u + u ^ 2 / 2) < 2 * Real.sqrt r * u := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr₁
  have hr3 : (r : ℝ) ≤ 3 := by exact_mod_cast hr₃
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
  set s := Real.sqrt r
  have hw : s * (1 + u / 2) < 2 := by
    rcases h with h | h
    · have : s < 7 / 4 := by nlinarith
      nlinarith
    · rw [← hs2] at h
      have hsq : (s * (1 + u / 2)) ^ 2 < 2 ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg u)]
      exact (sq_lt_sq₀ (by positivity) (by norm_num)).1 hsq
  rw [← hs2]
  nlinarith [mul_lt_mul_of_pos_left hw (mul_pos hs hu)]

/-! ## Section 5, after `cor:repro-half` -/

/-- **A sequence of game hops.** If `s (i) ≤ s (i+1) + t i` for every hop `i ≠ h`, the hop `h`
satisfies `s h ≤ 2 s (h+1) + K`, and the last game cannot be won (`s n = 0`), then
`s 0 ≤ ∑_{i<h} t i + K + 2 ∑_{h<i<n} t i`. -/
theorem hop_chain {n h : ℕ} (hh : h < n) {s : ℕ → ℝ} {t : ℕ → ℝ} {K : ℝ}
    (_ht : ∀ i, 0 ≤ t i) (hadd : ∀ i < n, i ≠ h → s i ≤ s (i + 1) + t i)
    (hhalf : s h ≤ 2 * s (h + 1) + K) (hlast : s n = 0) :
    s 0 ≤ (∑ i ∈ range h, t i) + K + 2 * ∑ i ∈ Ico (h + 1) n, t i := by
  have hb : ∀ d, d ≤ h → s (h - d) ≤ (∑ i ∈ Ico (h - d) h, t i) + s h := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have e : h - d = h - (d + 1) + 1 := by omega
      have h1 := hadd (h - (d + 1)) (by omega) (by omega)
      rw [← e] at h1
      rw [sum_eq_sum_Ico_succ_bot (by omega : h - (d + 1) < h), ← e]
      have := ih (by omega)
      linarith
  have ha : ∀ d, h + 1 + d ≤ n → s (n - d) ≤ ∑ i ∈ Ico (n - d) n, t i := by
    intro d
    induction d with
    | zero => intro _; simp [hlast]
    | succ d ih =>
      intro hd
      have e : n - d = n - (d + 1) + 1 := by omega
      have h1 := hadd (n - (d + 1)) (by omega) (by omega)
      rw [← e] at h1
      rw [sum_eq_sum_Ico_succ_bot (by omega : n - (d + 1) < n), ← e]
      have := ih (by omega)
      linarith
  have h0 := hb h le_rfl
  have h2 := ha (n - (h + 1)) (by omega)
  rw [Nat.sub_self, ← range_eq_Ico] at h0
  rw [show n - (n - (h + 1)) = h + 1 by omega] at h2
  linarith

/-- With `x = √(S/|X₁|)`: `T_b + 8x² + 2T_a < T_b + 2x + T_a` iff `8x² + T_a < 2x`, iff
`T_a < 2x(1 - 4x)`. -/
theorem half_form_better_iff (Tb Ta x : ℝ) :
    (Tb + 8 * x ^ 2 + 2 * Ta < Tb + 2 * x + Ta ↔ 8 * x ^ 2 + Ta < 2 * x) ∧
      (8 * x ^ 2 + Ta < 2 * x ↔ Ta < 2 * x * (1 - 4 * x)) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- The form with `8x²` can be smaller only if `x < 1/4` and `T_after < 1/8`. -/
theorem half_form_better_imp {Ta x : ℝ} (hTa : 0 ≤ Ta) (hx : 0 ≤ x)
    (h : 8 * x ^ 2 + Ta < 2 * x) : x < 1 / 4 ∧ Ta < 1 / 8 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (x - 1 / 8)]

/-! ## Section 6 -/

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

private lemma noColl_succ' (N R : ℕ) : noColl N (R + 1) = noColl N R * (1 - (R : ℝ) / N) :=
  prod_range_succ _ _

private lemma noColl_eq_zero' {N R : ℕ} (hN : 0 < N) (h : N < R) : noColl N R = 0 := by
  refine prod_eq_zero (i := N) (mem_range.2 h) ?_
  rw [div_self (by exact_mod_cast hN.ne'), sub_self]

/-- `0 ≤ P(N, R) ≤ 1` (as in `ReadsCor`, where the lemma is private). -/
private lemma noColl_mem' {N : ℕ} (hN : 0 < N) (R : ℕ) : 0 ≤ noColl N R ∧ noColl N R ≤ 1 := by
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      rw [noColl_succ']
      constructor <;> nlinarith [ih.1, ih.2]
    · rw [noColl_eq_zero' hN (by omega)]
      norm_num

/-- `1 - P(N, R) ≤ R(R-1)/(2N)` (union bound; as in `ReadsCor`, where the lemma is private). -/
private lemma noColl_ge' {N : ℕ} (hN : 0 < N) (R : ℕ) :
    1 - (R : ℝ) * (R - 1) / (2 * N) ≤ noColl N R := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      have he : ((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) =
          (R : ℝ) * (R - 1) / (2 * N) + R / N := by
        field_simp
        push_cast
        ring
      rw [noColl_succ', he]
      nlinarith [(noColl_mem' hN R).2]
    · rw [noColl_eq_zero' hN (by omega), sub_nonpos, le_div_iff₀ (by positivity)]
      have : (N : ℝ) ≤ R := by exact_mod_cast h
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      nlinarith

/-- **`rem:reads-tight`, `e = 1`.** If the bound of `lem:repro-reads` with `e = 1` holds for
`collide` with some `S`, then `S ≥ |X₁| (p₀ - p₁)²/4`. -/
theorem tight_e_one [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : |retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init| ≤
      2 * Real.sqrt (S / Fintype.card X₁)) :
    Fintype.card X₁ * (retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init) ^ 2 / 4 ≤ S := by
  rw [tight_prob_zero x₂ hinit, tight_prob_one x₂ hinit] at hS ⊢
  have hN : (0 : ℝ) < Fintype.card X₁ := by exact_mod_cast Fintype.card_pos
  set d := (1 - noColl (Fintype.card X₁) R * noColl (Fintype.card Y) R) -
    (1 - noColl (Fintype.card Y) R)
  have h2 : d ^ 2 ≤ 4 * (S / Fintype.card X₁) :=
    calc d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      _ ≤ (2 * Real.sqrt (S / Fintype.card X₁)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hS 2
      _ = 4 * (S / Fintype.card X₁) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hS0 hN.le)]
        norm_num
  calc (Fintype.card X₁ : ℝ) * d ^ 2 / 4 ≤ Fintype.card X₁ * (4 * (S / Fintype.card X₁)) / 4 := by
        gcongr
    _ = S := by field_simp

/-- **`rem:reads-tight`, `e = 1`: the forced value is only of order `R²(R-1)²/(16|X₁|)`.**
`|X₁| (p₀ - p₁)²/4 ≤ R²(R-1)²/(16|X₁|)`. -/
theorem tight_e_one_le [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    Fintype.card X₁ * (retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init) ^ 2 / 4 ≤
      (R : ℝ) ^ 2 * (R - 1) ^ 2 / (16 * Fintype.card X₁) := by
  rw [tight_prob_zero x₂ hinit, tight_prob_one x₂ hinit]
  have hN : (0 : ℝ) < Fintype.card X₁ := by exact_mod_cast Fintype.card_pos
  obtain ⟨ha0, ha1⟩ := noColl_mem' (Fintype.card_pos (α := X₁)) R
  obtain ⟨hb0, hb1⟩ := noColl_mem' (Fintype.card_pos (α := Y)) R
  have hge := noColl_ge' (Fintype.card_pos (α := X₁)) R
  set a := noColl (Fintype.card X₁) R
  set b := noColl (Fintype.card Y) R
  set σ := (R : ℝ) * (R - 1) / (2 * Fintype.card X₁)
  have hd : (1 - a * b) - (1 - b) = b * (1 - a) := by ring
  have h1 : (b * (1 - a)) ^ 2 ≤ σ ^ 2 :=
    calc (b * (1 - a)) ^ 2 = b ^ 2 * (1 - a) ^ 2 := by ring
      _ ≤ 1 * σ ^ 2 := mul_le_mul (by nlinarith)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) zero_le_one
      _ = σ ^ 2 := one_mul _
  rw [hd]
  calc (Fintype.card X₁ : ℝ) * (b * (1 - a)) ^ 2 / 4 ≤ Fintype.card X₁ * σ ^ 2 / 4 := by
        gcongr
    _ = (R : ℝ) ^ 2 * (R - 1) ^ 2 / (16 * Fintype.card X₁) := by
        simp only [σ]
        field_simp
        ring

/-- After `cor:reads-attempts`: for `s, t ≥ 2` the sum of the corollary exceeds the count
`s t q + s t (t-1)/2` of a single execution. -/
theorem attempts_vs_single {s t q : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (s * t * q + s * t * (t - 1) / 2 : ℝ) < s * t * q + (2 * s - 1) * t * (t - 1) / 2 := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < s - 1) (by linarith : (0 : ℝ) < t))
    (by linarith : (0 : ℝ) < t - 1)]

/-- After `cor:reads-attempts`: for `t = 1` the sum is `s q`. -/
theorem attempts_t_one (s q : ℕ) :
    (s * 1 * q + (2 * s - 1) * 1 * (1 - 1) / 2 : ℝ) = s * q := by
  ring

/-- After `cor:reads-attempts`: for `s = 1` the sum is the count `t q + t(t-1)/2` of
`rem:padding`. -/
theorem attempts_s_one (t q : ℕ) :
    (1 * t * q + (2 * 1 - 1) * t * (t - 1) / 2 : ℝ) = t * q + t * (t - 1) / 2 := by
  ring

omit [AddCommGroup Y] in
/-- **`rem:reads-limits`.** With at most `q` queries before every call, the count of the
`(j+1)`-th call is at most `q + j` (the note's `q + j - 1`), whatever the inputs; this is the count
of `rem:padding`, attained when all inputs coincide. -/
theorem kBound_same_input {R : ℕ} (A : RAdv X₁ X₂ Y E R) {q : ℕ} (hq : A.QBefore 0 q) :
    A.KBound 0 [] (fun j => q + j) := by
  suffices h : ∀ {r : ℕ} (B : RAdv X₁ X₂ Y E r) (k : ℕ) (prev : List X₂), B.QBefore k q →
      B.KBound k prev (fun j => q + (prev.length + j)) by
    simpa using h A 0 [] hq
  intro r B
  induction B with
  | unitary U next ih => exact fun k prev h1 => ih k prev h1
  | query next ih => exact fun k prev h1 => ih (k + 1) prev h1
  | meas f cont ih => exact fun k prev h1 o => ih o k prev (h1 o)
  | call msg cont ih =>
    intro k prev h1 ρ
    refine ⟨?_, fun x₁ y => ?_⟩
    · have h4 := List.count_le_length (a := msg ρ) (l := prev)
      have h5 := h1.1
      simp only [Fin.val_zero, add_zero]
      omega
    · have h6 := ih _ _ _ k (msg ρ :: prev) (h1.2 ρ x₁ y)
      convert h6 using 1
      funext j
      simp only [Fin.tail, Fin.val_succ, List.length_cons]
      omega
  | done accept => exact fun _ _ _ => trivial

end ShrincsSecurity.ReproNote.Remarks
