module

public import ShrincsSecurity.ReproNote.Remarks
public import ShrincsSecurity.ReproNote.Sets

/-!
# Reprogramming note: the remaining remark-level statements

Source: `Reprogramming-note/paper/sections/` (version of 2026-12-08). Gaps recorded in
`DEVIATIONS.md` §8.2, §8.5 and §8.6.

* **Section 2, `Hd⁻¹`** (`fourier_inv_conjTranspose`, `hd`, `hd_conjTranspose`, `hd_mul_hd`,
  `hd_inv`, `hd_mem_unitaryGroup`, `star_fEntry_hadamard`): `Quantum.fourierMatrix` has the
  two-sided inverse `Fᴴ`; on `{0,1}ⁿ`, with the rows relabelled by `a ↦ χ_a`, the Hadamard matrix
  satisfies `Hdᴴ = Hd` and `Hd Hd = 1`, so `Hd⁻¹ = Hd` and the entry `star (fEntry χ v)` used by
  `Fourier.fpoQuery` for `Hd⁻¹` is the entry of `Hd`.
* **Section 5, after `cor:repro-half`** (`hop_of_sandwich`, `hop_chain_mono`, `foldr_hops`,
  `hop_chain_of_mono`): a hop through a reduction that only sandwiches the two success
  probabilities, and a sequence of hops each bounding `Succⁱ` by an increasing function `fᵢ` of
  `Succⁱ⁺¹` gives `Succ⁰ ≤ f₀ (⋯ (f_{n-1} b))`; `Remarks.hop_chain` is the special case.
* **Section 6, `rem:reads-tight`, `e = 1`** (`tight_gap`, `tight_gap_pos`, `tight_e_one_pos`,
  `tight_e_one_ge`): for `2 ≤ R ≤ |Y|` the gap `p₀ - p₁` is positive, so every admissible `S` is
  positive, and `|X₁| (p₀ - p₁)²/4` is at least `R²(R-1)²/(16|X₁|)` times
  `(1 - R(R-1)/(4|X₁|))² (1 - R(R-1)/(2|Y|))²` (the upper bound is `Remarks.tight_e_one_le`).
* **Section 6, `rem:reads-limits`** (removed from the current note, DEVIATIONS §8.5)
  (`withQueries`, `collide_kBound_iff`, `same_input_attains`):
  `q` queries followed by `R` calls on one input has the counts exactly `q + j`.
* **Section 6, after `cor:reads-attempts`** (paragraph removed from the current note, DEVIATIONS
  §8.5) (`line`, `line_kBound_iff`, `exec_kBound_iff`, `cnt`,
  `execL`, `attempts_attain`, `attempts_attain_prog`, `attempts_single_lt`, `attempts_fixed`): an
  execution is the list of inputs of its calls, run as a straight-line program; every index
  attains `q + min(t - 1, j)` in some execution with `s` groups of sizes in `[1, t]`, a single
  execution has count sum at most `s t q + s t (t-1)/2`, and with groups of fixed size `t` the
  first call of the second group has count `q`.
* **Section 7, `rem:abelian`** (`addPerm`, `xorPerm`, `addByXor`, `xorByAdd`, `suncompute_eq_symm`,
  `addByXor_unitary`, `xorByAdd_unitary`, `addByXor_mulVec`, `xorByAdd_mulVec`): each step of the
  two-query simulations is a permutation of the computational basis, so the simulation is the
  unitary `Quantum.basisMatrix` of the composite permutation; the uncomputation of the addition
  query is the addition query conjugated by the negation; and on every state `ψ ⊗ |0⟩` the
  simulation acts as the target oracle, `U_sim (ψ ⊗ |0⟩) = (U ψ) ⊗ |0⟩`.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.RemarksMore

open Finset Matrix Quantum
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.ReadsCor
open ShrincsSecurity.ReproNote.Sets

/-! ## Section 2: `Hd⁻¹` is the conjugate transpose, and `Hd` itself on `{0,1}ⁿ` -/

/-- **`Hd⁻¹` is the conjugate transpose.** For every finite abelian group `Y`, the Fourier
transform `F = Quantum.fourierMatrix Y` (from `ℂ^Y` to `ℂ^Ŷ`) has the two-sided inverse `Fᴴ`. -/
theorem fourier_inv_conjTranspose (Y : Type*) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    (fourierMatrix Y)ᴴ * fourierMatrix Y = 1 ∧ fourierMatrix Y * (fourierMatrix Y)ᴴ = 1 :=
  ⟨conjTranspose_fourierMatrix_mul Y, fourierMatrix_mul_conjTranspose Y⟩

/-- The Hadamard transform `Hd` of `{0,1}ⁿ`: `Quantum.fourierMatrix` with the rows relabelled by
`a ↦ χ_a = (-1)^{a·(·)}`. -/
noncomputable def hd (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (fourierMatrix (Fin n → ZMod 2)).submatrix hadamardChar id

theorem hd_apply {n : ℕ} (a v : Fin n → ZMod 2) :
    hd n a v = ((Real.sqrt (2 ^ n))⁻¹ : ℝ) * (-1 : ℂ) ^ (dot a v).val :=
  fourierMatrix_hadamard a v

theorem dot_comm {n : ℕ} (a v : Fin n → ZMod 2) : dot a v = dot v a := by
  simp only [dot, mul_comm]

/-- `Hd` is symmetric. -/
theorem hd_transpose (n : ℕ) : (hd n)ᵀ = hd n := by
  ext a v
  rw [transpose_apply, hd_apply, hd_apply, dot_comm]

/-- `Hd` has real entries: the entry used by `Fourier.fpoQuery` for `Hd⁻¹`, `star (fEntry χ_a v)`,
is the entry `fEntry χ_a v` of `Hd`. -/
theorem star_fEntry_hadamard {n : ℕ} (a v : Fin n → ZMod 2) :
    star (fEntry (hadamardChar a) v) = fEntry (hadamardChar a) v := by
  change star (fourierMatrix _ (hadamardChar a) v) = fourierMatrix _ (hadamardChar a) v
  rw [fourierMatrix_hadamard, star_mul', star_pow, star_neg, star_one, Complex.star_def,
    Complex.conj_ofReal]

/-- **`Hdᴴ = Hd` on `{0,1}ⁿ`.** -/
theorem hd_conjTranspose (n : ℕ) : (hd n)ᴴ = hd n := by
  ext a v
  rw [conjTranspose_apply]
  change star (fEntry (hadamardChar v) a) = fEntry (hadamardChar a) v
  rw [star_fEntry_hadamard]
  change hd n v a = hd n a v
  rw [hd_apply, hd_apply, dot_comm]

/-- `Hdᴴ Hd = 1`. -/
theorem hd_conjTranspose_mul (n : ℕ) : (hd n)ᴴ * hd n = 1 := by
  unfold hd
  rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ (hadamardChar_bijective n),
    conjTranspose_fourierMatrix_mul, submatrix_id_id]

/-- **`Hd Hd = 1` on `{0,1}ⁿ`.** -/
theorem hd_mul_hd (n : ℕ) : hd n * hd n = 1 := by
  simpa only [hd_conjTranspose] using hd_conjTranspose_mul n

/-- **`Hd⁻¹ = Hdᴴ = Hd` on `{0,1}ⁿ`.** -/
theorem hd_inv (n : ℕ) : (hd n)⁻¹ = (hd n)ᴴ ∧ (hd n)⁻¹ = hd n := by
  have h : (hd n)⁻¹ = hd n := inv_eq_left_inv (hd_mul_hd n)
  exact ⟨h.trans (hd_conjTranspose n).symm, h⟩

/-- `Hd` is unitary. -/
theorem hd_mem_unitaryGroup (n : ℕ) : hd n ∈ unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact hd_conjTranspose_mul n

/-! ## Section 5, after `cor:repro-half`: hops by increasing functions -/

/-- **A hop through a reduction.** If `Succⁱ ≤ p₀`, `p₁ ≤ Succⁱ⁺¹` and `p₀ ≤ g p₁` for an
increasing `g`, then `Succⁱ ≤ g Succⁱ⁺¹`. -/
theorem hop_of_sandwich {g : ℝ → ℝ} (hg : Monotone g) {si si₁ p₀ p₁ : ℝ} (h₀ : si ≤ p₀)
    (h₁ : p₁ ≤ si₁) (h : p₀ ≤ g p₁) : si ≤ g si₁ :=
  h₀.trans (h.trans (hg h₁))

/-- The instance of `cor:repro-half`: `g x = 2x + 8S/|X₁|`. -/
theorem hop_of_sandwich_half {si si₁ p₀ p₁ K : ℝ} (h₀ : si ≤ p₀) (h₁ : p₁ ≤ si₁)
    (h : p₀ ≤ 2 * p₁ + K) : si ≤ 2 * si₁ + K :=
  hop_of_sandwich (g := fun x => 2 * x + K) (fun _ _ hxy => by linarith) h₀ h₁ h

/-- **A sequence of game hops with increasing functions.** If every hop `i < n` bounds `Succⁱ` by
an increasing function `fᵢ` of `Succⁱ⁺¹`, and `Succⁿ ≤ b`, then
`Succ⁰ ≤ f₀ (f₁ (⋯ (f_{n-1} b)))`. -/
theorem hop_chain_mono {n : ℕ} {s : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {b : ℝ}
    (hmono : ∀ i < n, Monotone (f i)) (hhop : ∀ i < n, s i ≤ f i (s (i + 1)))
    (hlast : s n ≤ b) : s 0 ≤ (List.range n).foldr f b := by
  have key : ∀ m, m ≤ n → s (n - m) ≤ (List.range' (n - m) m).foldr f b := by
    intro m
    induction m with
    | zero => intro _; simpa using hlast
    | succ m ih =>
      intro hm
      have e : n - m = n - (m + 1) + 1 := by omega
      rw [List.range'_succ, List.foldr_cons, ← e]
      have h1 := hhop (n - (m + 1)) (by omega)
      rw [← e] at h1
      exact h1.trans (hmono _ (by omega) (ih (by omega)))
  simpa [List.range_eq_range'] using key n le_rfl

/-- `hop_chain_mono` with hops `x ↦ x + tᵢ`, except one hop `x ↦ 2x + K`: the composite at `0`
is `∑_{i<h} tᵢ + K + 2 ∑_{h<i<n} tᵢ`, so `Remarks.hop_chain` is the special case. -/
theorem foldr_hops {n h : ℕ} (hh : h < n) (t : ℕ → ℝ) (K : ℝ) :
    (List.range n).foldr (fun i x => if i = h then 2 * x + K else x + t i) 0 =
      (∑ i ∈ range h, t i) + K + 2 * ∑ i ∈ Ico (h + 1) n, t i := by
  set F : ℕ → ℝ → ℝ := fun i x => if i = h then 2 * x + K else x + t i
  have after : ∀ m, h + 1 + m ≤ n →
      (List.range' (n - m) m).foldr F 0 = ∑ i ∈ Ico (n - m) n, t i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have e : n - m = n - (m + 1) + 1 := by omega
      rw [List.range'_succ, List.foldr_cons, ← e, ih (by omega),
        sum_eq_sum_Ico_succ_bot (by omega : n - (m + 1) < n), ← e]
      simp only [F, show n - (m + 1) ≠ h by omega, ↓reduceIte]
      ring
  have before : ∀ m, m ≤ h →
      (List.range' (h - m) (n - (h - m))).foldr F 0 =
        (∑ i ∈ Ico (h - m) h, t i) + K + 2 * ∑ i ∈ Ico (h + 1) n, t i := by
    intro m
    induction m with
    | zero =>
      intro _
      have ha := after (n - (h + 1)) (by omega)
      rw [show n - (n - (h + 1)) = h + 1 by omega] at ha
      rw [Nat.sub_zero, show n - h = (n - (h + 1)) + 1 by omega, List.range'_succ,
        List.foldr_cons, ha]
      simp only [F, ↓reduceIte, Ico_self, sum_empty]
      ring
    | succ m ih =>
      intro hm
      have e : h - m = h - (m + 1) + 1 := by omega
      rw [show n - (h - (m + 1)) = (n - (h - m)) + 1 by omega, List.range'_succ,
        List.foldr_cons, ← e, ih (by omega),
        sum_eq_sum_Ico_succ_bot (by omega : h - (m + 1) < h), ← e]
      simp only [F, show h - (m + 1) ≠ h by omega, ↓reduceIte]
      ring
  have := before h le_rfl
  rw [Nat.sub_self, Nat.sub_zero, ← range_eq_Ico] at this
  rw [List.range_eq_range']
  exact this

/-- `Remarks.hop_chain` recovered from `hop_chain_mono` (without the hypothesis `tᵢ ≥ 0`). -/
theorem hop_chain_of_mono {n h : ℕ} (hh : h < n) {s t : ℕ → ℝ} {K : ℝ}
    (hadd : ∀ i < n, i ≠ h → s i ≤ s (i + 1) + t i) (hhalf : s h ≤ 2 * s (h + 1) + K)
    (hlast : s n = 0) :
    s 0 ≤ (∑ i ∈ range h, t i) + K + 2 * ∑ i ∈ Ico (h + 1) n, t i := by
  rw [← foldr_hops hh t K]
  refine hop_chain_mono (fun i _ x y hxy => ?_) (fun i hi => ?_) hlast.le
  · by_cases hi : i = h
    · simp only [hi, ↓reduceIte]
      linarith
    · simp only [hi, ↓reduceIte]
      linarith
  · by_cases hi' : i = h
    · subst hi'
      simpa using hhalf
    · simpa [hi'] using hadd i hi hi'

/-! ## Section 6, `rem:reads-tight`: the `e = 1` sentence -/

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

/-- `1 - P(N, R) ≤ R(R-1)/(2N)` (as in `ReadsCor`, where the lemma is private). -/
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

/-- `P(N, R) ≤ 1 - σ + σ²/2` with `σ = R(R-1)/(2N)` (as in `ReadsCor`, where it is private). -/
private lemma noColl_le' {N : ℕ} (hN : 0 < N) (R : ℕ) :
    noColl N R ≤ 1 - (R : ℝ) * (R - 1) / (2 * N) + ((R : ℝ) * (R - 1) / (2 * N)) ^ 2 / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      have hσ : 0 ≤ (R : ℝ) * (R - 1) / (2 * N) := by
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ R := by exact_mod_cast h0
          apply div_nonneg <;> nlinarith
      have he : ((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) =
          (R : ℝ) * (R - 1) / (2 * N) + R / N := by
        field_simp
        push_cast
        ring
      rw [noColl_succ', he]
      set S := (R : ℝ) * (R - 1) / (2 * N)
      set x := (R : ℝ) / N
      have h3 : noColl N R * (1 - x) ≤ (1 - S + S ^ 2 / 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hσ hσ) h2]
    · rw [noColl_eq_zero' hN (by omega)]
      nlinarith [sq_nonneg (((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) - 1)]

/-- `P(N, R) > 0` for `R ≤ N`. -/
private lemma noColl_pos {N R : ℕ} (hN : 0 < N) (h : R ≤ N) : 0 < noColl N R := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine prod_pos fun i hi => ?_
  have hi' : (i : ℝ) < N := by exact_mod_cast (mem_range.1 hi).trans_le h
  rw [sub_pos, div_lt_one hN']
  exact hi'

/-- `P(N, R) < 1` for `R ≥ 2`. -/
private lemma noColl_lt_one {N R : ℕ} (hN : 0 < N) (h : 2 ≤ R) : noColl N R < 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have anti : ∀ m, noColl N (m + 1) ≤ noColl N m := by
    intro m
    rcases lt_or_ge m N with hm | hm
    · have h1 : (m : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hm.le)
      have h2 : 0 ≤ (m : ℝ) / N := by positivity
      rw [noColl_succ']
      nlinarith [(noColl_mem' hN m).1]
    · rw [noColl_eq_zero' hN (by omega)]
      exact (noColl_mem' hN m).1
  have h2 : noColl N 2 < 1 := by
    rw [noColl_succ', noColl_succ']
    simp only [noColl, range_zero, prod_empty, Nat.cast_zero, zero_div, sub_zero, one_mul,
      Nat.cast_one]
    have : (0 : ℝ) < 1 / N := by positivity
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => exact h2
  | succ m ih => exact (anti _).trans_lt (ih (by omega))

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

section Tight

variable [AddCommGroup Y]

/-- The gap `p₀ - p₁` of `collide` is `P(|Y|, R) (1 - P(|X₁|, R))`. -/
theorem tight_gap [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init =
      noColl (Fintype.card Y) R * (1 - noColl (Fintype.card X₁) R) := by
  rw [tight_prob_zero x₂ hinit, tight_prob_one x₂ hinit]
  ring

/-- **`rem:reads-tight`, `e = 1`: the gap is non-zero.** For `2 ≤ R ≤ |Y|`, `p₀ - p₁ > 0`. -/
theorem tight_gap_pos [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) (hR : 2 ≤ R)
    (hRY : R ≤ Fintype.card Y) :
    0 < retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init := by
  rw [tight_gap x₂ hinit]
  exact mul_pos (noColl_pos Fintype.card_pos hRY)
    (sub_pos.2 (noColl_lt_one Fintype.card_pos hR))

/-- **`rem:reads-tight`, `e = 1`: "the charge cannot be zero".** For `2 ≤ R ≤ |Y|`, every `S` for
which the bound of `lem:repro-reads` with `e = 1` holds for `collide` is positive. -/
theorem tight_e_one_pos [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) (hR : 2 ≤ R)
    (hRY : R ≤ Fintype.card Y) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : |retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init| ≤
      2 * Real.sqrt (S / Fintype.card X₁)) :
    0 < S := by
  have h := Remarks.tight_e_one x₂ hinit hS0 hS
  have hg := tight_gap_pos x₂ hinit hR hRY
  have hN : (0 : ℝ) < Fintype.card X₁ := by exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by positivity) h

/-- **`rem:reads-tight`, `e = 1`: the forced value is of order `R²(R-1)²/(16|X₁|)`.** If
`R(R-1) ≤ 4|X₁|` and `R(R-1) ≤ 2|Y|`, then
`R²(R-1)²/(16|X₁|) (1 - R(R-1)/(4|X₁|))² (1 - R(R-1)/(2|Y|))² ≤ |X₁| (p₀ - p₁)²/4`
(the upper bound `≤ R²(R-1)²/(16|X₁|)` is `Remarks.tight_e_one_le`). -/
theorem tight_e_one_ge [Nonempty X₁] [Nonempty X₂] {R : ℕ} (x₂ : X₂)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1)
    (h₁ : (R : ℝ) * (R - 1) ≤ 4 * Fintype.card X₁) (hY : (R : ℝ) * (R - 1) ≤ 2 * Fintype.card Y) :
    (R : ℝ) ^ 2 * (R - 1) ^ 2 / (16 * Fintype.card X₁) *
        (1 - R * (R - 1) / (4 * Fintype.card X₁)) ^ 2 *
        (1 - R * (R - 1) / (2 * Fintype.card Y)) ^ 2 ≤
      Fintype.card X₁ * (retProb false (collide (fun _ => x₂) R []) init -
        retProb true (collide (fun _ => x₂) R []) init) ^ 2 / 4 := by
  rw [tight_gap x₂ hinit]
  have hN : (0 : ℝ) < Fintype.card X₁ := by exact_mod_cast Fintype.card_pos
  have hNY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have ha := noColl_le' (Fintype.card_pos (α := X₁)) R
  have hb := noColl_ge' (Fintype.card_pos (α := Y)) R
  set a := noColl (Fintype.card X₁) R
  set b := noColl (Fintype.card Y) R
  set N := (Fintype.card X₁ : ℝ)
  set M := (Fintype.card Y : ℝ)
  set s := (R : ℝ) * (R - 1)
  have hs : 0 ≤ s := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · simp [s, h0]
    · have : (1 : ℝ) ≤ R := by exact_mod_cast h0
      exact mul_nonneg (by linarith) (by linarith)
  set σ := s / (2 * N)
  have hσ0 : 0 ≤ σ := by positivity
  have hσ2 : σ ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hτ : 0 ≤ 1 - s / (2 * M) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hY
  have hc : 0 ≤ σ * (1 - σ / 2) := mul_nonneg hσ0 (by linarith)
  have hgap : (1 - s / (2 * M)) * (σ * (1 - σ / 2)) ≤ b * (1 - a) := by
    have h1 : σ * (1 - σ / 2) ≤ 1 - a := by nlinarith
    calc (1 - s / (2 * M)) * (σ * (1 - σ / 2)) ≤ b * (σ * (1 - σ / 2)) :=
          mul_le_mul_of_nonneg_right hb hc
      _ ≤ b * (1 - a) := mul_le_mul_of_nonneg_left h1 (hτ.trans hb)
  have hsq : ((1 - s / (2 * M)) * (σ * (1 - σ / 2))) ^ 2 ≤ (b * (1 - a)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hτ hc) hgap 2
  have eq : s ^ 2 / (16 * N) * (1 - s / (4 * N)) ^ 2 * (1 - s / (2 * M)) ^ 2 =
      N * ((1 - s / (2 * M)) * (σ * (1 - σ / 2))) ^ 2 / 4 := by
    simp only [σ]
    field_simp
    ring
  calc (R : ℝ) ^ 2 * (R - 1) ^ 2 / (16 * N) * (1 - s / (4 * N)) ^ 2 * (1 - s / (2 * M)) ^ 2
      = s ^ 2 / (16 * N) * (1 - s / (4 * N)) ^ 2 * (1 - s / (2 * M)) ^ 2 := by
        simp only [s]; ring
    _ = N * ((1 - s / (2 * M)) * (σ * (1 - σ / 2))) ^ 2 / 4 := eq
    _ ≤ N * (b * (1 - a)) ^ 2 / 4 := by gcongr

end Tight

/-! ## Section 7, `rem:abelian`: the two-query simulations as unitaries -/

section Simulations

/-- A vector `ψ` on the oracle registers, with the fresh register at `0`: `ψ ⊗ |0⟩`. -/
def ext0 {A F : Type*} [DecidableEq F] [Zero F] (ψ : A → ℂ) : A × F → ℂ :=
  fun p => if p.2 = 0 then ψ p.1 else 0

/-- The basis matrix of a permutation acts by `v ↦ v ∘ e⁻¹`. -/
theorem basisMatrix_equiv_mulVec {A : Type*} [Fintype A] [DecidableEq A] (e : Equiv.Perm A)
    (v : A → ℂ) (b : A) : (basisMatrix e *ᵥ v) b = v (e.symm b) := by
  rw [mulVec, dotProduct, sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    have hb : b ≠ e a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
    rw [basisMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hb, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

/-- **A basis permutation that acts as `σ` on the states with fresh register `0` agrees with `σ` on
the whole subspace `ψ ⊗ |0⟩`.** -/
theorem sim_mulVec {A F : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] [Zero F]
    (e : Equiv.Perm (A × F)) (σ : Equiv.Perm A) (h : ∀ a, e (a, 0) = (σ a, 0)) (ψ : A → ℂ) :
    basisMatrix e *ᵥ ext0 ψ = ext0 (basisMatrix σ *ᵥ ψ) := by
  funext p
  rw [basisMatrix_equiv_mulVec]
  obtain ⟨a, f⟩ := p
  unfold ext0
  by_cases hf : f = 0
  · subst hf
    have he : e.symm (a, 0) = (σ.symm a, 0) := by
      rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
    simp [he, basisMatrix_equiv_mulVec]
  · have hne : (e.symm (a, f)).2 ≠ 0 := by
      intro h0
      have h1 := h (e.symm (a, f)).1
      rw [show ((e.symm (a, f)).1, (0 : F)) = e.symm (a, f) from Prod.ext rfl h0.symm,
        Equiv.apply_symm_apply] at h1
      exact hf (congrArg Prod.snd h1)
    simp [hne, hf]

variable {X : Type*} {N n : ℕ}

private lemma zmod2_add_add_self (a b : ZMod 2) : a + b + b = a := by
  revert a b
  decide

private lemma add_add_self_bits (z c : Fin n → ZMod 2) : z + c + c = z :=
  funext fun i => zmod2_add_add_self (z i) (c i)

private lemma bits_add_self (c : Fin n → ZMod 2) : c + c = 0 := by
  simpa using add_add_self_bits 0 c

/-- The addition oracle `(x, y) ↦ (x, y + H x)` as a permutation of the basis. -/
def addPerm (H : X → ZMod N) : Equiv.Perm (X × ZMod N) where
  toFun := addOracle H
  invFun p := (p.1, p.2 - H p.1)
  left_inv p := by simp [addOracle]
  right_inv p := by simp [addOracle]

/-- The XOR oracle `(x, z) ↦ (x, z ⊕ enc (H x))` as a permutation of the basis. -/
def xorPerm (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) :
    Equiv.Perm (X × (Fin n → ZMod 2)) where
  toFun := xorOracle H enc
  invFun := xorOracle H enc
  left_inv p := by simp [xorOracle, add_add_self_bits]
  right_inv p := by simp [xorOracle, add_add_self_bits]

/-! ### The addition oracle by two XOR queries, on `((x, y), z)`, `z` the fresh register -/

/-- Steps 1 and 3: the XOR query on `(x, z)`. -/
def sxor (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) :
    Equiv.Perm ((X × ZMod N) × (Fin n → ZMod 2)) where
  toFun p := (p.1, (xorOracle H enc (p.1.1, p.2)).2)
  invFun p := (p.1, (xorOracle H enc (p.1.1, p.2)).2)
  left_inv p := by simp [xorOracle, add_add_self_bits]
  right_inv p := by simp [xorOracle, add_add_self_bits]

/-- Step 2: add `dec z` to `y`. -/
def saddDec (dec : (Fin n → ZMod 2) → ZMod N) :
    Equiv.Perm ((X × ZMod N) × (Fin n → ZMod 2)) where
  toFun p := ((p.1.1, p.1.2 + dec p.2), p.2)
  invFun p := ((p.1.1, p.1.2 - dec p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The simulation: XOR query, add `dec z` to `y`, XOR query. -/
def addByXor (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) (dec : (Fin n → ZMod 2) → ZMod N) :
    Equiv.Perm ((X × ZMod N) × (Fin n → ZMod 2)) :=
  ((sxor H enc).trans (saddDec dec)).trans (sxor H enc)

/-- On the basis states with fresh register `0` the simulation is the addition oracle. -/
theorem addByXor_apply_zero (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (dec : (Fin n → ZMod 2) → ZMod N) (hdec : ∀ v, dec (enc v) = v) (p : X × ZMod N) :
    addByXor H enc dec (p, 0) = (addPerm H p, 0) := by
  simp [addByXor, sxor, saddDec, addPerm, addOracle, xorOracle, hdec, bits_add_self]

variable [Fintype X] [DecidableEq X] [NeZero N]

/-- **The addition oracle by two XOR queries, as a unitary.** The basis matrix of the simulation
is the product of the basis matrices of its three steps, each a basis permutation, so it is
unitary. -/
theorem addByXor_unitary (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (dec : (Fin n → ZMod 2) → ZMod N) :
    basisMatrix (addByXor H enc dec) =
        basisMatrix (sxor H enc) * basisMatrix (saddDec dec) * basisMatrix (sxor H enc) ∧
      basisMatrix (sxor H enc) ∈ unitaryGroup ((X × ZMod N) × (Fin n → ZMod 2)) ℂ ∧
      basisMatrix (saddDec (X := X) dec) ∈ unitaryGroup ((X × ZMod N) × (Fin n → ZMod 2)) ℂ ∧
      basisMatrix (addByXor H enc dec) ∈ unitaryGroup ((X × ZMod N) × (Fin n → ZMod 2)) ℂ := by
  refine ⟨?_, basisMatrix_perm_mem_unitaryGroup _, basisMatrix_perm_mem_unitaryGroup _,
    basisMatrix_perm_mem_unitaryGroup _⟩
  rw [addByXor, Equiv.coe_trans, Equiv.coe_trans, basisMatrix_comp, basisMatrix_comp,
    Matrix.mul_assoc]

/-- **The addition oracle by two XOR queries agrees with the addition oracle on all of the space
with the fresh register at `0`:** `U_sim (ψ ⊗ |0⟩) = (U_add ψ) ⊗ |0⟩` for every `ψ`. -/
theorem addByXor_mulVec (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (dec : (Fin n → ZMod 2) → ZMod N) (hdec : ∀ v, dec (enc v) = v) (ψ : X × ZMod N → ℂ) :
    basisMatrix (addByXor H enc dec) *ᵥ ext0 ψ = ext0 (basisMatrix (addPerm H) *ᵥ ψ) :=
  sim_mulVec _ _ (addByXor_apply_zero H enc dec hdec) ψ

omit [Fintype X] [DecidableEq X] [NeZero N]

/-! ### The XOR oracle by two addition queries, on `((x, z), w)`, `w` the fresh register -/

/-- Step 1: the addition query on `(x, w)`. -/
def sadd (H : X → ZMod N) : Equiv.Perm ((X × (Fin n → ZMod 2)) × ZMod N) where
  toFun p := (p.1, (addOracle H (p.1.1, p.2)).2)
  invFun p := (p.1, p.2 - H p.1.1)
  left_inv p := by simp [addOracle]
  right_inv p := by simp [addOracle]

/-- Step 2: XOR `enc w` into `z`. -/
def sxorEnc (enc : ZMod N → Fin n → ZMod 2) :
    Equiv.Perm ((X × (Fin n → ZMod 2)) × ZMod N) where
  toFun p := ((p.1.1, p.1.2 + enc p.2), p.2)
  invFun p := ((p.1.1, p.1.2 + enc p.2), p.2)
  left_inv p := by simp [add_add_self_bits]
  right_inv p := by simp [add_add_self_bits]

/-- The negation `|w⟩ ↦ |-w⟩` of the fresh register. -/
def sneg : Equiv.Perm ((X × (Fin n → ZMod 2)) × ZMod N) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Step 3, the uncomputation: the addition query conjugated by the negation. -/
def suncompute (H : X → ZMod N) : Equiv.Perm ((X × (Fin n → ZMod 2)) × ZMod N) :=
  (sneg.trans (sadd H)).trans sneg

/-- **The inverse of the addition query is the addition query conjugated by the negation.** -/
theorem suncompute_eq_symm (H : X → ZMod N) : suncompute (n := n) H = (sadd H).symm := by
  refine Equiv.ext fun p => Prod.ext rfl ?_
  simp only [suncompute, sneg, sadd, addOracle, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  abel

/-- The simulation: addition query, XOR `enc w` into `z`, inverse addition query. -/
def xorByAdd (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) :
    Equiv.Perm ((X × (Fin n → ZMod 2)) × ZMod N) :=
  ((sadd H).trans (sxorEnc enc)).trans (suncompute H)

/-- On the basis states with fresh register `0` the simulation is the XOR oracle. -/
theorem xorByAdd_apply_zero (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (p : X × (Fin n → ZMod 2)) : xorByAdd H enc (p, 0) = (xorPerm H enc p, 0) := by
  simp [xorByAdd, suncompute, sadd, sxorEnc, sneg, xorPerm, addOracle, xorOracle]

variable [Fintype X] [DecidableEq X] [NeZero N]

/-- **The XOR oracle by two addition queries, as a unitary.** The basis matrix of the simulation
is the product of the basis matrices of its steps (the third is the negation, the addition query,
the negation), each a basis permutation, so it is unitary. -/
theorem xorByAdd_unitary (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) :
    basisMatrix (xorByAdd H enc) =
        basisMatrix (sneg (X := X) (n := n) (N := N)) * basisMatrix (sadd H) *
          basisMatrix (sneg (X := X) (n := n) (N := N)) * basisMatrix (sxorEnc enc) *
          basisMatrix (sadd H) ∧
      basisMatrix (sadd (n := n) H) ∈ unitaryGroup ((X × (Fin n → ZMod 2)) × ZMod N) ℂ ∧
      basisMatrix (sxorEnc (X := X) enc) ∈ unitaryGroup ((X × (Fin n → ZMod 2)) × ZMod N) ℂ ∧
      basisMatrix (sneg (X := X) (n := n) (N := N)) ∈
        unitaryGroup ((X × (Fin n → ZMod 2)) × ZMod N) ℂ ∧
      basisMatrix (xorByAdd H enc) ∈ unitaryGroup ((X × (Fin n → ZMod 2)) × ZMod N) ℂ := by
  refine ⟨?_, basisMatrix_perm_mem_unitaryGroup _, basisMatrix_perm_mem_unitaryGroup _,
    basisMatrix_perm_mem_unitaryGroup _, basisMatrix_perm_mem_unitaryGroup _⟩
  rw [xorByAdd, suncompute, Equiv.coe_trans, Equiv.coe_trans, Equiv.coe_trans, Equiv.coe_trans,
    basisMatrix_comp, basisMatrix_comp, basisMatrix_comp, basisMatrix_comp]
  simp only [Matrix.mul_assoc]

/-- **The XOR oracle by two addition queries agrees with the XOR oracle on all of the space with
the fresh register at `0`:** `U_sim (ψ ⊗ |0⟩) = (U_xor ψ) ⊗ |0⟩` for every `ψ`. -/
theorem xorByAdd_mulVec (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (ψ : X × (Fin n → ZMod 2) → ℂ) :
    basisMatrix (xorByAdd H enc) *ᵥ ext0 ψ = ext0 (basisMatrix (xorPerm H enc) *ᵥ ψ) :=
  sim_mulVec _ _ (xorByAdd_apply_zero H enc) ψ

end Simulations

/-! ## Section 6, `rem:reads-limits`: the count `q + j - 1` is attained when all inputs coincide -/

section Counts

/-- `q` queries, then `A`. -/
def withQueries {r : ℕ} (A : RAdv X₁ X₂ Y E r) : ℕ → RAdv X₁ X₂ Y E r
  | 0 => A
  | q + 1 => .query (withQueries A q)

theorem withQueries_kBound {r : ℕ} (A : RAdv X₁ X₂ Y E r) (q : ℕ) :
    ∀ (k : ℕ) (prev : List X₂) (qh : Fin r → ℕ),
      (withQueries A q).KBound k prev qh ↔ A.KBound (k + q) prev qh := by
  induction q with
  | zero => intro k prev qh; rfl
  | succ q ih =>
    intro k prev qh
    change (withQueries A q).KBound (k + 1) prev qh ↔ _
    rw [ih, show k + 1 + q = k + (q + 1) by omega]

theorem withQueries_qBefore {r : ℕ} (A : RAdv X₁ X₂ Y E r) (q : ℕ) :
    ∀ (k q' : ℕ), (withQueries A q).QBefore k q' ↔ A.QBefore (k + q) q' := by
  induction q with
  | zero => intro k q'; rfl
  | succ q ih =>
    intro k q'
    change (withQueries A q).QBefore (k + 1) q' ↔ _
    rw [ih, show k + 1 + q = k + (q + 1) by omega]

variable [AddCommGroup Y]

omit [AddCommGroup Y] in
theorem collide_qBefore (xs : ℕ → X₂) :
    ∀ (n k q : ℕ) (ys : List Y), k ≤ q → (collide (X₁ := X₁) (E := E) xs n ys).QBefore k q := by
  intro n
  induction n with
  | zero => intro k q ys _; trivial
  | succ n ih => intro k q ys hk; exact ⟨hk, fun _ _ y => ih k q (y :: ys) hk⟩

/-- With all calls on one input, the count of the `(j+1)`-th call is exactly `k + m + j`. -/
theorem collide_kBound_iff [Nonempty X₁] [Nonempty E] (x₂ : X₂) :
    ∀ (n m k : ℕ) (ys : List Y) (qh : Fin n → ℕ),
      (collide (X₁ := X₁) (E := E) (fun _ => x₂) n ys).KBound k (List.replicate m x₂) qh ↔
        ∀ j : Fin n, k + m + j ≤ qh j := by
  intro n
  induction n with
  | zero => intro m k ys qh; exact ⟨fun _ j => j.elim0, fun _ => trivial⟩
  | succ n ih =>
    intro m k ys qh
    have hc : (List.replicate m x₂).count x₂ = m := List.count_replicate_self
    have step : ∀ y : Y, (collide (X₁ := X₁) (E := E) (fun _ => x₂) n (y :: ys)).KBound k
        (x₂ :: List.replicate m x₂) (Fin.tail qh) ↔ ∀ j : Fin n, k + m + j.succ ≤ qh j.succ := by
      intro y
      rw [← List.replicate_succ, ih (m + 1) k (y :: ys) (Fin.tail qh)]
      refine forall_congr' fun j => ?_
      simp only [Fin.tail, Fin.val_succ]
      constructor <;> intro h <;> omega
    change (∀ ρ : Reg (X₁ × X₂) Y E, k + (List.replicate m x₂).count x₂ ≤ qh 0 ∧
      ∀ (x₁ : X₁) (y : Y), (collide (X₁ := X₁) (E := E) (fun _ => x₂) n (y :: ys)).KBound k
        (x₂ :: List.replicate m x₂) (Fin.tail qh)) ↔ _
    rw [hc, Fin.forall_fin_succ]
    simp only [step, Fin.val_zero, add_zero]
    obtain ⟨x₁⟩ := ‹Nonempty X₁›
    obtain ⟨e⟩ := ‹Nonempty E›
    exact ⟨fun h => ⟨(h (((x₁, x₂), 0), e)).1, (h (((x₁, x₂), 0), e)).2 x₁ 0⟩,
      fun h _ => ⟨h.1, fun _ _ => h.2⟩⟩

/-- **`rem:reads-limits`: the count `q + j - 1` is attained when all inputs coincide.** The
algorithm that makes `q` queries and then `R` calls on one input `x₂` (`collide` of
`rem:reads-tight` after `q` queries) has at most `q` queries before every call, and its counts
are exactly `k_{j+1} = q + j`: the bound `q + j` holds (`Remarks.kBound_same_input`), and every
bound `qh` that holds for it satisfies `qh j ≥ q + j`. -/
theorem same_input_attains [Nonempty X₁] [Nonempty E] (x₂ : X₂) (q R : ℕ) :
    (withQueries (collide (X₁ := X₁) (E := E) (Y := Y) (fun _ => x₂) R []) q).QBefore 0 q ∧
      (withQueries (collide (X₁ := X₁) (E := E) (Y := Y) (fun _ => x₂) R []) q).KBound 0 []
        (fun j => q + j) ∧
      ∀ qh : Fin R → ℕ,
        (withQueries (collide (X₁ := X₁) (E := E) (Y := Y) (fun _ => x₂) R []) q).KBound 0 [] qh →
          ∀ j : Fin R, q + (j : ℕ) ≤ qh j := by
  have key := fun qh => (withQueries_kBound _ q 0 [] qh).trans
    (collide_kBound_iff (X₁ := X₁) (E := E) (Y := Y) x₂ R 0 (0 + q) [] qh)
  refine ⟨(withQueries_qBefore _ q 0 q).2 (collide_qBefore _ R _ q [] (by omega)),
    (key _).2 fun j => by simp, fun qh h j => ?_⟩
  have := (key qh).1 h j
  simpa using this

end Counts

/-! ## Section 6, after `cor:reads-attempts`: which executions attain the per-index bound -/

section Attempts

/-- The count of the call with index `j` (from `0`) among calls on the inputs `l`, without the
queries: the number of earlier calls on the same input. -/
def cnt {α : Type*} [DecidableEq α] [Inhabited α] (l : List α) (j : ℕ) : ℕ :=
  (l.take j).count (l[j]?.getD default)

theorem cnt_eq {α : Type*} [DecidableEq α] [Inhabited α] (l : List α) {j : ℕ}
    (hj : j < l.length) : cnt l j = (l.take j).count l[j] := by
  simp [cnt, hj]

/-- The straight-line algorithm that calls `Reprogram` on the inputs of `l` in order and makes no
query: one execution of a reduction, as a program. -/
def line [AddCommGroup Y] (accept : Reg (X₁ × X₂) Y E → Bool) :
    (l : List X₂) → RAdv X₁ X₂ Y E l.length
  | [] => .done accept
  | x :: l => .call (fun _ => x) (fun _ _ _ => line accept l)

theorem line_kBound_iff [AddCommGroup Y] [Nonempty X₁] [Nonempty E]
    (accept : Reg (X₁ × X₂) Y E → Bool) :
    ∀ (l : List X₂) (k : ℕ) (prev : List X₂) (qh : Fin l.length → ℕ),
      (line accept l).KBound k prev qh ↔
        ∀ j : Fin l.length, k + prev.count l[j] + (l.take j).count l[j] ≤ qh j := by
  intro l
  induction l with
  | nil => intro k prev qh; exact ⟨fun _ j => j.elim0, fun _ => trivial⟩
  | cons x l ih =>
    intro k prev qh
    change (∀ ρ : Reg (X₁ × X₂) Y E, k + prev.count x ≤ qh 0 ∧
      ∀ (x₁ : X₁) (y : Y), (line accept l).KBound k (x :: prev) (Fin.tail qh)) ↔ _
    rw [ih]
    refine Iff.trans ?_ (Fin.forall_fin_succ (n := l.length)).symm
    have step : (∀ j : Fin l.length, k + (x :: prev).count l[j] + (l.take j).count l[j] ≤
        Fin.tail qh j) ↔ ∀ j : Fin l.length, k + prev.count (x :: l)[j.succ] +
          ((x :: l).take j.succ).count (x :: l)[j.succ] ≤ qh j.succ := by
      refine forall_congr' fun j => ?_
      simp only [Fin.tail, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.take_succ_cons, List.count_cons]
      constructor <;> intro h <;> omega
    obtain ⟨x₁⟩ := ‹Nonempty X₁›
    obtain ⟨e⟩ := ‹Nonempty E›
    exact ⟨fun h => ⟨by simpa using (h (((x₁, x), 0), e)).1,
        step.1 ((h (((x₁, x), 0), e)).2 x₁ 0)⟩,
      fun h _ => ⟨by simpa using h.1, fun _ _ => step.2 h.2⟩⟩

/-- A relabelling injective on the inputs does not change the counts. -/
theorem cnt_map {β : Type*} [DecidableEq β] [Inhabited β] (ι : ℕ → β) (l : List ℕ)
    (hι : Set.InjOn ι {x | x ∈ l}) {j : ℕ} (hj : j < l.length) :
    cnt (l.map ι) j = cnt l j := by
  have hc : l[j] ∈ l := List.getElem_mem hj
  rw [cnt_eq _ (by simpa using hj), cnt_eq _ hj, List.getElem_map, ← List.map_take]
  have hsub : ∀ x ∈ l.take j, x ∈ l := fun x hx => List.mem_of_mem_take hx
  generalize l.take j = L at hsub
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih fun y hy => hsub y (List.mem_cons_of_mem _ hy)]
    have hx := hsub x List.mem_cons_self
    by_cases h : x = l[j]
    · simp [h]
    · have : ι x ≠ ι l[j] := fun h' => h (hι hx hc h')
      simp [h, this]

/-- **One execution as a program.** For the straight-line algorithm on the inputs `l` relabelled
injectively by `ι`, after `q` queries, the bound `qh` on the counts holds exactly when
`q + cnt l j ≤ qh j` for every call index `j`. -/
theorem exec_kBound_iff [AddCommGroup Y] [Nonempty X₁] [Nonempty E]
    (accept : Reg (X₁ × X₂) Y E → Bool) (ι : ℕ → X₂) (l : List ℕ) (hι : Set.InjOn ι {x | x ∈ l})
    (q : ℕ) (qh : Fin (l.map ι).length → ℕ) :
    (withQueries (line accept (l.map ι)) q).KBound 0 [] qh ↔
      ∀ j : Fin (l.map ι).length, q + cnt l j ≤ qh j := by
  have : Inhabited X₂ := ⟨ι 0⟩
  rw [withQueries_kBound, line_kBound_iff]
  refine forall_congr' fun j => ?_
  have hj : (j : ℕ) < l.length := by simpa using j.2
  rw [← cnt_map ι l hι hj, cnt_eq _ j.2]
  simp only [List.count_nil, add_zero, zero_add, Fin.getElem_fin]

/-- The calls of groups of sizes `a`, the groups on the inputs `i, i + 1, …`. -/
def grp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m :: a, i => List.replicate m i ++ grp a (i + 1)

/-- **An execution of `cor:reads-attempts`.** `s` consecutive groups of calls with sizes `a`, the
group `i` on input `i`, followed by the added calls on fresh inputs `s, s + 1, …` up to `s t`
calls. -/
def execL (s t : ℕ) (a : List ℕ) : List ℕ := grp a 0 ++ List.range' s (s * t - a.sum)

theorem grp_length (a : List ℕ) (i : ℕ) : (grp a i).length = a.sum := by
  induction a generalizing i with
  | nil => rfl
  | cons m a ih => simp [grp, ih]

theorem mem_grp {a : List ℕ} {i x : ℕ} (h : x ∈ grp a i) : i ≤ x ∧ x < i + a.length := by
  induction a generalizing i with
  | nil => simp [grp] at h
  | cons m a ih =>
    simp only [grp, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | h
    · simp
    · have := ih h
      simp only [List.length_cons]
      omega

theorem cnt_replicate_lt {m c j : ℕ} (l : List ℕ) (hj : j < m) :
    cnt (List.replicate m c ++ l) j = j := by
  rw [cnt_eq _ (by simp; omega), List.getElem_append_left (by simpa using hj),
    List.take_append_of_le_length (by simp; omega), List.take_replicate, List.getElem_replicate,
    List.count_replicate_self]
  omega

theorem cnt_append_left {l₁ l₂ : List ℕ} {j : ℕ} (hj : j < l₁.length) :
    cnt (l₁ ++ l₂) j = cnt l₁ j := by
  rw [cnt_eq _ (by simp; omega), cnt_eq _ hj, List.getElem_append_left hj,
    List.take_append_of_le_length hj.le]

theorem cnt_append_right {l₁ l₂ : List ℕ} (h : ∀ x ∈ l₂, x ∉ l₁) {j : ℕ} (hj : j < l₂.length) :
    cnt (l₁ ++ l₂) (l₁.length + j) = cnt l₂ j := by
  rw [cnt_eq _ (by simp; omega), cnt_eq _ hj, List.getElem_append_right (by omega),
    List.take_append, List.count_append, List.take_of_length_le (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.count_eq_zero.2 (h _ (List.getElem_mem hj)), zero_add]

theorem cnt_range' {s m j : ℕ} (hj : j < m) : cnt (List.range' s m) j = 0 := by
  rw [cnt_eq _ (by simpa using hj), List.getElem_range', List.take_range'_of_length_ge hj.le,
    List.count_eq_zero]
  simp

theorem cnt_zero {α : Type*} [DecidableEq α] [Inhabited α] (l : List α) : cnt l 0 = 0 := by
  simp [cnt]

/-- Over the calls of the groups, `2 ∑ⱼ cnt = ∑ₘ m(m-1)`. -/
theorem grp_sum_cnt (a : List ℕ) (i : ℕ) :
    2 * ∑ j ∈ range (grp a i).length, cnt (grp a i) j = (a.map fun m => m * (m - 1)).sum := by
  induction a generalizing i with
  | nil => simp [grp]
  | cons m a ih =>
    have hlen : (grp (m :: a) i).length = m + (grp a (i + 1)).length := by simp [grp]
    have hdis : ∀ x ∈ grp a (i + 1), x ∉ List.replicate m i := by
      intro x hx hx'
      have := (mem_grp hx).1
      rw [List.mem_replicate] at hx'
      omega
    have h1 : ∑ j ∈ range m, cnt (grp (m :: a) i) j = ∑ j ∈ range m, j :=
      sum_congr rfl fun j hj => cnt_replicate_lt _ (mem_range.1 hj)
    have h2 : ∑ j ∈ range (grp a (i + 1)).length, cnt (grp (m :: a) i) (m + j) =
        ∑ j ∈ range (grp a (i + 1)).length, cnt (grp a (i + 1)) j := by
      refine sum_congr rfl fun j hj => ?_
      have := cnt_append_right hdis (mem_range.1 hj)
      simpa [grp] using this
    rw [hlen, sum_range_add, h1, h2, mul_add, ih, List.map_cons, List.sum_cons, mul_comm 2,
      sum_range_id_mul_two]

private lemma length_le_sum {a : List ℕ} (ha : ∀ m ∈ a, 1 ≤ m) : a.length ≤ a.sum := by
  induction a with
  | nil => simp
  | cons m a ih =>
    simp only [List.length_cons, List.sum_cons]
    have := ha m List.mem_cons_self
    have := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    omega

/-- Over the `s t` calls of an execution, `2 ∑ⱼ cnt = ∑ₘ m(m-1)`: the added calls count `0`. -/
theorem execL_sum_cnt {s t : ℕ} {a : List ℕ} (hlen : a.length = s) (hsum : a.sum ≤ s * t) :
    2 * ∑ j ∈ range (s * t), cnt (execL s t a) j = (a.map fun m => m * (m - 1)).sum := by
  have hst : s * t = (grp a 0).length + (s * t - a.sum) := by rw [grp_length]; omega
  have h1 : ∑ j ∈ range (grp a 0).length, cnt (execL s t a) j =
      ∑ j ∈ range (grp a 0).length, cnt (grp a 0) j :=
    sum_congr rfl fun j hj => cnt_append_left (mem_range.1 hj)
  have h2 : ∑ j ∈ range (s * t - a.sum), cnt (execL s t a) ((grp a 0).length + j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hdis : ∀ x ∈ List.range' s (s * t - a.sum), x ∉ grp a 0 := by
      intro x hx hx'
      have := (mem_grp hx').2
      rw [List.mem_range'_1] at hx
      omega
    rw [execL, cnt_append_right hdis (by simpa using mem_range.1 hj),
      cnt_range' (mem_range.1 hj)]
  rw [hst, sum_range_add, mul_add, h1, h2, grp_sum_cnt, mul_zero, add_zero]

/-- In a single execution with group sizes at most `t`, `2 ∑ⱼ cnt ≤ s t (t - 1)`. -/
theorem execL_sum_le {s t : ℕ} {a : List ℕ} (hlen : a.length = s) (ha : ∀ m ∈ a, m ≤ t) :
    2 * ∑ j ∈ range (s * t), cnt (execL s t a) j ≤ s * (t * (t - 1)) := by
  have hsum : a.sum ≤ s * t := by
    have := List.sum_le_length_nsmul a t ha
    rw [hlen, smul_eq_mul] at this
    exact this
  rw [execL_sum_cnt hlen hsum]
  have := List.sum_le_length_nsmul (a.map fun m => m * (m - 1)) (t * (t - 1)) (by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact Nat.mul_le_mul (ha m hm) (Nat.sub_le_sub_right (ha m hm) 1))
  rw [List.length_map, hlen, smul_eq_mul] at this
  exact this

/-- **After `cor:reads-attempts`: a single execution.** With at most `q` queries before every call,
an execution whose `s` groups have sizes at most `t` has the count sum
`∑ⱼ (q + cnt) ≤ s t q + s t (t-1)/2`, and for `s, t ≥ 2` this is smaller than the sum
`s t q + (2s - 1) t (t-1)/2` of the corollary. -/
theorem attempts_single_lt {s t : ℕ} (q : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) {a : List ℕ}
    (hlen : a.length = s) (ha : ∀ m ∈ a, m ≤ t) :
    ∑ j ∈ range (s * t), ((q : ℝ) + cnt (execL s t a) j) ≤ s * t * q + s * t * (t - 1) / 2 ∧
      ∑ j ∈ range (s * t), ((q : ℝ) + cnt (execL s t a) j) <
        s * t * q + (2 * s - 1) * t * (t - 1) / 2 := by
  have h := execL_sum_le hlen ha
  have hR : (2 * ∑ j ∈ range (s * t), (cnt (execL s t a) j : ℝ)) ≤ s * (t * (t - 1)) := by
    have : ((2 * ∑ j ∈ range (s * t), cnt (execL s t a) j : ℕ) : ℝ) ≤
        ((s * (t * (t - 1)) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at this
    exact this
  have e : ∑ j ∈ range (s * t), ((q : ℝ) + cnt (execL s t a) j) =
      s * t * q + ∑ j ∈ range (s * t), (cnt (execL s t a) j : ℝ) := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have h1 : ∑ j ∈ range (s * t), ((q : ℝ) + cnt (execL s t a) j) ≤
      s * t * q + s * t * (t - 1) / 2 := by
    rw [e]
    linarith
  exact ⟨h1, h1.trans_lt (Remarks.attempts_vs_single hs ht)⟩

/-- The constructive core of `attempts_attain`. -/
theorem grp_attain (t : ℕ) :
    ∀ (s i j : ℕ), j < s * t → ∃ a : List ℕ, a.length = s ∧ (∀ m ∈ a, 1 ≤ m ∧ m ≤ t) ∧
      j < a.sum ∧ cnt (grp a i) j = min (t - 1) j := by
  intro s
  induction s with
  | zero => intro i j hj; simp at hj
  | succ s ih =>
    intro i j hj
    rw [Nat.succ_mul] at hj
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at hj
      · exact h0
    by_cases hjt : j < t
    · refine ⟨t :: List.replicate s 1, by simp, ?_, ?_, ?_⟩
      · intro m hm
        simp only [List.mem_cons, List.mem_replicate] at hm
        omega
      · simp only [List.sum_cons]
        omega
      · change cnt (List.replicate t i ++ grp (List.replicate s 1) (i + 1)) j = _
        rw [cnt_replicate_lt _ hjt]
        omega
    · have hs : t ≤ s * t := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · subst h0; omega
        · exact Nat.le_mul_of_pos_left t h0
      set m := if j - t + 1 < t then j - t + 1 else t with hm
      have hm1 : 1 ≤ m ∧ m ≤ t := by rw [hm]; split_ifs <;> omega
      have hjm : j - m < s * t := by rw [hm]; split_ifs <;> omega
      have hjm' : t - 1 ≤ j - m := by rw [hm]; split_ifs <;> omega
      obtain ⟨a', hlen, ha', hsum, hcnt⟩ := ih (i + 1) (j - m) hjm
      refine ⟨m :: a', by simp [hlen], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hm1
        · exact ha' x hx
      · simp only [List.sum_cons]
        omega
      · have hdis : ∀ x ∈ grp a' (i + 1), x ∉ List.replicate m i := by
          intro x hx hx'
          have := (mem_grp hx).1
          rw [List.mem_replicate] at hx'
          omega
        have h := cnt_append_right hdis (j := j - m) (by rw [grp_length]; exact hsum)
        rw [List.length_replicate, show m + (j - m) = j by omega, hcnt] at h
        change cnt (List.replicate m i ++ grp a' (i + 1)) j = _
        rw [h]
        omega

/-- **After `cor:reads-attempts`: every index attains the per-index bound in some execution.**
For every call index `j < s t` (the `(j+1)`-th call) there is an execution with `s` consecutive
groups of sizes in `[1, t]` in which the call `j` has the count `cnt = min(t - 1, j)`, i.e.
`k = q + min(t - 1, j)` with `q` queries before it: for `j ≥ t - 1` it is the `t`-th attempt of a
group, for `j < t` the `(j+1)`-th attempt of the first group. -/
theorem attempts_attain {s t j : ℕ} (hj : j < s * t) :
    ∃ a : List ℕ, a.length = s ∧ (∀ m ∈ a, 1 ≤ m ∧ m ≤ t) ∧
      cnt (execL s t a) j = min (t - 1) j := by
  obtain ⟨a, hlen, ha, hsum, hcnt⟩ := grp_attain t s 0 j hj
  exact ⟨a, hlen, ha, by rw [execL, cnt_append_left (by rw [grp_length]; exact hsum), hcnt]⟩

/-- The inputs of an execution with `s` groups of sizes in `[1, t]` are below `s t`. -/
theorem mem_execL {s t : ℕ} {a : List ℕ} (hlen : a.length = s) (ha : ∀ m ∈ a, 1 ≤ m ∧ m ≤ t)
    {x : ℕ} (hx : x ∈ execL s t a) : x < s * t := by
  have h1 : s ≤ a.sum := hlen ▸ length_le_sum fun m hm => (ha m hm).1
  have h2 : a.sum ≤ s * t := by
    have := List.sum_le_length_nsmul a t fun m hm => (ha m hm).2
    rw [hlen, smul_eq_mul] at this
    exact this
  rcases List.mem_append.1 hx with hx | hx
  · have := (mem_grp hx).2
    omega
  · rw [List.mem_range'_1] at hx
    omega

/-- **After `cor:reads-attempts`, as programs.** Let `ι` label `s t` inputs injectively (the
corollary assumes `|X₂| ≥ s t`). For every call index `j < s t` there is an execution with `s`
consecutive groups of sizes in `[1, t]` whose straight-line program, after `q` queries, admits a
bound `qh` on the counts only if `qh j ≥ q + min(t - 1, j)`: the per-index bound of
`cor:reads-attempts` (`ReadsCor.kBound_of_attempts`) is attained at every index. -/
theorem attempts_attain_prog [AddCommGroup Y] [Nonempty X₁] [Nonempty E]
    (accept : Reg (X₁ × X₂) Y E → Bool) {s t : ℕ} (ι : ℕ → X₂)
    (hι : Set.InjOn ι (Set.Iio (s * t))) (q : ℕ) {j : ℕ} (hj : j < s * t) :
    ∃ a : List ℕ, a.length = s ∧ (∀ m ∈ a, 1 ≤ m ∧ m ≤ t) ∧
      ∀ qh : Fin ((execL s t a).map ι).length → ℕ,
        (withQueries (line accept ((execL s t a).map ι)) q).KBound 0 [] qh →
          ∀ j' : Fin ((execL s t a).map ι).length, (j' : ℕ) = j → q + min (t - 1) j ≤ qh j' := by
  obtain ⟨a, hlen, ha, hcnt⟩ := attempts_attain (t := t) hj
  refine ⟨a, hlen, ha, fun qh h j' hj' => ?_⟩
  have hι' : Set.InjOn ι {x | x ∈ execL s t a} :=
    hι.mono fun x hx => mem_execL hlen ha hx
  have := (exec_kBound_iff accept ι _ hι' q qh).1 h j'
  rw [hj', hcnt] at this
  exact this

/-- **After `cor:reads-attempts`: groups of fixed size.** For `s, t ≥ 2` and all groups of size
`t`, the first call of the second group (index `t`) has the count `cnt = 0` (so `k = q`), while
the per-index bound there is `q + min(t - 1, t) > q`. -/
theorem attempts_fixed {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    cnt (execL s t (List.replicate s t)) t = 0 ∧ 0 < min (t - 1) t := by
  refine ⟨?_, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hl : t < (grp (List.replicate (s' + 1) t) 0).length := by
    rw [grp_length, List.sum_replicate, smul_eq_mul]
    nlinarith
  rw [execL, cnt_append_left hl]
  have hdis : ∀ x ∈ grp (List.replicate s' t) 1, x ∉ List.replicate t 0 := by
    intro x hx hx'
    have := (mem_grp hx).1
    rw [List.mem_replicate] at hx'
    omega
  have hl' : 0 < (grp (List.replicate s' t) 1).length := by
    rw [grp_length, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_pos (by omega) (by omega)
  have h := cnt_append_right hdis hl'
  rw [List.length_replicate, add_zero, cnt_zero] at h
  exact h

end Attempts

end ShrincsSecurity.ReproNote.RemarksMore
