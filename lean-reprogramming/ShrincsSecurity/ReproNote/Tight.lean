module

public import ShrincsSecurity.ReproNote.O2H

/-!
# Reprogramming note, Remark `rem:o2h-tight`: the general family and the optimal measurement

Source: `Reprogramming-note/paper/sections/o2h.tex`, Remark `rem:o2h-tight`, version of
2026-12-08. `O2H.tight_*` treats the instance `a = 4/9`, `c = 7/9` with a rational measurement;
this file treats the family `ψ = a|0⟩ - a|1⟩ + c|2⟩` (`a, c ≥ 0`, `2a² + c² = 1`,
`s := 2a²`) with `q = 1`, `P₀ = (0 1)`, `P₁ = id`, `U₁ = 1`:

* `fam_oneWayProb`: `ω₀ = ω₁ = s`; `fam_cInner`: `⟨Ψ₀, Ψ₁⟩ = 1 - 2s`.
* `pure_helstrom`: for unit vectors and every projective measurement,
  `|p₀ - p₁| ≤ √(1 - |⟨Ψ₀, Ψ₁⟩|²)`; hence `fam_adv_le`: every measurement has advantage at most
  `2√(s(1-s))`, and `fam_adv_opt`: the projector onto `(|2⟩ + (|1⟩ - |0⟩)/√2)/√2` attains it (the
  optimal measurement of the remark).
* `fam_gt`: for `0 < s < 1/2`, `2√(s(1-s)) > √(2s) = √(q(ω₀ + ω₁))`; `fam_tight`: the bound of
  `thm:o2h`, `√(qω₀) + √(qω₁) = 2√s`, exceeds the optimal advantage by the factor `1/√(1-s)`.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Tight

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.O2H

/-! ### Euclidean geometry of state vectors (adapted from `O2H.lean`) -/

private lemma cInner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    cInner u v = star u ⬝ᵥ v := rfl

/-- Cauchy–Schwarz in modulus form: `|⟨u, v⟩| ≤ ‖u‖ ‖v‖`. -/
private lemma norm_cInner_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖cInner u v‖ ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
  have h2 : ‖cInner u v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    calc ‖cInner u v‖ ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by
          refine sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.star_def, Complex.norm_conj]
  have hcs : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤ normSq u * normSq v :=
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : ∑ i : ι, ‖u i‖ * ‖v i‖ ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
    rw [← Real.sqrt_mul (normSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h2.trans h3

/-- A Hermitian matrix is self-adjoint for `cInner`. -/
private lemma cInner_mulVec_left {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (u v : ι → ℂ) :
    cInner (M.mulVec u) v = cInner u (M.mulVec v) := by
  rw [cInner_eq_dotProduct, cInner_eq_dotProduct, Matrix.star_mulVec, hM.eq,
    Matrix.dotProduct_mulVec]

/-- `⟨u, v⟩ = ⟨M u, M v⟩ + ⟨(1 - M) u, (1 - M) v⟩` for an orthogonal projector `M`. -/
private lemma cInner_proj_split {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) (u v : ι → ℂ) :
    cInner u v = cInner (M.mulVec u) (M.mulVec v) +
      cInner (fun i => u i - M.mulVec u i) (fun i => v i - M.mulVec v i) := by
  have h1 := cInner_mulVec_left hM u v
  have h2 : cInner (M.mulVec u) (M.mulVec v) = cInner u (M.mulVec v) := by
    rw [cInner_mulVec_left hM, Matrix.mulVec_mulVec, hI]
  have expand : cInner (fun i => u i - M.mulVec u i) (fun i => v i - M.mulVec v i) =
      cInner u v - cInner u (M.mulVec v) - cInner (M.mulVec u) v +
        cInner (M.mulVec u) (M.mulVec v) := by
    change cInner (u - M.mulVec u) (v - M.mulVec v) = _
    simp only [cInner_eq_dotProduct, star_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [expand, h1, h2]
  ring

/-- `‖u‖² = ‖M u‖² + ‖(1 - M) u‖²` for an orthogonal projector `M`. -/
private lemma normSq_proj_split {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) (u : ι → ℂ) :
    normSq u = normSq (M.mulVec u) + normSq (fun i => u i - M.mulVec u i) := by
  have h := congrArg Complex.re (cInner_proj_split hM hI u u)
  rwa [Complex.add_re, cInner_self_re, cInner_self_re, cInner_self_re] at h

/-- Cauchy–Schwarz on the two measurement branches, in modulus form: for unit vectors `u, v`,
`|⟨u, v⟩| ≤ √p_u √p_v + √(1 - p_u) √(1 - p_v)` with `p = ‖M ·‖²`. -/
private lemma norm_cInner_le_branches {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) {u v : ι → ℂ} (hu : normSq u = 1)
    (hv : normSq v = 1) :
    ‖cInner u v‖ ≤ Real.sqrt (normSq (M.mulVec u)) * Real.sqrt (normSq (M.mulVec v)) +
      Real.sqrt (1 - normSq (M.mulVec u)) * Real.sqrt (1 - normSq (M.mulVec v)) := by
  have nu := normSq_proj_split hM hI u
  have nv := normSq_proj_split hM hI v
  rw [cInner_proj_split hM hI u v]
  have e1 : 1 - normSq (M.mulVec u) = normSq (fun i => u i - M.mulVec u i) := by linarith
  have e2 : 1 - normSq (M.mulVec v) = normSq (fun i => v i - M.mulVec v i) := by linarith
  rw [e1, e2]
  exact (norm_add_le _ _).trans (add_le_add (norm_cInner_le _ _) (norm_cInner_le _ _))

private lemma normSq_proj_mem {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) {u : ι → ℂ} (hu : normSq u = 1) :
    normSq (M.mulVec u) ∈ Set.Icc (0 : ℝ) 1 := by
  have nu := normSq_proj_split hM hI u
  have := normSq_nonneg (fun i => u i - M.mulVec u i)
  exact ⟨normSq_nonneg _, by linarith⟩

/-- The real inequality behind the pure-state Helstrom bound: if `0 ≤ F ≤ √p√p' +
√(1-p)√(1-p')` for `p, p' ∈ [0, 1]`, then `|p - p'| ≤ √(1 - F²)`. -/
private lemma abs_sub_le_of_fid {p p' F : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hF : 0 ≤ F)
    (hfid : F ≤ Real.sqrt p * Real.sqrt p' + Real.sqrt (1 - p) * Real.sqrt (1 - p')) :
    |p - p'| ≤ Real.sqrt (1 - F ^ 2) := by
  have hs0 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.1
  have hs1 : Real.sqrt p' ^ 2 = p' := Real.sq_sqrt hp'.1
  have hq0 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith [hp.2])
  have hq1 : Real.sqrt (1 - p') ^ 2 = 1 - p' := Real.sq_sqrt (by linarith [hp'.2])
  have hF_sq : F ^ 2 ≤
      (Real.sqrt p * Real.sqrt p' + Real.sqrt (1 - p) * Real.sqrt (1 - p')) ^ 2 :=
    pow_le_pow_left₀ hF hfid 2
  have hident :
      (Real.sqrt p * Real.sqrt p' + Real.sqrt (1 - p) * Real.sqrt (1 - p')) ^ 2 +
      (Real.sqrt p * Real.sqrt (1 - p') - Real.sqrt (1 - p) * Real.sqrt p') ^ 2 = 1 := by
    nlinarith [hs0, hs1, hq0, hq1]
  have hdiff_factor :
      p - p' = (Real.sqrt p * Real.sqrt (1 - p') - Real.sqrt (1 - p) * Real.sqrt p') *
        (Real.sqrt p * Real.sqrt (1 - p') + Real.sqrt (1 - p) * Real.sqrt p') := by
    nlinarith [hs0, hs1, hq0, hq1]
  have hsum_sq :
      (Real.sqrt p * Real.sqrt (1 - p') + Real.sqrt (1 - p) * Real.sqrt p') ^ 2 ≤ 1 := by
    have hcs : 0 ≤ (Real.sqrt p * Real.sqrt p' - Real.sqrt (1 - p) * Real.sqrt (1 - p')) ^ 2 :=
      sq_nonneg _
    nlinarith [hs0, hs1, hq0, hq1, hcs]
  have hsq : (p - p') ^ 2 ≤ 1 - F ^ 2 := by
    have h1 : (p - p') ^ 2 ≤
        (Real.sqrt p * Real.sqrt (1 - p') - Real.sqrt (1 - p) * Real.sqrt p') ^ 2 := by
      rw [hdiff_factor, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hsum_sq
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **The Helstrom bound for pure states.** For unit vectors `u, v` and a Hermitian idempotent
`M`, `|‖M u‖² - ‖M v‖²| ≤ √(1 - |⟨u, v⟩|²)`. -/
theorem pure_helstrom {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hMh : M.IsHermitian) (hMi : M * M = M) {u v : ι → ℂ} (hu : normSq u = 1)
    (hv : normSq v = 1) :
    |normSq (M.mulVec u) - normSq (M.mulVec v)| ≤ Real.sqrt (1 - ‖cInner u v‖ ^ 2) :=
  abs_sub_le_of_fid (normSq_proj_mem hMh hMi hu) (normSq_proj_mem hMh hMi hv) (norm_nonneg _)
    (norm_cInner_le_branches hMh hMi hu hv)

/-- `ψ = a|0⟩ - a|1⟩ + c|2⟩` on `W = Fin 3` (trivial workspace). -/
noncomputable def famInit (a c : ℝ) : Fin 3 × Unit → ℂ :=
  fun x => ![(a : ℂ), -(a : ℂ), (c : ℂ)] x.1

/-- `ψ` is a unit vector when `2a² + c² = 1`. -/
theorem famInit_norm {a c : ℝ} (h : 2 * a ^ 2 + c ^ 2 = 1) : normSq (famInit a c) = 1 := by
  simp only [normSq, Fintype.sum_prod_type, Fin.sum_univ_three, famInit]
  simp
  linarith

/-- The algorithm of the remark with measurement `M`: `q = 1`, `U₁ = 1`, initial state `ψ`. -/
noncomputable def famAlg {a c : ℝ} (h : 2 * a ^ 2 + c ^ 2 = 1)
    (M : Matrix (Fin 3 × Unit) (Fin 3 × Unit) ℂ) (hMh : M.IsHermitian) (hMi : M * M = M) :
    Alg (Fin 3) Unit Unit 1 where
  init := fun _ => famInit a c
  init_norm := fun _ => famInit_norm h
  U := fun _ => 1
  M := M
  M_herm := hMh
  M_idem := hMi

private lemma fam_swap_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

variable {a c : ℝ} (h : 2 * a ^ 2 + c ^ 2 = 1)
  (M : Matrix (Fin 3 × Unit) (Fin 3 × Unit) ℂ) (hMh : M.IsHermitian) (hMi : M * M = M)

/-- `ω₀ = ω₁ = s = 2a²`. -/
theorem fam_oneWayProb (b : Bool) :
    oneWayProb (famAlg h M hMh hMi) tightDist b = 2 * a ^ 2 := by
  have h0 : ∀ P, (famAlg h M hMh hMi).stateAt P () ((0 : Fin 1) : ℕ) = famInit a c :=
    fun _ => rfl
  simp only [oneWayProb, oneWayProbAt, Fin.sum_univ_one, h0]
  simp only [tightDist, diffMass, Fintype.sum_prod_type, Fin.sum_univ_three, famInit]
  simp [fam_swap_two]
  ring

private lemma fam_stateAt_one (P : Equiv.Perm (Fin 3)) :
    (famAlg h M hMh hMi).stateAt P () 1 = inPlace P (famInit a c) := by
  rw [Alg.stateAt, dite_eq_left Nat.one_pos]
  exact Matrix.one_mulVec _

/-- `Ψ₀ = O_{(0 1)} ψ = -a|0⟩ + a|1⟩ + c|2⟩`. -/
private lemma fam_inPlace_swap :
    inPlace (Equiv.swap 0 1) (famInit a c) =
      fun x => ![-(a : ℂ), (a : ℂ), (c : ℂ)] x.1 := by
  funext x
  rcases x with ⟨i, u⟩
  fin_cases i <;> simp [inPlace, famInit, fam_swap_two]

private lemma normSq_inPlace (P : Equiv.Perm (Fin 3)) (ψ : Fin 3 × Unit → ℂ) :
    normSq (inPlace P ψ) = normSq ψ :=
  normSq_comp_equiv (P.symm.prodCongr (Equiv.refl Unit)) ψ

private lemma fam_hidingProb (b : Bool) :
    hidingProb (famAlg h M hMh hMi) tightDist b =
      normSq (M.mulVec (inPlace (if b then Equiv.refl _ else Equiv.swap 0 1) (famInit a c))) := by
  cases b <;>
  · simp only [hidingProb, Dist.perm, tightDist, Bool.false_eq_true, ite_false, ite_true,
      Fintype.univ_unit, sum_singleton, one_mul, Alg.acceptProb, fam_stateAt_one]
    rfl

/-- `√(1 - |1 - 2s|²) = 2√(s(1-s))` with `s = 2a²`. -/
private lemma sqrt_one_sub_norm_sq (a : ℝ) :
    Real.sqrt (1 - ‖(1 - 2 * (2 * (a : ℂ) ^ 2) : ℂ)‖ ^ 2) =
      2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) := by
  have hcast : (1 - 2 * (2 * (a : ℂ) ^ 2) : ℂ) = ((1 - 2 * (2 * a ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show 1 - (1 - 2 * (2 * a ^ 2)) ^ 2 = 2 ^ 2 * (2 * a ^ 2 * (1 - 2 * a ^ 2)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- `⟨Ψ₀, Ψ₁⟩ = 1 - 2s`. -/
theorem fam_cInner :
    cInner ((famAlg h M hMh hMi).stateAt (Equiv.swap 0 1) () 1)
        ((famAlg h M hMh hMi).stateAt (Equiv.refl _) () 1) = 1 - 2 * (2 * a ^ 2) := by
  rw [fam_stateAt_one, fam_stateAt_one, fam_inPlace_swap]
  have hC : 2 * (a : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp only [cInner, Fintype.sum_prod_type, Fin.sum_univ_three, famInit, inPlace]
  simp
  linear_combination hC

/-- Every measurement distinguishes the two runs with advantage at most `2√(s(1-s))`. -/
theorem fam_adv_le :
    |hidingProb (famAlg h M hMh hMi) tightDist false -
        hidingProb (famAlg h M hMh hMi) tightDist true| ≤
      2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) := by
  rw [fam_hidingProb, fam_hidingProb]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have hn : ∀ P : Equiv.Perm (Fin 3), normSq (inPlace P (famInit a c)) = 1 := fun P => by
    rw [normSq_inPlace]; exact famInit_norm h
  have key := pure_helstrom M hMh hMi (hn (Equiv.swap 0 1)) (hn (Equiv.refl _))
  have hc := fam_cInner h M hMh hMi
  rw [fam_stateAt_one, fam_stateAt_one] at hc
  rw [hc, sqrt_one_sub_norm_sq] at key
  exact key

/-- The optimal measurement: the projector onto `u = (-1/2, 1/2, 1/√2)`. -/
noncomputable def helstromVec : Fin 3 × Unit → ℂ :=
  fun x => ![-(1 / 2 : ℂ), 1 / 2, ((Real.sqrt 2)⁻¹ : ℝ)] x.1

/-- `|u⟩⟨u|` is Hermitian. -/
theorem helstrom_herm :
    (Matrix.vecMulVec helstromVec (star helstromVec)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]

private lemma sqrt_two_inv_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- `⟨u, u⟩ = 1`. -/
private lemma helstrom_dot : star helstromVec ⬝ᵥ helstromVec = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) sqrt_two_inv_sq
    push_cast at this
    exact this
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, helstromVec, Pi.star_apply]
  simp
  linear_combination h2

/-- `|u⟩⟨u|` is idempotent. -/
theorem helstrom_idem :
    Matrix.vecMulVec helstromVec (star helstromVec) *
        Matrix.vecMulVec helstromVec (star helstromVec) =
      Matrix.vecMulVec helstromVec (star helstromVec) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, helstrom_dot, one_smul]

private lemma normSq_smul {ι : Type*} [Fintype ι] (d : ℂ) (u : ι → ℂ) :
    normSq (d • u) = ‖d‖ ^ 2 * normSq u := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

private lemma helstrom_normSq_mulVec (ψ : Fin 3 × Unit → ℂ) :
    normSq ((Matrix.vecMulVec helstromVec (star helstromVec)).mulVec ψ) =
      ‖star helstromVec ⬝ᵥ ψ‖ ^ 2 := by
  have hn : normSq helstromVec = 1 := by
    have h1 := cInner_self helstromVec
    rw [cInner_eq_dotProduct, helstrom_dot] at h1
    exact_mod_cast h1.symm
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, normSq_smul, hn, mul_one]

/-- The optimal measurement attains `2√(s(1-s))` (for `a, c ≥ 0`). -/
theorem fam_adv_opt (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |hidingProb (famAlg h _ helstrom_herm helstrom_idem) tightDist false -
        hidingProb (famAlg h _ helstrom_herm helstrom_idem) tightDist true| =
      2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) := by
  rw [fam_hidingProb, fam_hidingProb]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [helstrom_normSq_mulVec, helstrom_normSq_mulVec, fam_inPlace_swap]
  have hd₀ : star helstromVec ⬝ᵥ (fun x : Fin 3 × Unit => ![-(a : ℂ), (a : ℂ), (c : ℂ)] x.1) =
      ((a + (Real.sqrt 2)⁻¹ * c : ℝ) : ℂ) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, helstromVec,
      Pi.star_apply]
    simp
    ring
  have hd₁ : star helstromVec ⬝ᵥ inPlace (Equiv.refl _) (famInit a c) =
      (((Real.sqrt 2)⁻¹ * c - a : ℝ) : ℂ) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, helstromVec,
      Pi.star_apply, inPlace, famInit]
    simp
    ring
  rw [hd₀, hd₁, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr2 : r * 2 = Real.sqrt 2 := by
    rw [hr, inv_mul_eq_iff_eq_mul₀ (by positivity), hs2]
  have h1 : 2 * a ^ 2 * (1 - 2 * a ^ 2) = (Real.sqrt 2 * a * c) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [show 1 - 2 * a ^ 2 = c ^ 2 by linarith]
  rw [h1, Real.sqrt_sq (by positivity)]
  rw [show (a + r * c) ^ 2 - (r * c - a) ^ 2 = 2 * (r * 2 * a * c) by ring, hr2]
  exact abs_of_nonneg (by positivity)

/-- For `0 < s < 1/2`: `2√(s(1-s)) > √(2s)`, so the optimal advantage exceeds
`√(q(ω₀ + ω₁))`. -/
theorem fam_gt (hs₀ : 0 < 2 * a ^ 2) (hs₁ : 2 * a ^ 2 < 1 / 2) :
    Real.sqrt (1 * (oneWayProb (famAlg h M hMh hMi) tightDist false +
        oneWayProb (famAlg h M hMh hMi) tightDist true)) <
      2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) := by
  rw [fam_oneWayProb, fam_oneWayProb]
  have h2 : 2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) =
      Real.sqrt (2 ^ 2 * (2 * a ^ 2 * (1 - 2 * a ^ 2))) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- The bound of `thm:o2h` on these instances is `2√s`, and the optimal advantage is
`√(1-s)` times it. -/
theorem fam_tight :
    Real.sqrt (1 * oneWayProb (famAlg h M hMh hMi) tightDist false) +
        Real.sqrt (1 * oneWayProb (famAlg h M hMh hMi) tightDist true) =
      2 * Real.sqrt (2 * a ^ 2) ∧
    2 * Real.sqrt (2 * a ^ 2 * (1 - 2 * a ^ 2)) =
      Real.sqrt (1 - 2 * a ^ 2) * (2 * Real.sqrt (2 * a ^ 2)) := by
  rw [fam_oneWayProb, fam_oneWayProb, one_mul]
  refine ⟨by ring, ?_⟩
  rw [Real.sqrt_mul (by positivity)]
  ring

end ShrincsSecurity.ReproNote.Tight
