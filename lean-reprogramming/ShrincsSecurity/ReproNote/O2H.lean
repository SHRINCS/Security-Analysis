module

public import ShrincsSecurity.Undetectability.Quantum.ReproQrom

/-!
# Reprogramming note, Section 3: the sharpened double-oracle O2H lemma

Source: `Reprogramming-note/paper/sections/o2h.tex` and `preliminaries.tex` (2026-12-08).

* **Model (note §2.2).** A unitary quantum oracle algorithm with `q` queries and input `z`
  (`Alg`): an initial unit vector `ψ_z` (`Alg.init`), fixed unitaries `U₁, …, U_q` (`Alg.U`),
  and a binary projective measurement `{1 - M, M}` (`Alg.M`, a Hermitian idempotent matrix).
  States are vectors on the finite register `W × E`: the oracle register `W` and a workspace
  `E`. The in-place oracle `O_P : |w⟩|e⟩ ↦ |P w⟩|e⟩` of a permutation `P` of `W` is `inPlace`.
  The run is `M ∘ U_q O ⋯ U₁ O ψ_z`; `Alg.stateAt P z j` is the state just before the
  `(j+1)`-th query, and `Alg.stateAt P z q` the state just before the final measurement.
* **Definition `def:o2h-games`.** A distribution with finite support on triples `(P₀, P₁, z)` is
  given by weights `Dist.μ` on a finite index type `T` and maps `Dist.P₀`, `Dist.P₁`, `Dist.z`
  (any finite-support distribution is of this form, with `T` its support). The hiding
  probability `p_b` is `hidingProb`; the one-way probability `ω_b` is `oneWayProb`: sample `τ`,
  `i ←$ [q]`, run until just before the `i`-th query, measure `W`, return `[P₀ w ≠ P₁ w]`.
* **Theorem `thm:o2h`** (`o2h`): for `e ∈ {1, 1/2}`,
  `|p₀^e - p₁^e| ≤ √(q ω₀) + √(q ω₁)`. The note assumes `q ≥ 1`; the Lean statement holds for
  every `q` (for `q = 0` both runs coincide).
* **Corollary `cor:o2h-xor`** (`o2h_fun`): the same for oracles `(x, y) ↦ (x, y + G x)` of
  functions `G, H : X → Y` into any finite additive commutative group `Y`; XOR on `{0,1}^n` is
  the case `Y = Fin n → ZMod 2`.
* **Remark `rem:o2h-tight`** (`tight_*`): the instance `q = 1`, `W = {0,1,2}`,
  `P₀ = (0 1)`, `P₁ = id`, `ψ = 4/9|0⟩ - 4/9|1⟩ + 7/9|2⟩` has `ω₀ = ω₁ = 32/81` and
  `⟨Ψ₀, Ψ₁⟩ = 1 - 2s = 17/81`, and a projective measurement (`M = 1 - |Ψ₁⟩⟨Ψ₁|`) separates the
  two runs by more than `√(q(ω₀ + ω₁)) = 8/9`, both for `e = 1` and for `e = 1/2`.

## Route (DEVIATIONS.md)

The note averages over `τ` with the joint concavity of the root fidelity and applies
[AHU19, Lemma 4] to the two mixed states. Here the averaging is done on the real parts of the
inner products of the final states: for each `τ`,
`Re⟨Ψ₀^τ, Ψ₁^τ⟩ ≤ √p₀(τ) √p₁(τ) + √(1-p₀(τ)) √(1-p₁(τ))` (Cauchy–Schwarz on the two
measurement branches), and Cauchy–Schwarz over `τ` gives the same inequality for the averaged
probabilities; `ReproQrom.abs_sqrt_sub_and_abs_sub_le_of_fidelity` turns it into both forms.
This is the pure-state content of the note's chain (eq:concave, eq:fid-norm, lem:ahu); the
statements about `p_b` and `ω_b` are unchanged.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.O2H

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom

/-! ## Model -/

section Model

variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- The in-place oracle `O_P : |w⟩|e⟩ ↦ |P w⟩|e⟩` acting on a state vector on `W × E`. -/
def inPlace (P : Equiv.Perm W) (ψ : W × E → ℂ) : W × E → ℂ :=
  fun x => ψ (P.symm x.1, x.2)

/-- A unitary quantum oracle algorithm with `q` queries to an in-place oracle on `W`, workspace
`E` and inputs in `Z` (note §2.2). The final measurement returns `1` with probability
`‖M Ψ‖²`, for a Hermitian idempotent `M`. -/
structure Alg (W E Z : Type*) [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (q : ℕ) where
  /-- The initial state `ψ_z`. -/
  init : Z → W × E → ℂ
  init_norm : ∀ z, normSq (init z) = 1
  /-- The unitary `U_{j+1}` applied after the `(j+1)`-th query. -/
  U : Fin q → Matrix.unitaryGroup (W × E) ℂ
  /-- The projector `M₁` of the final measurement. -/
  M : Matrix (W × E) (W × E) ℂ
  M_herm : M.IsHermitian
  M_idem : M * M = M

variable {Z : Type*} {q : ℕ}

/-- The state of `A^{O_P}(z)` just before its `(j+1)`-th query, `U_j O_P ⋯ U₁ O_P ψ_z`;
for `j = q` the state just before the final measurement. -/
noncomputable def Alg.stateAt (A : Alg W E Z q) (P : Equiv.Perm W) (z : Z) :
    ℕ → W × E → ℂ
  | 0 => A.init z
  | j + 1 =>
      if h : j < q then (A.U ⟨j, h⟩).1.mulVec (inPlace P (A.stateAt P z j))
      else A.stateAt P z j

/-- The probability that the final measurement of `A^{O_P}(z)` returns `1`. -/
noncomputable def Alg.acceptProb (A : Alg W E Z q) (P : Equiv.Perm W) (z : Z) : ℝ :=
  normSq (A.M.mulVec (A.stateAt P z q))

/-- The probability that measuring the register `W` of `ψ` in the computational basis gives a
point `w` with `P₀ w ≠ P₁ w`, that is, `‖J_S ψ‖²`. -/
noncomputable def diffMass (P₀ P₁ : Equiv.Perm W) (ψ : W × E → ℂ) : ℝ :=
  ∑ x : W × E, if P₀ x.1 ≠ P₁ x.1 then ‖ψ x‖ ^ 2 else 0

/-- A distribution with finite support on triples `(P₀, P₁, z)`: weights `μ` on a finite index
type `T`, pushed forward along `t ↦ (P₀ t, P₁ t, z t)`. -/
structure Dist (W Z T : Type*) [Fintype T] where
  μ : T → ℝ
  μ_nonneg : ∀ t, 0 ≤ μ t
  sum_μ : ∑ t, μ t = 1
  P₀ : T → Equiv.Perm W
  P₁ : T → Equiv.Perm W
  z : T → Z

variable {T : Type*} [Fintype T]

/-- The permutation `P_b` (`b = false` is `P₀`, `b = true` is `P₁`). -/
def Dist.perm (D : Dist W Z T) (b : Bool) : T → Equiv.Perm W :=
  if b then D.P₁ else D.P₀

/-- **Hiding probability** `p_b = Pr[1 ← A^{O_{P_b}}(z) : (P₀, P₁, z) ← D]`. -/
noncomputable def hidingProb (A : Alg W E Z q) (D : Dist W Z T) (b : Bool) : ℝ :=
  ∑ t, D.μ t * A.acceptProb (D.perm b t) (D.z t)

/-- One-way probability of a fixed triple, `ω_b(τ) = (1/q) ∑_{j<q} ‖J_S A_j^{(b)}‖²`. -/
noncomputable def oneWayProbAt (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) (b : Bool) : ℝ :=
  (q : ℝ)⁻¹ * ∑ i : Fin q, diffMass P₀ P₁ (A.stateAt (if b then P₁ else P₀) z i)

/-- **One-way probability** `ω_b`: sample `(P₀, P₁, z) ← D` and `i ←$ [q]`, run
`A^{O_{P_b}}(z)` until just before its `i`-th query, measure `W` to get `w`, return
`[P₀ w ≠ P₁ w]`. -/
noncomputable def oneWayProb (A : Alg W E Z q) (D : Dist W Z T) (b : Bool) : ℝ :=
  ∑ t, D.μ t * oneWayProbAt A (D.P₀ t) (D.P₁ t) (D.z t) b

/-! ## Proof (fixed triple) -/

/-- `J_S^⊥ ψ`: delete the components whose register `W` holds a point of
`S = {w | P₀ w ≠ P₁ w}`. -/
def projAgree (P₀ P₁ : Equiv.Perm W) (ψ : W × E → ℂ) : W × E → ℂ :=
  fun x => if P₀ x.1 ≠ P₁ x.1 then 0 else ψ x

omit [Fintype W] [Fintype E] [DecidableEq E] in
/-- **Claim `claim:o2h-common`.** `O₀ J_S^⊥ = O₁ J_S^⊥`. -/
theorem claim_common (P₀ P₁ : Equiv.Perm W) (ψ : W × E → ℂ) :
    inPlace P₀ (projAgree P₀ P₁ ψ) = inPlace P₁ (projAgree P₀ P₁ ψ) := by
  funext x
  simp only [inPlace, projAgree]
  by_cases ha : P₀ (P₀.symm x.1) ≠ P₁ (P₀.symm x.1)
  · by_cases hc : P₀ (P₁.symm x.1) ≠ P₁ (P₁.symm x.1)
    · rw [ite_eq_left ha, ite_eq_left hc]
    · exfalso
      rw [not_not, Equiv.apply_symm_apply] at hc
      have hac : P₀.symm x.1 = P₁.symm x.1 := P₀.injective (by rw [Equiv.apply_symm_apply, hc])
      apply ha
      rw [hac, hc, Equiv.apply_symm_apply]
  · rw [not_not] at ha
    have hca : P₁.symm x.1 = P₀.symm x.1 := P₁.injective (by rw [← ha, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
    rw [hca]

/-- The auxiliary run `B_j = U_j O J_S^⊥ ⋯ U₁ O J_S^⊥ ψ_z`, written with `O = O_{P₀}`
(by `claim_common` it is the same with `O_{P₁}`). -/
noncomputable def Alg.cutStateAt (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) :
    ℕ → W × E → ℂ
  | 0 => A.init z
  | j + 1 =>
      if h : j < q then
        (A.U ⟨j, h⟩).1.mulVec (inPlace P₀ (projAgree P₀ P₁ (A.cutStateAt P₀ P₁ z j)))
      else A.cutStateAt P₀ P₁ z j

omit [DecidableEq W] [Fintype W] [Fintype E] [DecidableEq E] in
private lemma inPlace_eq_comp (P : Equiv.Perm W) (ψ : W × E → ℂ) :
    inPlace P ψ = fun x => ψ ((P.symm.prodCongr (Equiv.refl E)) x) := rfl

omit [DecidableEq W] [DecidableEq E] in
private lemma normSq_inPlace (P : Equiv.Perm W) (ψ : W × E → ℂ) :
    normSq (inPlace P ψ) = normSq ψ := by
  rw [inPlace_eq_comp]
  exact normSq_comp_equiv _ ψ

private lemma stateAt_succ (A : Alg W E Z q) (P : Equiv.Perm W) (z : Z) {j : ℕ} (h : j < q) :
    A.stateAt P z (j + 1) = (A.U ⟨j, h⟩).1.mulVec (inPlace P (A.stateAt P z j)) := by
  rw [Alg.stateAt, dite_eq_left h]

private lemma cutStateAt_succ (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) {j : ℕ}
    (h : j < q) :
    A.cutStateAt P₀ P₁ z (j + 1) =
      (A.U ⟨j, h⟩).1.mulVec (inPlace P₀ (projAgree P₀ P₁ (A.cutStateAt P₀ P₁ z j))) := by
  rw [Alg.cutStateAt, dite_eq_left h]

/-- Every intermediate state of a run is a unit vector. -/
private lemma normSq_stateAt (A : Alg W E Z q) (P : Equiv.Perm W) (z : Z) :
    ∀ j, normSq (A.stateAt P z j) = 1
  | 0 => A.init_norm z
  | j + 1 => by
      by_cases h : j < q
      · rw [stateAt_succ A P z h, normSq_unitary_mulVec, normSq_inPlace, normSq_stateAt A P z j]
      · rw [Alg.stateAt, dite_eq_right h]
        exact normSq_stateAt A P z j

omit [DecidableEq E] in
private lemma diffMass_nonneg (P₀ P₁ : Equiv.Perm W) (ψ : W × E → ℂ) :
    0 ≤ diffMass P₀ P₁ ψ :=
  sum_nonneg fun x _ => by
    by_cases h : P₀ x.1 ≠ P₁ x.1
    · rw [ite_eq_left h]; positivity
    · rw [ite_eq_right h]

omit [DecidableEq E] in
/-- Pythagoras for `a - J_S^⊥ b = J_S a + J_S^⊥ (a - b)`, with `‖J_S^⊥ v‖ ≤ ‖v‖`. -/
private lemma normSq_sub_projAgree_le (P₀ P₁ : Equiv.Perm W) (a b : W × E → ℂ) :
    normSq (fun x => a x - projAgree P₀ P₁ b x) ≤
      diffMass P₀ P₁ a + normSq (fun x => a x - b x) := by
  unfold normSq diffMass projAgree
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  beta_reduce
  by_cases h : P₀ x.1 ≠ P₁ x.1
  · rw [ite_eq_left h, ite_eq_left h, sub_zero]
    have : 0 ≤ ‖a x - b x‖ ^ 2 := by positivity
    linarith
  · rw [ite_eq_right h, ite_eq_right h, zero_add]

/-- `claim:o2h-branch` for all prefixes `j ≤ q`, with a `range` sum. -/
private lemma claim_branch_aux (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) (b : Bool) :
    ∀ j, j ≤ q →
      normSq (fun x => A.stateAt (if b then P₁ else P₀) z j x - A.cutStateAt P₀ P₁ z j x) ≤
        ∑ i ∈ range j, diffMass P₀ P₁ (A.stateAt (if b then P₁ else P₀) z i)
  | 0, _ => by simp [Alg.stateAt, Alg.cutStateAt, normSq]
  | j + 1, hj => by
      have hjq : j < q := hj
      have ih := claim_branch_aux A P₀ P₁ z b j hjq.le
      have hP : inPlace P₀ (projAgree P₀ P₁ (A.cutStateAt P₀ P₁ z j)) =
          inPlace (if b then P₁ else P₀) (projAgree P₀ P₁ (A.cutStateAt P₀ P₁ z j)) := by
        cases b
        · rfl
        · exact claim_common _ _ _
      rw [sum_range_succ, stateAt_succ A _ z hjq, cutStateAt_succ A P₀ P₁ z hjq, hP]
      have hlin : ∀ (U : Matrix (W × E) (W × E) ℂ) (u v : W × E → ℂ),
          (fun x => U.mulVec u x - U.mulVec v x) = U.mulVec (fun x => u x - v x) :=
        fun U u v => (Matrix.mulVec_sub U u v).symm
      rw [hlin, normSq_unitary_mulVec]
      change normSq (inPlace _ (fun x => A.stateAt _ z j x -
        projAgree P₀ P₁ (A.cutStateAt P₀ P₁ z j) x)) ≤ _
      rw [normSq_inPlace]
      have := normSq_sub_projAgree_le P₀ P₁ (A.stateAt (if b then P₁ else P₀) z j)
        (A.cutStateAt P₀ P₁ z j)
      linarith

/-- **Claim `claim:o2h-branch`**, with `q ω_b(τ)` written out as `∑_{j<q} ‖J_S A_j^{(b)}‖²`:
`‖Ψ_b - B_q‖² ≤ ∑_{j<q} ‖J_S A_j^{(b)}‖²`. -/
theorem claim_branch (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) (b : Bool) :
    normSq (fun x => A.stateAt (if b then P₁ else P₀) z q x - A.cutStateAt P₀ P₁ z q x) ≤
      ∑ i : Fin q, diffMass P₀ P₁ (A.stateAt (if b then P₁ else P₀) z i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => diffMass P₀ P₁ (A.stateAt _ z i)) q]
  exact claim_branch_aux A P₀ P₁ z b q le_rfl

/-! ### Euclidean geometry of state vectors -/

private lemma cInner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    cInner u v = star u ⬝ᵥ v := rfl

private lemma normSq_add_eq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    normSq (fun i => u i + v i) = normSq u + normSq v + 2 * (cInner u v).re := by
  unfold normSq cInner
  rw [Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_sub_eq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    normSq (fun i => u i - v i) = normSq u + normSq v - 2 * (cInner u v).re := by
  unfold normSq cInner
  rw [Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_sub_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    normSq (fun i => u i - v i) = normSq (fun i => v i - u i) := by
  unfold normSq
  exact sum_congr rfl fun i _ => by rw [norm_sub_rev]

/-- Minkowski: `‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
private lemma sqrt_normSq_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Real.sqrt (normSq (fun i => u i + v i)) ≤
      Real.sqrt (normSq u) + Real.sqrt (normSq v) := by
  have h : normSq (fun i => u i + v i) ≤ (Real.sqrt (normSq u) + Real.sqrt (normSq v)) ^ 2 := by
    rw [normSq_add_eq, add_sq, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
    nlinarith [re_cInner_le_sqrt_mul_sqrt u v]
  calc Real.sqrt (normSq (fun i => u i + v i))
      ≤ Real.sqrt ((Real.sqrt (normSq u) + Real.sqrt (normSq v)) ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_sq (by positivity)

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

/-- Cauchy–Schwarz on the two measurement branches: for unit vectors `u, v`,
`Re⟨u, v⟩ ≤ √p_u √p_v + √(1 - p_u) √(1 - p_v)` with `p = ‖M ·‖²`. -/
private lemma re_cInner_le_branches {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) {u v : ι → ℂ} (hu : normSq u = 1)
    (hv : normSq v = 1) :
    (cInner u v).re ≤ Real.sqrt (normSq (M.mulVec u)) * Real.sqrt (normSq (M.mulVec v)) +
      Real.sqrt (1 - normSq (M.mulVec u)) * Real.sqrt (1 - normSq (M.mulVec v)) := by
  have nu := normSq_proj_split hM hI u
  have nv := normSq_proj_split hM hI v
  rw [cInner_proj_split hM hI u v, Complex.add_re]
  have e1 : 1 - normSq (M.mulVec u) = normSq (fun i => u i - M.mulVec u i) := by linarith
  have e2 : 1 - normSq (M.mulVec v) = normSq (fun i => v i - M.mulVec v i) := by linarith
  rw [e1, e2]
  exact add_le_add (re_cInner_le_sqrt_mul_sqrt _ _) (re_cInner_le_sqrt_mul_sqrt _ _)

private lemma normSq_proj_mem {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hI : M * M = M) {u : ι → ℂ} (hu : normSq u = 1) :
    normSq (M.mulVec u) ∈ Set.Icc (0 : ℝ) 1 := by
  have nu := normSq_proj_split hM hI u
  have := normSq_nonneg (fun i => u i - M.mulVec u i)
  exact ⟨normSq_nonneg _, by linarith⟩

/-! ### The fixed-triple bounds -/

private lemma q_mul_oneWayProbAt (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) (b : Bool) :
    (q : ℝ) * oneWayProbAt A P₀ P₁ z b =
      ∑ i : Fin q, diffMass P₀ P₁ (A.stateAt (if b then P₁ else P₀) z i) := by
  unfold oneWayProbAt
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma oneWayProbAt_nonneg (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z)
    (b : Bool) : 0 ≤ oneWayProbAt A P₀ P₁ z b :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => diffMass_nonneg _ _ _)

private lemma acceptProb_mem (A : Alg W E Z q) (P : Equiv.Perm W) (z : Z) :
    A.acceptProb P z ∈ Set.Icc (0 : ℝ) 1 :=
  normSq_proj_mem A.M_herm A.M_idem (normSq_stateAt A P z q)

/-- Triangle inequality through the common run `B_q`, in inner-product form:
`Re⟨Ψ₀, Ψ₁⟩ ≥ 1 - (√(q ω₀(τ)) + √(q ω₁(τ)))² / 2`. -/
private lemma re_cInner_ge (A : Alg W E Z q) (P₀ P₁ : Equiv.Perm W) (z : Z) :
    1 - (Real.sqrt (q * oneWayProbAt A P₀ P₁ z false) +
        Real.sqrt (q * oneWayProbAt A P₀ P₁ z true)) ^ 2 / 2 ≤
      (cInner (A.stateAt P₀ z q) (A.stateAt P₁ z q)).re := by
  have h0 := claim_branch A P₀ P₁ z false
  have h1 := claim_branch A P₀ P₁ z true
  rw [q_mul_oneWayProbAt, q_mul_oneWayProbAt]
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1 ⊢
  have n0 := normSq_stateAt A P₀ z q
  have n1 := normSq_stateAt A P₁ z q
  have hsub := normSq_sub_eq (A.stateAt P₀ z q) (A.stateAt P₁ z q)
  have htri := sqrt_normSq_add_le (fun x => A.stateAt P₀ z q x - A.cutStateAt P₀ P₁ z q x)
    (fun x => A.cutStateAt P₀ P₁ z q x - A.stateAt P₁ z q x)
  simp only [sub_add_sub_cancel] at htri
  rw [normSq_sub_comm (A.cutStateAt P₀ P₁ z q)] at htri
  set s₀ := ∑ i : Fin q, diffMass P₀ P₁ (A.stateAt P₀ z i)
  set s₁ := ∑ i : Fin q, diffMass P₀ P₁ (A.stateAt P₁ z i)
  have hle : Real.sqrt (normSq (fun x => A.stateAt P₀ z q x - A.stateAt P₁ z q x)) ≤
      Real.sqrt s₀ + Real.sqrt s₁ :=
    htri.trans (add_le_add (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt h1))
  have hsq : normSq (fun x => A.stateAt P₀ z q x - A.stateAt P₁ z q x) ≤
      (Real.sqrt s₀ + Real.sqrt s₁) ^ 2 := by
    rw [← Real.sq_sqrt (normSq_nonneg (fun x => A.stateAt P₀ z q x - A.stateAt P₁ z q x))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [hsub, n0, n1] at hsq
  linarith

/-- Weighted Cauchy–Schwarz: `∑ μ √f √g ≤ √(∑ μ f) √(∑ μ g)`. -/
private lemma wsum_sqrt_mul_sqrt_le {T : Type*} [Fintype T] {μ f g : T → ℝ}
    (hμ : ∀ t, 0 ≤ μ t) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) :
    ∑ t, μ t * (Real.sqrt (f t) * Real.sqrt (g t)) ≤
      Real.sqrt (∑ t, μ t * f t) * Real.sqrt (∑ t, μ t * g t) := by
  have hpt : ∀ t, μ t * (Real.sqrt (f t) * Real.sqrt (g t)) =
      Real.sqrt (μ t * f t) * Real.sqrt (μ t * g t) := by
    intro t
    rw [Real.sqrt_mul (hμ t), Real.sqrt_mul (hμ t)]
    have := Real.mul_self_sqrt (hμ t)
    calc μ t * (Real.sqrt (f t) * Real.sqrt (g t))
        = (Real.sqrt (μ t) * Real.sqrt (μ t)) * (Real.sqrt (f t) * Real.sqrt (g t)) := by
          rw [this]
      _ = _ := by ring
  simp_rw [hpt]
  exact sum_sqrt_mul_sqrt_le univ (fun t _ => mul_nonneg (hμ t) (hf t))
    (fun t _ => mul_nonneg (hμ t) (hg t))

/-- The averaging step: per-triple bounds on `r(τ) = Re⟨Ψ₀^τ, Ψ₁^τ⟩` give the two forms of
`thm:o2h` for the averaged probabilities. -/
private lemma avg_bound {T : Type*} [Fintype T] (μ p₀ p₁ s₀ s₁ r : T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t) (hsum : ∑ t, μ t = 1)
    (hp₀ : ∀ t, p₀ t ∈ Set.Icc (0 : ℝ) 1) (hp₁ : ∀ t, p₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hs₀ : ∀ t, 0 ≤ s₀ t) (hs₁ : ∀ t, 0 ≤ s₁ t)
    (hlo : ∀ t, 1 - (Real.sqrt (s₀ t) + Real.sqrt (s₁ t)) ^ 2 / 2 ≤ r t)
    (hhi : ∀ t, r t ≤ Real.sqrt (p₀ t) * Real.sqrt (p₁ t) +
      Real.sqrt (1 - p₀ t) * Real.sqrt (1 - p₁ t)) :
    |Real.sqrt (∑ t, μ t * p₀ t) - Real.sqrt (∑ t, μ t * p₁ t)| ≤
        Real.sqrt (∑ t, μ t * s₀ t) + Real.sqrt (∑ t, μ t * s₁ t) ∧
      |∑ t, μ t * p₀ t - ∑ t, μ t * p₁ t| ≤
        Real.sqrt (∑ t, μ t * s₀ t) + Real.sqrt (∑ t, μ t * s₁ t) := by
  set P₀ := ∑ t, μ t * p₀ t
  set P₁ := ∑ t, μ t * p₁ t
  set S₀ := ∑ t, μ t * s₀ t
  set S₁ := ∑ t, μ t * s₁ t
  have hmem : ∀ p : T → ℝ, (∀ t, p t ∈ Set.Icc (0 : ℝ) 1) →
      ∑ t, μ t * p t ∈ Set.Icc (0 : ℝ) 1 := fun p hp =>
    ⟨sum_nonneg fun t _ => mul_nonneg (hμ t) (hp t).1,
      hsum ▸ sum_le_sum fun t _ => mul_le_of_le_one_right (hμ t) (hp t).2⟩
  have hcompl : ∀ p : T → ℝ, ∑ t, μ t * (1 - p t) = 1 - ∑ t, μ t * p t := fun p => by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum]
  -- pointwise: `1 - (s₀ + s₁)/2 - √s₀√s₁ ≤ √p₀√p₁ + √(1-p₀)√(1-p₁)`
  have hpt : ∀ t, μ t - μ t * s₀ t / 2 - μ t * s₁ t / 2 -
      μ t * (Real.sqrt (s₀ t) * Real.sqrt (s₁ t)) ≤
      μ t * (Real.sqrt (p₀ t) * Real.sqrt (p₁ t)) +
        μ t * (Real.sqrt (1 - p₀ t) * Real.sqrt (1 - p₁ t)) := by
    intro t
    have h := (hlo t).trans (hhi t)
    rw [add_sq, Real.sq_sqrt (hs₀ t), Real.sq_sqrt (hs₁ t)] at h
    have h' := mul_le_mul_of_nonneg_left h (hμ t)
    linarith
  have hsum' := sum_le_sum fun t (_ : t ∈ univ) => hpt t
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, hsum, ← sum_div,
    ← sum_div] at hsum'
  have cs_s := wsum_sqrt_mul_sqrt_le hμ hs₀ hs₁
  have cs_p := wsum_sqrt_mul_sqrt_le hμ (fun t => (hp₀ t).1) (fun t => (hp₁ t).1)
  have cs_q := wsum_sqrt_mul_sqrt_le (f := fun t => 1 - p₀ t) (g := fun t => 1 - p₁ t) hμ
    (fun t => sub_nonneg.mpr (hp₀ t).2) (fun t => sub_nonneg.mpr (hp₁ t).2)
  rw [hcompl, hcompl] at cs_q
  have hS₀ : 0 ≤ S₀ := sum_nonneg fun t _ => mul_nonneg (hμ t) (hs₀ t)
  have hS₁ : 0 ≤ S₁ := sum_nonneg fun t _ => mul_nonneg (hμ t) (hs₁ t)
  have hε : 0 ≤ (Real.sqrt S₀ + Real.sqrt S₁) ^ 2 / 2 := by positivity
  have hfid : 1 - (Real.sqrt S₀ + Real.sqrt S₁) ^ 2 / 2 ≤
      Real.sqrt P₀ * Real.sqrt P₁ + Real.sqrt (1 - P₀) * Real.sqrt (1 - P₁) := by
    rw [add_sq, Real.sq_sqrt hS₀, Real.sq_sqrt hS₁]
    linarith
  have key := abs_sqrt_sub_and_abs_sub_le_of_fidelity (hmem p₀ hp₀) (hmem p₁ hp₁) hε hfid
  have h2 : Real.sqrt (2 * ((Real.sqrt S₀ + Real.sqrt S₁) ^ 2 / 2)) =
      Real.sqrt S₀ + Real.sqrt S₁ := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (by positivity)]
  rw [h2] at key
  exact key

/-! ## Theorem `thm:o2h` -/

/-- **Theorem `thm:o2h` (sharpened double-oracle O2H)**, for `e = 1/2` and `e = 1`:
`|√p₀ - √p₁| ≤ √(q ω₀) + √(q ω₁)` and `|p₀ - p₁| ≤ √(q ω₀) + √(q ω₁)`. -/
theorem o2h (A : Alg W E Z q) (D : Dist W Z T) :
    |Real.sqrt (hidingProb A D false) - Real.sqrt (hidingProb A D true)| ≤
        Real.sqrt (q * oneWayProb A D false) + Real.sqrt (q * oneWayProb A D true) ∧
      |hidingProb A D false - hidingProb A D true| ≤
        Real.sqrt (q * oneWayProb A D false) + Real.sqrt (q * oneWayProb A D true) := by
  have h := avg_bound D.μ (fun t => A.acceptProb (D.P₀ t) (D.z t))
    (fun t => A.acceptProb (D.P₁ t) (D.z t))
    (fun t => q * oneWayProbAt A (D.P₀ t) (D.P₁ t) (D.z t) false)
    (fun t => q * oneWayProbAt A (D.P₀ t) (D.P₁ t) (D.z t) true)
    (fun t => (cInner (A.stateAt (D.P₀ t) (D.z t) q) (A.stateAt (D.P₁ t) (D.z t) q)).re)
    D.μ_nonneg D.sum_μ (fun t => acceptProb_mem A _ _) (fun t => acceptProb_mem A _ _)
    (fun t => mul_nonneg (Nat.cast_nonneg _) (oneWayProbAt_nonneg A _ _ _ _))
    (fun t => mul_nonneg (Nat.cast_nonneg _) (oneWayProbAt_nonneg A _ _ _ _))
    (fun t => re_cInner_ge A _ _ _)
    (fun t => re_cInner_le_branches A.M_herm A.M_idem (normSq_stateAt A _ _ q)
      (normSq_stateAt A _ _ q))
  have hq : ∀ b, (q : ℝ) * oneWayProb A D b =
      ∑ t, D.μ t * (q * oneWayProbAt A (D.P₀ t) (D.P₁ t) (D.z t) b) := fun b => by
    unfold oneWayProb
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hq, hq]
  exact h

end Model

/-! ## Corollary `cor:o2h-xor` -/

section Fun

variable {X Y E Z T : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype T] {q : ℕ}

/-- A distribution with finite support on triples `(G, H, z)` of functions `X → Y` and inputs. -/
structure FunDist (X Y Z T : Type*) [Fintype T] where
  μ : T → ℝ
  μ_nonneg : ∀ t, 0 ≤ μ t
  sum_μ : ∑ t, μ t = 1
  G : T → X → Y
  H : T → X → Y
  z : T → Z

/-- `p_G` (`b = false`) and `p_H` (`b = true`): the probability that `A` outputs `1` with the
oracle `(x, y) ↦ (x, y + G x)`, respectively `(x, y) ↦ (x, y + H x)`. -/
noncomputable def funHidingProb (A : Alg (X × Y) E Z q) (D : FunDist X Y Z T) (b : Bool) : ℝ :=
  ∑ t, D.μ t * A.acceptProb (Quantum.oracleEquiv (if b then D.H t else D.G t)) (D.z t)

/-- `ω_G` (`b = false`) and `ω_H` (`b = true`): in the run with the oracle of `G`, respectively
`H`, the input `x` of a uniformly chosen query, measured just before it, has `G x ≠ H x`. -/
noncomputable def funOneWayProb (A : Alg (X × Y) E Z q) (D : FunDist X Y Z T) (b : Bool) : ℝ :=
  ∑ t, D.μ t * ((q : ℝ)⁻¹ * ∑ i : Fin q, ∑ w : (X × Y) × E,
    if D.G t w.1.1 ≠ D.H t w.1.1 then
      ‖A.stateAt (Quantum.oracleEquiv (if b then D.H t else D.G t)) (D.z t) i w‖ ^ 2
    else 0)

/-- **Corollary `cor:o2h-xor`.** For `e ∈ {1/2, 1}`,
`|p_G^e - p_H^e| ≤ √(q ω_G) + √(q ω_H)`. -/
theorem o2h_fun (A : Alg (X × Y) E Z q) (D : FunDist X Y Z T) :
    |Real.sqrt (funHidingProb A D false) - Real.sqrt (funHidingProb A D true)| ≤
        Real.sqrt (q * funOneWayProb A D false) + Real.sqrt (q * funOneWayProb A D true) ∧
      |funHidingProb A D false - funHidingProb A D true| ≤
        Real.sqrt (q * funOneWayProb A D false) + Real.sqrt (q * funOneWayProb A D true) := by
  let D' : Dist (X × Y) Z T :=
    { μ := D.μ, μ_nonneg := D.μ_nonneg, sum_μ := D.sum_μ,
      P₀ := fun t => Quantum.oracleEquiv (D.G t), P₁ := fun t => Quantum.oracleEquiv (D.H t),
      z := D.z }
  have hp : ∀ b, funHidingProb A D b = hidingProb A D' b := by
    intro b
    cases b <;> rfl
  have hω : ∀ b, funOneWayProb A D b = oneWayProb A D' b := by
    intro b
    unfold funOneWayProb oneWayProb oneWayProbAt diffMass
    refine sum_congr rfl fun t _ => ?_
    congr 2
    refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
    have hiff : Quantum.oracleEquiv (D.G t) w.1 ≠ Quantum.oracleEquiv (D.H t) w.1 ↔
        D.G t w.1.1 ≠ D.H t w.1.1 := by
      simp only [Quantum.oracleEquiv_apply, ne_eq, Prod.mk.injEq, true_and, add_right_inj]
    have hst : A.stateAt (Quantum.oracleEquiv (if b then D.H t else D.G t)) (D.z t) i =
        A.stateAt (if b then D'.P₁ t else D'.P₀ t) (D'.z t) i := by
      cases b <;> rfl
    rw [hst]
    exact if_congr hiff.symm rfl rfl
  rw [hp, hp, hω, hω]
  exact o2h A D'

end Fun

/-! ## Remark `rem:o2h-tight` -/

section Tight

/-- `ψ = 4/9 |0⟩ - 4/9 |1⟩ + 7/9 |2⟩` on `W = Fin 3` (trivial workspace). -/
noncomputable def tightInit : Fin 3 × Unit → ℂ :=
  fun x => ![(4 / 9 : ℂ), -(4 / 9), 7 / 9] x.1

/-- `Ψ₀ = O_{(0 1)} ψ = -4/9 |0⟩ + 4/9 |1⟩ + 7/9 |2⟩`. -/
noncomputable def tightVec : Fin 3 × Unit → ℂ :=
  fun x => ![-(4 / 9 : ℂ), 4 / 9, 7 / 9] x.1

/-- `⟨ψ, ψ⟩ = 1` (dot-product form). -/
lemma tight_dot_self : star tightInit ⬝ᵥ tightInit = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, tightInit, Pi.star_apply]
  simp
  norm_num

/-- `ψ` is a unit vector. -/
lemma normSq_tightInit : normSq tightInit = 1 := by
  have h := cInner_self tightInit
  rw [cInner_eq_dotProduct, tight_dot_self] at h
  exact_mod_cast h.symm

/-- The algorithm of Remark `rem:o2h-tight`: `q = 1`, `U₁ = 1`, initial state `ψ`, and the
measurement `M = 1 - |Ψ₁⟩⟨Ψ₁|` (with `Ψ₁ = ψ`). -/
noncomputable def tightAlg : Alg (Fin 3) Unit Unit 1 where
  init := fun _ => tightInit
  init_norm := fun _ => normSq_tightInit
  U := fun _ => 1
  M := 1 - Matrix.vecMulVec tightInit (star tightInit)
  M_herm := Matrix.isHermitian_one.sub (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star])
  M_idem := by
    have hPP : Matrix.vecMulVec tightInit (star tightInit) *
        Matrix.vecMulVec tightInit (star tightInit) =
        Matrix.vecMulVec tightInit (star tightInit) := by
      rw [Matrix.vecMulVec_mul_vecMulVec, tight_dot_self, one_smul]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP, sub_self, sub_zero]

/-- The point distribution on `(P₀, P₁, z) = ((0 1), id, ())`. -/
noncomputable def tightDist : Dist (Fin 3) Unit Unit where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  sum_μ := by simp
  P₀ := fun _ => Equiv.swap 0 1
  P₁ := fun _ => Equiv.refl _
  z := fun _ => ()

private lemma tight_stateAt_one (P : Equiv.Perm (Fin 3)) :
    tightAlg.stateAt P () 1 = inPlace P tightInit := by
  change tightAlg.stateAt P () (0 + 1) = _
  rw [stateAt_succ tightAlg P () Nat.one_pos]
  exact Matrix.one_mulVec _

private lemma tight_swap_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

private lemma tight_inPlace_swap : inPlace (Equiv.swap 0 1) tightInit = tightVec := by
  funext x
  rcases x with ⟨i, u⟩
  fin_cases i <;> simp [inPlace, tightInit, tightVec, tight_swap_two]

/-- `‖u‖² = r` from `⟨u, u⟩ = r`. -/
private lemma normSq_eq_of_cInner {ι : Type*} [Fintype ι] {u : ι → ℂ} {r : ℝ}
    (h : cInner u u = r) : normSq u = r := by
  rw [cInner_self] at h
  exact_mod_cast h

private lemma tight_cInner_vec : cInner tightVec tightInit = 17 / 81 := by
  simp only [cInner, Fintype.sum_prod_type, Fin.sum_univ_three, tightInit, tightVec]
  simp
  norm_num

private lemma tight_M_mulVec (u : Fin 3 × Unit → ℂ) :
    tightAlg.M.mulVec u = u - (star tightInit ⬝ᵥ u) • tightInit := by
  change (1 - Matrix.vecMulVec tightInit (star tightInit)).mulVec u = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- `ω₀ = ω₁ = s = 32/81`. -/
theorem tight_oneWayProb (b : Bool) : oneWayProb tightAlg tightDist b = 32 / 81 := by
  have h0 : ∀ P, tightAlg.stateAt P () ((0 : Fin 1) : ℕ) = tightInit := fun _ => rfl
  simp only [oneWayProb, oneWayProbAt, Fin.sum_univ_one, h0]
  simp only [tightDist, diffMass, Fintype.sum_prod_type, Fin.sum_univ_three, tightInit]
  simp [tight_swap_two]
  norm_num

/-- `⟨Ψ₀, Ψ₁⟩ = 1 - 2s = 17/81`. -/
theorem tight_cInner :
    cInner (tightAlg.stateAt (Equiv.swap 0 1) () 1) (tightAlg.stateAt (Equiv.refl _) () 1) =
      17 / 81 := by
  rw [tight_stateAt_one, tight_stateAt_one, tight_inPlace_swap]
  exact tight_cInner_vec

/-- `p₀ = 1 - (17/81)² = 6272/6561` and `p₁ = 0` for the measurement `M = 1 - |Ψ₁⟩⟨Ψ₁|`. -/
theorem tight_hidingProb :
    hidingProb tightAlg tightDist false = 6272 / 6561 ∧
      hidingProb tightAlg tightDist true = 0 := by
  simp only [hidingProb, Dist.perm, tightDist, Bool.false_eq_true, ite_false, ite_true,
    Fintype.univ_unit, sum_singleton, one_mul, Alg.acceptProb, tight_stateAt_one,
    tight_inPlace_swap, tight_M_mulVec]
  constructor
  · have hd : star tightInit ⬝ᵥ tightVec = 17 / 81 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, tightInit, tightVec,
        Pi.star_apply]
      simp
      norm_num
    rw [hd]
    apply normSq_eq_of_cInner
    simp only [cInner, Fintype.sum_prod_type, Fin.sum_univ_three, tightInit, tightVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp
    norm_num
  · change normSq (tightInit - (star tightInit ⬝ᵥ tightInit) • tightInit) = 0
    rw [tight_dot_self, one_smul, sub_self]
    simp [normSq]

private lemma tight_sqrt_oneWay : Real.sqrt (1 * (32 / 81 + 32 / 81)) = 8 / 9 := by
  rw [show (1 : ℝ) * (32 / 81 + 32 / 81) = (8 / 9) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **Remark `rem:o2h-tight`.** The bound of `thm:o2h` cannot be replaced by
`√(q(ω₀ + ω₁))`: here `|p₀ - p₁| = 6272/6561 > 8/9 = √(q(ω₀ + ω₁))`. -/
theorem tight_single_sqrt_fails :
    Real.sqrt (1 * (oneWayProb tightAlg tightDist false + oneWayProb tightAlg tightDist true)) <
      |hidingProb tightAlg tightDist false - hidingProb tightAlg tightDist true| := by
  rw [tight_oneWayProb, tight_oneWayProb, tight_hidingProb.1, tight_hidingProb.2,
    tight_sqrt_oneWay, sub_zero, abs_of_pos (by norm_num)]
  norm_num

/-- e = 1/2: `|√p₀ - √p₁| = √(6272/6561) > 8/9`. -/
theorem tight_single_sqrt_fails_half :
    Real.sqrt (1 * (oneWayProb tightAlg tightDist false + oneWayProb tightAlg tightDist true)) <
      |Real.sqrt (hidingProb tightAlg tightDist false) -
        Real.sqrt (hidingProb tightAlg tightDist true)| := by
  rw [tight_oneWayProb, tight_oneWayProb, tight_hidingProb.1, tight_hidingProb.2,
    tight_sqrt_oneWay, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.lt_sqrt (by norm_num)]
  norm_num

end Tight

end ShrincsSecurity.ReproNote.O2H
