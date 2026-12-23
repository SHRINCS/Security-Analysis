module

public import ShrincsSecurity.ReproNote.Ghhm
public import ShrincsSecurity.ReproNote.O2H
public import ShrincsSecurity.ReproNote.FourierJaeger

/-!
# Reprogramming note, Theorem `thm:ghhm`: the note's proof (the algorithm `D`, `G₀`–`G₃`, O2H)

Source: `Reprogramming-note/paper/sections/ghhm.tex` (proof of `thm:ghhm`: "Setting", "The
games", "The algorithm `D`", Claim `claim:ghhm-count`, "The step from `G₁` to `G₂`", "The step
from `G₂` to `G₃`") and `preliminaries.tex` (the model of unitary oracle algorithms, Lemma
`lem:fourier`), version of 2026-12-08.

This file is a second, independent proof of `Ghhm.thm_ghhm` (same statement, same definitions
`Adv`, `MsgDist`, `gameProb`, `pMax`, `sigma`, `qhat` of `ReproNote/Ghhm.lean`) that follows the
note's argument: the bound between `G₁` and `G₂` is `O2H.o2h` applied to an explicit unitary
oracle algorithm `D` (`algD`) with the fixed permutations `P` (identity) and `P'` (`permP'`). It
does not use the overlap (fidelity) induction of `Ghhm.lean`.

## Structure (note step ↦ Lean declaration)

* **Setting, registers of `D`**: `Slot` and `Hist` (the registers `𝖣ᵢ 𝖷ᵢ 𝖷'ᵢ 𝖸'ᵢ`, empty value
  `none`), `RReg` (`𝖱`, empty value `R₀ = (0, x₀, 0)`), `WReg` (`W = 𝖱 𝖧_u 𝖹ᵢ`, the table and
  the registers `𝖹ᵢ` in the dual basis, as `Fourier.FState`), `EReg` (register of `A` and the
  records), `DState`.
* **Unitaries**: `UOp` and `UOp.unitary` ("a linear map preserving the inner product on a finite
  space is unitary"), `UOp.perm` (basis permutations), `UOp.ctrl` (controlled unitaries),
  `hhMat`/`hh` (Householder reflections: the unitary `V_i` exists, no samplability needed,
  `rem:samplable`), `opU`/`listU` (the operations of `FourierJaeger`'s way (b) are unitary).
* **The algorithm `D`**: `writeSlot` (the message copied into `𝖣ᵢ` and `V_i`; `hh_vmsg`),
  `writeR` (the write and erasure of `(i, xᵢ, y'ᵢ)` in `𝖱`), `ctrlStage` (stage `A_k`, its
  random-oracle queries answered by `Hd ∘ FPO ∘ Hd`), `stageD`, `startD`, `accMat`, `permP'`
  (`P'`), `permB` (`O_P`, `O_{P'}`), `algD`, `distD`.
* **The state of `D`**: `PsiD` (just before the query `j`), `ThetaD`, `FinalD`, `stateAt_eq` (from
  `startD_eq`, `stage_lt`, `query_step`, `stage_last`): the branch of the record `h` is the run
  `phiB` of way (b) of `FourierJaeger` along `h` (`opsTo`), with amplitude `amp`.
* **The games**: `game_paths`, `msgExp_paths` (the classical measurements and samplings of
  `def:ghhm` as sums over records), `probGa` (`G₀` and `G₃` in register form), `G0`, `G1`, `G2`,
  `G3` (Lemma `lem:fourier` through `FourierJaeger.hybrid1`/`hybrid3`, `avg_fourier`),
  `gameProb_eq`, `pMax_eq`; `hiding_D` (`p_b = Pr[1 ← G^{ghhm}_b(A)]`).
* **The step from `G₁` to `G₂`**: `claim_ghhm_count` (sparsity and `z_j = 0`, via `SuppInv`),
  `ne_permP'` (`P(w) ≠ P'(w)` only if `y_{x_j} ≠ z_j`), `union_bound`, `slot_bound`,
  `oneWay_le_j`, `oneWay_D_le` (`r ω_b ≤ Σ_b`), and `thm_ghhm_paper` (`O2H.o2h` with `q = r`).

## Encoding notes

* The registers `𝖣ᵢ 𝖷ᵢ 𝖷'ᵢ 𝖸'ᵢ` of the `i`-th reprogramming form one register `Slot` with an
  extra empty value `none`; "write the message into `𝖣ᵢ`, then apply `V_i`" is one unitary
  (`writeSlot`, a Householder reflection controlled by the register of `A` through its message)
  that maps the empty record to `∑_{(x, x'), y'} √(p_d(x, x') / |Y|) |d, (x, x'), y'⟩`.
* The reprogramming `i ∈ [r]` of the note is `j = i - 1 : Fin r` here: `𝖱` holds
  `(j + 1, x_j, y'_j)` and `P'` exchanges `𝖧_{x_j}` with `𝖹_j`. The empty value of `𝖱` is
  `(0, x₀, 0)` with `x₀` an arbitrary point of `X` (the note's `(0, 0^m, 0^n)`).
* `O2H.Alg` has no unitary before the first query, so the initial state of `D` is its state just
  before the first query (stage `A₀`, `V₀` and the write into `𝖱`, applied to `A`'s initial
  state with all other registers empty).
* The range is any finite additive commutative group `Y`, and the table registers are in the dual
  basis, as in `Fourier.lean` and `FourierJaeger.lean`.
* The measurements of the records ("measuring them in the computational basis right after `V_i`
  does not change any output distribution") are proved for `D` directly: the state of `D` is
  `∑_h amp(h) |h⟩ ⊗ φ_h` (`stateAt_eq`), and the measured games are sums over the same records
  (`game_paths`, `msgExp_paths`).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.GhhmPaper

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm

noncomputable section

/-! ## 0. Unitaries from inner-product-preserving linear maps -/

section Unitary

/-- An inner-product-preserving linear map on `Ω → ℂ`. -/
structure UOp (Ω : Type*) [Fintype Ω] where
  toFun : (Ω → ℂ) → Ω → ℂ
  map_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  map_smul : ∀ (c : ℂ) u, toFun (c • u) = c • toFun u
  inner : ∀ u v, cInner (toFun u) (toFun v) = cInner u v

variable {Ω : Type*} [Fintype Ω]

/-- The underlying linear map. -/
def UOp.lin (T : UOp Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun := T.toFun
  map_add' := T.map_add
  map_smul' := T.map_smul

/-- Composition `T₂ ∘ T₁`. -/
def UOp.comp (T₂ T₁ : UOp Ω) : UOp Ω where
  toFun u := T₂.toFun (T₁.toFun u)
  map_add u v := by rw [T₁.map_add, T₂.map_add]
  map_smul c u := by rw [T₁.map_smul, T₂.map_smul]
  inner u v := by rw [T₂.inner, T₁.inner]

/-- The identity. -/
def UOp.id : UOp Ω := ⟨fun u => u, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [DecidableEq Ω]

lemma cInner_single (i k : Ω) :
    cInner (Pi.single i (1 : ℂ)) (Pi.single k 1) = if i = k then 1 else 0 := by
  unfold cInner
  rw [sum_eq_single i]
  · by_cases h : i = k <;> simp [h]
  · intro l _ hl; simp [hl]
  · intro h; exact (h (mem_univ _)).elim

/-- **A linear map preserving the inner product on a finite space is unitary.** -/
noncomputable def UOp.unitary (T : UOp Ω) : Matrix.unitaryGroup Ω ℂ :=
  ⟨LinearMap.toMatrix' T.lin, by
    rw [mem_unitaryGroup_iff']
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, LinearMap.toMatrix'_apply]
    have h := T.inner (Pi.single i 1) (Pi.single k 1)
    rw [cInner_single] at h
    change _ = (1 : Matrix Ω Ω ℂ) i k
    rw [Matrix.one_apply, ← h]
    rfl⟩

lemma UOp.unitary_mulVec (T : UOp Ω) (v : Ω → ℂ) : T.unitary.1.mulVec v = T.toFun v :=
  LinearMap.toMatrix'_mulVec T.lin v

omit [DecidableEq Ω] in
/-- A permutation of the computational basis, `f ↦ f ∘ σ`, is unitary. -/
def UOp.perm (σ : Ω ≃ Ω) : UOp Ω where
  toFun f ω := f (σ ω)
  map_add _ _ := rfl
  map_smul _ _ := rfl
  inner u v := cInner_comp_equiv σ u v

omit [DecidableEq Ω] in
/-- A controlled operation: for `Ω ≃ C × S`, apply `T c` on `S` in the block of the control
value `c`. It is unitary when every `T c` is. -/
def UOp.ctrl {C S : Type*} [Fintype C] [Fintype S] (e : Ω ≃ C × S) (T : C → UOp S) :
    UOp Ω where
  toFun f ω := (T (e ω).1).toFun (fun s => f (e.symm ((e ω).1, s))) (e ω).2
  map_add u v := by
    funext ω
    have h : (fun s => (u + v) (e.symm ((e ω).1, s))) =
        (fun s => u (e.symm ((e ω).1, s))) + (fun s => v (e.symm ((e ω).1, s))) := rfl
    rw [h, (T _).map_add]
    rfl
  map_smul c u := by
    funext ω
    have h : (fun s => (c • u) (e.symm ((e ω).1, s))) =
        c • (fun s => u (e.symm ((e ω).1, s))) := rfl
    rw [h, (T _).map_smul]
    rfl
  inner u v := by
    unfold cInner
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp e.symm (fun ω => star (u ω) * v ω), Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    refine sum_congr rfl fun c _ => ?_
    exact (T c).inner _ _

/-- A unitary matrix as an inner-product-preserving linear map. -/
def UOp.ofMat (U : Matrix.unitaryGroup Ω ℂ) : UOp Ω where
  toFun f := U.1.mulVec f
  map_add u v := Matrix.mulVec_add _ u v
  map_smul c u := Matrix.mulVec_smul _ c u
  inner u v := cInner_unitary_mulVec U u v

end Unitary

/-! ### Householder reflections

"Such a unitary exists because `𝓜` and `X'` are finite" (Setting): a unitary mapping the basis
vector `e_{s₀}` to a unit vector `v` orthogonal to it is the reflection `1 - u u*` with
`u = e_{s₀} - v`. -/

section Householder

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `u = e_{s₀} - v`. -/
def hhVec (s₀ : S) (v : S → ℂ) : S → ℂ := fun s => (if s = s₀ then 1 else 0) - v s

/-- `v` is a unit vector orthogonal to `e_{s₀}`. -/
def HhOK (s₀ : S) (v : S → ℂ) : Prop := v s₀ = 0 ∧ normSq v = 1

/-- The reflection `1 - u u*`. -/
noncomputable def hhMat (s₀ : S) (v : S → ℂ) : Matrix S S ℂ :=
  1 - vecMulVec (hhVec s₀ v) (star (hhVec s₀ v))

lemma normSq_hhVec {s₀ : S} {v : S → ℂ} (h : HhOK s₀ v) : normSq (hhVec s₀ v) = 2 := by
  have hpt : ∀ s, ‖hhVec s₀ v s‖ ^ 2 = (if s = s₀ then 1 else 0) + ‖v s‖ ^ 2 := by
    intro s
    unfold hhVec
    by_cases hs : s = s₀
    · subst hs; simp [h.1]
    · simp [hs]
  unfold normSq
  simp_rw [hpt]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have := h.2
  unfold normSq at this
  rw [this]
  norm_num

lemma hhMat_mem {s₀ : S} {v : S → ℂ} (h : HhOK s₀ v) : hhMat s₀ v ∈ unitaryGroup S ℂ := by
  set u := hhVec s₀ v
  set K : Matrix S S ℂ := vecMulVec u (star u)
  have hK : star K = K := by
    refine Matrix.ext fun a b => ?_
    simp only [K, Matrix.star_apply, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
    ring
  have hu : ∑ l, star (u l) * u l = 2 := by
    have := cInner_self u
    unfold cInner at this
    rw [this, normSq_hhVec h]
    norm_num
  have hKK : K * K = (2 : ℂ) • K := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    simp only [K, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hu, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [mem_unitaryGroup_iff']
  change star (1 - K) * (1 - K) = 1
  rw [star_sub, star_one, hK, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hKK,
    two_smul]
  abel

/-- The Householder unitary (the identity when `v` is not a unit vector orthogonal to
`e_{s₀}`). -/
noncomputable def hh (s₀ : S) (v : S → ℂ) : Matrix.unitaryGroup S ℂ := by
  classical
  exact if h : HhOK s₀ v then ⟨hhMat s₀ v, hhMat_mem h⟩ else 1

/-- The Householder unitary maps `e_{s₀}` to `v`: its column `s₀` is `v`. -/
lemma hh_apply {s₀ : S} {v : S → ℂ} (h : HhOK s₀ v) (s : S) : (hh s₀ v).1 s s₀ = v s := by
  unfold hh
  split_ifs
  change (1 - vecMulVec (hhVec s₀ v) (star (hhVec s₀ v))) s s₀ = v s
  rw [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
  simp only [hhVec, Pi.star_apply, ite_true, h.1, sub_zero, star_one, mul_one]
  by_cases hs : s = s₀ <;> simp [hs, h.1]

end Householder

/-! ## The operations of way (b) are unitary

The run of `D` uses the operations of `FourierJaeger` (`stepB`): unitaries of `A`, queries
`Hd ∘ FPO ∘ Hd` (`fpoQuery`) and exchanges of a table register with a register `𝖹ₖ`. Each is
`Hd ∘ (operation of way (a)) ∘ Hd†` (`FourierJaeger.ftT_stepA`), and the operations of way (a)
permute the basis or act by a unitary on the register of `A`. -/

section OpsU

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E]

open FourierJaeger

omit [DecidableEq E] in
/-- Parseval: `Hd` on the table and fresh registers preserves the inner product. -/
lemma cInner_ftT {R : ℕ} (u v : JA X Y E R → ℂ) : cInner (ftT u) (ftT v) = cInner u v := by
  unfold cInner
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [ftT, star_sum, star_mul']
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  trans ∑ h₁ : (X → Y) × (Fin R → Y), ∑ h₂ : (X → Y) × (Fin R → Y),
      (∑ d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ), star (wt d h₁) * wt d h₂) *
        (star (u (r, h₁)) * v (r, h₂))
  · refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h₂ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun d _ => by ring
  · simp_rw [sum_wt_conj_mul]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_eq_single h₁]
    · simp
    · intro h₂ _ hne; simp [Ne.symm hne]
    · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq E] in
lemma cInner_iftT {R : ℕ} (a b : JB X Y E R → ℂ) : cInner (iftT a) (iftT b) = cInner a b := by
  rw [← cInner_ftT, ftT_iftT, ftT_iftT]

/-- An operation other than an outcome projection. -/
def IsU {R : ℕ} : FourierJaeger.Op X Y E R → Prop
  | .proj _ _ => False
  | _ => True

/-- The basis permutation of a standard query on `JA`. -/
def qEquivA {R : ℕ} : JA X Y E R ≃ JA X Y E R where
  toFun q := (((q.1.1.1, q.1.1.2 - q.2.1 q.1.1.1), q.1.2), q.2)
  invFun q := (((q.1.1.1, q.1.1.2 + q.2.1 q.1.1.1), q.1.2), q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- The basis permutation of an exchange on `JA`. -/
def xEquivA {R : ℕ} (x : X) (k : Fin R) : JA X Y E R ≃ JA X Y E R :=
  Function.Involutive.toPerm (fun q => (q.1, swapT x k q.2))
    (fun q => Prod.ext rfl (swapT_swapT x k q.2))

lemma cInner_stepA {R : ℕ} (op : FourierJaeger.Op X Y E R) (hop : IsU op)
    (u v : JA X Y E R → ℂ) : cInner (stepA op u) (stepA op v) = cInner u v := by
  cases op with
  | unitary U =>
      calc cInner (stepA (.unitary U) u) (stepA (.unitary U) v)
          = ∑ t : (X → Y) × (Fin R → Y), cInner (U.1.mulVec (fun r => u (r, t)))
              (U.1.mulVec (fun r => v (r, t))) :=
            Fintype.sum_prod_type_right
              (fun q : JA X Y E R => star (stepA (.unitary U) u q) * stepA (.unitary U) v q)
        _ = ∑ t : (X → Y) × (Fin R → Y), cInner (fun r => u (r, t)) (fun r => v (r, t)) :=
            sum_congr rfl fun t _ => cInner_unitary_mulVec U _ _
        _ = cInner u v :=
            (Fintype.sum_prod_type_right (fun q : JA X Y E R => star (u q) * v q)).symm
  | query => exact cInner_comp_equiv qEquivA u v
  | proj req o => exact hop.elim
  | exch x k => exact cInner_comp_equiv (xEquivA x k) u v

lemma stepB_eq_ftT {R : ℕ} (op : FourierJaeger.Op X Y E R) (w : JB X Y E R → ℂ) :
    stepB op w = ftT (stepA op (iftT w)) := by
  rw [ftT_stepA, ftT_iftT]

lemma cInner_stepB {R : ℕ} (op : FourierJaeger.Op X Y E R) (hop : IsU op)
    (a b : JB X Y E R → ℂ) : cInner (stepB op a) (stepB op b) = cInner a b := by
  rw [stepB_eq_ftT, stepB_eq_ftT, cInner_ftT, cInner_stepA op hop, cInner_iftT]

lemma stepB_add {R : ℕ} (op : FourierJaeger.Op X Y E R) (a b : JB X Y E R → ℂ) :
    stepB op (a + b) = stepB op a + stepB op b := by
  funext q
  cases op with
  | unitary U =>
      simp only [stepB, unitaryB, mulVec, dotProduct, Pi.add_apply, mul_add, sum_add_distrib]
  | query =>
      simp only [stepB, fpoQuery, Pi.add_apply, mul_add, sum_add_distrib]
  | proj req o =>
      simp only [stepB, Pi.add_apply]
      split_ifs <;> simp
  | exch x k => rfl

lemma stepB_smul {R : ℕ} (op : FourierJaeger.Op X Y E R) (c : ℂ) (a : JB X Y E R → ℂ) :
    stepB op (c • a) = c • stepB op a := by
  funext q
  cases op with
  | unitary U =>
      simp only [stepB, unitaryB, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  | query =>
      simp only [stepB, fpoQuery, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | proj req o =>
      simp only [stepB, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
  | exch x k => rfl

/-- An operation of way (b) as a unitary (the identity for an outcome projection, which is
never used as a unitary). -/
noncomputable def opU {R : ℕ} : FourierJaeger.Op X Y E R → UOp (JB X Y E R)
  | .unitary U => ⟨stepB (.unitary U), stepB_add _, stepB_smul _, cInner_stepB _ trivial⟩
  | .query => ⟨stepB .query, stepB_add _, stepB_smul _, cInner_stepB _ trivial⟩
  | .proj _ _ => UOp.id
  | .exch x k => ⟨stepB (.exch x k), stepB_add _, stepB_smul _, cInner_stepB _ trivial⟩

/-- A list of operations as a unitary. -/
noncomputable def listU {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) : UOp (JB X Y E R) :=
  L.foldl (fun T op => (opU op).comp T) UOp.id

lemma listU_aux {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) (hL : ∀ op ∈ L, IsU op)
    (T : UOp (JB X Y E R)) (w : JB X Y E R → ℂ) :
    (L.foldl (fun T op => (opU op).comp T) T).toFun w = runB L (T.toFun w) := by
  induction L generalizing T with
  | nil => rfl
  | cons op L ih =>
      rw [List.foldl_cons, ih (fun o ho => hL o (List.mem_cons_of_mem _ ho)), runB_cons]
      congr 1
      have hop := hL op List.mem_cons_self
      cases op with
      | unitary U => rfl
      | query => rfl
      | proj req o => exact hop.elim
      | exch x k => rfl

/-- On a list without outcome projections, `listU` is the run of way (b). -/
lemma listU_toFun {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) (hL : ∀ op ∈ L, IsU op)
    (w : JB X Y E R → ℂ) : (listU L).toFun w = runB L w :=
  listU_aux L hL UOp.id w

end OpsU

/-! ## The classical record of a run and the operations along it -/

section Tree

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

open FourierJaeger

/-- Content of the registers `𝖣ᵢ 𝖷ᵢ 𝖷'ᵢ 𝖸'ᵢ` of the `i`-th reprogramming: `none` while they are
empty, `some (dᵢ, (xᵢ, x'ᵢ), y'ᵢ)` once written. -/
abbrev Slot (M X X' Y : Type*) := Option (M × (X × X') × Y)

/-- The registers `(𝖣ᵢ 𝖷ᵢ 𝖷'ᵢ 𝖸'ᵢ)_{i < r}`. -/
abbrev Hist (M X X' Y : Type*) (r : ℕ) := Fin r → Slot M X X' Y

/-- The operations of stage `k` of `A` along the record `h` (the stage that follows the messages
and points recorded in `h 0, …, h (k-1)`). -/
def stageOpsAt : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q →
    Hist M X X' Y r → ℕ → List (FourierJaeger.Op X Y E r)
  | _, _, .done m stage _, _, 0 => stageOps m stage
  | _, _, .done _ _ _, _, _ + 1 => []
  | _, _, .call m stage _ _, _, 0 => stageOps m stage
  | _, _, .call _ _ _ cont, h, k + 1 =>
      match h 0 with
      | none => []
      | some (d, xx, _) => (stageOpsAt (cont d xx) (Fin.tail h) k).map Op.lift

/-- The message measurement at the end of stage `k` along `h` (`none` if there is none). -/
def msgAt : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q →
    Hist M X X' Y r → ℕ → Reg X Y E → Option M
  | _, _, .done _ _ _, _, _ => fun _ => none
  | _, _, .call _ _ msg _, _, 0 => fun ρ => some (msg ρ)
  | _, _, .call _ _ _ cont, h, k + 1 =>
      match h 0 with
      | none => fun _ => none
      | some (d, xx, _) => msgAt (cont d xx) (Fin.tail h) k

/-- The output measurement of the last stage along `h`. -/
def accAt : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q →
    Hist M X X' Y r → Reg X Y E → Bool
  | _, _, .done _ _ accept, _ => accept
  | _, _, .call _ _ _ cont, h =>
      match h 0 with
      | none => fun _ => false
      | some (d, xx, _) => accAt (cont d xx) (Fin.tail h)

/-- The request function of the projection onto the recorded message: outcome `none` exactly
on the components whose message `om ρ` is the one recorded in `o`. -/
def mreq (x₀ : X) (om : Reg X Y E → Option M) (o : Slot M X X' Y) : Reg X Y E → Option X :=
  fun ρ => if om ρ = o.map Prod.fst then none else some x₀

/-- The exchange of the reprogramming `0` at `x`, in game `b` (none for `b = false`). -/
def exchIf {R : ℕ} (b : Bool) (x : X) : List (FourierJaeger.Op X Y E (R + 1)) :=
  if b then [.exch x 0] else []

/-- The operations of the run along the record `h` until the projection onto the message `d_j`
of stage `j` (for `j ≥ r`, the whole run): stage `0`, projection onto `d₀`, exchange at `x₀`
(in game `b = true`), stage `1`, … The `i`-th exchange is with the register `𝖹ᵢ`. -/
def opsTo (x₀ : X) (b : Bool) : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E M X' r q →
    Hist M X X' Y r → ℕ → List (FourierJaeger.Op X Y E r)
  | _, _, .done m stage _, _, _ => stageOps m stage
  | _, _, .call m stage msg _, h, 0 =>
      stageOps m stage ++ [.proj (mreq x₀ (fun ρ => some (msg ρ)) (h 0)) none]
  | _, _, .call m stage msg cont, h, j + 1 =>
      stageOps m stage ++ [.proj (mreq x₀ (fun ρ => some (msg ρ)) (h 0)) none] ++
        match h 0 with
        | none => []
        | some (d, xx, _) =>
            exchIf b xx.1 ++ (opsTo x₀ b (cont d xx) (Fin.tail h) j).map Op.lift

/-- The exchange made by the `k`-th query of `D` to `O_{P'}`, along `h` (game `b`). -/
def exchG {r : ℕ} (b : Bool) (h : Hist M X X' Y r) (k : ℕ) : List (FourierJaeger.Op X Y E r) :=
  if hk : k < r then
    (if b then
      (match h ⟨k, hk⟩ with
        | none => []
        | some (_, xx, _) => [.exch xx.1 ⟨k, hk⟩])
    else [])
  else []

/-- The projection onto the message recorded in `h k`. -/
def projG (x₀ : X) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (h : Hist M X X' Y r)
    (k : ℕ) : List (FourierJaeger.Op X Y E r) :=
  if hk : k < r then [.proj (mreq x₀ (msgAt A h k) (h ⟨k, hk⟩)) none] else []

omit [AddCommGroup Y] in
lemma isU_stageOps {R : ℕ} :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ),
      ∀ op ∈ (stageOps m U : List (FourierJaeger.Op X Y E R)), IsU op
  | 0, U, op, hop => by
      simp only [stageOps, List.mem_singleton] at hop
      subst hop; trivial
  | m + 1, U, op, hop => by
      simp only [stageOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with hop | rfl | rfl
      · exact isU_stageOps m _ op hop
      · trivial
      · trivial

omit [AddCommGroup Y] in
lemma isU_lift {R : ℕ} (op : FourierJaeger.Op X Y E R) (h : IsU op) : IsU op.lift := by
  cases op <;> trivial

omit [Fintype M] [DecidableEq M] [Fintype X'] [AddCommGroup Y] in
lemma isU_stageOpsAt : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) (k : ℕ), ∀ op ∈ stageOpsAt A h k, IsU op
  | _, _, .done m stage _, _, 0 => isU_stageOps m stage
  | _, _, .done _ _ _, _, _ + 1 => fun _ h => by simp [stageOpsAt] at h
  | _, _, .call m stage _ _, _, 0 => isU_stageOps m stage
  | _, _, .call _ _ _ cont, h, k + 1 => by
      intro op hop
      simp only [stageOpsAt] at hop
      split at hop
      · simp at hop
      · simp only [List.mem_map] at hop
        obtain ⟨op', hop', rfl⟩ := hop
        exact isU_lift _ (isU_stageOpsAt _ _ _ op' hop')

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- Stage `k` depends only on the records `h 0, …, h (k-1)`. -/
lemma stageOpsAt_congr : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h h' : Hist M X X' Y r) (k : ℕ), (∀ i : Fin r, (i : ℕ) < k → h i = h' i) →
      stageOpsAt A h k = stageOpsAt A h' k
  | _, _, .done _ _ _, _, _, 0, _ => rfl
  | _, _, .done _ _ _, _, _, _ + 1, _ => rfl
  | _, _, .call _ _ _ _, _, _, 0, _ => rfl
  | _, _, .call _ _ _ cont, h, h', k + 1, hh => by
      have h0 : h 0 = h' 0 := hh 0 (Nat.succ_pos k)
      simp only [stageOpsAt, h0]
      rcases h' 0 with _ | ⟨d, xx, y⟩
      · rfl
      · dsimp only
        rw [stageOpsAt_congr (cont d xx) (Fin.tail h) (Fin.tail h') k
          (fun i hi => hh i.succ (by simp [Fin.val_succ]; omega))]

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- The message of stage `k` depends only on the records `h 0, …, h (k-1)`. -/
lemma msgAt_congr : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h h' : Hist M X X' Y r) (k : ℕ), (∀ i : Fin r, (i : ℕ) < k → h i = h' i) →
      msgAt A h k = msgAt A h' k
  | _, _, .done _ _ _, _, _, _, _ => rfl
  | _, _, .call _ _ _ _, _, _, 0, _ => rfl
  | _, _, .call _ _ _ cont, h, h', k + 1, hh => by
      have h0 : h 0 = h' 0 := hh 0 (Nat.succ_pos k)
      simp only [msgAt, h0]
      rcases h' 0 with _ | ⟨d, xx, y⟩
      · rfl
      · dsimp only
        rw [msgAt_congr (cont d xx) (Fin.tail h) (Fin.tail h') k
          (fun i hi => hh i.succ (by simp [Fin.val_succ]; omega))]

omit [AddCommGroup Y] [Fintype M] [Fintype X'] in
lemma opsTo_zero (x₀ : X) (b : Bool) : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (h : Hist M X X' Y r),
    opsTo x₀ b A h 0 = stageOpsAt A h 0 ++ projG x₀ A h 0
  | _, _, .done _ _ _, _ => by simp [opsTo, stageOpsAt, projG]
  | _, _, .call _ _ _ _, _ => by simp [opsTo, stageOpsAt, projG, msgAt]

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
lemma exchG_tail {r : ℕ} (b : Bool) (h : Hist M X X' Y (r + 1)) (k : ℕ) :
    (exchG b (Fin.tail h) k).map Op.lift = (exchG b h (k + 1) : List (FourierJaeger.Op X Y E _))
    := by
  unfold exchG
  by_cases hk : k < r
  · have hk' : k + 1 < r + 1 := by omega
    rw [dite_eq_left hk, dite_eq_left hk']
    have : h ⟨k + 1, hk'⟩ = Fin.tail h ⟨k, hk⟩ := rfl
    rw [this]
    cases b
    · rfl
    · simp only [ite_true]
      rcases Fin.tail h ⟨k, hk⟩ with _ | ⟨d, xx, y⟩
      · rfl
      · rfl
  · have hk' : ¬ k + 1 < r + 1 := by omega
    rw [dite_eq_right hk, dite_eq_right hk']
    rfl

omit [AddCommGroup Y] [Fintype M] [Fintype X'] in
lemma projG_tail (x₀ : X) {r : ℕ} {q : Fin (r + 1) → ℕ} {m : ℕ}
    {stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ} {msg : Reg X Y E → M}
    {cont : M → X × X' → Adv X Y E M X' r q} (h : Hist M X X' Y (r + 1)) {d : M} {xx : X × X'}
    {y : Y} (h0 : h 0 = some (d, xx, y)) (k : ℕ) :
    (projG x₀ (cont d xx) (Fin.tail h) k).map Op.lift =
      projG x₀ (Adv.call m stage msg cont) h (k + 1) := by
  unfold projG
  by_cases hk : k < r
  · have hk' : k + 1 < r + 1 := by omega
    rw [dite_eq_left hk, dite_eq_left hk']
    simp only [msgAt, h0, List.map_cons, List.map_nil, Op.lift]
    rfl
  · have hk' : ¬ k + 1 < r + 1 := by omega
    rw [dite_eq_right hk, dite_eq_right hk']
    rfl

omit [AddCommGroup Y] [Fintype M] [Fintype X'] in
/-- **The run of `D` step by step**: the operations until the projection onto the message of
stage `k + 1` are those until the message of stage `k`, then the `k`-th exchange (the query of
`D` to `O_{P'}`), stage `k + 1` and the projection onto its message. -/
lemma opsTo_succ (x₀ : X) (b : Bool) : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (h : Hist M X X' Y r) (k : ℕ), k < r →
    (∀ i : Fin r, (i : ℕ) ≤ k → h i ≠ none) →
    opsTo x₀ b A h (k + 1) =
      opsTo x₀ b A h k ++ exchG b h k ++ stageOpsAt A h (k + 1) ++ projG x₀ A h (k + 1)
  | _, _, .done _ _ _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _, _, .call m stage msg cont, h, k, hk, hv => by
      obtain ⟨⟨d, xx, y⟩, h0⟩ := Option.ne_none_iff_exists'.mp (hv 0 (Nat.zero_le _))
      rcases k with _ | k
      · have e1 : exchG b h 0 = (exchIf b xx.1 : List (FourierJaeger.Op X Y E _)) := by
          unfold exchG exchIf
          rw [dite_eq_left (Nat.succ_pos _)]
          cases b
          · rfl
          · simp only [ite_true]
            have : h ⟨0, Nat.succ_pos _⟩ = some (d, xx, y) := h0
            rw [this]
            rfl
        rw [e1, ← projG_tail x₀ h h0]
        simp only [opsTo, stageOpsAt, h0, opsTo_zero, List.map_append, List.append_assoc]
      · have hv' : ∀ i : Fin _, (i : ℕ) ≤ k → Fin.tail h i ≠ none :=
          fun i hi => hv i.succ (by simp [Fin.val_succ]; omega)
        have ih := opsTo_succ x₀ b (cont d xx) (Fin.tail h) k (by omega) hv'
        rw [← exchG_tail, ← projG_tail x₀ h h0]
        simp only [opsTo, stageOpsAt, h0, ih, List.map_append, List.append_assoc]

omit [AddCommGroup Y] [Fintype M] [Fintype X'] in
/-- The operations until the message of stage `j` depend only on the records of the earlier
reprogrammings and on the message recorded in `h j` (not on its point `(x_j, x'_j)` or
`y'_j`). -/
lemma opsTo_congr (x₀ : X) (b : Bool) : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (h h' : Hist M X X' Y r) (j : ℕ),
    (∀ i : Fin r, (i : ℕ) < j → h i = h' i) →
    (∀ i : Fin r, (i : ℕ) = j → (h i).map Prod.fst = (h' i).map Prod.fst) →
    opsTo x₀ b A h j = opsTo x₀ b A h' j
  | _, _, .done _ _ _, _, _, _, _, _ => rfl
  | _, _, .call _ _ msg _, h, h', 0, _, hj => by
      have e : (h 0).map Prod.fst = (h' 0).map Prod.fst := hj 0 rfl
      have e' : (mreq x₀ (fun ρ => some (msg ρ)) (h 0) : Reg X Y E → Option X) =
          mreq x₀ (fun ρ => some (msg ρ)) (h' 0) := by
        funext ρ; simp only [mreq, e]
      simp only [opsTo, e']
  | _, _, .call _ _ _ cont, h, h', j + 1, hlt, hj => by
      have h0 : h 0 = h' 0 := hlt 0 (Nat.succ_pos j)
      simp only [opsTo, h0]
      rcases h' 0 with _ | ⟨d, xx, y⟩
      · rfl
      · dsimp only
        rw [opsTo_congr x₀ b (cont d xx) (Fin.tail h) (Fin.tail h') j
          (fun i hi => hlt i.succ (by simp [Fin.val_succ]; omega))
          (fun i hi => hj i.succ (by simp [Fin.val_succ]; omega))]

end Tree

/-! ## The algorithm `D` -/

section AlgD

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X']

open FourierJaeger

/-- The weight of the record `o` in slot `i` when the slots `0, …, n-1` are written: the
probability `p_d(x, x') / |Y|` of `(d, (x, x'), y')` for a written slot, and the indicator of
the empty value for a slot not yet written. -/
noncomputable def wt (P : MsgDist M X X') (n i : ℕ) : Slot M X X' Y → ℝ
  | none => if i < n then 0 else 1
  | some (d, xx, _) => if i < n then P.p d xx / Fintype.card Y else 0

/-- The weight of a record: `∏ᵢ wt n i (h i)`. -/
noncomputable def wtH (P : MsgDist M X X') (n : ℕ) {r : ℕ} (h : Hist M X X' Y r) : ℝ :=
  ∏ i : Fin r, wt P n i (h i)

/-- The amplitude of a record: `∏ᵢ √(wt n i (h i))`. -/
noncomputable def amp (P : MsgDist M X X') (n : ℕ) {r : ℕ} (h : Hist M X X' Y r) : ℂ :=
  ∏ i : Fin r, ((Real.sqrt (wt P n i (h i)) : ℝ) : ℂ)

variable (X Y E M X') in
/-- The register `𝖱` of a reprogramming request: `(i, x, y')`, with `(0, x₀, 0)` for the empty
register. -/
abbrev RReg (r : ℕ) := Fin (r + 1) × X × Y

variable (X Y) in
/-- The register `W = 𝖱 𝖧_{u} 𝖹₁ ⋯ 𝖹_r` of the oracle of `D`: the request register, the table
registers (in the dual basis, as in `Fourier.FState`) and the registers `𝖹ᵢ`. -/
abbrev WReg (r : ℕ) := RReg X Y r × ((X → AddChar Y ℂ) × (Fin r → AddChar Y ℂ))

variable (X Y E M X') in
/-- The other registers of `D`: the register of `A` and the record registers. -/
abbrev EReg (r : ℕ) := Reg X Y E × Hist M X X' Y r

variable (X Y E M X') in
/-- All registers of `D`. -/
abbrev DState (r : ℕ) := WReg X Y r × EReg X Y E M X' r

instance instDecEqEReg {r : ℕ} : DecidableEq (EReg X Y E M X' r) :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq (Reg X Y E))
    (inferInstance : DecidableEq (Hist M X X' Y r))

noncomputable instance instDecEqWReg {r : ℕ} : DecidableEq (WReg X Y r) := inferInstance

noncomputable instance instDecEqDState {r : ℕ} : DecidableEq (DState X Y E M X' r) :=
  @instDecidableEqProd _ _ instDecEqWReg instDecEqEReg

/-- The empty request register `(0, x₀, 0)`. -/
def R₀ {r : ℕ} (x₀ : X) : RReg X Y r := (0, x₀, 0)

/-- The content `(i, xᵢ, y'ᵢ)` written into `𝖱` for the `i`-th request (`(0, x₀, 0)` if the
record is empty). -/
def Rof {r : ℕ} (x₀ : X) (i : Fin r) : Slot M X X' Y → RReg X Y r
  | none => (0, x₀, 0)
  | some (_, xx, y') => (i.succ, xx.1, y')

/-- The permutation `P'` on basis states: exchange the table entry at `x` with `𝖹ᵢ` when `𝖱`
holds `(i + 1, x, y')`; the identity when `𝖱` holds an index `0`. -/
def pSwap {r : ℕ} (w : WReg X Y r) : WReg X Y r :=
  if h : w.1.1 = 0 then w else (w.1, swapT w.1.2.1 (w.1.1.pred h) w.2)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma pSwap_involutive {r : ℕ} : Function.Involutive (pSwap (X := X) (Y := Y) (r := r)) := by
  intro w
  unfold pSwap
  by_cases h : w.1.1 = 0
  · simp only [h, dite_true]
  · simp only [h, dite_false, swapT_swapT]

/-- **The permutation `P'`** of the note: "`P'` exchanges the entries `y_x` and `z_i` if
`i ≥ 1`, and is the identity if `i = 0`". -/
def permP' {r : ℕ} : Equiv.Perm (WReg X Y r) :=
  Function.Involutive.toPerm pSwap pSwap_involutive

/-- Exchange the empty request `(0, x₀, 0)` with `Rof i (h i)` in `𝖱`, controlled by the record
`h i`: this writes `(i+1, xᵢ, y'ᵢ)` into the empty register `𝖱`, and erases it again ("empties
`𝖱` again by the same write"). -/
def rSwap {r : ℕ} (x₀ : X) (i : Fin r) (ω : DState X Y E M X' r) : DState X Y E M X' r :=
  ((Equiv.swap (R₀ x₀) (Rof x₀ i (ω.2.2 i)) ω.1.1, ω.1.2), ω.2)

omit [Fintype X] [Fintype Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X'] in
lemma rSwap_involutive {r : ℕ} (x₀ : X) (i : Fin r) :
    Function.Involutive (rSwap (E := E) (M := M) (X' := X') (Y := Y) x₀ i) := by
  intro ω
  simp only [rSwap, Equiv.swap_apply_self]

/-- The write of the request into `𝖱`, as a unitary of `D`. -/
def writeR {r : ℕ} (x₀ : X) (i : Fin r) : UOp (DState X Y E M X' r) :=
  UOp.perm (Function.Involutive.toPerm _ (rSwap_involutive x₀ i))

/-- The registers of `D` as (control: `𝖱` and the records) × (the registers on which a stage
acts: the register of `A`, the table and the registers `𝖹ᵢ`). -/
def eStage {r : ℕ} : DState X Y E M X' r ≃ (RReg X Y r × Hist M X X' Y r) × JB X Y E r where
  toFun ω := ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2))
  invFun c := ((c.1.1, c.2.2), (c.2.1, c.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Stage `k` of `A` run by `D`**: the stage `A_k` that follows the recorded messages and
points (its unitaries chosen by the records, which are used only as controls), with its
random-oracle queries answered by `Hd ∘ FPO ∘ Hd` on the table registers. -/
noncomputable def ctrlStage {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (k : ℕ) :
    UOp (DState X Y E M X' r) :=
  UOp.ctrl eStage (fun c => listU (stageOpsAt A c.2 k))

/-- The registers of `D` as (everything but the record `i`) × (the record `i`). -/
def eSlot {r : ℕ} (i : Fin r) :
    DState X Y E M X' r ≃ (WReg X Y r × Reg X Y E × ({j // j ≠ i} → Slot M X X' Y)) ×
      Slot M X X' Y where
  toFun ω := ((ω.1, ω.2.1, fun j => ω.2.2 j), ω.2.2 i)
  invFun c := (c.1.1, c.1.2.1, fun j => if hj : j = i then c.2 else c.1.2.2 ⟨j, hj⟩)
  left_inv ω := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv c := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))) ?_
    · simp [j.2]
    · simp

/-- The record with slot `i` empty and the other slots from `g`. -/
def fillNone {r : ℕ} (i : Fin r) (g : {j // j ≠ i} → Slot M X X' Y) : Hist M X X' Y r :=
  fun j => if hj : j = i then none else g ⟨j, hj⟩

/-- The column of `V_i` on the empty record, for the message `d`:
`∑_{(x, x'), y'} √(p_d(x, x') / |Y|) |d, (x, x'), y'⟩` (for no message, the empty record). -/
noncomputable def vmsg (P : MsgDist M X X') : Option M → Slot M X X' Y → ℂ
  | none => fun o => if o = none then 1 else 0
  | some d => fun o =>
      match o with
      | none => 0
      | some (d', xx, _) => if d' = d then ((Real.sqrt (P.p d xx / Fintype.card Y) : ℝ) : ℂ)
          else 0

/-- **The message register `𝖣ᵢ` and the preparation `V_i`** (Setting: "each message `dᵢ` is
written into a register `𝖣ᵢ` that is not modified afterwards ... the unitary `V_i` maps
`|d⟩_{𝖣ᵢ}|0⟩` to `|d⟩_{𝖣ᵢ} ∑_{(x, x')} √(p_d(x, x')) |x, x'⟩_{𝖷ᵢ𝖷'ᵢ}` and prepares the uniform
superposition `|+⟩` ... in a register `𝖸'ᵢ`. Such a unitary exists because `𝓜` and `X'` are
finite; we never need to implement it efficiently (`rem:samplable`)"). On the records of the
`i`-th reprogramming, controlled by the register of `A` (through its message `d`) and by the
earlier records: the Householder unitary `hh` mapping the empty record to `vmsg P d`, that is,
the copy of `d` into `𝖣ᵢ` followed by `V_i` (`hh_vmsg`). The records are afterwards only used as
controls. -/
noncomputable def writeSlot (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (i : Fin r) : UOp (DState X Y E M X' r) :=
  UOp.ctrl (eSlot i)
    (fun c => UOp.ofMat (hh none (vmsg P (msgAt A (fillNone i c.2.2) i c.2.1))))

/-- The unitary of `D` after the stage `k` of `A`: stage `k`, then (for `k < r`) the preparation
`V_k` and the write of `(k + 1, x_k, y'_k)` into `𝖱`. -/
noncomputable def stageD (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ} (x₀ : X)
    (A : Adv X Y E M X' r q) (k : ℕ) : UOp (DState X Y E M X' r) :=
  if hk : k < r then (writeR x₀ ⟨k, hk⟩).comp ((writeSlot P A ⟨k, hk⟩).comp (ctrlStage A k))
  else ctrlStage A k

/-- The initial state of `D`: `A`'s initial state, all other registers empty. -/
def startD {r : ℕ} (x₀ : X) (init : Reg X Y E → ℂ) : DState X Y E M X' r → ℂ :=
  fun ω => if ω.1 = (R₀ x₀, 0, 0) ∧ ω.2.2 = (fun _ => none) then init ω.2.1 else 0

/-- The final measurement of `D`: the output bit of `A` (on the register of `A`, chosen by the
records). -/
noncomputable def accMat {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) :
    Matrix (DState X Y E M X' r) (DState X Y E M X' r) ℂ :=
  Matrix.diagonal fun ω => if accAt A ω.2.2 ω.2.1 then 1 else 0

omit [DecidableEq E] in
lemma normSq_startD {r : ℕ} (x₀ : X) (init : Reg X Y E → ℂ) :
    normSq (startD (M := M) (X' := X') (r := r) x₀ init) = normSq init := by
  unfold normSq startD
  rw [Fintype.sum_prod_type, sum_eq_single (R₀ x₀, 0, 0)]
  · rw [Fintype.sum_prod_type_right, sum_eq_single (fun _ => none)]
    · simp
    · intro h _ hh; simp [hh]
    · intro hh; exact (hh (mem_univ _)).elim
  · intro w _ hw; simp [hw]
  · intro hh; exact (hh (mem_univ _)).elim

/-- **The algorithm `D`** ("a unitary oracle algorithm `D` that runs `A` and does everything else
that the two games do, and makes its only oracle queries to an in-place oracle on `W`: its
registers include the table registers `𝖧_u`, initially `|0ⁿ⟩`, the register `𝖱`, initially
empty, and the registers `𝖹₁, …, 𝖹_r`, initially `|0ⁿ⟩`; it runs the stages `A₀, …, A_r` and
answers their random-oracle queries with `Hd ∘ FPO ∘ Hd` on the table registers `𝖧_u`; between
the stages `A_{i-1}` and `A_i` ... it applies `V_i`, ... writes `(i, xᵢ, y'ᵢ)` into the empty
register `𝖱`, makes its `i`-th query to the oracle on `W`, empties `𝖱` again, and gives
`(xᵢ, x'ᵢ)` to `A_i`; it outputs the output bit of `A`"). As an `O2H.Alg` with `r` queries: its
initial state is the state just before its first query (stage `A₀`, `V₀`, write into `𝖱`); its
`j`-th unitary empties `𝖱`, runs stage `A_{j+1}` (which receives `(x_j, x'_j)` through the
records it is controlled by) and, if `j + 1 < r`, applies `V_{j+1}` and writes into `𝖱`; its
final measurement is the output bit of `A`. -/
noncomputable def algD (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ} (x₀ : X)
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    O2H.Alg (WReg X Y r) (EReg X Y E M X' r) Unit r where
  init _ := (stageD P x₀ A 0).toFun (startD x₀ init)
  init_norm _ := by
    rw [← cInner_self_re, (stageD P x₀ A 0).inner, cInner_self_re, normSq_startD, hinit]
  U j := ((stageD P x₀ A (j + 1)).comp (writeR x₀ j)).unitary
  M := accMat A
  M_herm := by
    unfold accMat
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext ω
    by_cases h : accAt A ω.2.2 ω.2.1 <;> simp [h]
  M_idem := by
    unfold accMat
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext ω
    by_cases h : accAt A ω.2.2 ω.2.1 <;> simp [h]

end AlgD

/-! ## The state of `D` -/

section StateD

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X']

open FourierJaeger

lemma runB_smul {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) (c : ℂ) (w : JB X Y E R → ℂ) :
    runB L (fun q => c * w q) = fun q => c * runB L w q := by
  induction L generalizing w with
  | nil => rfl
  | cons op L ih =>
      rw [runB_cons, runB_cons]
      have h := stepB_smul op c w
      have h' : stepB op (fun q => c * w q) = fun q => c * stepB op w q := h
      rw [h', ih]

lemma ofMat_apply {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix.unitaryGroup S ℂ)
    (f : S → ℂ) (s : S) : (UOp.ofMat U).toFun f s = ∑ o, U.1 s o * f o := rfl

/-- The column of `V_i` on the empty record is `vmsg P d`. -/
lemma hh_vmsg (P : MsgDist M X X') (om : Option M) (s : Slot M X X' Y) :
    (hh none (vmsg P om)).1 s none = vmsg P om s := by
  cases om with
  | none =>
      have hn : ¬ HhOK none (vmsg (Y := Y) P none) := by
        intro h; have := h.1; simp [vmsg] at this
      unfold hh
      rw [dite_eq_right hn]
      cases s <;> simp [vmsg]
  | some d =>
      refine hh_apply (s₀ := none) (v := vmsg P (some d)) ⟨rfl, ?_⟩ s
      unfold normSq
      rw [Fintype.sum_option]
      simp only [vmsg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      rw [Fintype.sum_prod_type, sum_eq_single d]
      · rw [Fintype.sum_prod_type]
        simp only [ite_true]
        have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
        have h1 : ∀ xx : X × X', ∑ _y : Y,
            ‖((Real.sqrt (P.p d xx / Fintype.card Y) : ℝ) : ℂ)‖ ^ 2 = P.p d xx := by
          intro xx
          rw [sum_const, card_univ, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (div_nonneg (P.p_nonneg d xx) hY.le)]
          field_simp
        simp_rw [h1]
        exact P.sum_p d
      · intro d' _ hd'; simp [hd']
      · intro h; exact (h (mem_univ _)).elim

lemma runB_zero {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) :
    runB L (fun _ : JB X Y E R => (0 : ℂ)) = fun _ => 0 := by
  simpa using runB_smul L 0 (fun _ => 0)

/-! ### Weights and amplitudes -/

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wt_nonneg (P : MsgDist M X X') (n i : ℕ) (o : Slot M X X' Y) : 0 ≤ wt P n i o := by
  rcases o with _ | ⟨d, xx, y⟩ <;> simp only [wt] <;> split_ifs <;>
    first | positivity | exact div_nonneg (P.p_nonneg d xx) (Nat.cast_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
/-- `|amp|² = wtH`. -/
lemma norm_amp_sq (P : MsgDist M X X') (n : ℕ) {r : ℕ} (h : Hist M X X' Y r) :
    ‖amp P n h‖ ^ 2 = wtH P n h := by
  unfold amp wtH
  rw [norm_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (wt_nonneg P n i _)]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma amp_eq_zero (P : MsgDist M X X') (n : ℕ) {r : ℕ} {h : Hist M X X' Y r} (j : Fin r)
    (hj : wt P n j (h j) = 0) : amp P n h = 0 :=
  prod_eq_zero (mem_univ j) (by rw [hj, Real.sqrt_zero, Complex.ofReal_zero])

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
/-- Writing the record of slot `k` multiplies the amplitude by `√(wt (k+1) k (h k))`. -/
lemma amp_succ (P : MsgDist M X X') {r : ℕ} (h : Hist M X X' Y r) (k : Fin r) :
    amp P (k + 1) h =
      amp P k (Function.update h k none) * ((Real.sqrt (wt P (k + 1) k (h k)) : ℝ) : ℂ) := by
  unfold amp
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k)]
  have h1 : ((Real.sqrt (wt P k k (Function.update h k none k)) : ℝ) : ℂ) = 1 := by
    rw [Function.update_self]
    simp [wt]
  have h2 : ∏ j ∈ univ.erase k, ((Real.sqrt (wt P (k + 1) j (h j)) : ℝ) : ℂ) =
      ∏ j ∈ univ.erase k, ((Real.sqrt (wt P k j (Function.update h k none j)) : ℝ) : ℂ) := by
    refine prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    rw [Function.update_of_ne hjk]
    have e : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
    rcases h j with _ | ⟨d, xx, y⟩
    · simp only [wt, e]
    · simp only [wt, e]
  rw [h1, h2]
  ring

/-! ### The operations along a record -/

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] [DecidableEq X'] in
/-- Along a record whose first `k` slots are written, stage `k` ends with a message. -/
lemma msgAt_valid : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) (k : ℕ), k < r → (∀ j : Fin r, (j : ℕ) < k → h j ≠ none) →
    ∃ msg : Reg X Y E → M, msgAt A h k = fun ρ => some (msg ρ)
  | _, _, .done _ _ _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _, _, .call _ _ msg _, _, 0, _, _ => ⟨msg, rfl⟩
  | _, _, .call _ _ _ cont, h, k + 1, hk, hv => by
      obtain ⟨⟨d, xx, y⟩, h0⟩ := Option.ne_none_iff_exists'.mp (hv 0 (Nat.succ_pos k))
      obtain ⟨msg, hmsg⟩ := msgAt_valid (cont d xx) (Fin.tail h) k (by omega)
        (fun j hj => hv j.succ (by simp [Fin.val_succ]; omega))
      exact ⟨msg, by simp only [msgAt, h0]; exact hmsg⟩

/-- The operations of `D` before stage `k`: until the message of stage `k - 1`, then the
`(k-1)`-th exchange. -/
def opsPre (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) : ℕ → List (FourierJaeger.Op X Y E r)
  | 0 => []
  | k + 1 => opsTo x₀ b A h k ++ exchG b h k

omit [DecidableEq X'] [AddCommGroup Y] [Fintype M] [Fintype X'] in
lemma opsPre_congr (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h h' : Hist M X X' Y r) (k : ℕ) (hh : ∀ j : Fin r, (j : ℕ) < k → h j = h' j) :
    opsPre x₀ b A h k = opsPre x₀ b A h' k := by
  rcases k with _ | k
  · rfl
  · simp only [opsPre]
    rw [opsTo_congr x₀ b A h h' k (fun j hj => hh j (by omega))
      (fun j hj => by rw [hh j (by omega)])]
    congr 1
    unfold exchG
    by_cases hk : k < r
    · rw [dite_eq_left hk, dite_eq_left hk, hh ⟨k, hk⟩ (by simp)]
    · rw [dite_eq_right hk, dite_eq_right hk]

omit [DecidableEq X'] [AddCommGroup Y] [Fintype M] [Fintype X'] in
/-- Along a record whose first `k` slots are written (`k ≤ r`), the operations until the
message of stage `k` are those before stage `k`, stage `k` and the projection onto its
message. -/
lemma opsTo_eq_pre (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) (k : ℕ) (hk : k ≤ r) (hv : ∀ j : Fin r, (j : ℕ) < k → h j ≠ none) :
    opsTo x₀ b A h k = opsPre x₀ b A h k ++ stageOpsAt A h k ++ projG x₀ A h k := by
  rcases k with _ | k
  · rw [opsTo_zero]; rfl
  · rw [opsTo_succ x₀ b A h k (by omega) (fun j hj => hv j (by omega))]
    simp only [opsPre, List.append_assoc]

/-! ### The unitaries of `D` on basis states -/

omit [DecidableEq E] [DecidableEq M] [DecidableEq X'] in
lemma writeR_apply {r : ℕ} (x₀ : X) (i : Fin r) (f : DState X Y E M X' r → ℂ)
    (ω : DState X Y E M X' r) : (writeR x₀ i).toFun f ω = f (rSwap x₀ i ω) := rfl

omit [DecidableEq M] [DecidableEq X'] in
lemma ctrlStage_apply {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (k : ℕ)
    (f : DState X Y E M X' r → ℂ) (ω : DState X Y E M X' r) :
    (ctrlStage A k).toFun f ω =
      runB (stageOpsAt A ω.2.2 k) (fun q => f ((ω.1.1, q.2), (q.1, ω.2.2))) (ω.2.1, ω.1.2) := by
  show (listU (stageOpsAt A ω.2.2 k)).toFun _ _ = _
  rw [listU_toFun _ (isU_stageOpsAt A ω.2.2 k)]
  rfl

lemma writeSlot_apply (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (i : Fin r) (f : DState X Y E M X' r → ℂ)
    (ω : DState X Y E M X' r) :
    (writeSlot P A i).toFun f ω = ∑ o, (hh none (vmsg P (msgAt A ω.2.2 i ω.2.1))).1 (ω.2.2 i) o *
      f (ω.1, ω.2.1, Function.update ω.2.2 i o) := by
  have e1 : fillNone i (fun j : {j // j ≠ i} => ω.2.2 j) = Function.update ω.2.2 i none := by
    funext j
    unfold fillNone
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have e2 : msgAt A (Function.update ω.2.2 i none) i = msgAt A ω.2.2 i :=
    msgAt_congr A _ _ i (fun j hj => Function.update_of_ne (fun h => by
      subst h; exact lt_irrefl _ hj) _ _)
  have e3 : ∀ o, (eSlot i).symm ((eSlot i ω).1, o) = (ω.1, ω.2.1, Function.update ω.2.2 i o) := by
    intro o
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    show (if hj : j = i then o else ω.2.2 j) = _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  show ∑ o, (hh none (vmsg P (msgAt A (fillNone i (fun j : {j // j ≠ i} => ω.2.2 j)) i
      ω.2.1))).1 (ω.2.2 i) o * f ((eSlot i).symm ((eSlot i ω).1, o)) = _
  simp only [e1, e2, e3]

lemma stageD_lt (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ} (x₀ : X)
    (A : Adv X Y E M X' r q) (k : ℕ) (hk : k < r) (f : DState X Y E M X' r → ℂ) :
    (stageD P x₀ A k).toFun f =
      (writeR x₀ ⟨k, hk⟩).toFun ((writeSlot P A ⟨k, hk⟩).toFun ((ctrlStage A k).toFun f)) := by
  unfold stageD
  rw [dite_eq_left hk]
  rfl

lemma stageD_last (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ} (x₀ : X)
    (A : Adv X Y E M X' r q) (f : DState X Y E M X' r → ℂ) :
    (stageD P x₀ A r).toFun f = (ctrlStage A r).toFun f := by
  unfold stageD
  rw [dite_eq_right (lt_irrefl r)]

/-! ### The state of `D` before each query

For a record `h`, the vector of the branch of `D` in which the records hold `h` is the run of
way (b) of `FourierJaeger` along `h` (the operations `opsTo`), from the initial state of `A` with
all table registers and all registers `𝖹ᵢ` at `0`; its amplitude is `amp`. -/

/-- The initial state of `A` with all table registers at `0`. -/
def w0 (init : Reg X Y E → ℂ) : FState X Y E → ℂ := fun p => if p.2 = 0 then init p.1 else 0

/-- The branch of `D` along `h` until the message of stage `j`. -/
def phiB (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) (h : Hist M X X' Y r) (j : ℕ) : JB X Y E r → ℂ :=
  runB (opsTo x₀ b A h j) (deltaB0 (w0 init))

/-- The branch of `D` along `h` before stage `k`. -/
def thetaB (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) (h : Hist M X X' Y r) (k : ℕ) : JB X Y E r → ℂ :=
  runB (opsPre x₀ b A h k) (deltaB0 (w0 init))

/-- **The state of `D` just before its query `j`** (with oracle `O_P` for `b = false`, `O_{P'}`
for `b = true`): the records `0, …, j` are written, `𝖱` holds `(j + 1, x_j, y'_j)`. -/
def PsiD (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) : DState X Y E M X' r → ℂ :=
  fun ω => amp P (j + 1) ω.2.2 *
    (if ω.1.1 = Rof x₀ j (ω.2.2 j) then phiB x₀ b A init ω.2.2 j (ω.2.1, ω.1.2) else 0)

/-- The state of `D` before stage `k`: the records `0, …, k-1` are written, `𝖱` is empty. -/
def ThetaD (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (k : ℕ) : DState X Y E M X' r → ℂ :=
  fun ω => amp P k ω.2.2 *
    (if ω.1.1 = R₀ x₀ then thetaB x₀ b A init ω.2.2 k (ω.2.1, ω.1.2) else 0)

/-- The final state of `D`. -/
def FinalD (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) : DState X Y E M X' r → ℂ :=
  fun ω => amp P r ω.2.2 *
    (if ω.1.1 = R₀ x₀ then phiB x₀ b A init ω.2.2 r (ω.2.1, ω.1.2) else 0)

omit [AddCommGroup Y] [Fintype M] in
lemma amp_zero (P : MsgDist M X X') {r : ℕ} (h : Hist M X X' Y r) :
    amp P 0 h = if h = (fun _ => none) then 1 else 0 := by
  by_cases hh : h = fun _ => none
  · subst hh; simp [amp, wt]
  · rw [ite_eq_right hh]
    obtain ⟨j, hj⟩ : ∃ j, h j ≠ none := by
      by_contra hc; push Not at hc; exact hh (funext hc)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hj
    exact amp_eq_zero P 0 j (by rw [hs]; simp [wt])

omit [Fintype M] in
/-- The initial state of `D` is the state before stage `0`. -/
lemma startD_eq (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    startD x₀ init = ThetaD P x₀ b A init 0 := by
  funext ω
  obtain ⟨⟨R, tab, zs⟩, ρ, h⟩ := ω
  simp only [startD, ThetaD, thetaB, opsPre, runB_nil, deltaB0, w0, amp_zero]
  by_cases h1 : h = fun _ => none <;> by_cases h2 : R = R₀ x₀ <;> by_cases h3 : zs = 0 <;>
    by_cases h4 : tab = 0 <;> simp [h1, h2, h3, h4]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma amp_invalid (P : MsgDist M X X') {r : ℕ} {h : Hist M X X' Y r} {n : ℕ}
    (hv : ¬ ∀ j : Fin r, (j : ℕ) < n → h j ≠ none) : amp P n h = 0 := by
  push Not at hv
  obtain ⟨j, hj, hn⟩ := hv
  exact amp_eq_zero P n j (by rw [hn]; simp [wt, hj])

/-- **Stage `k < r` of `D`**: from the state before stage `k`, stage `k`, `V_k` and the write
into `𝖱` give the state before the query `k`. -/
lemma stage_lt (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (k : ℕ) (hk : k < r) :
    (stageD P x₀ A k).toFun (ThetaD P x₀ b A init k) = PsiD P x₀ b A init ⟨k, hk⟩ := by
  funext ω
  obtain ⟨⟨R, w2⟩, ρ, h⟩ := ω
  rw [stageD_lt P x₀ A k hk, writeR_apply, writeSlot_apply]
  simp only [rSwap, ctrlStage_apply]
  set i : Fin r := ⟨k, hk⟩ with hi
  set R' := Equiv.swap (R₀ x₀) (Rof x₀ i (h i)) R with hR'
  have hT : ∀ h' : Hist M X X' Y r,
      (fun q : JB X Y E r => ThetaD P x₀ b A init k ((R', q.2), (q.1, h'))) =
        fun q => (amp P k h' * (if R' = R₀ x₀ then 1 else 0)) * thetaB x₀ b A init h' k q := by
    intro h'; funext q; simp only [ThetaD]; split_ifs <;> ring
  simp only [hT, runB_smul]
  rw [sum_eq_single none]
  · rw [hh_vmsg]
    have hS : stageOpsAt A (Function.update h i none) k = stageOpsAt A h k :=
      stageOpsAt_congr A _ _ k (fun j hj => Function.update_of_ne (fun e => by
        subst e; exact lt_irrefl _ hj) _ _)
    have hθ : thetaB x₀ b A init (Function.update h i none) k = thetaB x₀ b A init h k := by
      unfold thetaB
      rw [opsPre_congr x₀ b A _ h k (fun j hj => Function.update_of_ne (fun e => by
        subst e; exact lt_irrefl _ hj) _ _)]
    have hRR : (R' = R₀ x₀) ↔ (R = Rof x₀ i (h i)) := by
      rw [hR', Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [hS, hθ]
    simp only [PsiD, hRR]
    by_cases hv : ∀ j : Fin r, (j : ℕ) < k → h j ≠ none
    · obtain ⟨msg, hmsg⟩ := msgAt_valid A h k hk hv
      have hφ : phiB x₀ b A init h k =
          runB (projG x₀ A h k) (runB (stageOpsAt A h k) (thetaB x₀ b A init h k)) := by
        unfold phiB thetaB
        rw [opsTo_eq_pre x₀ b A h k hk.le hv, runB_append, runB_append]
      rw [hφ, amp_succ P h i]
      have hproj : ∀ v : JB X Y E r → ℂ, runB (projG x₀ A h k) v (ρ, w2) =
          if msgAt A h k ρ = (h i).map Prod.fst then v (ρ, w2) else 0 := by
        intro v
        unfold projG
        rw [dite_eq_left hk]
        simp only [runB_cons, runB_nil, stepB, mreq]
        split_ifs <;> simp_all
      rw [hproj, hmsg]
      have hk' : ((i : ℕ)) = k := rfl
      rcases hhi : h i with _ | ⟨d, xx, y⟩
      · simp [vmsg, wt]
      · simp only [vmsg, wt, Option.map_some, Option.some.injEq, hk']
        by_cases hd : d = msg ρ
        · subst hd
          simp only [lt_add_one, ite_true]
          split_ifs <;> ring
        · simp only [hd, ite_false, Ne.symm hd]
          split_ifs <;> ring
    · have hik : ((i : Fin r) : ℕ) = k := rfl
      have hv1 : ¬ ∀ j : Fin r, (j : ℕ) < k → Function.update h i none j ≠ none := by
        intro h'
        refine hv fun j hj => ?_
        have hji : j ≠ i := fun e => by subst e; exact lt_irrefl _ hj
        have := h' j hj
        rwa [Function.update_of_ne hji] at this
      have hv2 : ¬ ∀ j : Fin r, (j : ℕ) < (i : ℕ) + 1 → h j ≠ none :=
        fun h' => hv fun j hj => h' j (by omega)
      rw [amp_invalid P hv1, amp_invalid P hv2]
      ring
  · intro o _ ho
    have h0 : amp P k (Function.update h i o) = 0 := by
      obtain ⟨s, rfl⟩ := Option.ne_none_iff_exists'.mp ho
      have hik : ((i : Fin r) : ℕ) = k := rfl
      exact amp_eq_zero P k i (by rw [Function.update_self]; simp [wt, hik])
    simp [h0]
  · intro h; exact (h (mem_univ _)).elim

/-- **The last stage of `D`**: from the state before stage `r`, stage `r` gives the final
state. -/
lemma stage_last (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    (stageD P x₀ A r).toFun (ThetaD P x₀ b A init r) = FinalD P x₀ b A init := by
  funext ω
  obtain ⟨⟨R, w2⟩, ρ, h⟩ := ω
  rw [stageD_last, ctrlStage_apply]
  have hT : (fun q : JB X Y E r => ThetaD P x₀ b A init r ((R, q.2), (q.1, h))) =
      fun q => (amp P r h * (if R = R₀ x₀ then 1 else 0)) * thetaB x₀ b A init h r q := by
    funext q; simp only [ThetaD]; split_ifs <;> ring
  simp only [hT, runB_smul, FinalD]
  by_cases hv : ∀ j : Fin r, (j : ℕ) < r → h j ≠ none
  · have hφ : phiB x₀ b A init h r = runB (stageOpsAt A h r) (thetaB x₀ b A init h r) := by
      unfold phiB thetaB
      rw [opsTo_eq_pre x₀ b A h r le_rfl hv, runB_append, runB_append]
      unfold projG
      rw [dite_eq_right (lt_irrefl r)]
      rfl
    rw [hφ]
    split_ifs <;> ring
  · rw [amp_invalid P hv]
    ring

/-- `O_P` (`b = false`) and `O_{P'}` (`b = true`). -/
def permB {r : ℕ} (b : Bool) : Equiv.Perm (WReg X Y r) := if b then permP' else Equiv.refl _

omit [DecidableEq X'] in
/-- **The query `j` of `D`, then the erasure of `𝖱`**: from the state before the query `j`,
the oracle (`O_P`: nothing; `O_{P'}`: the exchange of `𝖧_{x_j}` with `𝖹_j`) and the erasure
of `𝖱` give the state before stage `j + 1`. -/
lemma query_step (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    (writeR x₀ j).toFun (O2H.inPlace (permB b) (PsiD P x₀ b A init j)) =
      ThetaD P x₀ b A init (j + 1) := by
  funext ω
  obtain ⟨⟨R, w2⟩, ρ, h⟩ := ω
  rw [writeR_apply]
  simp only [rSwap, O2H.inPlace, PsiD, ThetaD]
  have hRR : (Equiv.swap (R₀ x₀) (Rof x₀ j (h j)) R = Rof x₀ j (h j)) ↔ (R = R₀ x₀) := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hθ : thetaB x₀ b A init h (j + 1) = runB (exchG b h j) (phiB x₀ b A init h j) := by
    unfold thetaB phiB
    simp only [opsPre, runB_append]
  rw [hθ]
  rcases Option.eq_none_or_eq_some (h j) with hhj | ⟨⟨d, xx, y⟩, hhj⟩
  · have h0 : amp P (j + 1) h = 0 := amp_eq_zero P _ j (by rw [hhj]; simp [wt])
    simp [h0]
  · have hfst : ∀ w : WReg X Y r, ((permB b).symm w).1 = w.1 := by
      intro w
      cases b
      · rfl
      · show (permP' w).1 = w.1
        simp only [permP', Function.Involutive.coe_toPerm, pSwap]
        split_ifs <;> rfl
    simp only [hfst, hRR]
    by_cases hR : R = R₀ x₀
    · simp only [hR, ite_true]
      congr 1
      have hR' : Equiv.swap (R₀ x₀) (Rof x₀ j (h j)) (R₀ x₀) = (j.succ, xx.1, y) := by
        rw [Equiv.swap_apply_left, hhj]; rfl
      rw [hR']
      cases b
      · have hE : exchG (X := X) (Y := Y) (E := E) false h j = [] := by
          simp [exchG]
        rw [hE]
        rfl
      · have hE : exchG (X := X) (Y := Y) (E := E) true h j = [.exch xx.1 j] := by
          unfold exchG
          rw [dite_eq_left j.2]
          simp only [ite_true]
          rw [show h ⟨(j : ℕ), j.2⟩ = some (d, xx, y) from hhj]
        rw [hE]
        show phiB x₀ true A init h j (ρ, (permP' ((j.succ, xx.1, y), w2)).2) =
          phiB x₀ true A init h j (ρ, swapT xx.1 j w2)
        simp only [permP', Function.Involutive.coe_toPerm, pSwap]
        rw [dite_eq_right (Fin.succ_ne_zero j)]
        simp only [Fin.pred_succ]
    · simp only [hR, ite_false]

/-- **The states of `D`**: with oracle `O_P` (`b = false`) or `O_{P'}` (`b = true`), the state
of `D` just before its query `j < r` is `PsiD j`, and its final state is `FinalD`. -/
lemma stateAt_eq (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    ∀ j, j ≤ r → (algD P x₀ A init hinit).stateAt (permB b) () j =
      if hj : j < r then PsiD P x₀ b A init ⟨j, hj⟩ else FinalD P x₀ b A init
  | 0, _ => by
      show (stageD P x₀ A 0).toFun (startD x₀ init) = _
      rw [startD_eq P x₀ b A init]
      by_cases h0 : 0 < r
      · rw [dite_eq_left h0, stage_lt P x₀ b A init 0 h0]
      · have hr : r = 0 := by omega
        subst hr
        rw [dite_eq_right h0, stage_last]
  | j + 1, hj => by
      have hjr : j < r := by omega
      rw [O2H.Alg.stateAt, dite_eq_left hjr, stateAt_eq P x₀ b A init hinit j hjr.le,
        dite_eq_left hjr]
      show ((stageD P x₀ A (j + 1)).comp (writeR x₀ ⟨j, hjr⟩)).unitary.1.mulVec _ = _
      rw [UOp.unitary_mulVec]
      show (stageD P x₀ A (j + 1)).toFun ((writeR x₀ ⟨j, hjr⟩).toFun
        (O2H.inPlace (permB b) (PsiD P x₀ b A init ⟨j, hjr⟩))) = _
      rw [query_step]
      by_cases h1 : j + 1 < r
      · rw [dite_eq_left h1, stage_lt P x₀ b A init (j + 1) h1]
      · have hr : j + 1 = r := by omega
        rw [dite_eq_right h1]
        subst hr
        exact stage_last P x₀ b A init

/-- The registers of `D` regrouped as (records) × (`𝖱`) × (register of `A`, table, `𝖹`). -/
def eRegroup {r : ℕ} : Hist M X X' Y r × (RReg X Y r × JB X Y E r) ≃ DState X Y E M X' r where
  toFun a := ((a.2.1, a.2.2.2), (a.2.2.1, a.1))
  invFun ω := (ω.2.2, ω.1.1, (ω.2.1, ω.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq Y] [DecidableEq E] [DecidableEq M] [DecidableEq X'] in
lemma sum_DState {r : ℕ} (F : DState X Y E M X' r → ℝ) :
    ∑ ω, F ω = ∑ h : Hist M X X' Y r, ∑ R : RReg X Y r, ∑ q : JB X Y E r,
      F ((R, q.2), (q.1, h)) := by
  rw [← Fintype.sum_equiv eRegroup (fun a => F (eRegroup a)) F (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

end StateD

/-! ## The games `G₀`, …, `G₃` along the records

The games `G^{ghhm}_b` sample the messages, the points and the reprogrammed values classically
(`gameProbFrom`, `msgExpFrom`). Along a fixed record `h` (messages, points and the dummy `y'`),
the run of the game is the straight-line run `opsTo` of `FourierJaeger`, in way (a) (standard
oracle with the table registers `𝖧_u` and the registers `𝖹ᵢ` holding the fresh values, the
reprogramming being the exchange of `𝖧_{xᵢ}` with `𝖹ᵢ`) and in way (b) (Fourier oracle, all
registers starting at `0`). -/

section Games

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X']

open FourierJaeger

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wtH_cons (P : MsgDist M X X') (n : ℕ) {r : ℕ} (o : Slot M X X' Y) (h : Hist M X X' Y r) :
    wtH P (n + 1) (Fin.cons o h : Hist M X X' Y (r + 1)) = wt P (n + 1) 0 o * wtH P n h := by
  unfold wtH
  rw [Fin.prod_univ_succ]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Fin.cons_succ, Fin.val_succ]
  rcases h i with _ | ⟨d, xx, y⟩ <;> simp only [wt, Nat.add_lt_add_iff_right]

omit [AddCommGroup Y] [Fintype M] in
lemma wtH_zero (P : MsgDist M X X') {r : ℕ} (h : Hist M X X' Y r) :
    wtH P 0 h = if h = (fun _ => none) then 1 else 0 := by
  by_cases hh : h = fun _ => none
  · subst hh; simp [wtH, wt]
  · rw [ite_eq_right hh]
    obtain ⟨j, hj⟩ : ∃ j, h j ≠ none := by
      by_contra hc; push Not at hc; exact hh (funext hc)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hj
    exact prod_eq_zero (mem_univ j) (by rw [hs]; simp [wt])

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]
  [Fintype M] [Fintype X'] [DecidableEq X'] in
lemma projReq_mreq (x₀ : X) (msg : Reg X Y E → M) (s : M × (X × X') × Y)
    (ψ : Reg X Y E → ℂ) :
    projReq (mreq x₀ (fun ρ => some (msg ρ)) (some s : Slot M X X' Y)) none ψ =
      projMsg msg s.1 ψ := by
  funext ρ
  simp only [projReq, mreq, projMsg, Option.map_some, Option.some.injEq]
  by_cases h : msg ρ = s.1 <;> simp [h]

/-- One call of the game in way (a) with registers: stage, projection onto the message, the
exchange of `𝖧_x` with `𝖹₀` (game `b = true`: `H(x)` resampled to the value `f` of `𝖹₀`), and the
rest of the run, which does not touch `𝖹₀`. -/
lemma outP_runA_call (b : Bool) {R : ℕ} (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (req : Reg X Y E → Option X)
    (x : X) (L : List (FourierJaeger.Op X Y E R)) (H : X → Y) (f : Y) (F : Fin R → Y)
    (ψ : Reg X Y E → ℂ) :
    outP acc (runA (stageOps m stage ++ [.proj req none] ++ (exchIf b x ++ L.map Op.lift))
        (deltaA (H, Fin.cons f F) ψ)) =
      outP acc (runA L (deltaA ((if b then Function.update H x f else H), F)
        (projReq req none (stageA H m stage ψ)))) := by
  simp only [runA_append, runA_stageOps_delta, runA_cons, runA_nil, stepA_proj_delta]
  cases b
  · simp only [exchIf, Bool.false_eq_true, ite_false, runA_nil, outP_runA_map_lift,
      sum_outP_deltaA_cons, Fin.tail_cons]
  · simp only [exchIf, ite_true, runA_cons, runA_nil, stepA_exch_delta, outP_runA_map_lift,
      sum_outP_deltaA_cons]
    simp only [swapT, Fin.cons_zero, Fin.update_cons_zero, Fin.tail_cons]

omit [DecidableEq Y] [AddCommGroup Y] in
lemma card_fin_succ_fun (R : ℕ) :
    (Fintype.card (Fin (R + 1) → Y) : ℝ) = Fintype.card Y * Fintype.card (Fin R → Y) := by
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_pow]
  ring

omit [DecidableEq X'] in
/-- **The game `G^{ghhm}_b` along the records** (the measurements of the messages and the
samplings, written as a sum over their outcomes): the output probability of game `b` from
`H` and `ψ` is the sum over records `h` of their weight times the average over the fresh values
`F` of the output probability of the straight-line run along `h` in way (a). -/
theorem game_paths (x₀ : X) (b : Bool) (P : MsgDist M X X') : ∀ {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y) (ψ : Reg X Y E → ℂ),
    gameProbFrom b P A H ψ = (Fintype.card (Fin r → Y) : ℝ)⁻¹ *
      ∑ h : Hist M X X' Y r, ∑ F : Fin r → Y,
        wtH P r h * outP (accAt A h) (runA (opsTo x₀ b A h r) (deltaA (H, F) ψ))
  | _, _, .done m stage accept, H, ψ => by
      simp only [Fintype.sum_unique, gameProbFrom, wtH, univ_eq_empty, prod_empty, one_mul,
        Fintype.card_unique, Nat.cast_one, inv_one, accAt, opsTo, runA_stageOps_delta,
        outP_deltaA]
  | _, _, .call m stage msg cont, H, ψ => by
      simp only [gameProbFrom]
      rw [sum_fun_fin_succ, Fintype.sum_option]
      simp only [wtH_cons, wt, Nat.succ_pos, ite_true, zero_mul, sum_const_zero, zero_add]
      conv_rhs => rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun xx _ => ?_
      simp only [accAt, opsTo, Fin.cons_zero, Fin.tail_cons]
      simp only [sum_fun_fin_succ (fun F : Fin (_ + 1) → Y => _), outP_runA_call,
        projReq_mreq]
      simp_rw [game_paths x₀ b P (cont d xx)]
      rw [card_fin_succ_fun]
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [mul_sum]
      rw [sum_comm]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_sum]
      refine sum_congr rfl fun h' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun F _ => ?_
      rw [mul_inv]
      field_simp

/-- `f` of the message recorded in a slot (`0` for an empty slot). -/
def fOf (f : M → ℝ) : Slot M X X' Y → ℝ
  | none => 0
  | some (d, _, _) => f d

omit [AddCommGroup Y] in
lemma sum_wtH_zero (P : MsgDist M X X') {r : ℕ} (g : Hist M X X' Y r → ℝ) :
    ∑ h : Hist M X X' Y r, wtH P 0 h * g h = g (fun _ => none) := by
  simp only [wtH_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

omit [AddCommGroup Y] [DecidableEq E] in
lemma outP_true_deltaA {R : ℕ} (a : (X → Y) × (Fin R → Y)) (ψ : Reg X Y E → ℂ) :
    outP (fun _ => true) (deltaA a ψ) = normSq ψ := by
  rw [outP_deltaA]
  simp [normSq]

/-- **The expectation of `f(d_{j+1})` in `G^{ghhm}_b` along the records**: as `game_paths`, with
the run stopped at the projection onto the message of stage `j`. -/
theorem msgExp_paths (x₀ : X) (b : Bool) (P : MsgDist M X X') (f : M → ℝ) : ∀ {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y) (ψ : Reg X Y E → ℂ) (j : ℕ)
    (hj : j < r),
    msgExpFrom b P f A H ψ j = (Fintype.card (Fin r → Y) : ℝ)⁻¹ *
      ∑ h : Hist M X X' Y r, ∑ F : Fin r → Y,
        wtH P (j + 1) h * fOf f (h ⟨j, hj⟩) *
          outP (fun _ => true) (runA (opsTo x₀ b A h j) (deltaA (H, F) ψ))
  | _, _, .done _ _ _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _, .call m stage msg cont, H, ψ, 0, hj => by
      rename_i r q
      simp only [msgExpFrom]
      rw [sum_fun_fin_succ, Fintype.sum_option]
      have e0 : ∀ (o : Slot M X X' Y) (h' : Hist M X X' Y r),
          (Fin.cons o h' : Hist M X X' Y (r + 1)) ⟨0, hj⟩ = o := fun _ _ => rfl
      simp only [wtH_cons, wt, Nat.succ_pos, ite_true, zero_mul, sum_const_zero, zero_add,
        opsTo, runA_append, runA_stageOps_delta, runA_cons, runA_nil, stepA_proj_delta,
        outP_true_deltaA, Fin.cons_zero, projReq_mreq, e0, sum_const, card_univ, nsmul_eq_mul,
        fOf]
      simp only [wtH_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq',
        mem_univ, ite_true]
      rw [mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type]
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hc : (Fintype.card (Fin (r + 1) → Y) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
      field_simp
      rw [← sum_div, P.sum_p d]
      field_simp
  | _, _, .call m stage msg cont, H, ψ, j + 1, hj => by
      simp only [msgExpFrom]
      rw [sum_fun_fin_succ, Fintype.sum_option]
      simp only [wtH_cons, wt, Nat.succ_pos, ite_true, zero_mul, sum_const_zero, zero_add]
      conv_rhs => rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun xx _ => ?_
      have e : ∀ (o : Slot M X X' Y) (h' : Hist M X X' Y _),
          (Fin.cons o h' : Hist M X X' Y (_ + 1)) ⟨j + 1, hj⟩ = h' ⟨j, by omega⟩ :=
        fun o h' => Fin.cons_succ (α := fun _ => Slot M X X' Y) o h' ⟨j, by omega⟩
      simp only [e, opsTo, Fin.cons_zero, Fin.tail_cons]
      simp only [sum_fun_fin_succ (fun F : Fin (_ + 1) → Y => _), outP_runA_call,
        projReq_mreq]
      simp_rw [msgExp_paths x₀ b P f (cont d xx) _ _ j (by omega)]
      rw [card_fin_succ_fun]
      simp only [mul_sum]
      rw [sum_comm]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_sum]
      refine sum_congr rfl fun h' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun F _ => ?_
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [mul_inv]
      field_simp

omit [DecidableEq E] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] in
lemma deltaB0_w0 {R : ℕ} (init : Reg X Y E → ℂ) :
    deltaB0 (R := R) (w0 init) = fun q => if q.2 = 0 then init q.1 else 0 :=
  deltaB0_init init

/-- **Lemma `lem:fourier` along a record** (`FourierJaeger.hybrid1`, `FourierJaeger.hybrid3`):
the average over the random function `H` and the fresh values `F` of the run in way (a) has the
output probability of the run in way (b), from all registers at `0`. -/
lemma avg_fourier {R : ℕ} (L : List (FourierJaeger.Op X Y E R)) (acc : Reg X Y E → Bool)
    (init : Reg X Y E → ℂ) :
    (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, ((Fintype.card (Fin R → Y) : ℝ)⁻¹ *
        ∑ F : Fin R → Y, outP acc (runA L (deltaA (H, F) init))) =
      outP acc (runB L (deltaB0 (w0 init))) := by
  rw [deltaB0_w0, ← hybrid3, ← hybrid1, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, mul_inv, ← mul_sum, mul_assoc]

/-- **The games `G₀` (`b = false`) and `G₃` in register form**: the run along the records with
the standard oracle `StO'` on the truth table of `H` held in the registers `𝖧_u`, the registers
`𝖹ᵢ` holding fresh uniform values, and the `i`-th reprogramming (game `b = true`) the exchange
of `𝖧_{xᵢ}` with `𝖹ᵢ`; averaged over `H` and the fresh values, and summed over the records
with their weights. -/
def probGa (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) : ℝ :=
  ∑ h : Hist M X X' Y r, wtH P r h * ((Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y,
    ((Fintype.card (Fin r → Y) : ℝ)⁻¹ * ∑ F : Fin r → Y,
      outP (accAt A h) (runA (opsTo x₀ b A h r) (deltaA (H, F) init))))

omit [DecidableEq X'] in
/-- The games of `def:ghhm` in register form (`game_paths`, averaged over `H`). -/
theorem gameProb_eq_probGa (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    gameProb b P A init = probGa x₀ b P A init := by
  unfold gameProb probGa
  simp_rw [game_paths x₀ b P A, ← mul_sum]
  rw [Finset.sum_comm (β := ℝ), mul_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum]
  ring

omit [DecidableEq X'] in
/-- **Lemma `lem:fourier` for the games in register form**: replacing `StO'` by
`Hd ∘ FPO ∘ Hd` with all table registers and all registers `𝖹ᵢ` initialised to `0` (way (b))
does not change the output probability along any record (`avg_fourier`). -/
theorem probGa_eq_fourier (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    probGa x₀ b P A init =
      ∑ h : Hist M X X' Y r, wtH P r h * outP (accAt A h) (phiB x₀ b A init h r) := by
  unfold probGa phiB
  exact sum_congr rfl fun h _ => by rw [avg_fourier]

omit [DecidableEq X'] in
/-- **`Pr[G^{ghhm}_b] = ∑_h wt(h) ‖M φ_h‖²`**: the output probability of game `b` is that of the
runs of way (b) along the records. -/
theorem gameProb_eq (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    gameProb b P A init =
      ∑ h : Hist M X X' Y r, wtH P r h * outP (accAt A h) (phiB x₀ b A init h r) := by
  rw [gameProb_eq_probGa x₀, probGa_eq_fourier]

/-- **`p^{j+1}_{max,b}` along the records**: the expectation in game `b` of `max_u p^{j+1}(u)` is
the sum over records of their weight, `max_u p_{d_j}(u)` and `‖φ_h‖²` in way (b). -/
theorem pMax_eq [Nonempty X] (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    pMax b P A init j = ∑ h : Hist M X X' Y r, wtH P (j + 1) h * fOf P.maxMarg (h j) *
      outP (fun _ => true) (phiB x₀ b A init h j) := by
  unfold pMax phiB
  simp_rw [msgExp_paths x₀ b P P.maxMarg A _ init j j.2, ← mul_sum]
  rw [Finset.sum_comm (β := ℝ), mul_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← avg_fourier, ← mul_sum, ← mul_sum]
  ring

end Games

/-! ## Claim `claim:ghhm-count`: sparsity and the registers `𝖹ⱼ` -/

section Count

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X']

open FourierJaeger

/-- Every component with non-zero amplitude has at most `n` table entries different from `0`,
and the registers `𝖹ₖ`, `k ≥ K`, hold `0`. -/
def SuppInv {R : ℕ} (n K : ℕ) (w : JB X Y E R → ℂ) : Prop :=
  ∀ q, w q ≠ 0 → (univ.filter fun u => q.2.1 u ≠ 0).card ≤ n ∧
    ∀ k : Fin R, K ≤ (k : ℕ) → q.2.2 k = 0

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma SuppInv.mono {R : ℕ} {n n' K K' : ℕ} {w : JB X Y E R → ℂ} (h : SuppInv n K w)
    (hn : n ≤ n') (hK : K ≤ K') : SuppInv n' K' w := fun q hq =>
  ⟨(h q hq).1.trans hn, fun k hk => (h q hq).2 k (hK.trans hk)⟩

omit [DecidableEq E] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] in
lemma suppInv_deltaB0 {R : ℕ} (init : Reg X Y E → ℂ) :
    SuppInv 0 0 (deltaB0 (R := R) (w0 init)) := by
  intro q hq
  rw [deltaB0_w0] at hq
  by_cases h : q.2 = 0
  · refine ⟨?_, fun k _ => by rw [h]; rfl⟩
    rw [show q.2.1 = 0 from congrArg Prod.fst h]
    simp
  · exact absurd (by simp [h]) hq

lemma suppInv_unitary {R : ℕ} {n K : ℕ} {w : JB X Y E R → ℂ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (h : SuppInv n K w) : SuppInv n K (stepB (.unitary U) w) := by
  intro q hq
  have : ∃ r, w (r, q.2) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hq
    simp only [stepB, unitaryB, mulVec, dotProduct]
    exact sum_eq_zero fun r _ => by rw [hc r, mul_zero]
  obtain ⟨r, hr⟩ := this
  exact h (r, q.2) hr

omit [Fintype Y] [DecidableEq Y] in
lemma card_filter_update_le (D : X → AddChar Y ℂ) (x : X) (χ : AddChar Y ℂ) :
    (univ.filter fun u => Function.update D x χ u ≠ 0).card ≤
      (univ.filter fun u => D u ≠ 0).card + 1 := by
  calc (univ.filter fun u => Function.update D x χ u ≠ 0).card
      ≤ (insert x (univ.filter fun u => D u ≠ 0)).card := by
        refine card_le_card fun u hu => ?_
        simp only [mem_filter, mem_univ, true_and] at hu
        by_cases hux : u = x
        · rw [hux]; exact Finset.mem_insert_self x _
        · rw [Function.update_of_ne hux] at hu
          exact mem_insert_of_mem (by simp [hu])
    _ ≤ _ := card_insert_le _ _

lemma suppInv_query {R : ℕ} {n K : ℕ} {w : JB X Y E R → ℂ} (h : SuppInv n K w) :
    SuppInv (n + 1) K (stepB .query w) := by
  intro q hq
  have : ∃ χ y, w (((q.1.1.1, y), q.1.2), Function.update q.2.1 q.1.1.1 (q.2.1 q.1.1.1 * χ),
      q.2.2) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hq
    simp only [stepB, fpoQuery]
    exact sum_eq_zero fun χ _ => by
      rw [sum_eq_zero fun y _ => by rw [hc χ y, mul_zero], mul_zero]
  obtain ⟨χ, y, hw⟩ := this
  obtain ⟨h1, h2⟩ := h _ hw
  refine ⟨?_, h2⟩
  have e := card_filter_update_le (Function.update q.2.1 q.1.1.1 (q.2.1 q.1.1.1 * χ)) q.1.1.1
    (q.2.1 q.1.1.1)
  rw [Function.update_idem, Function.update_eq_self] at e
  exact e.trans (by simpa using h1)

lemma suppInv_proj {R : ℕ} {n K : ℕ} {w : JB X Y E R → ℂ} (req : Reg X Y E → Option X)
    (o : Option X) (h : SuppInv n K w) : SuppInv n K (stepB (.proj req o) w) := by
  intro q hq
  simp only [stepB] at hq
  split_ifs at hq
  · exact h q hq
  · exact absurd rfl hq

/-- The exchange at the index `K` (the next register `𝖹_K`, which holds `0`) does not increase
the number of non-zero table entries: "it can only turn a non-zero entry into `0ⁿ`". -/
lemma suppInv_exch {R : ℕ} {n K : ℕ} {w : JB X Y E R → ℂ} (x : X) (hK : K < R)
    (h : SuppInv n K w) : SuppInv n (K + 1) (stepB (.exch x ⟨K, hK⟩) w) := by
  intro q hq
  simp only [stepB] at hq
  obtain ⟨h1, h2⟩ := h _ hq
  have hz : q.2.1 x = 0 := by
    have := h2 ⟨K, hK⟩ le_rfl
    simpa [swapT] using this
  refine ⟨?_, fun k hk => ?_⟩
  · refine (card_le_card fun u hu => ?_).trans h1
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    by_cases hux : u = x
    · subst hux; exact absurd hz hu
    · simp only [swapT]; rw [Function.update_of_ne hux]; exact hu
  · have := h2 k (by omega)
    have hk' : k ≠ ⟨K, hK⟩ := fun e => by subst e; simp at hk
    simpa [swapT, Function.update_of_ne hk'] using this

lemma suppInv_stageOps {R : ℕ} {n K : ℕ} :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) {w : JB X Y E R → ℂ},
      SuppInv n K w → SuppInv (n + m) K (runB (stageOps m U) w)
  | 0, U, w, h => by
      simp only [stageOps, runB_cons, runB_nil]
      exact suppInv_unitary _ h
  | m + 1, U, w, h => by
      simp only [stageOps, runB_append, runB_cons, runB_nil]
      have := suppInv_query (suppInv_stageOps m (fun k => U k.castSucc) h)
      exact suppInv_unitary _ (by rwa [Nat.add_assoc] at this)

omit [AddCommGroup Y] in
lemma stageOps_map_lift {R : ℕ} :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ),
      (stageOps m U : List (FourierJaeger.Op X Y E R)).map Op.lift = stageOps m U
  | 0, U => rfl
  | m + 1, U => by
      simp only [stageOps, List.map_append, stageOps_map_lift m, List.map_cons, List.map_nil]
      rfl

omit [Fintype M] [DecidableEq M] [Fintype X'] [DecidableEq X'] [AddCommGroup Y] in
/-- Along a record whose first `k` slots are written, stage `k` is a stage of `A` with `q_k`
queries. -/
lemma stageOpsAt_eq : ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) (k : ℕ) (hk : k ≤ r), (∀ j : Fin r, (j : ℕ) < k → h j ≠ none) →
    ∃ U : Fin (q ⟨k, Nat.lt_succ_of_le hk⟩ + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ,
      stageOpsAt A h k = stageOps _ U
  | _, _, .done _ stage _, _, 0, _, _ => ⟨stage, rfl⟩
  | _, _, .call _ stage _ _, _, 0, _, _ => ⟨stage, rfl⟩
  | _, _, .call _ _ _ cont, h, k + 1, hk, hv => by
      obtain ⟨⟨d, xx, y⟩, h0⟩ := Option.ne_none_iff_exists'.mp (hv 0 (Nat.succ_pos k))
      obtain ⟨U, hU⟩ := stageOpsAt_eq (cont d xx) (Fin.tail h) k (by omega)
        (fun j hj => hv j.succ (by simp [Fin.val_succ]; omega))
      refine ⟨U, ?_⟩
      simp only [stageOpsAt, h0, hU, stageOps_map_lift]
      rfl

lemma qhat_zero' {r : ℕ} (q : Fin (r + 1) → ℕ) (hr : 0 < r) :
    qhat q ⟨0, hr⟩ = q ⟨0, Nat.succ_pos r⟩ := by
  unfold qhat
  simp

lemma qhat_succ' {r : ℕ} (q : Fin (r + 1) → ℕ) (k : ℕ) (hk : k + 1 < r) :
    qhat q ⟨k + 1, hk⟩ = qhat q ⟨k, by omega⟩ + q ⟨k + 1, by omega⟩ := by
  unfold qhat
  rw [Fin.sum_univ_castSucc]
  rfl

omit [Fintype M] [Fintype X'] [DecidableEq X'] in
lemma suppInv_projG (x₀ : X) {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (h : Hist M X X' Y r) (k : ℕ) {n K : ℕ} {w : JB X Y E r → ℂ} (hw : SuppInv n K w) :
    SuppInv n K (runB (projG x₀ A h k) w) := by
  unfold projG
  split_ifs
  · exact suppInv_proj _ _ hw
  · exact hw

omit [DecidableEq X'] [Fintype M] [Fintype X'] in
/-- **Claim `claim:ghhm-count`** ("Just before the `j`-th query of `D`, with either oracle, every
basis state in the support has `𝖱 = (j, x_j, y'_j)`, `z_j = 0ⁿ`, and at most `q̂_j` indices `u`
with `y_u ≠ 0ⁿ`"; the proof: a query to `Hd ∘ FPO ∘ Hd` "changes the content of at most one
register `𝖧_x`", and `O_{P'}` "at its `k`-th query with `k < j`, exchanges `y_{x_k}` with
`z_k = 0ⁿ`, so it can only turn a non-zero entry into `0ⁿ`"). In the branch of the record `h`
(`phiB`, the state `PsiD` restricted to the records `h`), every basis state in the support has
`z_k = 0` for all `k ≥ j` and at most `q̂_j` non-zero table entries; `𝖱` holds `Rof j (h j)` by
the definition of `PsiD`. The consequence "`P(w) ≠ P'(w)` if and only if `y_{x_j} ≠ 0ⁿ`" is
`ne_permP'` with `z_j = 0`. -/
theorem claim_ghhm_count (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (h : Hist M X X' Y r) :
    ∀ (k : ℕ) (hk : k < r), (∀ j : Fin r, (j : ℕ) < k → h j ≠ none) →
      SuppInv (qhat q ⟨k, hk⟩) k (phiB x₀ b A init h k)
  | 0, hk, _ => by
      unfold phiB
      rw [opsTo_zero, runB_append, qhat_zero' q hk]
      obtain ⟨U, hU⟩ := stageOpsAt_eq A h 0 (Nat.zero_le _) (fun j hj => absurd hj (by omega))
      rw [hU]
      refine suppInv_projG x₀ A h 0 ?_
      simpa using suppInv_stageOps _ U (suppInv_deltaB0 (R := r) init)
  | k + 1, hk, hv => by
      have ih := claim_ghhm_count x₀ b A init h k (by omega) (fun j hj => hv j (by omega))
      unfold phiB at ih ⊢
      rw [opsTo_succ x₀ b A h k (by omega) (fun j hj => hv j (by omega)), runB_append,
        runB_append, runB_append, qhat_succ' q k hk]
      refine suppInv_projG x₀ A h (k + 1) ?_
      obtain ⟨U, hU⟩ := stageOpsAt_eq A h (k + 1) hk.le hv
      rw [hU]
      refine suppInv_stageOps _ U ?_
      unfold exchG
      rw [dite_eq_left (by omega : k < r)]
      cases b
      · exact ih.mono le_rfl (Nat.le_succ k)
      · simp only [ite_true]
        rcases h ⟨k, by omega⟩ with _ | ⟨d, xx, y⟩
        · exact ih.mono le_rfl (Nat.le_succ k)
        · simp only [runB_cons, runB_nil]
          exact suppInv_exch xx.1 (by omega) ih

end Count

/-! ## The step from `G₁` to `G₂`: the one-way probabilities of `D` -/

section OneWay

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  [DecidableEq X']

open FourierJaeger

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma valid_of_wtH {P : MsgDist M X X'} {n : ℕ} {r : ℕ} {h : Hist M X X' Y r}
    (hw : wtH P n h ≠ 0) : ∀ j : Fin r, (j : ℕ) < n → h j ≠ none := by
  intro j hj hn
  apply hw
  exact prod_eq_zero (mem_univ j) (by rw [hn]; simp [wt, hj])

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wtH_nonneg (P : MsgDist M X X') (n : ℕ) {r : ℕ} (h : Hist M X X' Y r) : 0 ≤ wtH P n h :=
  prod_nonneg fun i _ => wt_nonneg P n i _

/-- The point `x` of a record (`x₀` for the empty record). -/
def xOf (x₀ : X) : Slot M X X' Y → X
  | none => x₀
  | some (_, xx, _) => xx.1

omit [DecidableEq X'] in
/-- `‖J_S ψ‖²` for the state `PsiD j` before the query `j`: the components with
`P(w) ≠ P'(w)`. -/
lemma diffMass_PsiD (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    O2H.diffMass (Equiv.refl _) permP' (PsiD P x₀ b A init j) =
      ∑ h : Hist M X X' Y r, wtH P (j + 1) h * ∑ w : JB X Y E r,
        (if (Rof x₀ j (h j), w.2) ≠ permP' (Rof x₀ j (h j), w.2) then
          ‖phiB x₀ b A init h j w‖ ^ 2 else 0) := by
  unfold O2H.diffMass
  rw [sum_DState]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (Rof x₀ j (h j)), mul_sum]
  · refine sum_congr rfl fun w _ => ?_
    simp only [PsiD, Equiv.refl_apply, ite_true, norm_mul, mul_pow, norm_amp_sq]
    split_ifs <;> simp
  · intro R _ hR
    refine sum_eq_zero fun w _ => ?_
    simp [PsiD, hR]
  · intro hh; exact (hh (mem_univ _)).elim

omit [Fintype M] [DecidableEq M] [Fintype X'] [DecidableEq X'] [Fintype X] [Fintype Y]
  [DecidableEq Y] in
/-- `P(w) ≠ P'(w)` for `𝖱 = (j + 1, x, y')` only if the table entry at `x` differs from
`z_j`. -/
lemma ne_permP' {r : ℕ} (x₀ : X) (j : Fin r) (s : M × (X × X') × Y)
    (w2 : (X → AddChar Y ℂ) × (Fin r → AddChar Y ℂ))
    (hne : (Rof x₀ j (some s), w2) ≠ permP' (Rof x₀ j (some s), w2)) :
    w2.1 s.2.1.1 ≠ w2.2 j := by
  intro heq
  apply hne
  simp only [permP', Function.Involutive.coe_toPerm, pSwap, Rof]
  rw [dite_eq_right (Fin.succ_ne_zero j), Fin.pred_succ]
  refine Prod.ext rfl ?_
  obtain ⟨H, F⟩ := w2
  simp only [swapT] at heq ⊢
  refine Prod.ext ?_ ?_
  · funext u
    by_cases hu : u = s.2.1.1
    · subst hu; simp [heq]
    · simp [Function.update_of_ne hu]
  · funext k
    by_cases hk : k = j
    · subst hk; simp [heq]
    · simp [Function.update_of_ne hk]

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [DecidableEq X'] in
/-- The union bound: if every table with non-zero amplitude has at most `n` non-zero entries,
the probability that the sampled point `x` (marginal `p_d`) is one of them is at most
`n · max_u p_d(u)`. -/
lemma union_bound [Nonempty X] (P : MsgDist M X X') (d : M) {R : ℕ} (n : ℕ)
    (φ : JB X Y E R → ℂ)
    (hφ : ∀ w, φ w ≠ 0 → (univ.filter fun u => w.2.1 u ≠ 0).card ≤ n) :
    ∑ xx : X × X', P.p d xx * ∑ w : JB X Y E R, (if w.2.1 xx.1 ≠ 0 then ‖φ w‖ ^ 2 else 0) ≤
      n * P.maxMarg d * normSq φ := by
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold normSq
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : φ w = 0
  · simp [hw]
  have hsum : ∑ xx : X × X', P.p d xx * (if w.2.1 xx.1 ≠ 0 then ‖φ w‖ ^ 2 else 0) =
      (∑ u ∈ univ.filter (fun u => w.2.1 u ≠ 0), P.marg d u) * ‖φ w‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_mul, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    unfold MsgDist.marg
    split_ifs with hu
    · rw [sum_mul]
    · simp
  rw [hsum]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∑ u ∈ univ.filter (fun u => w.2.1 u ≠ 0), P.marg d u
      ≤ ∑ _u ∈ univ.filter (fun u => w.2.1 u ≠ 0), P.maxMarg d :=
        sum_le_sum fun u _ => le_sup' (P.marg d) (mem_univ u)
    _ = (univ.filter fun u => w.2.1 u ≠ 0).card * P.maxMarg d := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ n * P.maxMarg d := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hφ w hw) ?_
        exact le_trans (sum_nonneg fun x' _ => P.p_nonneg d _)
          (le_sup' (P.marg d) (mem_univ (Classical.arbitrary X)))

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [DecidableEq X'] in
/-- The union bound for one record slot, averaged over the sampled point `(x, x')` and `y'`;
the branch `Φ t` does not depend on them. -/
lemma slot_bound [Nonempty X] (P : MsgDist M X X') (d : M) {R : ℕ} (W : ℝ) (hW : 0 ≤ W)
    (n : ℕ) (Φ : (X × X') × Y → JB X Y E R → ℂ) (hconst : ∀ t t', Φ t = Φ t')
    (hsupp : W ≠ 0 → ∀ t w, Φ t w ≠ 0 → (univ.filter fun u => w.2.1 u ≠ 0).card ≤ n) :
    ∑ xx : X × X', ∑ y : Y, (P.p d xx / Fintype.card Y * W) *
        ∑ w : JB X Y E R, (if w.2.1 xx.1 ≠ 0 then ‖Φ (xx, y) w‖ ^ 2 else 0) ≤
      ∑ xx : X × X', ∑ y : Y, (n : ℝ) * ((P.p d xx / Fintype.card Y * W) * P.maxMarg d *
        normSq (Φ (xx, y))) := by
  rcases isEmpty_or_nonempty ((X × X') × Y) with he | ⟨⟨t₁⟩⟩
  · have : IsEmpty (X × X') ∨ IsEmpty Y := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨a⟩, ⟨c⟩⟩ := hc
      exact he.false (a, c)
    rcases this with h1 | h1 <;> simp
  by_cases hW0 : W = 0
  · simp [hW0]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [fun t => hconst t t₁]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hub := union_bound P d n (Φ t₁) (hsupp hW0 t₁)
  have e1 : ∀ xx : X × X', (Fintype.card Y : ℝ) * ((P.p d xx / Fintype.card Y * W) *
      ∑ w : JB X Y E R, (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)) =
      W * (P.p d xx * ∑ w : JB X Y E R, (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)) := by
    intro xx; field_simp
  have e2 : ∀ xx : X × X', (Fintype.card Y : ℝ) * ((n : ℝ) * ((P.p d xx / Fintype.card Y * W) *
      P.maxMarg d * normSq (Φ t₁))) = P.p d xx * (n * W * P.maxMarg d * normSq (Φ t₁)) := by
    intro xx; field_simp
  simp_rw [e1, e2, ← mul_sum, ← sum_mul, P.sum_p d, one_mul]
  calc W * ∑ xx : X × X', P.p d xx *
        ∑ w : JB X Y E R, (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)
      ≤ W * (n * P.maxMarg d * normSq (Φ t₁)) := mul_le_mul_of_nonneg_left hub hW
    _ = _ := by ring

/-- The registers of `D`'s records split at the slot `i`. -/
def splitE {r : ℕ} (i : Fin r) :
    Hist M X X' Y r ≃ Slot M X X' Y × ({k // k ≠ i} → Slot M X X' Y) where
  toFun h := (h i, fun k => h k)
  invFun p k := if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  left_inv h := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  right_inv p := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp
    · simp [k.2]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
  [DecidableEq M] [Fintype X'] [DecidableEq X'] in
lemma splitE_symm_self {r : ℕ} (i : Fin r) (o : Slot M X X' Y) (g : {k // k ≠ i} → Slot M X X' Y) :
    (splitE i).symm (o, g) i = o := by
  simp [splitE]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
  [DecidableEq M] [Fintype X'] [DecidableEq X'] in
lemma splitE_symm_ne {r : ℕ} (i : Fin r) (o : Slot M X X' Y) (g : {k // k ≠ i} → Slot M X X' Y)
    (k : Fin r) (hk : k ≠ i) : (splitE i).symm (o, g) k = g ⟨k, hk⟩ := by
  simp [splitE, hk]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wtH_splitE (P : MsgDist M X X') (n : ℕ) {r : ℕ} (i : Fin r) (o : Slot M X X' Y)
    (g : {k // k ≠ i} → Slot M X X' Y) :
    wtH P n ((splitE i).symm (o, g)) = wt P n i o * ∏ k : {k // k ≠ i}, wt P n k (g k) := by
  unfold wtH
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, splitE_symm_self]
  congr 1
  exact prod_congr rfl fun k _ => by rw [splitE_symm_ne i o g k k.2]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wt_lt_none (P : MsgDist M X X') {n i : ℕ} (h : i < n) :
    wt (Y := Y) P n i none = 0 := by
  simp [wt, h]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M] [DecidableEq X']
  in
lemma wt_lt_some (P : MsgDist M X X') {n i : ℕ} (h : i < n) (s : M × (X × X') × Y) :
    wt P n i (some s) = P.p s.1 s.2.1 / Fintype.card Y := by
  obtain ⟨d, xx, y⟩ := s
  simp [wt, h]

omit [DecidableEq Y] [DecidableEq E] in
lemma outP_true {R : ℕ} (v : JB X Y E R → ℂ) : outP (fun _ => true) v = normSq v := by
  simp [outP, normSq]

/-- **The one-way probability of the query `j` of `D`** ("First, fix `j` ... Second, the outcome
`c` fixes the set `T(c)` ... By the union bound ... Third, we average over `c`"): the probability
that measuring `W` just before the query `j` gives a point with `P(w) ≠ P'(w)` is at most
`q̂_j · p^{j+1}_{max,b}`. -/
theorem oneWay_le_j [Nonempty X] (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    O2H.diffMass (Equiv.refl _) permP' (PsiD P x₀ b A init j) ≤
      qhat q j * pMax b P A init j := by
  rw [diffMass_PsiD, pMax_eq x₀ b P A init j, mul_sum]
  -- First: `P(w) ≠ P'(w)` only if the table entry at `x_j` is non-zero (`claim:ghhm-count`).
  calc ∑ h : Hist M X X' Y r, wtH P (j + 1) h * ∑ w : JB X Y E r,
        (if (Rof x₀ j (h j), w.2) ≠ permP' (Rof x₀ j (h j), w.2) then
          ‖phiB x₀ b A init h j w‖ ^ 2 else 0)
      ≤ ∑ h : Hist M X X' Y r, wtH P (j + 1) h * ∑ w : JB X Y E r,
        (if w.2.1 (xOf x₀ (h j)) ≠ 0 then ‖phiB x₀ b A init h j w‖ ^ 2 else 0) := by
        refine sum_le_sum fun h _ => ?_
        by_cases hw : wtH P (j + 1) h = 0
        · simp [hw]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (wtH_nonneg _ _ _)
        have hv := valid_of_wtH hw
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hv j (Nat.lt_succ_self _))
        by_cases hφ : phiB x₀ b A init h j w = 0
        · simp [hφ]
        have hz := (claim_ghhm_count x₀ b A init h j j.2 (fun i hi => hv i (by omega)) w
          hφ).2 j le_rfl
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso
          rw [hs] at h1
          exact ne_permP' x₀ j s w.2 h1 (by rw [hz]; simpa [hs, xOf] using h2)
        · exact sq_nonneg _
        · exact le_rfl
    _ ≤ _ := by
        -- Second and third: the union bound in the slot `j`, averaged over the other records.
        rw [← Fintype.sum_equiv (splitE j).symm _ _ (fun _ => rfl),
          ← Fintype.sum_equiv (splitE j).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (Slot M X X' Y)))]
        refine sum_le_sum fun g _ => ?_
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [wtH_splitE, splitE_symm_self, wt_lt_none P (Nat.lt_succ_self j),
          wt_lt_some P (Nat.lt_succ_self j), zero_mul, mul_zero, zero_add]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine sum_le_sum fun d _ => ?_
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp only [xOf, fOf, outP_true]
        refine slot_bound P d (∏ k : {k // k ≠ j}, wt P (j + 1) k (g k))
          (prod_nonneg fun k _ => wt_nonneg _ _ _ _) _
          (fun t => phiB x₀ b A init ((splitE j).symm (some (d, t), g)) j) ?_ ?_
        · intro t t'
          unfold phiB
          rw [opsTo_congr x₀ b A _ ((splitE j).symm (some (d, t'), g)) j
            (fun i hi => by
              have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
              rw [splitE_symm_ne _ _ _ i hij, splitE_symm_ne _ _ _ i hij])
            (fun i hi => by
              have hij : i = j := Fin.ext hi
              subst hij
              rw [splitE_symm_self, splitE_symm_self]; rfl)]
        · intro hW t w hφ
          refine (claim_ghhm_count x₀ b A init _ j j.2 (fun i hi => ?_) w hφ).1
          have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
          rw [splitE_symm_ne _ _ _ i hij]
          intro hn
          apply hW
          refine prod_eq_zero (mem_univ ⟨i, hij⟩) ?_
          rw [hn]
          simp [wt]
          omega

end OneWay

/-! ## The O2H step and the theorem -/

section Main

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

open FourierJaeger

/-- The fixed permutations `P₀ := P` (the identity) and `P₁ := P'`, and the empty input. -/
def distD {r : ℕ} : O2H.Dist (WReg X Y r) Unit Unit where
  μ _ := 1
  μ_nonneg _ := zero_le_one
  sum_μ := by simp
  P₀ _ := Equiv.refl _
  P₁ _ := permP'
  z _ := ()

lemma acceptProb_D [DecidableEq X'] (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ)
    (hinit : normSq init = 1) :
    (algD P x₀ A init hinit).acceptProb (permB b) () =
      ∑ h : Hist M X X' Y r, wtH P r h * outP (accAt A h) (phiB x₀ b A init h r) := by
  unfold O2H.Alg.acceptProb
  rw [stateAt_eq P x₀ b A init hinit r le_rfl, dite_eq_right (lt_irrefl r)]
  show normSq ((accMat A).mulVec (FinalD P x₀ b A init)) = _
  unfold normSq accMat
  simp only [Matrix.mulVec_diagonal]
  rw [sum_DState]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (R₀ x₀)]
  · unfold outP
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [FinalD, ite_true, norm_mul, mul_pow, norm_amp_sq]
    by_cases ha : accAt A h w.1 <;> simp [ha]
  · intro R _ hR
    refine sum_eq_zero fun w _ => ?_
    simp [FinalD, hR]
  · intro hh; exact (hh (mem_univ _)).elim

/-- **Game `G₀`** ("`G₀` is `G^{ghhm}_0(A)` with the random oracle simulated by `StO'` on the
truth table of `H`, held in the registers `𝖧_u`, and with step 3(b) replaced by a query to the
in-place oracle `O_P` on `W` ... `Pr[G₀] = Pr[1 ← G^{ghhm}_0(A)]`"). -/
theorem G0 (x₀ : X) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    probGa x₀ false P A init = gameProb false P A init :=
  (gameProb_eq_probGa x₀ false P A init).symm

/-- **Game `G₁`** ("`G₁` is `G₀` with the registers `𝖧_u` initialized to `|0ⁿ⟩` and the oracle
`Hd ∘ FPO ∘ Hd` in place of `StO'`. By `lem:fourier` without reprogramming ...
`Pr[G₁] = Pr[G₀]`"): the run of `D` with oracle `O_P` has the output probability of `G₀`. -/
theorem G1 [DecidableEq X'] (P : MsgDist M X X') (x₀ : X) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    (algD P x₀ A init hinit).acceptProb (permB false) () = probGa x₀ false P A init := by
  rw [acceptProb_D, probGa_eq_fourier]

/-- **Game `G₂`** ("`G₂` is `G₁` with `O_{P'}` in place of `O_P`, so the `i`-th reprogramming now
exchanges `𝖧_{xᵢ}` with `𝖹ᵢ`"), and **the step from `G₂` to `G₃`** ("So `G₂` is the run (b) of
`lem:fourier`, with `𝖹ᵢ` as the fresh register of the `i`-th reprogramming request. By
`lem:fourier`, `G₂` has the output distribution of the run (a), in which the random oracle is
reprogrammed at `xᵢ` to a fresh uniform value"): the run of `D` with oracle `O_{P'}` has the
output probability of the run (a). -/
theorem G2 [DecidableEq X'] (P : MsgDist M X X') (x₀ : X) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    (algD P x₀ A init hinit).acceptProb (permB true) () = probGa x₀ true P A init := by
  rw [acceptProb_D, probGa_eq_fourier]

/-- **Game `G₃`** ("`G₃` is `G^{ghhm}_1(A)` ... This is step 3(b) of `G^{ghhm}_1(A)`, where the
value `y'ᵢ` is uniform, independent of everything else, and not shown to `A`. Hence
`Pr[G₂] = Pr[G₃]`"): the run (a), with the reprogramming as the exchange with a register holding
a fresh uniform value, is `G^{ghhm}_1`. -/
theorem G3 (x₀ : X) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) :
    probGa x₀ true P A init = gameProb true P A init :=
  (gameProb_eq_probGa x₀ true P A init).symm

/-- **The hiding probabilities of `D`** ("With oracle `O_P` the run of `D` is `G₁`, and with
oracle `O_{P'}` it is `G₂`. Hence, for the fixed permutations `P₀ := P` and `P₁ := P'` and the
empty input, the hiding probabilities of `D` are `p_b = Pr[G_{1+b}]`"), combined with
`Pr[G₁] = Pr[G₀] = Pr[G^{ghhm}_0]` (`G1`, `G0`) and `Pr[G₂] = Pr[G₃] = Pr[G^{ghhm}_1]`
(`G2`, `G3`): `p_b = Pr[1 ← G^{ghhm}_b(A)]`. -/
theorem hiding_D [DecidableEq X'] (P : MsgDist M X X') (x₀ : X) (b : Bool) {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ)
    (hinit : normSq init = 1) :
    O2H.hidingProb (algD P x₀ A init hinit) distD b = gameProb b P A init := by
  unfold O2H.hidingProb
  rw [Fintype.sum_unique]
  have hp : (distD (X := X) (Y := Y) (r := r)).perm b default = permB b := by
    cases b <;> rfl
  have hμ : (distD (X := X) (Y := Y) (r := r)).μ default = 1 := rfl
  have hz : (distD (X := X) (Y := Y) (r := r)).z default = () := rfl
  rw [hμ, hp, hz, one_mul]
  cases b
  · rw [G1, G0]
  · rw [G2, G3]

/-- **`r · ω_b ≤ Σ_b`** ("Averaging also over `j ←$ [r]`, as the one-way experiment does,
gives `ω_b ≤ (1/r) ∑_j q̂_j E_{G_{1+b}}[max_u p^j(u)]` ... The message `d_j` has the same
distribution in `G₁` as in `G^{ghhm}_0(A)`, and in `G₂` as in `G^{ghhm}_1(A)` ... this gives
`ω_b ≤ Σ_b/r`"): `r` times the one-way probability of `D` with oracle `O_{P_b}` is at most
`Σ_b = ∑_j q̂_j p^j_{max,b}` (per query `oneWay_le_j`; the distribution of `d_j` is `pMax_eq`). -/
theorem oneWay_D_le [Nonempty X] [DecidableEq X'] (P : MsgDist M X X') (x₀ : X) (b : Bool)
    {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ)
    (hinit : normSq init = 1) :
    (r : ℝ) * O2H.oneWayProb (algD P x₀ A init hinit) distD b ≤ sigma b P A init := by
  unfold O2H.oneWayProb O2H.oneWayProbAt
  rw [Fintype.sum_unique]
  have hμ : (distD (X := X) (Y := Y) (r := r)).μ default = 1 := rfl
  have h0 : (distD (X := X) (Y := Y) (r := r)).P₀ default = Equiv.refl _ := rfl
  have h1 : (distD (X := X) (Y := Y) (r := r)).P₁ default = permP' := rfl
  have hz : (distD (X := X) (Y := Y) (r := r)).z default = () := rfl
  have hP : (if b then (permP' : Equiv.Perm (WReg X Y r)) else Equiv.refl _) = permB b := rfl
  rw [hμ, h0, h1, hz, one_mul, hP]
  have hS : ∑ i : Fin r, O2H.diffMass (Equiv.refl _) permP'
      ((algD P x₀ A init hinit).stateAt (permB b) () i) ≤ sigma b P A init := by
    unfold sigma
    refine sum_le_sum fun i _ => ?_
    rw [stateAt_eq P x₀ b A init hinit i i.2.le, dite_eq_left i.2]
    exact oneWay_le_j P x₀ b A init i
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [Nat.cast_zero, zero_mul]
    exact le_trans (by simp) hS
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]
    exact hS

variable {r : ℕ} {q : Fin (r + 1) → ℕ}

/-- **Theorem `thm:ghhm` (tighter adaptive reprogramming), the note's proof**: for
`e ∈ {1/2, 1}`, `|Pr[G^{ghhm}_0]^e - Pr[G^{ghhm}_1]^e| ≤ √Σ₀ + √Σ₁ ≤ 2 √(∑ⱼ q̂ⱼ p^j_max)`.
The bound between `G₁` and `G₂` is `O2H.o2h` applied to the algorithm `D` (`algD`) with the
fixed permutations `P` (identity) and `P'` (`permP'`); `Pr[G₀] = Pr[G₁]` and
`Pr[G₂] = Pr[G₃]` are `hiding_D`; the one-way probabilities are bounded by `oneWay_D_le`. -/
theorem thm_ghhm_paper [Nonempty X] (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (gameProb false P A init) - Real.sqrt (gameProb true P A init)| ≤
        Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init) ∧
      |gameProb false P A init - gameProb true P A init| ≤
        Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init)) ∧
    Real.sqrt (sigma false P A init) + Real.sqrt (sigma true P A init) ≤
      2 * Real.sqrt (∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)) := by
  classical
  -- The algorithm `D` and Theorem `thm:o2h` applied to it with `q = r`.
  obtain ⟨h1, h2⟩ := O2H.o2h (algD P (Classical.arbitrary X) A init hinit) distD
  rw [hiding_D, hiding_D] at h1 h2
  -- The one-way probabilities: `r ω_b ≤ Σ_b`.
  have hw : ∀ b, Real.sqrt (r * O2H.oneWayProb (algD P (Classical.arbitrary X) A init hinit)
      distD b) ≤ Real.sqrt (sigma b P A init) :=
    fun b => Real.sqrt_le_sqrt (oneWay_D_le P _ b A init hinit)
  have hle := add_le_add (hw false) (hw true)
  -- `p^j_{max,b} ≤ p^j_max`.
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

end Main

end

end ShrincsSecurity.ReproNote.GhhmPaper
