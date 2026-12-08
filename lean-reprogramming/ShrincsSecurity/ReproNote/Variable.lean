module

public import ShrincsSecurity.ReproNote.Ghhm

/-!
# Reprogramming note, Section 5: variable numbers of queries (`lem:ghhm-variable`)

Source: `Reprogramming-note/paper/sections/application.tex`, Lemma `lem:ghhm-variable`, version of
2026-12-08.

* **Model** (`VAdv`). An adversary in the standard query model: a finite program tree whose nodes
  are a unitary on the register, a query `|x, y⟩ ↦ |x, y + H x⟩`, a binary computational-basis
  measurement with a continuation for each outcome, a message to the game of Definition
  `def:ghhm` (measured, followed by the game's sampling of `(x, x')` and, in game 1, the
  reprogramming), and the final output bit. Whether the next step is a query, a measurement or a
  message depends only on earlier outcomes (classical control), so the number of queries between
  two messages may depend on the execution. Every branch has exactly `r` messages.
* **Query bound** (`VAdv.QBound A 0 qh`): on every path of the tree, at most `qh j` queries are
  issued before the `(j+1)`-th message (paths of the tree are a superset of the executions of
  both games).
* **Lemma `lem:ghhm-variable`** (`lem_ghhm_variable`): the bounds of `thm:ghhm` hold with these
  `qh j`; `lem_ghhm_variable_sharp` is the sharper form of the route (not in the note).

## Scope and route (DEVIATIONS.md §8)

A tree has bounded depth, so the lemma is proved only for algorithms whose runs have bounded
length; the note's "halting" step (truncate an algorithm that halts with probability 1 and pass
to the limit), which covers algorithms with unbounded runs, is not formalised. The query bound is
required on every path of the tree, also on paths of probability zero; the note's form "over all
executions" is `Exec.lem_ghhm_variable_exec` (by pruning). The note rebuilds every stage with a
fixed schedule of real and dummy query slots and reruns the proof of `thm:ghhm` with the count of
real queries; this file reruns the overlap argument of `Ghhm.thm_ghhm_fidelity` directly on the
tree, where a query node adds at most one non-zero table entry and the other nodes add none. The
note's route is `VariablePaper.lem_ghhm_variable_paper`.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Variable

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm

variable (X Y E M X' : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- An adversary in the standard query model with `r` messages still to send. -/
inductive VAdv : ℕ → Type _ where
  /-- Apply a unitary to the register. -/
  | unitary {r : ℕ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (next : VAdv r) : VAdv r
  /-- Make one query `|x, y⟩ ↦ |x, y + H x⟩`. -/
  | query {r : ℕ} (next : VAdv r) : VAdv r
  /-- Measure the predicate `f` in the computational basis and continue on the outcome. -/
  | meas {r : ℕ} (f : Reg X Y E → Bool) (cont : Bool → VAdv r) : VAdv r
  /-- Send the message `msg` (measured); continue on the message and the sampled `(x, x')`. -/
  | call {r : ℕ} (msg : Reg X Y E → M) (cont : M → X × X' → VAdv r) : VAdv (r + 1)
  /-- Measure the output bit. -/
  | done (accept : Reg X Y E → Bool) : VAdv 0

variable {X Y E M X'}

/-- Probability that game `b` of Definition `def:ghhm` outputs `1` for a `VAdv`, from the
current function `H` (the one the adversary queries) and the (unnormalised) state `ψ`. -/
noncomputable def vProbFrom (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ}, VAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => vProbFrom b P next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => vProbFrom b P next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, vProbFrom b P (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        vProbFrom b P (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d ψ))
  | _, .done accept, _, ψ => ∑ r : Reg X Y E, if accept r then ‖ψ r‖ ^ 2 else 0

/-- **`Pr[1 ← G_b^{ghhm}(A)]`** for a `VAdv`: `H ←$ (X → Y)`, initial state `init`. -/
noncomputable def vProb (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, vProbFrom b P A H init

/-- The (unnormalised) expectation in game `b` of `f` applied to the `(j+1)`-th message. -/
noncomputable def vExpFrom (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ}, VAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℕ → ℝ
  | _, .unitary U next, H, ψ, j => vExpFrom b P f next H (U.1.mulVec ψ) j
  | _, .query next, H, ψ, j => vExpFrom b P f next H (queryA H ψ) j
  | _, .meas g cont, H, ψ, j =>
      ∑ o : Bool, vExpFrom b P f (cont o) H (fun r => if g r = o then ψ r else 0) j
  | _, .call msg _, _, ψ, 0 => ∑ d : M, normSq (projMsg msg d ψ) * f d
  | _, .call msg cont, H, ψ, j + 1 =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        vExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d ψ) j)
  | _, .done _, _, _, _ => 0

/-- **`p^{j+1}_{max,b}`** `= E_{G_b}[max_u p^{j+1}(u)]` for a `VAdv`. -/
noncomputable def vpMax [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) (init : Reg X Y E → ℂ) (j : Fin r) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, vExpFrom b P P.maxMarg A H init j

/-- On every path, with `k` queries issued so far, at most `qh j` queries are issued before the
`(j+1)`-th of the remaining messages. -/
def VAdv.QBound : ∀ {r : ℕ}, VAdv X Y E M X' r → ℕ → (Fin r → ℕ) → Prop
  | _, .unitary _ next, k, qh => next.QBound k qh
  | _, .query next, k, qh => next.QBound (k + 1) qh
  | _, .meas _ cont, k, qh => ∀ o, (cont o).QBound k qh
  | _, .call _ cont, k, qh => k ≤ qh 0 ∧ ∀ d xx, (cont d xx).QBound k (Fin.tail qh)
  | _, .done _, _, _ => True

/-- `∑_j q̂ⱼ p^j_{max,b}` with the running bounds `qh`. -/
noncomputable def vSigma [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) (init : Reg X Y E → ℂ) (qh : Fin r → ℕ) : ℝ :=
  ∑ j : Fin r, (qh j : ℝ) * vpMax b P A init j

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

/-- The index bijection of one query. -/
private def qEquiv (H : X → Y) : Reg X Y E ≃ Reg X Y E where
  toFun r := ((r.1.1, r.1.2 - H r.1.1), r.2)
  invFun r := ((r.1.1, r.1.2 + H r.1.1), r.2)
  left_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp
  right_inv r := by rcases r with ⟨⟨x, y⟩, e⟩; simp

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

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma queryA_add' (H : X → Y) (u v : Reg X Y E → ℂ) :
    queryA H (fun r => u r + v r) = fun r => queryA H u r + queryA H v r := rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma queryA_smul' (H : X → Y) (c : ℂ) (u : Reg X Y E → ℂ) :
    queryA H (fun r => c * u r) = fun r => c * queryA H u r := rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] in
private lemma cInner_queryA (H : X → Y) (u v : Reg X Y E → ℂ) :
    cInner (queryA H u) (queryA H v) = cInner u v :=
  cInner_comp_equiv (qEquiv H) u v

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] in
private lemma normSq_queryA (H : X → Y) (u : Reg X Y E → ℂ) :
    normSq (queryA H u) = normSq u := by
  rw [← cInner_self_re, cInner_queryA, cInner_self_re]

/-- A unitary on the register of the adversary, on joint states. -/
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

private lemma suppLe_jU {k : ℕ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppLe k (ftJ v)) : SuppLe k (ftJ (jU U v)) := by
  have h := suppLe_unitaryB U hv
  rw [ftJ_unitary] at h
  exact h

omit [Fintype E] [DecidableEq E] in
private lemma suppLe_jQ {k : ℕ} {v : Reg X Y E × (X → Y) → ℂ} (hv : SuppLe k (ftJ v)) :
    SuppLe (k + 1) (ftJ (jQ v)) := by
  have h := suppLe_fpoQuery hv
  rw [ftJ_query] at h
  exact h

end Aux

/-! ### Game-level facts -/

section Game

/-- `vProbFrom`, with the outcome `out` of the final measurement as a parameter. -/
private noncomputable def gpoV (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ}, VAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => gpoV b out P next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => gpoV b out P next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, gpoV b out P (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gpoV b out P (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d ψ))
  | _, .done accept, _, ψ => ∑ s : Reg X Y E, if accept s = out then ‖ψ s‖ ^ 2 else 0

private lemma gpoV_true (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ),
      gpoV b true P A H ψ = vProbFrom b P A H ψ
  | _, .unitary U next, H, ψ => by simp only [gpoV, vProbFrom, gpoV_true]
  | _, .query next, H, ψ => by simp only [gpoV, vProbFrom, gpoV_true]
  | _, .meas f cont, H, ψ => by simp only [gpoV, vProbFrom, gpoV_true]
  | _, .call msg cont, H, ψ => by simp only [gpoV, vProbFrom, gpoV_true]
  | _, .done accept, H, ψ => by simp only [gpoV, vProbFrom]

private lemma gpoV_nonneg (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ),
      0 ≤ gpoV b out P A H ψ
  | _, .unitary U next, H, ψ => by
      simp only [gpoV]; exact gpoV_nonneg b out P next _ _
  | _, .query next, H, ψ => by
      simp only [gpoV]; exact gpoV_nonneg b out P next _ _
  | _, .meas f cont, H, ψ => by
      simp only [gpoV]; exact sum_nonneg fun o _ => gpoV_nonneg b out P (cont o) _ _
  | _, .call _ cont, _, _ => by
      simp only [gpoV]
      exact sum_nonneg fun d _ => sum_nonneg fun xx _ => mul_nonneg (P.p_nonneg d xx)
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => gpoV_nonneg b out P (cont d xx) _ _))
  | _, .done _, _, _ => by
      simp only [gpoV]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma gpoV_true_add_false (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ),
      gpoV b true P A H ψ + gpoV b false P A H ψ = normSq ψ
  | _, .unitary U next, H, ψ => by
      simp only [gpoV]
      rw [gpoV_true_add_false b P next, normSq_unitary_mulVec]
  | _, .query next, H, ψ => by
      simp only [gpoV]
      rw [gpoV_true_add_false b P next, normSq_queryA]
  | _, .meas f cont, H, ψ => by
      simp only [gpoV, ← sum_add_distrib, gpoV_true_add_false]
      exact sum_normSq_projMsg f ψ
  | _, .call msg cont, H, ψ => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [gpoV, ← sum_add_distrib, ← mul_add, gpoV_true_add_false]
      simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul,
        P.sum_p, one_mul]
      exact sum_normSq_projMsg msg ψ
  | _, .done accept, H, ψ => by
      simp only [gpoV, ← sum_add_distrib, normSq]
      refine sum_congr rfl fun s _ => by cases accept s <;> simp

private lemma gpoV_smul (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (c : ℂ) (ψ : Reg X Y E → ℂ),
      gpoV b out P A H (fun s => c * ψ s) = ‖c‖ ^ 2 * gpoV b out P A H ψ
  | _, .unitary U next, H, c, ψ => by
      simp only [gpoV, mulVec_smul', gpoV_smul]
  | _, .query next, H, c, ψ => by
      simp only [gpoV, queryA_smul', gpoV_smul]
  | _, .meas f cont, H, c, ψ => by
      simp only [gpoV, mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [← gpoV_smul b out P (cont o)]
      congr 1
      funext s
      split_ifs <;> simp
  | _, .call msg cont, H, c, ψ => by
      simp only [gpoV, projMsg_smul, gpoV_smul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_congr rfl fun y' _ => ?_
      ring
  | _, .done accept, H, c, ψ => by
      simp only [gpoV, mul_sum]
      refine sum_congr rfl fun s _ => by split_ifs <;> simp [mul_pow]

private lemma isQF_gpoV (b out : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y), IsQF (gpoV b out P A H)
  | _, .unitary U next, H => by
      have hEq : gpoV b out P (.unitary U next) H =
          fun ψ => gpoV b out P next H (U.1.mulVec ψ) := by
        funext ψ; simp only [gpoV]
      rw [hEq]
      exact isQF_comp_linear (isQF_gpoV b out P next H) _ (mulVec_add' U) (mulVec_smul' U)
  | _, .query next, H => by
      have hEq : gpoV b out P (.query next) H = fun ψ => gpoV b out P next H (queryA H ψ) := by
        funext ψ; simp only [gpoV]
      rw [hEq]
      exact isQF_comp_linear (isQF_gpoV b out P next H) _ (queryA_add' H) (queryA_smul' H)
  | _, .meas f cont, H => by
      have hEq : gpoV b out P (.meas f cont) H =
          fun ψ => ∑ o ∈ univ, gpoV b out P (cont o) H (projMsg f o ψ) := by
        funext ψ; simp only [gpoV]; rfl
      rw [hEq]
      exact isQF_sum univ fun o _ => isQF_comp_linear (isQF_gpoV b out P (cont o) H) _
        (projMsg_add f o) (projMsg_smul f o)
  | _, .call msg cont, H => by
      have hEq : gpoV b out P (.call msg cont) H = fun ψ' => ∑ d ∈ univ, ∑ xx ∈ univ,
          P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' ∈ univ,
            gpoV b out P (cont d xx) (if b then Function.update H xx.1 y' else H)
              (projMsg msg d ψ')) := by
        funext ψ; simp only [gpoV]
      rw [hEq]
      exact isQF_sum univ fun d _ => isQF_sum univ fun xx _ => isQF_const_mul _ (isQF_const_mul _
        (isQF_sum univ fun y' _ => isQF_comp_linear (isQF_gpoV b out P (cont d xx) _) _
          (projMsg_add msg d) (projMsg_smul msg d)))
  | _, .done accept, H => by
      let L : (Reg X Y E → ℂ) → Reg X Y E → ℂ :=
        fun ψ s => if accept s = out then ψ s else 0
      have hEq : gpoV b out P (.done accept) H = fun ψ => normSq (L ψ) := by
        funext ψ
        simp only [gpoV, normSq, L]
        refine sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hEq]
      exact isQF_normSq_linear L
        (fun u v => by funext s; simp only [L]; split_ifs <;> simp)
        (fun c u => by funext s; simp only [L]; split_ifs <;> simp)

private lemma vExp_nonneg (b : Bool) (P : MsgDist M X X') {f : M → ℝ} (hf : ∀ d, 0 ≤ f d) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (j : ℕ),
      0 ≤ vExpFrom b P f A H ψ j
  | _, .unitary U next, H, ψ, j => by
      simp only [vExpFrom]; exact vExp_nonneg b P hf next _ _ j
  | _, .query next, H, ψ, j => by
      simp only [vExpFrom]; exact vExp_nonneg b P hf next _ _ j
  | _, .meas g cont, H, ψ, j => by
      simp only [vExpFrom]; exact sum_nonneg fun o _ => vExp_nonneg b P hf (cont o) _ _ j
  | _, .call _ _, _, _, 0 => by
      simp only [vExpFrom]
      exact sum_nonneg fun d _ => mul_nonneg (normSq_nonneg _) (hf d)
  | _, .call _ cont, _, _, j + 1 => by
      simp only [vExpFrom]
      exact sum_nonneg fun d _ => sum_nonneg fun xx _ => mul_nonneg (P.p_nonneg d xx)
        (mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => vExp_nonneg b P hf (cont d xx) _ _ j))
  | _, .done _, _, _, _ => by simp only [vExpFrom, le_refl]

private lemma vExp_smul (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (c : ℂ) (ψ : Reg X Y E → ℂ) (j : ℕ),
      vExpFrom b P f A H (fun s => c * ψ s) j = ‖c‖ ^ 2 * vExpFrom b P f A H ψ j
  | _, .unitary U next, H, c, ψ, j => by
      simp only [vExpFrom, mulVec_smul', vExp_smul]
  | _, .query next, H, c, ψ, j => by
      simp only [vExpFrom, queryA_smul', vExp_smul]
  | _, .meas g cont, H, c, ψ, j => by
      simp only [vExpFrom, mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [← vExp_smul b P f (cont o)]
      congr 1
      funext s
      split_ifs <;> simp
  | _, .call msg cont, H, c, ψ, 0 => by
      simp only [vExpFrom, projMsg_smul, normSq_smul, mul_sum]
      refine sum_congr rfl fun d _ => by ring
  | _, .call msg cont, H, c, ψ, j + 1 => by
      simp only [vExpFrom, projMsg_smul, vExp_smul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_congr rfl fun y' _ => ?_
      ring
  | _, .done _, _, _, _, _ => by simp only [vExpFrom, mul_zero]

private lemma isQF_vExp (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (j : ℕ),
      IsQF (fun ψ => vExpFrom b P f A H ψ j)
  | _, .unitary U next, H, j => by
      have hEq : (fun ψ => vExpFrom b P f (.unitary U next) H ψ j) =
          fun ψ => vExpFrom b P f next H (U.1.mulVec ψ) j := by
        funext ψ; simp only [vExpFrom]
      rw [hEq]
      exact isQF_comp_linear (isQF_vExp b P f next H j) _ (mulVec_add' U) (mulVec_smul' U)
  | _, .query next, H, j => by
      have hEq : (fun ψ => vExpFrom b P f (.query next) H ψ j) =
          fun ψ => vExpFrom b P f next H (queryA H ψ) j := by
        funext ψ; simp only [vExpFrom]
      rw [hEq]
      exact isQF_comp_linear (isQF_vExp b P f next H j) _ (queryA_add' H) (queryA_smul' H)
  | _, .meas g cont, H, j => by
      have hEq : (fun ψ => vExpFrom b P f (.meas g cont) H ψ j) =
          fun ψ => ∑ o ∈ univ, vExpFrom b P f (cont o) H (projMsg g o ψ) j := by
        funext ψ; simp only [vExpFrom]; rfl
      rw [hEq]
      exact isQF_sum univ fun o _ => isQF_comp_linear (isQF_vExp b P f (cont o) H j) _
        (projMsg_add g o) (projMsg_smul g o)
  | _, .call msg cont, H, 0 => by
      have hEq : (fun ψ => vExpFrom b P f (.call msg cont) H ψ 0) =
          fun ψ => ∑ d ∈ univ, f d * normSq (projMsg msg d ψ) := by
        funext ψ
        simp only [vExpFrom]
        exact sum_congr rfl fun d _ => mul_comm _ _
      rw [hEq]
      exact isQF_sum univ fun d _ => isQF_const_mul _
        (isQF_normSq_linear (projMsg msg d) (projMsg_add msg d) (projMsg_smul msg d))
  | _, .call msg cont, H, j + 1 => by
      have hEq : (fun ψ => vExpFrom b P f (.call msg cont) H ψ (j + 1)) =
          fun ψ' => ∑ d ∈ univ, ∑ xx ∈ univ,
            P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' ∈ univ,
              vExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
                (projMsg msg d ψ') j) := by
        funext ψ; simp only [vExpFrom]
      rw [hEq]
      exact isQF_sum univ fun d _ => isQF_sum univ fun xx _ => isQF_const_mul _ (isQF_const_mul _
        (isQF_sum univ fun y' _ => isQF_comp_linear (isQF_vExp b P f (cont d xx) _ j) _
          (projMsg_add msg d) (projMsg_smul msg d)))
  | _, .done _, _, _ => by
      intro g
      simp only [vExpFrom, sum_const_zero, mul_zero]

/-- If `f ≤ pm` then the expectation of `f` is at most `pm` times the weight of the state. -/
private lemma vExp_le (b : Bool) (P : MsgDist M X X') {f : M → ℝ} {pm : ℝ}
    (hf : ∀ d, f d ≤ pm) (hpm : 0 ≤ pm) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (j : ℕ),
      vExpFrom b P f A H ψ j ≤ pm * normSq ψ
  | _, .unitary U next, H, ψ, j => by
      simp only [vExpFrom]
      rw [← normSq_unitary_mulVec U ψ]
      exact vExp_le b P hf hpm next _ _ j
  | _, .query next, H, ψ, j => by
      simp only [vExpFrom]
      rw [← normSq_queryA H ψ]
      exact vExp_le b P hf hpm next _ _ j
  | _, .meas g cont, H, ψ, j => by
      simp only [vExpFrom]
      rw [← sum_normSq_projMsg g ψ, mul_sum]
      exact sum_le_sum fun o _ => vExp_le b P hf hpm (cont o) _ _ j
  | _, .call msg _, H, ψ, 0 => by
      simp only [vExpFrom]
      rw [← sum_normSq_projMsg msg ψ, mul_sum]
      exact sum_le_sum fun d _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hf d) (normSq_nonneg _)
  | _, .call msg cont, H, ψ, j + 1 => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [vExpFrom]
      rw [← sum_normSq_projMsg msg ψ, mul_sum]
      refine sum_le_sum fun d _ => ?_
      calc ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
              vExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
                (projMsg msg d ψ) j)
          ≤ ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ _y' : Y,
              pm * normSq (projMsg msg d ψ)) := by
            refine sum_le_sum fun xx _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg d xx)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum fun y' _ => vExp_le b P hf hpm (cont d xx) _ _ j
        _ = pm * normSq (projMsg msg d ψ) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul,
              P.sum_p, one_mul]
  | _, .done _, _, ψ, _ => by
      simp only [vExpFrom]
      exact mul_nonneg hpm (normSq_nonneg ψ)

end Game

variable [Nonempty X] {r : ℕ}


/-! ### The fidelity induction on the tree -/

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
private noncomputable def G (b out : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) (w : Reg X Y E × (X → Y) → ℂ) : ℝ :=
  ∑ H : X → Y, gpoV b out P A H (fun s => w (s, H))

/-- The expectation of `max_u p^{j+1}(u)` in game `b` from the joint state `w`. -/
private noncomputable def Ex (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) : ℝ :=
  ∑ H : X → Y, vExpFrom b P P.maxMarg A H (fun s => w (s, H)) j

omit [Nonempty X] in
private lemma G_nonneg (b out : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) : 0 ≤ G b out P A w :=
  sum_nonneg fun _ _ => gpoV_nonneg _ _ _ _ _ _

private lemma Ex_nonneg (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) : 0 ≤ Ex b P A w j :=
  sum_nonneg fun _ _ => vExp_nonneg b P (maxMarg_nonneg P) _ _ _ _

omit [Nonempty X] in
private lemma G_unitary (b out : Bool) (P : MsgDist M X X') {r : ℕ}
    (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (next : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) : G b out P (.unitary U next) w = G b out P next (jU U w) := by
  simp only [G, gpoV]; rfl

omit [Nonempty X] in
private lemma G_query (b out : Bool) (P : MsgDist M X X') {r : ℕ} (next : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) : G b out P (.query next) w = G b out P next (jQ w) := by
  simp only [G, gpoV]; rfl

omit [Nonempty X] in
private lemma G_meas (b out : Bool) (P : MsgDist M X X') {r : ℕ} (f : Reg X Y E → Bool)
    (cont : Bool → VAdv X Y E M X' r) (w : Reg X Y E × (X → Y) → ℂ) :
    G b out P (.meas f cont) w = ∑ o : Bool, G b out P (cont o) (jPr f o w) := by
  simp only [G, gpoV]; exact sum_comm

private lemma Ex_unitary (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (next : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) :
    Ex b P (.unitary U next) w j = Ex b P next (jU U w) j := by
  simp only [Ex, vExpFrom]; rfl

private lemma Ex_query (b : Bool) (P : MsgDist M X X') {r : ℕ} (next : VAdv X Y E M X' r)
    (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) : Ex b P (.query next) w j = Ex b P next (jQ w) j := by
  simp only [Ex, vExpFrom]; rfl

private lemma Ex_meas (b : Bool) (P : MsgDist M X X') {r : ℕ} (f : Reg X Y E → Bool)
    (cont : Bool → VAdv X Y E M X' r) (w : Reg X Y E × (X → Y) → ℂ) (j : ℕ) :
    Ex b P (.meas f cont) w j = ∑ o : Bool, Ex b P (cont o) (jPr f o w) j := by
  simp only [Ex, vExpFrom]; exact sum_comm

/-- **Main induction.** With `k` queries issued so far and the running bounds `qh`, the overlap
of the two games' joint states, minus the accumulated drops `∑ⱼ q̂ⱼ √E₀ⱼ √E₁ⱼ`, is at most the
Bernoulli fidelity of the two outputs. -/
private theorem fidV (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (k : ℕ) (qh : Fin r → ℕ), A.QBound k qh →
      ∀ {u v : Reg X Y E × (X → Y) → ℂ}, SuppLe k (ftJ u) → SuppLe k (ftJ v) →
      (cInner u v).re - ∑ j : Fin r, (qh j : ℝ) *
          (Real.sqrt (Ex false P A u j) * Real.sqrt (Ex true P A v j)) ≤
        Real.sqrt (G false true P A u) * Real.sqrt (G true true P A v) +
          Real.sqrt (G false false P A u) * Real.sqrt (G true false P A v)
  | _, .unitary U next, k, qh, hq, u, v, hu, hv => by
      have h := fidV P next k qh hq (suppLe_jU U hu) (suppLe_jU U hv)
      rw [cInner_jU] at h
      simp only [G_unitary, Ex_unitary]
      exact h
  | _, .query next, k, qh, hq, u, v, hu, hv => by
      have h := fidV P next (k + 1) qh hq (suppLe_jQ hu) (suppLe_jQ hv)
      rw [cInner_jQ] at h
      simp only [G_query, Ex_query]
      exact h
  | _, .meas f cont, k, qh, hq, u, v, hu, hv => by
      have ih : ∀ o, (cInner (jPr f o u) (jPr f o v)).re - ∑ j, (qh j : ℝ) *
            (Real.sqrt (Ex false P (cont o) (jPr f o u) j) *
              Real.sqrt (Ex true P (cont o) (jPr f o v) j)) ≤
          Real.sqrt (G false true P (cont o) (jPr f o u)) *
              Real.sqrt (G true true P (cont o) (jPr f o v)) +
            Real.sqrt (G false false P (cont o) (jPr f o u)) *
              Real.sqrt (G true false P (cont o) (jPr f o v)) :=
        fun o => fidV P (cont o) k qh (hq o) (suppLe_jPr f o hu) (suppLe_jPr f o hv)
      have hcs : ∀ a c : Bool → ℝ, (∀ o, 0 ≤ a o) → (∀ o, 0 ≤ c o) →
          ∑ o, Real.sqrt (a o) * Real.sqrt (c o) ≤
            Real.sqrt (∑ o, a o) * Real.sqrt (∑ o, c o) :=
        fun a c ha hc => sum_sqrt_mul_sqrt_le univ (fun o _ => ha o) (fun o _ => hc o)
      have hinner : (cInner u v).re = ∑ o, (cInner (jPr f o u) (jPr f o v)).re := by
        rw [← sum_cInner_jPr f u v, Complex.re_sum]
      have h1 : ∑ o, ∑ j : Fin _, (qh j : ℝ) *
            (Real.sqrt (Ex false P (cont o) (jPr f o u) j) *
              Real.sqrt (Ex true P (cont o) (jPr f o v) j)) ≤
          ∑ j : Fin _, (qh j : ℝ) *
            (Real.sqrt (∑ o, Ex false P (cont o) (jPr f o u) j) *
              Real.sqrt (∑ o, Ex true P (cont o) (jPr f o v) j)) := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hcs _ _ (fun o => Ex_nonneg _ _ _ _ _) (fun o => Ex_nonneg _ _ _ _ _))
          (Nat.cast_nonneg _)
      have h2 : ∑ o, (Real.sqrt (G false true P (cont o) (jPr f o u)) *
              Real.sqrt (G true true P (cont o) (jPr f o v)) +
            Real.sqrt (G false false P (cont o) (jPr f o u)) *
              Real.sqrt (G true false P (cont o) (jPr f o v))) ≤
          Real.sqrt (∑ o, G false true P (cont o) (jPr f o u)) *
              Real.sqrt (∑ o, G true true P (cont o) (jPr f o v)) +
            Real.sqrt (∑ o, G false false P (cont o) (jPr f o u)) *
              Real.sqrt (∑ o, G true false P (cont o) (jPr f o v)) := by
        rw [sum_add_distrib]
        exact add_le_add
          (hcs _ _ (fun o => G_nonneg _ _ _ _ _) (fun o => G_nonneg _ _ _ _ _))
          (hcs _ _ (fun o => G_nonneg _ _ _ _ _) (fun o => G_nonneg _ _ _ _ _))
      have h3 := sum_le_sum fun o (_ : o ∈ univ) => ih o
      rw [sum_sub_distrib, ← hinner] at h3
      simp only [G_meas, Ex_meas]
      linarith
  | _, .call (r := r') msg cont, k, qh, hq, u, v, hu, hv => by
      obtain ⟨hk, hcont⟩ := hq
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hmm : ∀ d, 0 ≤ P.maxMarg d := maxMarg_nonneg P
      let ud : M → Reg X Y E × (X → Y) → ℂ := fun d => jPr msg d u
      let vd : M → Reg X Y E × (X → Y) → ℂ := fun d => jPr msg d v
      have hud : ∀ d, SuppLe k (ftJ (ud d)) := fun d => suppLe_jPr _ _ hu
      have hvd : ∀ d, SuppLe k (ftJ (vd d)) := fun d => suppLe_jPr _ _ hv
      let a : M → X × X' → ℝ := fun d xx => normSq (perp xx.1 (ftJ (ud d)))
      let a' : M → X × X' → ℝ := fun d xx => normSq (perp xx.1 (ftJ (vd d)))
      let c : Fin r' → ℝ := fun j => (Fin.tail qh j : ℝ)
      let E0 : Fin r' → M → X × X' → ℝ := fun j d xx => Ex false P (cont d xx) (ud d) j
      let E1 : Fin r' → M → X × X' → ℝ := fun j d xx =>
        (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, ∑ H : X → Y, vExpFrom true P P.maxMarg (cont d xx)
          (Function.update H xx.1 y') (fun s => vd d (s, H)) j
      let G0 : Bool → M → X × X' → ℝ := fun out d xx => G false out P (cont d xx) (ud d)
      let G1 : Bool → M → X × X' → ℝ := fun out d xx =>
        (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, ∑ H : X → Y,
          gpoV true out P (cont d xx) (Function.update H xx.1 y') (fun s => vd d (s, H))
      have ha : ∀ d xx, 0 ≤ a d xx := fun _ _ => normSq_nonneg _
      have ha' : ∀ d xx, 0 ≤ a' d xx := fun _ _ => normSq_nonneg _
      have hc : ∀ j, 0 ≤ c j := fun _ => Nat.cast_nonneg _
      have hE0 : ∀ j d xx, 0 ≤ E0 j d xx := fun _ _ _ => Ex_nonneg _ _ _ _ _
      have hE1 : ∀ j d xx, 0 ≤ E1 j d xx := fun _ _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => vExp_nonneg true P hmm _ _ _ _)
      have hG0 : ∀ out d xx, 0 ≤ G0 out d xx := fun _ _ _ => G_nonneg _ _ _ _ _
      have hG1 : ∀ out d xx, 0 ≤ G1 out d xx := fun _ _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => gpoV_nonneg _ _ _ _ _ _)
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
          fidV P (cont d xx) k (Fin.tail qh) (hcont d xx) (hud d)
            (suppLe_branch_zero xx.1 (hvd d))
        have hmE : ∀ j : Fin r', Ex true P (cont d xx) (branch xx.1 0 (vd d)) j ≤ E1 j d xx :=
          fun j => sum_branch_zero_le (fun H ψ => vExpFrom true P P.maxMarg (cont d xx) H ψ j)
            (fun H => isQF_vExp true P _ (cont d xx) H j)
            (fun H ψ => vExp_nonneg true P hmm _ H ψ j) xx.1 (vd d)
        have hmG : ∀ out, G true out P (cont d xx) (branch xx.1 0 (vd d)) ≤ G1 out d xx :=
          fun out => sum_branch_zero_le (fun H ψ => gpoV true out P (cont d xx) H ψ)
            (fun H => isQF_gpoV true out P (cont d xx) H)
            (fun H ψ => gpoV_nonneg true out P _ H ψ) xx.1 (vd d)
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
          ← sum_cInner_jPr msg, Complex.re_sum]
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
      -- The four identities linking the branch quantities to the current node.
      have hA : ∀ (b : Bool) (w : Reg X Y E × (X → Y) → ℂ), SuppLe k (ftJ w) →
          ∑ d : M, ∑ xx : X × X', P.p d xx * normSq (perp xx.1 (ftJ (jPr msg d w)))
            ≤ (k : ℝ) * Ex b P (.call msg cont) w 0 := by
        intro b w hw
        calc ∑ d : M, ∑ xx : X × X', P.p d xx * normSq (perp xx.1 (ftJ (jPr msg d w)))
            ≤ ∑ d : M, (k : ℝ) * P.maxMarg d * normSq (ftJ (jPr msg d w)) :=
              sum_le_sum fun d _ => sum_p_normSq_perp_le P d (suppLe_jPr _ _ hw)
          _ = (k : ℝ) * Ex b P (.call msg cont) w 0 := by
              simp only [Ex, vExpFrom, normSq_ftJ, normSq_joint, mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun H _ => sum_congr rfl fun d _ => ?_
              change _ * normSq (projMsg msg d (fun s => w (s, H))) = _
              ring
      have hE0sum : ∀ j : Fin r', ∑ d : M, ∑ xx : X × X', P.p d xx * E0 j d xx =
          Ex false P (.call msg cont) u (j + 1) := by
        intro j
        simp only [E0, Ex, vExpFrom, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul, inv_mul_cancel_left₀ hY, mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hE1sum : ∀ j : Fin r', ∑ d : M, ∑ xx : X × X', P.p d xx * E1 j d xx =
          Ex true P (.call msg cont) v (j + 1) := by
        intro j
        simp only [E1, Ex, vExpFrom, ↓reduceIte, mul_sum]
        refine (sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_comm).trans ?_
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hG0sum : ∀ out : Bool, ∑ d : M, ∑ xx : X × X', P.p d xx * G0 out d xx =
          G false out P (.call msg cont) u := by
        intro out
        simp only [G0, G, gpoV, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul, inv_mul_cancel_left₀ hY, mul_sum]
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      have hG1sum : ∀ out : Bool, ∑ d : M, ∑ xx : X × X', P.p d xx * G1 out d xx =
          G true out P (.call msg cont) v := by
        intro out
        simp only [G1, G, gpoV, ↓reduceIte, mul_sum]
        refine (sum_congr rfl fun d _ => sum_congr rfl fun xx _ => sum_comm).trans ?_
        refine (sum_congr rfl fun d _ => sum_comm).trans ?_
        exact sum_comm
      -- Cauchy–Schwarz over `(d, xx)` for each of the four terms.
      have hT1 : ∑ d : M, ∑ xx : X × X', P.p d xx * (Real.sqrt (a d xx) * Real.sqrt (a' d xx)) ≤
          (qh 0 : ℝ) * (Real.sqrt (Ex false P (.call msg cont) u 0) *
            Real.sqrt (Ex true P (.call msg cont) v 0)) := by
        refine (dsum_wcs P.p a a' P.p_nonneg ha ha').trans ?_
        have hc0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        calc Real.sqrt (∑ d : M, ∑ xx : X × X', P.p d xx * a d xx) *
              Real.sqrt (∑ d : M, ∑ xx : X × X', P.p d xx * a' d xx)
            ≤ Real.sqrt ((k : ℝ) * Ex false P (.call msg cont) u 0) *
                Real.sqrt ((k : ℝ) * Ex true P (.call msg cont) v 0) :=
              mul_le_mul (Real.sqrt_le_sqrt (hA false u hu)) (Real.sqrt_le_sqrt (hA true v hv))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (k : ℝ) * (Real.sqrt (Ex false P (.call msg cont) u 0) *
                Real.sqrt (Ex true P (.call msg cont) v 0)) := by
              rw [Real.sqrt_mul hc0, Real.sqrt_mul hc0]
              rw [show ∀ x y z : ℝ, x * y * (x * z) = (x * x) * (y * z) from
                fun x y z => by ring, Real.mul_self_sqrt hc0]
          _ ≤ (qh 0 : ℝ) * (Real.sqrt (Ex false P (.call msg cont) u 0) *
                Real.sqrt (Ex true P (.call msg cont) v 0)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
                (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hT2 : ∑ j, c j * ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (E0 j d xx) * Real.sqrt (E1 j d xx)) ≤
          ∑ j : Fin r', c j * (Real.sqrt (Ex false P (.call msg cont) u (j + 1)) *
            Real.sqrt (Ex true P (.call msg cont) v (j + 1))) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
        have h := dsum_wcs P.p (E0 j) (E1 j) P.p_nonneg (hE0 j) (hE1 j)
        rwa [hE0sum j, hE1sum j] at h
      have hT3 : ∀ out : Bool, ∑ d : M, ∑ xx : X × X',
            P.p d xx * (Real.sqrt (G0 out d xx) * Real.sqrt (G1 out d xx)) ≤
          Real.sqrt (G false out P (.call msg cont) u) *
            Real.sqrt (G true out P (.call msg cont) v) := by
        intro out
        have h := dsum_wcs P.p (G0 out) (G1 out) P.p_nonneg (hG0 out) (hG1 out)
        rwa [hG0sum out, hG1sum out] at h
      have key : (cInner u v).re ≤
          (qh 0 : ℝ) * (Real.sqrt (Ex false P (.call msg cont) u 0) *
            Real.sqrt (Ex true P (.call msg cont) v 0)) +
          ∑ j : Fin r', c j * (Real.sqrt (Ex false P (.call msg cont) u (j + 1)) *
            Real.sqrt (Ex true P (.call msg cont) v (j + 1))) +
          (Real.sqrt (G false true P (.call msg cont) u) *
              Real.sqrt (G true true P (.call msg cont) v) +
            Real.sqrt (G false false P (.call msg cont) u) *
              Real.sqrt (G true false P (.call msg cont) v)) := by
        rw [← hL]
        refine hsum.trans ?_
        rw [hR]
        linarith [hT1, hT2, hT3 true, hT3 false]
      have key' : (cInner u v).re ≤
          (qh 0 : ℝ) * (Real.sqrt (Ex false P (.call msg cont) u 0) *
            Real.sqrt (Ex true P (.call msg cont) v 0)) +
          ∑ j : Fin r', (qh j.succ : ℝ) *
            (Real.sqrt (Ex false P (.call msg cont) u (j + 1)) *
              Real.sqrt (Ex true P (.call msg cont) v (j + 1))) +
          (Real.sqrt (G false true P (.call msg cont) u) *
              Real.sqrt (G true true P (.call msg cont) v) +
            Real.sqrt (G false false P (.call msg cont) u) *
              Real.sqrt (G true false P (.call msg cont) v)) := key
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      linarith [key']
  | _, .done accept, k, qh, _, u, v, _, _ => by
      simp only [univ_eq_empty, sum_empty, sub_zero]
      have hG : ∀ (b out : Bool) (w : Reg X Y E × (X → Y) → ℂ),
          G b out P (.done accept) w = normSq (jPr accept out w) := by
        intro b out w
        rw [normSq_joint]
        simp only [G, gpoV, normSq, jPr]
        refine sum_congr rfl fun H _ => sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hG, hG, hG, hG]
      have hinner : (cInner u v).re =
          (cInner (jPr accept true u) (jPr accept true v)).re +
          (cInner (jPr accept false u) (jPr accept false v)).re := by
        have hsp := sum_cInner_jPr accept u v
        rw [Fintype.sum_bool] at hsp
        simpa only [Complex.add_re] using (congrArg Complex.re hsp).symm
      rw [hinner]
      exact add_le_add (re_cInner_le_sqrt_mul_sqrt _ _) (re_cInner_le_sqrt_mul_sqrt _ _)

/-! ### Normalisation -/

omit [Nonempty X] in
private lemma vProb_add_false (b : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    vProb b P A init + (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpoV b false P A H init =
      1 := by
  unfold vProb
  rw [← mul_add, ← sum_add_distrib]
  simp_rw [← gpoV_true, gpoV_true_add_false, hinit, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [DecidableEq Y] [DecidableEq E] [Nonempty X] in
private lemma normSq_initJ {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    normSq (initJ (X := X) init) = 1 := by
  rw [normSq_joint]
  simp only [initJ, normSq_smul, norm_cellAmp_pow_sq, hinit, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Nonempty X] in
private lemma G_initJ (b out : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) :
    G b out P A (initJ init) =
      (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpoV b out P A H init := by
  simp only [G, initJ, gpoV_smul, norm_cellAmp_pow_sq, mul_sum]

private lemma Ex_initJ (b : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) (j : Fin r) :
    Ex b P A (initJ init) j = vpMax b P A init j := by
  simp only [Ex, vpMax, initJ, vExp_smul, norm_cellAmp_pow_sq, mul_sum]

end Fidelity

omit [Nonempty X] in
/-- `Pr[G_b] ∈ [0, 1]` for a `VAdv` from a unit initial state. -/
theorem vProb_mem_Icc (b : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    vProb b P A init ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ vProb b P A init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => by
      rw [← gpoV_true]; exact gpoV_nonneg b true P A H init)
  have h1 : 0 ≤ (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpoV b false P A H init :=
    mul_nonneg (by positivity) (sum_nonneg fun H _ => gpoV_nonneg b false P A H init)
  exact ⟨h0, by linarith [vProb_add_false b P A hinit]⟩

/-- `p^{j+1}_{max,b} ≥ 0`. -/
theorem vpMax_nonneg (b : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) (j : Fin r) : 0 ≤ vpMax b P A init j :=
  mul_nonneg (by positivity)
    (sum_nonneg fun H _ => vExp_nonneg b P (maxMarg_nonneg P) A H init j)

/-- If `max_u p_d(u) ≤ c` for every message `d`, then `p^{j+1}_{max,b} ≤ c` (unit initial
state). -/
theorem vpMax_le (b : Bool) (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ d, P.maxMarg d ≤ c) (j : Fin r) : vpMax b P A init j ≤ c := by
  have hle : ∀ H : X → Y, vExpFrom b P P.maxMarg A H init j ≤ c := fun H => by
    have h := vExp_le b P hf hc A H init j
    rwa [hinit, mul_one] at h
  have hN : (Fintype.card (X → Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc vpMax b P A init j
      ≤ (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ _H : X → Y, c :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun H _ => hle H) (by positivity)
    _ = c := by rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]

/-- **Route lemma (fidelity form).** `1 - √Σ₀ √Σ₁ ≤ √p₀ √p₁ + √(1-p₀) √(1-p₁)` for a `VAdv`. -/
private theorem lem_ghhm_variable_fidelity (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {qh : Fin r → ℕ} (hq : A.QBound 0 qh) {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    1 - Real.sqrt (vSigma false P A init qh) * Real.sqrt (vSigma true P A init qh) ≤
      Real.sqrt (vProb false P A init) * Real.sqrt (vProb true P A init) +
        Real.sqrt (1 - vProb false P A init) * Real.sqrt (1 - vProb true P A init) := by
  have hfid := fidV P A 0 qh hq (suppLe_initJ init) (suppLe_initJ init)
  rw [cInner_self_re, normSq_initJ hinit] at hfid
  simp only [G_initJ, Ex_initJ] at hfid
  have hT : ∀ b, (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpoV b true P A H init =
      vProb b P A init := fun b => by simp only [gpoV_true, vProb]
  have hF : ∀ b, (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, gpoV b false P A H init =
      1 - vProb b P A init := fun b => by linarith [vProb_add_false b P A hinit]
  rw [hT, hT, hF, hF] at hfid
  have hdrop : ∑ j : Fin r, (qh j : ℝ) *
        (Real.sqrt (vpMax false P A init j) * Real.sqrt (vpMax true P A init j)) ≤
      Real.sqrt (vSigma false P A init qh) * Real.sqrt (vSigma true P A init qh) := by
    have h := sum_sqrt_mul_sqrt_le univ
      (f := fun j : Fin r => (qh j : ℝ) * vpMax false P A init j)
      (g := fun j : Fin r => (qh j : ℝ) * vpMax true P A init j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (vpMax_nonneg false P A init j))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (vpMax_nonneg true P A init j))
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h
    have hq0 : (0 : ℝ) ≤ (qh j : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_mul hq0, Real.sqrt_mul hq0,
      show ∀ x y z : ℝ, x * y * (x * z) = (x * x) * (y * z) from fun x y z => by ring,
      Real.mul_self_sqrt hq0]
  linarith

/-- **Lemma `lem:ghhm-variable` (variable numbers of queries).** If at most `qh j` queries are
issued before the `(j+1)`-th message on every path, then for `e ∈ {1/2, 1}`
`|Pr[G₀]^e - Pr[G₁]^e| ≤ √Σ₀ + √Σ₁ ≤ 2 √(∑ⱼ q̂ⱼ p^j_max)` with these `q̂ⱼ`. -/
theorem lem_ghhm_variable (P : MsgDist M X X') (A : VAdv X Y E M X' r) {qh : Fin r → ℕ}
    (hq : A.QBound 0 qh) {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (vProb false P A init) - Real.sqrt (vProb true P A init)| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ∧
      |vProb false P A init - vProb true P A init| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh)) ∧
    Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ≤
      2 * Real.sqrt (∑ j : Fin r,
        (qh j : ℝ) * max (vpMax false P A init j) (vpMax true P A init j)) := by
  obtain ⟨h1, h2⟩ := abs_sqrt_sub_and_abs_sub_le_of_fidelity (vProb_mem_Icc false P A hinit)
    (vProb_mem_Icc true P A hinit) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (lem_ghhm_variable_fidelity P A hq hinit)
  have hs0 := Real.sqrt_nonneg (vSigma false P A init qh)
  have hs1 := Real.sqrt_nonneg (vSigma true P A init qh)
  have hle : Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
      Real.sqrt (vSigma true P A init qh))) ≤
      Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) := by
    calc Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
          Real.sqrt (vSigma true P A init qh)))
        ≤ Real.sqrt ((Real.sqrt (vSigma false P A init qh) +
            Real.sqrt (vSigma true P A init qh)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt (vSigma false P A init qh) -
            Real.sqrt (vSigma true P A init qh))])
      _ = _ := Real.sqrt_sq (add_nonneg hs0 hs1)
  have hS : ∀ b, vSigma b P A init qh ≤ ∑ j : Fin r,
      (qh j : ℝ) * max (vpMax false P A init j) (vpMax true P A init j) := by
    intro b
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h3 := Real.sqrt_le_sqrt (hS false)
  have h4 := Real.sqrt_le_sqrt (hS true)
  exact ⟨⟨h1.trans hle, h2.trans hle⟩, by linarith⟩

/-- The sharper form of the route (not in the note): for `e ∈ {1/2, 1}`,
`|Pr[G₀]^e - Pr[G₁]^e| ≤ √(2 √Σ₀ √Σ₁)`. -/
theorem lem_ghhm_variable_sharp (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {qh : Fin r → ℕ} (hq : A.QBound 0 qh) {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (vProb false P A init) - Real.sqrt (vProb true P A init)| ≤
        Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
          Real.sqrt (vSigma true P A init qh))) ∧
      |vProb false P A init - vProb true P A init| ≤
        Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
          Real.sqrt (vSigma true P A init qh))) := by
  have hε : 0 ≤ Real.sqrt (vSigma false P A init qh) * Real.sqrt (vSigma true P A init qh) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact abs_sqrt_sub_and_abs_sub_le_of_fidelity (vProb_mem_Icc false P A hinit)
    (vProb_mem_Icc true P A hinit) hε (lem_ghhm_variable_fidelity P A hq hinit)

end ShrincsSecurity.ReproNote.Variable
