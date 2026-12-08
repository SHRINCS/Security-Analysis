module

public import ShrincsSecurity.Undetectability.Quantum.ReproQrom

/-!
# Reprogramming note, Section 2: Fourier representation with reprogramming

Source: `Reprogramming-note/paper/sections/preliminaries.tex`, Lemma `lem:fourier` (with
Definition `def:classical-requests`), version of 2026-12-08.

* **Model.** A unitary oracle algorithm `B` whose reprogramming requests are classical, in the
  measured form to which the note's proof reduces them: `Prog`. A program runs a *stage* (a
  unitary `U₀`, then `m` pairs "query, unitary"), and then either measures its output bit
  (`Prog.done`, a computational-basis predicate `accept` on the register) or measures a
  classical request `req : Reg → Option X` (`none`: no request at this step; `some x`: request
  at `x`) and continues with a program that may depend on the outcome (`Prog.step`). Points may
  be chosen adaptively and may repeat. The register is `Reg X Y E = (X × Y) × E`: query input,
  query output, workspace. `B` never acts on the oracle's registers.
* **Way (a)** (`probA`, `outProbA`): sample `H ←$ (X → Y)`; answer queries with the oracle
  `|x, y⟩ ↦ |x, y + H x⟩` of the current `H`; on a request at `x`, set `H := H[x ↦ y]` for a
  fresh `y ←$ Y`.
* **Way (b)** (`probB`, `outProbB`): table registers `𝖧_u` (`u ∈ X`) with content in the dual
  group `Ŷ = AddChar Y ℂ`, initially the trivial character `0` (the note's `|0ⁿ⟩`); queries are
  answered by `Hd ∘ FPO ∘ Hd` (`fpoQuery`), with `Hd` the Fourier transform
  `Quantum.fourierMatrix Y` on the query output register and `FPO : |x, χ⟩|D⟩ ↦
  |x, χ⟩|D[x ↦ D x · χ⁻¹]⟩`; a request at `x` exchanges `𝖧_x` with a fresh register in state
  `|0⟩` that is not used again (`resetBranch`, see below).
* **Lemma `lem:fourier`** (`lem_fourier`): the output distributions of (a) and (b) coincide.
  The case without reprogramming is `lem_fourier_noRepro`.

## Encoding notes (DEVIATIONS.md §8)

* The range is any finite additive commutative group `Y` (note §7); for `Y = {0,1}ⁿ` with XOR,
  `Ŷ ≅ Y` via `χ_a(y) = (-1)^{a·y}`, `fourierMatrix` is `Hd`, and `χ⁻¹ = χ`, so `FPO` is the
  note's `y_x ↦ y_x ⊕ y`. This identification is not formalised.
* The fresh register of a request is never used again, so the probability of any later event is
  the sum, over its content `χ`, of the probabilities of the branch in which it holds `χ`
  (`resetBranch x χ`: keep the components with `D x = 0`, and read the old content of `𝖧_x` as
  `χ`). `probB` uses this sum instead of carrying the fresh registers.
* The first sentence of the lemma (control registers may be measured at the step from which they
  are only used as controls) is the reduction to `Prog`; it is formalised in
  `ReproNote/Deferred.lean` (`deferred_a`, `deferred_b`, `lem_fourier_coherent`).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Fourier

open Finset Matrix Quantum
open ShrincsSecurity.Undetectability.ReproQrom

variable (X Y E : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The register of `B`: query input `x`, query output `y`, workspace `e`. -/
abbrev Reg := (X × Y) × E

/-- A program of `B` with classical (measured) reprogramming requests. -/
inductive Prog : Type _ where
  /-- A stage with `m` queries, then the measurement of the output bit `accept`. -/
  | done (m : ℕ) (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (accept : Reg X Y E → Bool) : Prog
  /-- A stage with `m` queries, then the measurement of the request `req` (`none`: no request;
  `some x`: reprogram at `x`), and the continuation for the outcome. -/
  | step (m : ℕ) (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (req : Reg X Y E → Option X) (cont : Option X → Prog) : Prog

variable {X Y E}

/-- Measure `req` with outcome `o`: keep the components with `req r = o`. -/
def projReq (req : Reg X Y E → Option X) (o : Option X) (ψ : Reg X Y E → ℂ) :
    Reg X Y E → ℂ :=
  fun r => if req r = o then ψ r else 0

/-! ## Way (a): a random function, resampled at each request -/

/-- One query `|x, y⟩|e⟩ ↦ |x, y + H x⟩|e⟩`. -/
def queryA (H : X → Y) (ψ : Reg X Y E → ℂ) : Reg X Y E → ℂ :=
  fun r => ψ ((r.1.1, r.1.2 - H r.1.1), r.2)

/-- A stage: `U₀`, then `m` pairs `(queryA H, U_{k+1})`. -/
noncomputable def stageA (H : X → Y) :
    ∀ (m : ℕ), (Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) →
      (Reg X Y E → ℂ) → (Reg X Y E → ℂ)
  | 0, U, ψ => (U 0).1.mulVec ψ
  | m + 1, U, ψ =>
      (U (Fin.last (m + 1))).1.mulVec (queryA H (stageA H m (fun k => U k.castSucc) ψ))

/-- Probability that `B` outputs `1` in way (a), from the current function `H` and the
(unnormalised) state `ψ`. -/
noncomputable def probA : Prog X Y E → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | .done m stage accept, H, ψ =>
      ∑ r : Reg X Y E, if accept r then ‖stageA H m stage ψ r‖ ^ 2 else 0
  | .step m stage req cont, H, ψ =>
      probA (cont none) H (projReq req none (stageA H m stage ψ)) +
        ∑ x : X, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y,
          probA (cont (some x)) (Function.update H x y)
            (projReq req (some x) (stageA H m stage ψ))

/-- **Way (a)**: `Pr[B ⇒ 1]` with `H ←$ (X → Y)` and initial state `init`. -/
noncomputable def outProbA (prog : Prog X Y E) (init : Reg X Y E → ℂ) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, probA prog H init

/-! ## Way (b): the Fourier representation -/

/-- A state of `B` together with the table registers `𝖧_u`, `u ∈ X`, in the dual basis. -/
abbrev FState (X Y E : Type*) [AddCommGroup Y] := Reg X Y E × (X → AddChar Y ℂ)

/-- One query `Hd ∘ FPO ∘ Hd`: `Hd` on the query output register, then
`FPO : |x, χ⟩|D⟩ ↦ |x, χ⟩|D[x ↦ D x · χ⁻¹]⟩`, then `Hd⁻¹`. -/
noncomputable def fpoQuery (w : FState X Y E → ℂ) : FState X Y E → ℂ :=
  fun p => ∑ χ : AddChar Y ℂ, star (fEntry χ p.1.1.2) *
    ∑ y : Y, fEntry χ y *
      w (((p.1.1.1, y), p.1.2), Function.update p.2 p.1.1.1 (p.2 p.1.1.1 * χ))

/-- A unitary of `B`, acting on its register only. -/
noncomputable def unitaryB (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (w : FState X Y E → ℂ) :
    FState X Y E → ℂ :=
  fun p => U.1.mulVec (fun r => w (r, p.2)) p.1

/-- A stage in way (b): `U₀`, then `m` pairs `(fpoQuery, U_{k+1})`. -/
noncomputable def stageB :
    ∀ (m : ℕ), (Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) →
      (FState X Y E → ℂ) → (FState X Y E → ℂ)
  | 0, U, w => unitaryB (U 0) w
  | m + 1, U, w =>
      unitaryB (U (Fin.last (m + 1))) (fpoQuery (stageB m (fun k => U k.castSucc) w))

/-- Measure `req` (on the register of `B`) with outcome `o`. -/
def projReqB (req : Reg X Y E → Option X) (o : Option X) (w : FState X Y E → ℂ) :
    FState X Y E → ℂ :=
  fun p => if req p.1 = o then w p else 0

/-- The branch of a request at `x` in which the fresh register, after the exchange with `𝖧_x`,
holds `χ`: afterwards `𝖧_x` holds `0` and the components are those of `w` with `𝖧_x = χ`. -/
noncomputable def resetBranch (x : X) (χ : AddChar Y ℂ) (w : FState X Y E → ℂ) :
    FState X Y E → ℂ :=
  fun p => if p.2 x = 0 then w (p.1, Function.update p.2 x χ) else 0

/-- Probability that `B` outputs `1` in way (b), from the (unnormalised) joint state `w`. -/
noncomputable def probB : Prog X Y E → (FState X Y E → ℂ) → ℝ
  | .done m stage accept, w =>
      ∑ p : FState X Y E, if accept p.1 then ‖stageB m stage w p‖ ^ 2 else 0
  | .step m stage req cont, w =>
      probB (cont none) (projReqB req none (stageB m stage w)) +
        ∑ x : X, ∑ χ : AddChar Y ℂ,
          probB (cont (some x)) (resetBranch x χ (projReqB req (some x) (stageB m stage w)))

/-- **Way (b)**: `Pr[B ⇒ 1]` with all table registers initially `|0⟩` and initial state `init`. -/
noncomputable def outProbB (prog : Prog X Y E) (init : Reg X Y E → ℂ) : ℝ :=
  probB prog (fun p => if p.2 = 0 then init p.1 else 0)

/-! ## Auxiliary material for the proof

The proof works with joint states `v : Reg X Y E × (X → Y) → ℂ` (the table of `H` in a register,
computational basis) and their coordinatewise Fourier transform `ftX v`. By induction on the
program, `∑ H, probA prog H (v (·, H)) = probB prog (ftX v)` (`sum_probA_eq_probB`). -/

/-! ### Way (a) is linear and a Fourier-Parseval quadratic form in its state -/

/-- `Q` satisfies the Fourier Parseval identity of reprogramming (as `ReproQrom.IsQuadForm`, for
the register `Reg X Y E`). -/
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

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma queryA_add (H : X → Y) (u v : Reg X Y E → ℂ) :
    queryA H (fun r => u r + v r) = fun r => queryA H u r + queryA H v r := rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma queryA_smul (H : X → Y) (c : ℂ) (u : Reg X Y E → ℂ) :
    queryA H (fun r => c * u r) = fun r => c * queryA H u r := rfl

private lemma stageA_add (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (u v : Reg X Y E → ℂ),
      stageA H m U (fun r => u r + v r) = fun r => stageA H m U u r + stageA H m U v r
  | 0, U, u, v => by
      funext r; simp only [stageA, mulVec, dotProduct, mul_add, sum_add_distrib]
  | m + 1, U, u, v => by
      simp only [stageA]
      rw [stageA_add H m, queryA_add]
      funext r
      simp only [mulVec, dotProduct, mul_add, sum_add_distrib]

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
      rw [stageA_smul H m, queryA_smul]
      funext r
      simp only [mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun r' _ => by ring

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] in
private lemma projReq_add (req : Reg X Y E → Option X) (o : Option X) (u v : Reg X Y E → ℂ) :
    projReq req o (fun r => u r + v r) = fun r => projReq req o u r + projReq req o v r := by
  funext r; unfold projReq; split_ifs <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] in
private lemma projReq_smul (req : Reg X Y E → Option X) (o : Option X) (c : ℂ)
    (u : Reg X Y E → ℂ) :
    projReq req o (fun r => c * u r) = fun r => c * projReq req o u r := by
  funext r; unfold projReq; split_ifs <;> simp

private theorem isQF_probA : ∀ (prog : Prog X Y E) (H : X → Y), IsQF (probA prog H)
  | .done m stage accept, H => by
      let L : (Reg X Y E → ℂ) → Reg X Y E → ℂ :=
        fun ψ r => if accept r then stageA H m stage ψ r else 0
      have hEq : probA (.done m stage accept) H = fun ψ => normSq (L ψ) := by
        funext ψ
        simp only [probA, normSq, L]
        refine sum_congr rfl fun r _ => by split_ifs <;> simp
      rw [hEq]
      exact isQF_normSq_linear L
        (fun u v => by funext r; simp only [L, stageA_add]; split_ifs <;> simp)
        (fun c u => by funext r; simp only [L, stageA_smul]; split_ifs <;> simp)
  | .step m stage req cont, H => by
      have hinner : IsQF (fun ψ' =>
          probA (cont none) H (projReq req none ψ') +
            ∑ x : X, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y,
              probA (cont (some x)) (Function.update H x y) (projReq req (some x) ψ')) := by
        refine isQF_add ?_ (isQF_sum univ fun x _ =>
          isQF_const_mul _ (isQF_sum univ fun y _ => ?_))
        · exact isQF_comp_linear (isQF_probA (cont none) H) _
            (projReq_add _ _) (projReq_smul _ _)
        · exact isQF_comp_linear (isQF_probA (cont (some x)) _) _
            (projReq_add _ _) (projReq_smul _ _)
      exact isQF_comp_linear hinner (stageA H m stage)
        (stageA_add H m stage) (stageA_smul H m stage)

/-- `probA` is homogeneous of degree `2` in the state. -/
private theorem probA_smul : ∀ (prog : Prog X Y E) (H : X → Y) (c : ℂ) (ψ : Reg X Y E → ℂ),
    probA prog H (fun r => c * ψ r) = ‖c‖ ^ 2 * probA prog H ψ
  | .done m stage accept, H, c, ψ => by
      simp only [probA, stageA_smul, mul_sum]
      refine sum_congr rfl fun r _ => by split_ifs <;> simp [mul_pow]
  | .step m stage req cont, H, c, ψ => by
      simp only [probA, stageA_smul, projReq_smul]
      rw [probA_smul (cont none), mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      simp only [probA_smul (cont (some x)), ← mul_sum]
      ring

/-! ### The coordinatewise Fourier transform of the table -/

/-- Coordinatewise Fourier transform of the table register. -/
private noncomputable def ftX (v : Reg X Y E × (X → Y) → ℂ) : FState X Y E → ℂ :=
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

omit [Fintype E] [DecidableEq E] in
/-- Parseval for `ftX`, for each value of the register of `B`. -/
private lemma sum_norm_sq_ftX (w : Reg X Y E × (X → Y) → ℂ) (r : Reg X Y E) :
    ∑ D : X → AddChar Y ℂ, ‖ftX w (r, D)‖ ^ 2 = ∑ H : X → Y, ‖w (r, H)‖ ^ 2 := by
  have h : cInner (fun D => ftX w (r, D)) (fun D => ftX w (r, D)) =
      cInner (fun H => w (r, H)) (fun H => w (r, H)) := by
    simp only [cInner, ftX, star_sum, star_mul']
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    trans ∑ H₁ : X → Y, ∑ H₂ : X → Y,
        (∑ D : X → AddChar Y ℂ,
          star (∏ u : X, fEntry (D u) (H₁ u)) * (∏ u : X, fEntry (D u) (H₂ u))) *
        (star (w (r, H₁)) * w (r, H₂))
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
  rw [cInner_self, cInner_self] at h
  exact Complex.ofReal_injective h

private lemma ftX_unitary (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) :
    unitaryB U (ftX v) = ftX (fun p => U.1.mulVec (fun r => v (r, p.2)) p.1) := by
  funext p
  simp only [ftX, unitaryB, mulVec, dotProduct, mul_sum]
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
/-- The core identity: `Hd ∘ FPO ∘ Hd` is the Fourier transform of the standard query. -/
private lemma ftX_query (v : Reg X Y E × (X → Y) → ℂ) :
    fpoQuery (ftX v) = ftX (fun p => queryA p.2 (fun r => v (r, p.2)) p.1) := by
  funext ⟨⟨⟨x, y₀⟩, e⟩, D⟩
  simp only [fpoQuery, ftX, queryA, prod_fEntry_update_mul]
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

/-- The joint stage of way (a), on joint states. -/
private noncomputable def jStage (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => stageA p.2 m U (fun r => v (r, p.2)) p.1

private theorem ftX_stage :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
      (v : Reg X Y E × (X → Y) → ℂ), stageB m U (ftX v) = ftX (jStage m U v)
  | 0, U, v => ftX_unitary (U 0) v
  | m + 1, U, v => by
      simp only [stageB]
      rw [ftX_stage m, ftX_query, ftX_unitary]
      rfl

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftX_proj (req : Reg X Y E → Option X) (o : Option X)
    (v : Reg X Y E × (X → Y) → ℂ) :
    projReqB req o (ftX v) = ftX (fun p => if req p.1 = o then v p else 0) := by
  funext p
  unfold projReqB ftX
  by_cases h : req p.1 = o <;> simp [h]

/-- The branch of a request at `x` in way (a), with the fresh register holding `χ`. -/
private noncomputable def reproBranchX (x : X) (χ : AddChar Y ℂ)
    (v : Reg X Y E × (X → Y) → ℂ) : Reg X Y E × (X → Y) → ℂ :=
  fun p => ∑ h : Y, fEntry χ h * (cellAmp Y * v (p.1, Function.update p.2 x h))

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftX_reproBranch (x : X) (χ : AddChar Y ℂ) (v : Reg X Y E × (X → Y) → ℂ) :
    resetBranch x χ (ftX v) = ftX (reproBranchX x χ v) := by
  funext ⟨r, D⟩
  unfold ftX reproBranchX resetBranch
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

/-- The Fourier Parseval identity for a request at `x` in way (a). -/
private lemma sum_probA_reproBranchX (prog : Prog X Y E) (x : X)
    (v : Reg X Y E × (X → Y) → ℂ) :
    ∑ χ : AddChar Y ℂ, ∑ H : X → Y, probA prog H (fun r => reproBranchX x χ v (r, H)) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∑ H : X → Y,
        probA prog (Function.update H x y) (fun r => v (r, H)) := by
  rw [sum_comm]
  have hH : ∀ H : X → Y,
      ∑ χ : AddChar Y ℂ, probA prog H (fun r => reproBranchX x χ v (r, H)) =
        (Fintype.card Y : ℝ)⁻¹ * ∑ h : Y,
          probA prog H (fun r => v (r, Function.update H x h)) :=
    fun H => isQF_probA prog H (fun h r => v (r, Function.update H x h))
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
  let g : ((X → Y) × Y) → ℝ := fun p =>
    probA prog p.1 (fun r => v (r, Function.update p.1 x p.2))
  change ∑ H : X → Y, ∑ h : Y, g (H, h) = _
  rw [← Fintype.sum_prod_type g, ← Equiv.sum_comp e g, Fintype.sum_prod_type, sum_comm]
  dsimp only [g, e]
  refine sum_congr rfl fun y' _ => sum_congr rfl fun H' _ => ?_
  have hupd : Function.update (Function.update H' x y') x (H' x) = H' := by
    funext z'; by_cases hz : z' = x <;> simp [hz]
  simp [hupd]

/-- **Main induction**: way (a) on the joint state `v` equals way (b) on `ftX v`. -/
private theorem sum_probA_eq_probB :
    ∀ (prog : Prog X Y E) (v : Reg X Y E × (X → Y) → ℂ),
      ∑ H : X → Y, probA prog H (fun r => v (r, H)) = probB prog (ftX v)
  | .done m stage accept, v => by
      simp only [probA, probB, ftX_stage]
      rw [sum_comm]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : accept r
      · simp only [h, ↓reduceIte]
        exact (sum_norm_sq_ftX (jStage m stage v) r).symm
      · simp [h]
  | .step m stage req cont, v => by
      simp only [probA, probB, ftX_stage, ftX_proj, ftX_reproBranch]
      rw [sum_add_distrib]
      congr 1
      · exact sum_probA_eq_probB (cont none)
          (fun p => if req p.1 = none then jStage m stage v p else 0)
      · rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        simp_rw [← sum_probA_eq_probB (cont (some x)), sum_probA_reproBranchX, ← mul_sum]
        congr 1
        rw [sum_comm]
        rfl

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma ftX_init (init : Reg X Y E → ℂ) :
    ftX (fun p => cellAmp Y ^ Fintype.card X * init p.1) =
      fun p => if p.2 = 0 then init p.1 else 0 := by
  funext ⟨r, D⟩
  unfold ftX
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

omit [DecidableEq Y] [AddCommGroup Y] in
private lemma norm_cellAmp_pow_sq :
    ‖cellAmp Y ^ Fintype.card X‖ ^ 2 = (Fintype.card (X → Y) : ℝ)⁻¹ := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Fintype.card_fun, Nat.cast_pow, ← inv_pow]
  congr 1
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-! ## Lemma `lem:fourier` -/

/-- **Lemma `lem:fourier` (Fourier representation with reprogramming).** For every algorithm
with classical reprogramming requests, the output distribution is the same in way (a) and in
way (b). -/
theorem lem_fourier (prog : Prog X Y E) (init : Reg X Y E → ℂ) :
    outProbA prog init = outProbB prog init := by
  have hmain := sum_probA_eq_probB prog (fun p => cellAmp Y ^ Fintype.card X * init p.1)
  rw [ftX_init] at hmain
  unfold outProbA outProbB
  rw [← hmain]
  simp only [probA_smul, ← mul_sum]
  rw [norm_cellAmp_pow_sq]

/-- **Lemma `lem:fourier`, without reprogramming.** The oracle of a uniformly random function and
`Hd ∘ FPO ∘ Hd` are perfectly indistinguishable. -/
theorem lem_fourier_noRepro (m : ℕ) (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    (accept : Reg X Y E → Bool) (init : Reg X Y E → ℂ) :
    outProbA (.done m stage accept) init = outProbB (.done m stage accept) init :=
  lem_fourier _ init

end ShrincsSecurity.ReproNote.Fourier
