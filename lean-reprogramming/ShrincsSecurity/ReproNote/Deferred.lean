module

public import ShrincsSecurity.ReproNote.FourierJaeger

/-!
# Reprogramming note, Section 2: classical reprogramming requests

Source: `Reprogramming-note/paper/sections/preliminaries.tex`, Definition `def:classical-requests`
and the first sentences of Lemma `lem:fourier` ("The registers in `def:classical-requests` can be
measured at the step from which they are used only as controls without changing any output
distribution, so each reprogramming request is in effect classical"), version of 2026-12-08.

* **Model** (`Op`, `ClassicalRequests`). A unitary oracle algorithm is a list of operations on its
  register `Reg X Y E = (X × Y) × E`: a unitary, a query, or a reprogramming request whose
  occurrence and point are read coherently from the register through `c : Reg → Option X`
  (`none`: no request; `some x`: request at `x`); the output is measured by a computational-basis
  predicate `accept`. **Definition `def:classical-requests`** (`ClassicalRequests`): from each
  request on, its control `c` is used only as a control: every later unitary is block-diagonal
  for the values of `c`, and every later query leaves `c` unchanged (the query changes only the
  answer register `y`). A constant `c` (a request at a fixed step and point) always qualifies.
* **Coherent ways (a) and (b)** (`probCohA`, `probCohB`). The register picture of the note's proof
  of `lem:fourier`, with the request *not* measured: in (a) the table registers `𝖧_u` and one
  fresh register `𝖥_k` per request start with independent uniform values, a query is the oracle of
  the table, and the `k`-th request exchanges `𝖧_x` with `𝖥_k` in the components with `c = some x`;
  in (b) the table and fresh registers (in the dual group) start at `0`, a query is
  `Hd ∘ FPO ∘ Hd`, and the request is the same controlled exchange.
* **The measurement step** (`deferred_a`, `deferred_b`): for an algorithm with classical requests,
  measuring every request's control at the request (the measured program `toProg`, the model of
  `Fourier.lem_fourier`) changes no output probability, in (a) and in (b).
* **Lemma `lem:fourier` for unmeasured algorithms** (`lem_fourier_coherent`).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Deferred

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier

variable (X Y E : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
  [DecidableEq E]

/-- An operation of a unitary oracle algorithm with (coherent) reprogramming requests. -/
inductive Op : Type _ where
  /-- A unitary on the register. -/
  | unitary (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
  /-- A query `|x, y⟩ ↦ |x, y + H x⟩`. -/
  | query
  /-- A reprogramming request controlled by `c`: none where `c = none`, at `x` where
  `c = some x`. -/
  | request (c : Reg X Y E → Option X)

variable {X Y E} [AddCommGroup Y]

/-- The number of requests of a list of operations. -/
def nReq : List (Op X Y E) → ℕ
  | [] => 0
  | .request _ :: L => nReq L + 1
  | .unitary _ :: L => nReq L
  | .query :: L => nReq L

/-- `op` uses `c` only as a control: a unitary is block-diagonal for the values of `c`, and a
query does not change `c`. -/
def Op.KeepsControl (c : Reg X Y E → Option X) : Op X Y E → Prop
  | .unitary U => ∀ (o : Option X) (ψ : Reg X Y E → ℂ),
      U.1.mulVec (fun r => if c r = o then ψ r else 0) =
        fun r => if c r = o then U.1.mulVec ψ r else 0
  | .query => ∀ (r : Reg X Y E) (h : Y), c ((r.1.1, r.1.2 + h), r.2) = c r
  | .request _ => True

/-- **Definition `def:classical-requests`.** From each request on, its control is used only as a
control by all later operations. -/
def ClassicalRequests : List (Op X Y E) → Prop
  | [] => True
  | .request c :: L => (∀ op ∈ L, op.KeepsControl c) ∧ ClassicalRequests L
  | .unitary _ :: L => ClassicalRequests L
  | .query :: L => ClassicalRequests L

/-! ## Coherent way (a) -/

/-- Register, table registers `𝖧_u` and fresh registers `𝖥_k`, `k < K`, in the computational
basis. -/
abbrev SA (X Y E : Type*) (K : ℕ) := Reg X Y E × (X → Y) × (Fin K → Y)

/-- One operation in way (a); `k` is the index of the next request. -/
def stepA (K k : ℕ) : Op X Y E → (SA X Y E K → ℂ) → SA X Y E K → ℂ
  | .unitary U, w => fun p => U.1.mulVec (fun r => w (r, p.2)) p.1
  | .query, w => fun p => w (((p.1.1.1, p.1.1.2 - p.2.1 p.1.1.1), p.1.2), p.2)
  | .request c, w => fun p =>
      match c p.1 with
      | none => w p
      | some x =>
          if h : k < K then
            w (p.1, Function.update p.2.1 x (p.2.2 ⟨k, h⟩),
              Function.update p.2.2 ⟨k, h⟩ (p.2.1 x))
          else w p

/-- Run a list of operations in way (a), the next request having index `k`. -/
def runA (K : ℕ) : ℕ → List (Op X Y E) → (SA X Y E K → ℂ) → SA X Y E K → ℂ
  | _, [], w => w
  | k, .request c :: L, w => runA K (k + 1) L (stepA K k (.request c) w)
  | k, .unitary U :: L, w => runA K k L (stepA K k (.unitary U) w)
  | k, .query :: L, w => runA K k L (stepA K k .query w)

/-- **Coherent way (a).** `Pr[1]` with the table and fresh registers starting with independent
uniform values and the requests not measured. -/
noncomputable def probCohA (L : List (Op X Y E)) (accept : Reg X Y E → Bool)
    (init : Reg X Y E → ℂ) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * (Fintype.card (Fin (nReq L) → Y) : ℝ)⁻¹ *
    ∑ H : X → Y, ∑ F : Fin (nReq L) → Y, ∑ p : SA X Y E (nReq L),
      if accept p.1 then
        ‖runA (nReq L) 0 L (fun p' => if p'.2 = (H, F) then init p'.1 else 0) p‖ ^ 2
      else 0

/-! ## Coherent way (b) -/

/-- Register, table registers and fresh registers in the dual basis. -/
abbrev SB (X Y E : Type*) [AddCommGroup Y] (K : ℕ) :=
  Reg X Y E × (X → AddChar Y ℂ) × (Fin K → AddChar Y ℂ)

/-- One operation in way (b); `k` is the index of the next request. -/
noncomputable def stepB (K k : ℕ) : Op X Y E → (SB X Y E K → ℂ) → SB X Y E K → ℂ
  | .unitary U, w => fun p => U.1.mulVec (fun r => w (r, p.2)) p.1
  | .query, w => fun p => fpoQuery (fun q => w (q.1, q.2, p.2.2)) (p.1, p.2.1)
  | .request c, w => fun p =>
      match c p.1 with
      | none => w p
      | some x =>
          if h : k < K then
            w (p.1, Function.update p.2.1 x (p.2.2 ⟨k, h⟩),
              Function.update p.2.2 ⟨k, h⟩ (p.2.1 x))
          else w p

/-- Run a list of operations in way (b), the next request having index `k`. -/
noncomputable def runB (K : ℕ) : ℕ → List (Op X Y E) → (SB X Y E K → ℂ) → SB X Y E K → ℂ
  | _, [], w => w
  | k, .request c :: L, w => runB K (k + 1) L (stepB K k (.request c) w)
  | k, .unitary U :: L, w => runB K k L (stepB K k (.unitary U) w)
  | k, .query :: L, w => runB K k L (stepB K k .query w)

/-- **Coherent way (b).** `Pr[1]` with the table and fresh registers starting at `0` and the
requests not measured. -/
noncomputable def probCohB (L : List (Op X Y E)) (accept : Reg X Y E → Bool)
    (init : Reg X Y E → ℂ) : ℝ :=
  ∑ p : SB X Y E (nReq L),
    if accept p.1 then
      ‖runB (nReq L) 0 L (fun p' => if p'.2 = (0, 0) then init p'.1 else 0) p‖ ^ 2
    else 0

/-! ## The measured program and the measurement step -/

/-- The program with every request's control measured at the request (the model of
`Fourier.lem_fourier`). -/
def toProg (accept : Reg X Y E → Bool) : List (Op X Y E) → Prog X Y E
  | [] => .done 0 (fun _ => 1) accept
  | .unitary U :: L => .step 0 (fun _ => U) (fun _ => none) (fun _ => toProg accept L)
  | .query :: L => .step 1 (fun _ => 1) (fun _ => none) (fun _ => toProg accept L)
  | .request c :: L => .step 0 (fun _ => 1) c (fun _ => toProg accept L)

/-! ## Proof of the measurement step

The deferred-measurement argument: the projectors `[c = o]` onto the outcomes of a request's
control commute with every later operation (`stepA_supp`, `stepB_supp`), so the branches of the
outcomes stay supported on `{c = o}`, hence orthogonal, and the output probability is the sum of
the output probabilities of the branches (`outP_sum_supp`). -/

open ShrincsSecurity.ReproNote.FourierJaeger (outP deltaA swapT outP_deltaA)

/-- `v` is supported on the components with `c = o`. -/
private def Supp {S : Type*} (c : Reg X Y E → Option X) (o : Option X)
    (v : Reg X Y E × S → ℂ) : Prop :=
  ∀ p, c p.1 ≠ o → v p = 0

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] in
/-- **Deferred measurement.** The output probability of a sum of components supported on the
different outcomes of `c` is the sum of their output probabilities. -/
private lemma outP_sum_supp {S : Type*} [Fintype S] (acc : Reg X Y E → Bool)
    (c : Reg X Y E → Option X) (v : Option X → Reg X Y E × S → ℂ)
    (hv : ∀ o, Supp c o (v o)) :
    outP acc (fun p => ∑ o, v o p) = ∑ o, outP acc (v o) := by
  unfold outP
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have h1 : ∑ o, v o p = v (c p.1) p := by
    rw [sum_eq_single (c p.1)]
    · intro o _ ho; exact hv o p (Ne.symm ho)
    · intro h; exact (h (mem_univ _)).elim
  dsimp only
  rw [h1]
  split_ifs
  · rw [sum_eq_single (c p.1)]
    · intro o _ ho; simp [hv o p (Ne.symm ho)]
    · intro h; exact (h (mem_univ _)).elim
  · simp

/-! ### Way (a) -/

private lemma stepA_sum {K k : ℕ} (op : Op X Y E) {ι : Type*} (s : Finset ι)
    (v : ι → SA X Y E K → ℂ) :
    stepA K k op (fun p => ∑ i ∈ s, v i p) = fun p => ∑ i ∈ s, stepA K k op (v i) p := by
  funext p
  cases op with
  | unitary U =>
      simp only [stepA, mulVec, dotProduct, mul_sum]
      rw [sum_comm]
  | query => rfl
  | request c =>
      simp only [stepA]
      rcases c p.1 with _ | x
      · rfl
      · split_ifs <;> rfl

private lemma runA_sum {K : ℕ} {ι : Type*} (s : Finset ι) :
    ∀ (k : ℕ) (L : List (Op X Y E)) (v : ι → SA X Y E K → ℂ),
      runA K k L (fun p => ∑ i ∈ s, v i p) = fun p => ∑ i ∈ s, runA K k L (v i) p
  | _, [], _ => rfl
  | k, .request c :: L, v => by
      simp only [runA, stepA_sum]; exact runA_sum s (k + 1) L _
  | k, .unitary U :: L, v => by
      simp only [runA, stepA_sum]; exact runA_sum s k L _
  | k, .query :: L, v => by
      simp only [runA, stepA_sum]; exact runA_sum s k L _

private lemma stepA_supp {K k : ℕ} {c : Reg X Y E → Option X} {o : Option X} (op : Op X Y E)
    (hop : op.KeepsControl c) {v : SA X Y E K → ℂ} (hv : Supp c o v) :
    Supp c o (stepA K k op v) := by
  intro p hp
  cases op with
  | unitary U =>
      simp only [Op.KeepsControl] at hop
      have hψ : (fun r => v (r, p.2)) = fun r => if c r = o then v (r, p.2) else 0 := by
        funext r
        split_ifs with h
        · rfl
        · exact hv _ h
      simp only [stepA]
      rw [hψ, hop o]
      simp [hp]
  | query =>
      simp only [Op.KeepsControl] at hop
      apply hv
      show c ((p.1.1.1, p.1.1.2 - p.2.1 p.1.1.1), p.1.2) ≠ o
      rw [sub_eq_add_neg, hop p.1]
      exact hp
  | request c' =>
      simp only [stepA]
      rcases c' p.1 with _ | x
      · exact hv _ hp
      · split_ifs
        · exact hv _ hp
        · exact hv _ hp

private lemma runA_supp {K : ℕ} {c : Reg X Y E → Option X} {o : Option X} :
    ∀ (k : ℕ) (L : List (Op X Y E)), (∀ op ∈ L, op.KeepsControl c) →
      ∀ {v : SA X Y E K → ℂ}, Supp c o v → Supp c o (runA K k L v)
  | _, [], _, _, hv => hv
  | k, .request c' :: L, hL, _, hv =>
      runA_supp (k + 1) L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepA_supp _ (hL _ (by simp)) hv)
  | k, .unitary U :: L, hL, _, hv =>
      runA_supp k L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepA_supp _ (hL _ (by simp)) hv)
  | k, .query :: L, hL, _, hv =>
      runA_supp k L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepA_supp _ (hL _ (by simp)) hv)

/-- The branch of the outcome `o` of the `k`-th request, from the basis state `a` of the table
and fresh registers. -/
private def pieceA {K : ℕ} (kk : Fin K) (c : Reg X Y E → Option X)
    (a : (X → Y) × (Fin K → Y)) (ψ : Reg X Y E → ℂ) : Option X → SA X Y E K → ℂ
  | none => deltaA a (projReq c none ψ)
  | some x => deltaA (swapT x kk a) (projReq c (some x) ψ)

omit [Fintype Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] in
private lemma pieceA_supp {K : ℕ} (kk : Fin K) (c : Reg X Y E → Option X)
    (a : (X → Y) × (Fin K → Y)) (ψ : Reg X Y E → ℂ) (o : Option X) :
    Supp c o (pieceA kk c a ψ o) := by
  intro p hp
  cases o <;> simp [pieceA, deltaA, projReq, hp]

private lemma stepA_request_deltaA {K k : ℕ} (hk : k < K) (c : Reg X Y E → Option X)
    (a : (X → Y) × (Fin K → Y)) (ψ : Reg X Y E → ℂ) :
    stepA K k (.request c) (deltaA a ψ) = fun p => ∑ o, pieceA ⟨k, hk⟩ c a ψ o p := by
  funext p
  rw [sum_eq_single (c p.1)]
  · rcases h : c p.1 with _ | x
    · simp [stepA, h, pieceA, deltaA, projReq]
    · have hs : (Function.update p.2.1 x (p.2.2 ⟨k, hk⟩),
            Function.update p.2.2 ⟨k, hk⟩ (p.2.1 x)) = a ↔ p.2 = swapT x ⟨k, hk⟩ a := by
        constructor
        · intro h'; rw [← h']; exact (FourierJaeger.swapT_swapT x ⟨k, hk⟩ p.2).symm
        · intro h'; rw [h']; exact FourierJaeger.swapT_swapT x ⟨k, hk⟩ a
      simp only [stepA, h, hk, ↓reduceDIte, pieceA, deltaA, projReq, hs, ↓reduceIte]
  · intro o _ ho
    cases o <;> simp [pieceA, deltaA, projReq, Ne.symm ho]
  · intro h; exact (h (mem_univ _)).elim

/-- One request of way (a), from a basis state of the table and fresh registers, splits into the
branches of its outcomes. -/
private lemma decompA {K k : ℕ} (hk : k < K) (acc : Reg X Y E → Bool)
    (c : Reg X Y E → Option X) (L : List (Op X Y E)) (hL : ∀ op ∈ L, op.KeepsControl c)
    (H : X → Y) (F : Fin K → Y) (ψ : Reg X Y E → ℂ) :
    outP acc (runA K (k + 1) L (stepA K k (.request c) (deltaA (H, F) ψ))) =
      outP acc (runA K (k + 1) L (deltaA (H, F) (projReq c none ψ))) +
      ∑ x : X, outP acc (runA K (k + 1) L
        (deltaA (Function.update H x (F ⟨k, hk⟩), Function.update F ⟨k, hk⟩ (H x))
          (projReq c (some x) ψ))) := by
  rw [stepA_request_deltaA hk, runA_sum univ,
    outP_sum_supp acc c _ (fun o => runA_supp _ L hL (pieceA_supp _ c _ ψ o)),
    Fintype.sum_option]
  rfl

private lemma probA_zero : ∀ (prog : Prog X Y E) (H : X → Y), probA prog H (fun _ => 0) = 0
  | .done m stage accept, H => by simp [probA, FourierJaeger.stageA_zero]
  | .step m stage req cont, H => by
      have h0 : ∀ o, projReq req o (fun _ : Reg X Y E => (0 : ℂ)) = fun _ => 0 := by
        intro o; funext r; simp [projReq]
      simp only [probA, FourierJaeger.stageA_zero, h0, probA_zero, sum_const_zero, mul_zero,
        add_zero]

private lemma stageA_one (H : X → Y) (ψ : Reg X Y E → ℂ) :
    stageA H 0 (fun _ => 1) ψ = ψ := by
  simp [stageA]

omit [DecidableEq Y] in
/-- Averaging over the `k`-th fresh value. -/
private lemma sum_avg {K : ℕ} (kk : Fin K) (g : Y → (Fin K → Y) → ℝ)
    (hg : ∀ y F a, g y (Function.update F kk a) = g y F) :
    ∑ F : Fin K → Y, g (F kk) F = (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∑ F : Fin K → Y, g y F := by
  let f : Y × (Fin K → Y) → Y × (Fin K → Y) := fun q => (q.2 kk, Function.update q.2 kk q.1)
  have hf : ∀ q, f (f q) = q := by
    intro q
    ext
    · simp [f]
    · simp [f]
  let e : Y × (Fin K → Y) ≃ Y × (Fin K → Y) :=
    { toFun := f, invFun := f, left_inv := hf, right_inv := hf }
  have h1 : ∑ y : Y, ∑ F : Fin K → Y, g y F =
      (Fintype.card Y : ℝ) * ∑ F : Fin K → Y, g (F kk) F := by
    rw [← Fintype.sum_prod_type' (f := g), ← Equiv.sum_comp e (fun q => g q.1 q.2),
      Fintype.sum_prod_type]
    simp only [e, f, Equiv.coe_fn_mk, hg, sum_const, card_univ, nsmul_eq_mul]
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem mainA (acc : Reg X Y E → Bool) {K : ℕ} :
    ∀ (L : List (Op X Y E)), ClassicalRequests L → ∀ k, k + nReq L = K →
      (∀ (H : X → Y) (F F' : Fin K → Y) (ψ : Reg X Y E → ℂ),
        (∀ i : Fin K, k ≤ i.val → F i = F' i) →
        outP acc (runA K k L (deltaA (H, F) ψ)) = outP acc (runA K k L (deltaA (H, F') ψ))) ∧
      (∀ (H : X → Y) (ψ : Reg X Y E → ℂ),
        ∑ F : Fin K → Y, outP acc (runA K k L (deltaA (H, F) ψ)) =
          (Fintype.card (Fin K → Y) : ℝ) * probA (toProg acc L) H ψ)
  | [], _, k, _ => by
      refine ⟨fun H F F' ψ _ => ?_, fun H ψ => ?_⟩
      · simp only [runA, outP_deltaA]
      · simp only [runA, outP_deltaA, toProg, probA, stageA_one, sum_const, card_univ,
          nsmul_eq_mul]
  | .unitary U :: L, hcl, k, hK => by
      have ih := mainA acc L hcl k hK
      have hstep : ∀ (H : X → Y) (F : Fin K → Y) (ψ : Reg X Y E → ℂ),
          stepA K k (.unitary U) (deltaA (H, F) ψ) = deltaA (H, F) (U.1.mulVec ψ) := by
        intro H F ψ
        funext p
        simp only [stepA, deltaA]
        split_ifs <;> simp [mulVec, dotProduct]
      have hprob : ∀ (H : X → Y) (ψ : Reg X Y E → ℂ),
          probA (toProg acc (.unitary U :: L)) H ψ = probA (toProg acc L) H (U.1.mulVec ψ) := by
        intro H ψ
        have h0 : ∀ x : X, projReq (fun _ => none) (some x) (stageA H 0 (fun _ => U) ψ) =
            fun _ => 0 := by
          intro x; funext r; simp [projReq]
        simp only [toProg, probA, h0, probA_zero, sum_const_zero, mul_zero, add_zero]
        rfl
      refine ⟨fun H F F' ψ hF => ?_, fun H ψ => ?_⟩
      · simp only [runA, hstep]; exact ih.1 H F F' _ hF
      · simp only [runA, hstep, hprob]; exact ih.2 H _
  | .query :: L, hcl, k, hK => by
      have ih := mainA acc L hcl k hK
      have hstep : ∀ (H : X → Y) (F : Fin K → Y) (ψ : Reg X Y E → ℂ),
          stepA K k .query (deltaA (H, F) ψ) = deltaA (H, F) (queryA H ψ) := by
        intro H F ψ
        funext p
        simp only [stepA, deltaA, queryA]
        split_ifs with h
        · rw [h]
        · rfl
      have hprob : ∀ (H : X → Y) (ψ : Reg X Y E → ℂ),
          probA (toProg acc (.query :: L)) H ψ = probA (toProg acc L) H (queryA H ψ) := by
        intro H ψ
        have h0 : ∀ x : X, projReq (fun _ => none) (some x) (stageA H 1 (fun _ => 1) ψ) =
            fun _ => 0 := by
          intro x; funext r; simp [projReq]
        simp only [toProg, probA, h0, probA_zero, sum_const_zero, mul_zero, add_zero]
        congr 1
        funext r
        simp [projReq, stageA, queryA]
      refine ⟨fun H F F' ψ hF => ?_, fun H ψ => ?_⟩
      · simp only [runA, hstep]; exact ih.1 H F F' _ hF
      · simp only [runA, hstep, hprob]; exact ih.2 H _
  | .request c :: L, hcl, k, hK => by
      obtain ⟨hL, hcl⟩ := hcl
      have hK' : k + 1 + nReq L = K := by simp only [nReq] at hK; omega
      have hk : k < K := by omega
      have ih := mainA acc L hcl (k + 1) hK'
      have hdec := decompA hk acc c L hL
      have hupd : ∀ (F : Fin K → Y) (a : Y) (i : Fin K), k + 1 ≤ i.val →
          Function.update F ⟨k, hk⟩ a i = F i := by
        intro F a i hi
        have hne : i ≠ ⟨k, hk⟩ := by intro h; subst h; simp at hi
        exact Function.update_of_ne hne _ _
      refine ⟨fun H F F' ψ hF => ?_, fun H ψ => ?_⟩
      · simp only [runA]
        rw [hdec, hdec, ih.1 H F F' _ (fun i hi => hF i (by omega)), hF ⟨k, hk⟩ le_rfl]
        congr 1
        refine sum_congr rfl fun x _ => ih.1 _ _ _ _ fun i hi => ?_
        rw [hupd F _ i hi, hupd F' _ i hi]
        exact hF i (by omega)
      · simp only [runA]
        simp_rw [hdec]
        rw [sum_add_distrib, ih.2, sum_comm]
        have hx : ∀ x : X,
            ∑ F : Fin K → Y, outP acc (runA K (k + 1) L
              (deltaA (Function.update H x (F ⟨k, hk⟩), Function.update F ⟨k, hk⟩ (H x))
                (projReq c (some x) ψ))) =
            (Fintype.card (Fin K → Y) : ℝ) * ((Fintype.card Y : ℝ)⁻¹ * ∑ y : Y,
              probA (toProg acc L) (Function.update H x y) (projReq c (some x) ψ)) := by
          intro x
          rw [sum_congr rfl fun F _ => ih.1 (Function.update H x (F ⟨k, hk⟩))
            (Function.update F ⟨k, hk⟩ (H x)) F _ fun i hi => hupd F _ i hi]
          rw [sum_avg ⟨k, hk⟩ (fun y F => outP acc (runA K (k + 1) L
            (deltaA (Function.update H x y, F) (projReq c (some x) ψ))))
            (fun y F a => ih.1 _ _ _ _ fun i hi => hupd F _ i hi)]
          simp only [ih.2]
          rw [← mul_sum]
          ring
        simp only [hx, toProg, probA, stageA_one, ← mul_sum]
        ring

/-! ### Way (b) -/

/-- The joint state of way (b) with the fresh registers in the basis state `G`. -/
private noncomputable def deltaBG {K : ℕ} (G : Fin K → AddChar Y ℂ) (w : FState X Y E → ℂ) :
    SB X Y E K → ℂ :=
  fun p => if p.2.2 = G then w (p.1, p.2.1) else 0

/-- The block in which the fresh register `𝖥_kk` holds `χ`. -/
private noncomputable def blkF {K : ℕ} (kk : Fin K) (χ : AddChar Y ℂ) (v : SB X Y E K → ℂ) :
    SB X Y E K → ℂ :=
  fun p => if p.2.2 kk = χ then v p else 0

private lemma stepB_sum {K k : ℕ} (op : Op X Y E) {ι : Type*} (s : Finset ι)
    (v : ι → SB X Y E K → ℂ) :
    stepB K k op (fun p => ∑ i ∈ s, v i p) = fun p => ∑ i ∈ s, stepB K k op (v i) p := by
  funext p
  cases op with
  | unitary U =>
      simp only [stepB, mulVec, dotProduct, mul_sum]
      rw [sum_comm]
  | query =>
      simp only [stepB, fpoQuery, mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun χ _ => ?_
      rw [sum_comm]
  | request c =>
      simp only [stepB]
      rcases c p.1 with _ | x
      · rfl
      · split_ifs <;> rfl

private lemma runB_sum {K : ℕ} {ι : Type*} (s : Finset ι) :
    ∀ (k : ℕ) (L : List (Op X Y E)) (v : ι → SB X Y E K → ℂ),
      runB K k L (fun p => ∑ i ∈ s, v i p) = fun p => ∑ i ∈ s, runB K k L (v i) p
  | _, [], _ => rfl
  | k, .request c :: L, v => by
      simp only [runB, stepB_sum]; exact runB_sum s (k + 1) L _
  | k, .unitary U :: L, v => by
      simp only [runB, stepB_sum]; exact runB_sum s k L _
  | k, .query :: L, v => by
      simp only [runB, stepB_sum]; exact runB_sum s k L _

private lemma stepB_supp {K k : ℕ} {c : Reg X Y E → Option X} {o : Option X} (op : Op X Y E)
    (hop : op.KeepsControl c) {v : SB X Y E K → ℂ} (hv : Supp c o v) :
    Supp c o (stepB K k op v) := by
  intro p hp
  cases op with
  | unitary U =>
      simp only [Op.KeepsControl] at hop
      have hψ : (fun r => v (r, p.2)) = fun r => if c r = o then v (r, p.2) else 0 := by
        funext r
        split_ifs with h
        · rfl
        · exact hv _ h
      simp only [stepB]
      rw [hψ, hop o]
      simp [hp]
  | query =>
      simp only [Op.KeepsControl] at hop
      simp only [stepB, fpoQuery]
      refine sum_eq_zero fun χ _ => ?_
      refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
      refine mul_eq_zero_of_right _ (hv _ ?_)
      show c ((p.1.1.1, y), p.1.2) ≠ o
      have h := hop p.1 (y - p.1.1.2)
      rw [add_sub_cancel] at h
      rw [h]
      exact hp
  | request c' =>
      simp only [stepB]
      rcases c' p.1 with _ | x
      · exact hv _ hp
      · split_ifs
        · exact hv _ hp
        · exact hv _ hp

private lemma runB_supp {K : ℕ} {c : Reg X Y E → Option X} {o : Option X} :
    ∀ (k : ℕ) (L : List (Op X Y E)), (∀ op ∈ L, op.KeepsControl c) →
      ∀ {v : SB X Y E K → ℂ}, Supp c o v → Supp c o (runB K k L v)
  | _, [], _, _, hv => hv
  | k, .request c' :: L, hL, _, hv =>
      runB_supp (k + 1) L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepB_supp _ (hL _ (by simp)) hv)
  | k, .unitary U :: L, hL, _, hv =>
      runB_supp k L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepB_supp _ (hL _ (by simp)) hv)
  | k, .query :: L, hL, _, hv =>
      runB_supp k L (fun op h => hL op (List.mem_cons_of_mem _ h))
        (stepB_supp _ (hL _ (by simp)) hv)

/-- Later operations do not touch the fresh register `𝖥_kk`. -/
private lemma stepB_blkF {K k : ℕ} (kk : Fin K) (hkk : kk.val < k) (χ : AddChar Y ℂ)
    (op : Op X Y E) (v : SB X Y E K → ℂ) :
    stepB K k op (blkF kk χ v) = blkF kk χ (stepB K k op v) := by
  funext p
  cases op with
  | unitary U =>
      simp only [stepB, blkF]
      split_ifs <;> simp [mulVec, dotProduct]
  | query =>
      simp only [stepB, blkF]
      split_ifs <;> simp [fpoQuery]
  | request c =>
      rcases h : c p.1 with _ | x
      · simp only [stepB, blkF, h]
      · by_cases hk : k < K
        · have hne : kk ≠ ⟨k, hk⟩ := fun h' => by subst h'; simp at hkk
          simp only [stepB, blkF, h, hk, ↓reduceDIte, Function.update_of_ne hne]
        · simp only [stepB, blkF, h, hk, ↓reduceDIte]

private lemma runB_blkF {K : ℕ} (kk : Fin K) (χ : AddChar Y ℂ) :
    ∀ (k : ℕ) (L : List (Op X Y E)), kk.val < k → ∀ (v : SB X Y E K → ℂ),
      runB K k L (blkF kk χ v) = blkF kk χ (runB K k L v)
  | _, [], _, _ => rfl
  | k, .request c :: L, hk, v => by
      simp only [runB, stepB_blkF kk hk]; exact runB_blkF kk χ (k + 1) L (by omega) _
  | k, .unitary U :: L, hk, v => by
      simp only [runB, stepB_blkF kk hk]; exact runB_blkF kk χ k L hk _
  | k, .query :: L, hk, v => by
      simp only [runB, stepB_blkF kk hk]; exact runB_blkF kk χ k L hk _

omit [DecidableEq Y] [DecidableEq E] in
/-- Tracing out the fresh register `𝖥_kk`. -/
private lemma outP_blkF {K : ℕ} (acc : Reg X Y E → Bool) (kk : Fin K) (v : SB X Y E K → ℂ) :
    outP acc v = ∑ χ : AddChar Y ℂ, outP acc (blkF kk χ v) := by
  unfold outP blkF
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (p.2.2 kk)]
  · simp
  · intro χ _ hχ; simp [Ne.symm hχ]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq Y] [DecidableEq E] in
private lemma outP_deltaBG {K : ℕ} (acc : Reg X Y E → Bool) (G : Fin K → AddChar Y ℂ)
    (w : FState X Y E → ℂ) :
    outP acc (deltaBG G w) = ∑ q : FState X Y E, if acc q.1 then ‖w q‖ ^ 2 else 0 := by
  unfold outP deltaBG
  rw [← Fintype.sum_equiv (Equiv.prodAssoc _ _ _)
    (fun a => if acc a.1.1 then ‖if a.2 = G then w a.1 else 0‖ ^ 2 else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single G]
  · simp
  · intro G' _ hG; simp [hG]
  · intro h; exact (h (mem_univ _)).elim

/-- The branch of the outcome `o` of the `k`-th request in way (b). -/
private noncomputable def pieceB {K : ℕ} (kk : Fin K) (c : Reg X Y E → Option X)
    (G : Fin K → AddChar Y ℂ) (w : FState X Y E → ℂ) : Option X → SB X Y E K → ℂ
  | none => deltaBG G (projReqB c none w)
  | some x => fun p => if c p.1 = some x then deltaBG G w (p.1, swapT x kk p.2) else 0

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
private lemma pieceB_supp {K : ℕ} (kk : Fin K) (c : Reg X Y E → Option X)
    (G : Fin K → AddChar Y ℂ) (w : FState X Y E → ℂ) (o : Option X) :
    Supp c o (pieceB kk c G w o) := by
  intro p hp
  cases o <;> simp [pieceB, deltaBG, projReqB, hp]

private lemma stepB_request_deltaBG {K k : ℕ} (hk : k < K) (c : Reg X Y E → Option X)
    (G : Fin K → AddChar Y ℂ) (w : FState X Y E → ℂ) :
    stepB K k (.request c) (deltaBG G w) = fun p => ∑ o, pieceB ⟨k, hk⟩ c G w o p := by
  funext p
  rw [sum_eq_single (c p.1)]
  · rcases h : c p.1 with _ | x
    · simp [stepB, h, pieceB, deltaBG, projReqB]
    · simp only [stepB, h, hk, ↓reduceDIte, pieceB, ↓reduceIte]
      rfl
  · intro o _ ho
    cases o <;> simp [pieceB, deltaBG, projReqB, Ne.symm ho]
  · intro h; exact (h (mem_univ _)).elim

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- The branch of a request at `x` in which the fresh register `𝖥_kk` holds `χ` is
`resetBranch x χ`. -/
private lemma blkF_pieceB {K : ℕ} (kk : Fin K) (c : Reg X Y E → Option X)
    (G : Fin K → AddChar Y ℂ) (hG : G kk = 0) (w : FState X Y E → ℂ) (x : X)
    (χ : AddChar Y ℂ) :
    blkF kk χ (pieceB kk c G w (some x)) =
      deltaBG (Function.update G kk χ) (resetBranch x χ (projReqB c (some x) w)) := by
  funext p
  obtain ⟨r, D, F⟩ := p
  simp only [blkF, pieceB, deltaBG, resetBranch, projReqB, swapT]
  by_cases hc : c r = some x
  · simp only [hc, ↓reduceIte]
    by_cases hF : F kk = χ
    · subst hF
      have hiff : Function.update F kk (D x) = G ↔
          (D x = 0 ∧ F = Function.update G kk (F kk)) := by
        rw [Function.update_eq_iff, Function.eq_update_iff, hG]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, rfl, h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      by_cases h1 : D x = 0 <;> by_cases h2 : F = Function.update G kk (F kk)
      · simp only [eq_true (hiff.mpr ⟨h1, h2⟩), eq_true h2, eq_true h1,
          ↓reduceIte]
      · simp only [eq_false (fun h => h2 (hiff.mp h).2), eq_false h2,
          ↓reduceIte]
      · simp only [eq_false (fun h => h1 (hiff.mp h).1), eq_true h2,
          eq_false h1, ↓reduceIte]
      · simp only [eq_false (fun h => h2 (hiff.mp h).2), eq_false h2,
          ↓reduceIte]
    · have h2 : F ≠ Function.update G kk χ := by
        intro h; apply hF; rw [h, Function.update_self]
      simp only [eq_false hF, eq_false h2, ↓reduceIte]
  · simp [hc]

private lemma probB_zero : ∀ (prog : Prog X Y E), probB prog (fun _ => 0) = 0
  | .done m stage accept => by simp [probB, FourierJaeger.stageB_zero]
  | .step m stage req cont => by
      have h0 : ∀ o, projReqB req o (fun _ : FState X Y E => (0 : ℂ)) = fun _ => 0 := by
        intro o; funext r; simp [projReqB]
      have h1 : ∀ x χ, resetBranch x χ (fun _ : FState X Y E => (0 : ℂ)) = fun _ => 0 := by
        intro x χ; funext r; simp [resetBranch]
      simp only [probB, FourierJaeger.stageB_zero, h0, h1, probB_zero, sum_const_zero,
        add_zero]

private lemma unitaryB_one (w : FState X Y E → ℂ) : unitaryB 1 w = w := by
  funext p
  simp [unitaryB]

private theorem mainB (acc : Reg X Y E → Bool) {K : ℕ} :
    ∀ (L : List (Op X Y E)), ClassicalRequests L → ∀ k, k + nReq L = K →
      ∀ (G : Fin K → AddChar Y ℂ), (∀ i : Fin K, k ≤ i.val → G i = 0) →
      ∀ (w : FState X Y E → ℂ),
        outP acc (runB K k L (deltaBG G w)) = probB (toProg acc L) w
  | [], _, k, _, G, _, w => by
      simp only [runB, outP_deltaBG, toProg, probB, stageB, unitaryB_one]
  | .unitary U :: L, hcl, k, hK, G, hG, w => by
      have hstep : stepB K k (.unitary U) (deltaBG G w) = deltaBG G (unitaryB U w) := by
        funext p
        simp only [stepB, deltaBG, unitaryB]
        split_ifs <;> simp [mulVec, dotProduct]
      have h0 : ∀ x : X, projReqB (fun _ => none) (some x) (stageB 0 (fun _ => U) w) =
          fun _ => 0 := by
        intro x; funext r; simp [projReqB]
      have h1 : ∀ x χ, resetBranch x χ (fun _ : FState X Y E => (0 : ℂ)) = fun _ => 0 := by
        intro x χ; funext r; simp [resetBranch]
      simp only [runB, hstep, toProg, probB, h0, h1, probB_zero, sum_const_zero, add_zero]
      exact mainB acc L hcl k hK G hG _
  | .query :: L, hcl, k, hK, G, hG, w => by
      have hstep : stepB K k .query (deltaBG G w) = deltaBG G (fpoQuery w) := by
        funext p
        simp only [stepB, deltaBG]
        split_ifs <;> simp [fpoQuery]
      have h0 : ∀ x : X, projReqB (fun _ => none) (some x) (stageB 1 (fun _ => 1) w) =
          fun _ => 0 := by
        intro x; funext r; simp [projReqB]
      have h1 : ∀ x χ, resetBranch x χ (fun _ : FState X Y E => (0 : ℂ)) = fun _ => 0 := by
        intro x χ; funext r; simp [resetBranch]
      have h2 : projReqB (fun _ => none) none (stageB 1 (fun _ => 1) w) = fpoQuery w := by
        funext r; simp [projReqB, stageB, unitaryB_one]
      simp only [runB, hstep, toProg, probB, h0, h1, h2, probB_zero, sum_const_zero, add_zero]
      exact mainB acc L hcl k hK G hG _
  | .request c :: L, hcl, k, hK, G, hG, w => by
      obtain ⟨hL, hcl⟩ := hcl
      have hK' : k + 1 + nReq L = K := by simp only [nReq] at hK; omega
      have hk : k < K := by omega
      have hGk : G ⟨k, hk⟩ = 0 := hG _ le_rfl
      simp only [runB, toProg, probB, stageB, unitaryB_one]
      rw [stepB_request_deltaBG hk, runB_sum univ,
        outP_sum_supp acc c _ (fun o => runB_supp _ L hL (pieceB_supp _ c _ w o)),
        Fintype.sum_option]
      congr 1
      · exact mainB acc L hcl (k + 1) hK' G (fun i hi => hG i (by omega)) _
      · refine sum_congr rfl fun x _ => ?_
        rw [outP_blkF acc ⟨k, hk⟩]
        refine sum_congr rfl fun χ _ => ?_
        rw [← runB_blkF ⟨k, hk⟩ χ (k + 1) L (by simp), blkF_pieceB _ c G hGk]
        refine mainB acc L hcl (k + 1) hK' _ (fun i hi => ?_) _
        have hne : i ≠ ⟨k, hk⟩ := by intro h; subst h; simp at hi
        rw [Function.update_of_ne hne]
        exact hG i (by omega)

/-- **The measurement step of `lem:fourier`, way (a).** For an algorithm with classical requests,
measuring every request's control at the request changes no output probability. -/
theorem deferred_a (L : List (Op X Y E)) (accept : Reg X Y E → Bool) (init : Reg X Y E → ℂ)
    (hcl : ClassicalRequests L) :
    probCohA L accept init = outProbA (toProg accept L) init := by
  have hm := (mainA accept L hcl 0 (Nat.zero_add _)).2
  unfold probCohA outProbA
  have h : ∀ H : X → Y, ∑ F : Fin (nReq L) → Y, ∑ p : SA X Y E (nReq L),
      (if accept p.1 then
        ‖runA (nReq L) 0 L (fun p' => if p'.2 = (H, F) then init p'.1 else 0) p‖ ^ 2
      else 0) =
      (Fintype.card (Fin (nReq L) → Y) : ℝ) * probA (toProg accept L) H init :=
    fun H => hm H init
  rw [sum_congr rfl fun H _ => h H, ← mul_sum, ← mul_assoc, mul_assoc _ _ (Fintype.card _ : ℝ),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]

/-- **The measurement step of `lem:fourier`, way (b).** -/
theorem deferred_b (L : List (Op X Y E)) (accept : Reg X Y E → Bool) (init : Reg X Y E → ℂ)
    (hcl : ClassicalRequests L) :
    probCohB L accept init = outProbB (toProg accept L) init := by
  have hm := mainB accept L hcl 0 (Nat.zero_add _) 0 (fun _ _ => rfl)
    (fun p => if p.2 = 0 then init p.1 else 0)
  unfold probCohB outProbB
  rw [← hm]
  have h0 : deltaBG (0 : Fin (nReq L) → AddChar Y ℂ)
      (fun p : FState X Y E => if p.2 = 0 then init p.1 else 0) =
      fun p' => if p'.2 = (0, 0) then init p'.1 else 0 := by
    funext p
    simp only [deltaBG, Prod.ext_iff]
    by_cases h1 : p.2.2 = 0 <;> by_cases h2 : p.2.1 = 0 <;> simp [h1, h2]
  rw [h0]
  rfl

/-- **Lemma `lem:fourier` for algorithms with classical reprogramming requests**, the requests not
measured: ways (a) and (b) have the same output probability. -/
theorem lem_fourier_coherent (L : List (Op X Y E)) (accept : Reg X Y E → Bool)
    (init : Reg X Y E → ℂ) (hcl : ClassicalRequests L) :
    probCohA L accept init = probCohB L accept init := by
  rw [deferred_a L accept init hcl, deferred_b L accept init hcl]
  exact lem_fourier _ init

end ShrincsSecurity.ReproNote.Deferred
