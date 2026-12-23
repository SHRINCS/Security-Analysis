module

public import ShrincsSecurity.ReproNote.Fourier

/-!
# Reprogramming note, Lemma `lem:fourier`: the note's proof (Jaeger's three hybrids)

Source: `Reprogramming-note/paper/sections/preliminaries.tex`, Lemma `lem:fourier` and its proof
("First, we make the reprogramming requests classical", "Second, we write (a) with registers",
and the three hybrids of [Jaeger, Appendix A]).

This file is a second, independent proof of `Fourier.lem_fourier` (same statement, same
definitions `Prog`, `probA`, `outProbA`, `probB`, `outProbB` from `ReproNote/Fourier.lean`). It
does not use the induction of `Fourier.lean` (Fourier transform of the table as an intertwiner
of the whole program, Parseval quadratic forms); it follows the structure of the note's proof.

## Structure (note step ↦ Lean declaration)

* **Fixing the outcomes** ("we make the reprogramming requests classical ... from now on fix one
  outcome of these measurements"): an outcome path `Path prog` fixes the outcome of every request
  measurement; along it the run is a straight-line list `Path.ops` of operations `Op R`
  (unitary of `B`, query, projection onto the outcome, and, for the `k`-th request at `x`, the
  exchange `Op.exch x k` of `𝖧_x` with `𝖥_k`), with `R = Path.nreq` requests and output
  measurement `Path.acc`. `probA_eq_pathSum` and `probB_eq_pathSum` write `probA` and `probB`
  as sums (`pathSum`) of the path contributions `contribA` (with the average `(card Y)⁻¹ ∑ y`
  over the fresh value at each request) and `contribB` (with the sum `∑ χ` over branches).
* **Way (a) with registers** (`contribA_eq_registers`): state space
  `JA R = Reg × (X → Y) × (Fin R → Y)` (table registers `𝖧_u`, fresh registers `𝖥_k`); the
  `k`-th request is the exchange `swapT x k` (a basis permutation, `stepA`). The path
  contribution with table `H` is the average over uniformly random classical `F` of the output
  probability `outP` of the run `runA` from the basis state `(H, F)` (`deltaA`). The steps are
  `registersA_none` and `registersA_some` (the old value of `H x` sits in `𝖥_0` and is summed
  out, `outP_runA_map_lift`).
* **Hybrid 1** (`hybrid1`): the table and fresh registers in the uniform superposition instead of
  uniformly random classical values give the same output probability, since the run is
  block-diagonal in their computational basis up to the permutation of the exchanges
  (`stepA_blk`, `runA_blk`).
* **Hybrid 2** ([Jaeger, Lemma 1]): with `Hd` (`ftT`, the Fourier transform
  `Quantum.fourierMatrix Y` on every table and fresh register; `iftT` is `Hd†`), the standard
  query is `Hd† ∘ (Hd ∘ FPO ∘ Hd) ∘ Hd` (`hybrid2_query`, with the inner `Hd` on `𝖸` inside
  `fpoQuery`), and an exchange `S` is `Hd† ∘ S ∘ Hd` (`hybrid2_exch`); the unitaries of `B` and
  the outcome projections commute with `Hd` (`ftT_unitary`, `ftT_proj`). All cases: `hybrid2`.
* **Hybrid 3**: the transforms cancel in pairs (`hybrid3_cancel`, from `hybrid2` and
  `ftT_iftT`); `Hd` maps the uniform superposition to the all-zero (trivial character) state
  (`hybrid3_init`); the last `Hd†` does not change the output probability (`hybrid3_final`).
  Together: `hybrid3`, the run of way (b) with explicit fresh registers (`stepB`, `runB` on
  `JB R = Reg × (X → Ŷ) × (Fin R → Ŷ)`, all registers starting at `0`).
* **Back to `probB`** (`outP_registersB_eq_contribB`): tracing out the fresh register `𝖥_k` of
  a request at `x` (summing over its content `χ`) is the `∑ χ, … resetBranch x χ …` of `probB`
  (`exch_deltaB0_cons`, `outP_runB_map_lift`). This also justifies the encoding of `probB`.
* **Summing over the outcomes**: `path_eq` (one path) and `lem_fourier_jaeger`.

## Encoding notes

* The range is any finite additive commutative group `Y`, so `Hd` maps `Y` to the dual group
  `Ŷ = AddChar Y ℂ` and the note's `Hd ∘ X ∘ Hd` is written `Hd† ∘ X ∘ Hd`; for `Y = {0,1}ⁿ`
  with XOR, `Ŷ ≅ Y` and `Hd† = Hd` (not formalised, as in `Fourier.lean`).
* The note applies `Hd` separately to the table registers (in the query) and to the table and
  fresh registers (in the exchange), and remarks that the transform of the fresh registers
  commutes with the queries. Here one transform `ftT` acts on all table and fresh registers at
  once; the query acts as the identity on the fresh registers, which is that remark.
* As in `Fourier.lean`, the reduction of the first sentence of the lemma (measuring the request
  registers) to `Prog` is not formalised: `Prog` already has measured requests.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.FourierJaeger

open Finset Matrix Quantum
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier

variable (X Y E : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-! ## Step 1: fixing the outcomes of the request measurements -/

/-- An outcome path of a program: one outcome of every request measurement that is reached. -/
inductive Path : Prog X Y E → Type _ where
  /-- The run ends with the output measurement. -/
  | done {m : ℕ} {stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ}
      {accept : Reg X Y E → Bool} : Path (.done m stage accept)
  /-- The request measurement has outcome `o`, and the run continues along `p`. -/
  | step {m : ℕ} {stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ}
      {req : Reg X Y E → Option X} {cont : Option X → Prog X Y E} (o : Option X)
      (p : Path (cont o)) : Path (.step m stage req cont)

/-- A straight-line operation, for a run with `R` reprogramming requests. -/
inductive Op (R : ℕ) : Type _ where
  /-- A unitary of `B`, on its register only. -/
  | unitary (U : Matrix.unitaryGroup (Reg X Y E) ℂ)
  /-- A quantum query. -/
  | query
  /-- The projection onto the outcome `o` of the request measurement `req`. -/
  | proj (req : Reg X Y E → Option X) (o : Option X)
  /-- The `k`-th reprogramming request, at the point `x`: the exchange of the table register
  `𝖧_x` with the fresh register `𝖥_k`. -/
  | exch (x : X) (k : Fin R)

variable {X Y E}

/-- The sum of `f` over the outcome paths of `prog`. -/
noncomputable def pathSum : (prog : Prog X Y E) → (Path X Y E prog → ℝ) → ℝ
  | .done _ _ _, f => f .done
  | .step _ _ _ cont, f => ∑ o : Option X, pathSum (cont o) (fun p => f (.step o p))

/-- The number `R` of reprogramming requests on a path. -/
def Path.nreq : {prog : Prog X Y E} → Path X Y E prog → ℕ
  | _, .done => 0
  | _, .step none p => p.nreq
  | _, .step (some _) p => p.nreq + 1

/-- The output measurement at the end of a path. -/
def Path.acc : {prog : Prog X Y E} → Path X Y E prog → Reg X Y E → Bool
  | .done _ _ accept, .done => accept
  | _, .step _ p => p.acc

/-- Renumber the fresh registers `𝖥_k ↦ 𝖥_{k+1}`. -/
def Op.lift {R : ℕ} : Op X Y E R → Op X Y E (R + 1)
  | .unitary U => .unitary U
  | .query => .query
  | .proj req o => .proj req o
  | .exch x k => .exch x k.succ

/-- The operations of a stage: `U₀`, then `m` pairs (query, `U_{k+1}`). -/
def stageOps {R : ℕ} :
    ∀ (m : ℕ), (Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) → List (Op X Y E R)
  | 0, U => [.unitary (U 0)]
  | m + 1, U => stageOps m (fun k => U k.castSucc) ++ [.query, .unitary (U (Fin.last (m + 1)))]

/-- The straight-line run along a path: the `k`-th reprogramming request (at `x`) is the
exchange of `𝖧_x` with `𝖥_k`. -/
def Path.ops : {prog : Prog X Y E} → (p : Path X Y E prog) → List (Op X Y E p.nreq)
  | .done m stage _, .done => stageOps m stage
  | .step m stage req _, .step none p => stageOps m stage ++ [.proj req none] ++ p.ops
  | .step m stage req _, .step (some x) p =>
      stageOps m stage ++ [.proj req (some x), .exch x 0] ++ p.ops.map Op.lift

/-- The contribution of a path to `probA`: at a request at `x`, the average over the fresh
value `y`. -/
noncomputable def contribA :
    {prog : Prog X Y E} → Path X Y E prog → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | .done m stage accept, .done, H, ψ =>
      ∑ r : Reg X Y E, if accept r then ‖stageA H m stage ψ r‖ ^ 2 else 0
  | .step m stage req _, .step none p, H, ψ =>
      contribA p H (projReq req none (stageA H m stage ψ))
  | .step m stage req _, .step (some x) p, H, ψ =>
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y,
        contribA p (Function.update H x y) (projReq req (some x) (stageA H m stage ψ))

/-- The contribution of a path to `probB`: at a request at `x`, the sum over the content `χ`
of the fresh register. -/
noncomputable def contribB :
    {prog : Prog X Y E} → Path X Y E prog → (FState X Y E → ℂ) → ℝ
  | .done m stage accept, .done, w =>
      ∑ q : FState X Y E, if accept q.1 then ‖stageB m stage w q‖ ^ 2 else 0
  | .step m stage req _, .step none p, w =>
      contribB p (projReqB req none (stageB m stage w))
  | .step m stage req _, .step (some x) p, w =>
      ∑ χ : AddChar Y ℂ,
        contribB p (resetBranch x χ (projReqB req (some x) (stageB m stage w)))

omit [AddCommGroup Y] in
lemma pathSum_mul (c : ℝ) :
    ∀ (prog : Prog X Y E) (f : Path X Y E prog → ℝ),
      pathSum prog (fun p => c * f p) = c * pathSum prog f
  | .done _ _ _, _ => rfl
  | .step _ _ _ cont, f => by
      simp only [pathSum, mul_sum]
      exact sum_congr rfl fun o _ => pathSum_mul c (cont o) _

omit [AddCommGroup Y] in
lemma pathSum_sum {ι : Type*} (s : Finset ι) :
    ∀ (prog : Prog X Y E) (f : ι → Path X Y E prog → ℝ),
      pathSum prog (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, pathSum prog (f i)
  | .done _ _ _, _ => rfl
  | .step _ _ _ cont, f => by
      simp only [pathSum]
      rw [sum_comm]
      exact sum_congr rfl fun o _ => pathSum_sum s (cont o) _

/-- **Fixing the outcomes, way (a)** ("we make the reprogramming requests classical ... from now
on fix one outcome of these measurements"): `probA` is the sum over outcome paths of the path
contributions. -/
theorem probA_eq_pathSum :
    ∀ (prog : Prog X Y E) (H : X → Y) (ψ : Reg X Y E → ℂ),
      probA prog H ψ = pathSum prog (fun p => contribA p H ψ)
  | .done _ _ _, _, _ => rfl
  | .step m stage req cont, H, ψ => by
      simp only [probA, pathSum, Fintype.sum_option, contribA]
      congr 1
      · exact probA_eq_pathSum (cont none) H _
      · refine sum_congr rfl fun x _ => ?_
        rw [pathSum_mul, pathSum_sum]
        congr 1
        exact sum_congr rfl fun y _ => probA_eq_pathSum (cont (some x)) _ _

/-- **Fixing the outcomes, way (b)**: `probB` is the sum over outcome paths of the path
contributions. -/
theorem probB_eq_pathSum :
    ∀ (prog : Prog X Y E) (w : FState X Y E → ℂ),
      probB prog w = pathSum prog (fun p => contribB p w)
  | .done _ _ _, _ => rfl
  | .step m stage req cont, w => by
      simp only [probB, pathSum, Fintype.sum_option, contribB]
      congr 1
      · exact probB_eq_pathSum (cont none) _
      · refine sum_congr rfl fun x _ => ?_
        rw [pathSum_sum]
        exact sum_congr rfl fun χ _ => probB_eq_pathSum (cont (some x)) _

/-! ## Registers: the joint states of a straight-line run

For a run with `R` reprogramming requests, the oracle keeps the table registers `𝖧_u` (`u ∈ X`)
and the fresh registers `𝖥_k` (`k < R`). In way (a) they hold values in `Y` (computational
basis), in way (b) characters in `Ŷ = AddChar Y ℂ` (Fourier basis). -/

variable (X Y E) in
/-- Joint state of way (a) with registers: register of `B`, table `𝖧`, fresh registers `𝖥`. -/
abbrev JA (R : ℕ) := Reg X Y E × ((X → Y) × (Fin R → Y))

variable (X Y E) in
/-- Joint state of way (b) with registers, in the dual basis. -/
abbrev JB (R : ℕ) := Reg X Y E × ((X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ))

/-- The exchange of `𝖧_x` with `𝖥_k`, on the contents of the oracle's registers. -/
def swapT {Z : Type*} {R : ℕ} (x : X) (k : Fin R) (h : (X → Z) × (Fin R → Z)) :
    (X → Z) × (Fin R → Z) :=
  (Function.update h.1 x (h.2 k), Function.update h.2 k (h.1 x))

omit [Fintype X] in
lemma swapT_swapT {Z : Type*} {R : ℕ} (x : X) (k : Fin R) (h : (X → Z) × (Fin R → Z)) :
    swapT x k (swapT x k h) = h := by
  unfold swapT
  ext <;> simp

omit [Fintype X] in
lemma swapT_involutive {Z : Type*} {R : ℕ} (x : X) (k : Fin R) :
    Function.Involutive (swapT (Z := Z) x k) :=
  swapT_swapT x k

/-- The output probability of a joint state: the norm squared of the components in which the
final measurement of `B` (on its register only) accepts. -/
noncomputable def outP {S : Type*} [Fintype S] (acc : Reg X Y E → Bool)
    (v : Reg X Y E × S → ℂ) : ℝ :=
  ∑ q : Reg X Y E × S, if acc q.1 then ‖v q‖ ^ 2 else 0

/-- One operation in way (a) with registers: a query reads the table register `𝖧_x`; the
`k`-th request at `x` exchanges `𝖧_x` with `𝖥_k` (a permutation of the basis). -/
noncomputable def stepA {R : ℕ} : Op X Y E R → (JA X Y E R → ℂ) → (JA X Y E R → ℂ)
  | .unitary U, v => fun q => U.1.mulVec (fun r => v (r, q.2)) q.1
  | .query, v => fun q => queryA q.2.1 (fun r => v (r, q.2)) q.1
  | .proj req o, v => fun q => if req q.1 = o then v q else 0
  | .exch x k, v => fun q => v (q.1, swapT x k q.2)

/-- One operation in way (b) with registers: a query is `fpoQuery` (`Hd ∘ FPO ∘ Hd`) on the
table registers; the `k`-th request at `x` exchanges `𝖧_x` with `𝖥_k`. -/
noncomputable def stepB {R : ℕ} : Op X Y E R → (JB X Y E R → ℂ) → (JB X Y E R → ℂ)
  | .unitary U, w => fun q => unitaryB U (fun q' => w (q'.1, q'.2, q.2.2)) (q.1, q.2.1)
  | .query, w => fun q => fpoQuery (fun q' => w (q'.1, q'.2, q.2.2)) (q.1, q.2.1)
  | .proj req o, w => fun q => if req q.1 = o then w q else 0
  | .exch x k, w => fun q => w (q.1, swapT x k q.2)

/-- The run of a list of operations in way (a) with registers. -/
noncomputable def runA {R : ℕ} (L : List (Op X Y E R)) (v : JA X Y E R → ℂ) : JA X Y E R → ℂ :=
  L.foldl (fun v op => stepA op v) v

/-- The run of a list of operations in way (b) with registers. -/
noncomputable def runB {R : ℕ} (L : List (Op X Y E R)) (w : JB X Y E R → ℂ) : JB X Y E R → ℂ :=
  L.foldl (fun w op => stepB op w) w

@[simp] lemma runA_nil {R : ℕ} (v : JA X Y E R → ℂ) : runA [] v = v := rfl

@[simp] lemma runA_cons {R : ℕ} (op : Op X Y E R) (L : List (Op X Y E R))
    (v : JA X Y E R → ℂ) : runA (op :: L) v = runA L (stepA op v) := rfl

@[simp] lemma runA_append {R : ℕ} (L₁ L₂ : List (Op X Y E R)) (v : JA X Y E R → ℂ) :
    runA (L₁ ++ L₂) v = runA L₂ (runA L₁ v) := List.foldl_append ..

@[simp] lemma runB_nil {R : ℕ} (w : JB X Y E R → ℂ) : runB [] w = w := rfl

@[simp] lemma runB_cons {R : ℕ} (op : Op X Y E R) (L : List (Op X Y E R))
    (w : JB X Y E R → ℂ) : runB (op :: L) w = runB L (stepB op w) := rfl

@[simp] lemma runB_append {R : ℕ} (L₁ L₂ : List (Op X Y E R)) (w : JB X Y E R → ℂ) :
    runB (L₁ ++ L₂) w = runB L₂ (runB L₁ w) := List.foldl_append ..

/-! ### Linearity and stages -/

lemma stepA_smul {R : ℕ} (op : Op X Y E R) (c : ℂ) (v : JA X Y E R → ℂ) :
    stepA op (fun q => c * v q) = fun q => c * stepA op v q := by
  funext q
  cases op with
  | unitary U =>
      simp only [stepA, mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  | query => rfl
  | proj req o => simp only [stepA]; split_ifs <;> simp
  | exch x k => rfl

lemma runA_smul {R : ℕ} (L : List (Op X Y E R)) (c : ℂ) (v : JA X Y E R → ℂ) :
    runA L (fun q => c * v q) = fun q => c * runA L v q := by
  induction L generalizing v with
  | nil => rfl
  | cons op L ih => simp only [runA_cons, stepA_smul, ih]

lemma runA_zero {R : ℕ} (L : List (Op X Y E R)) :
    runA L (fun _ => 0) = fun _ => 0 := by
  simpa using runA_smul L 0 (fun _ => 0)

lemma stageA_zero (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ),
      stageA H m U (fun _ => 0) = fun _ => 0
  | 0, U => by funext r; simp [stageA, mulVec, dotProduct]
  | m + 1, U => by
      simp only [stageA, stageA_zero H m]
      funext r
      simp [queryA, mulVec, dotProduct]

lemma stageB_zero :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ),
      stageB m U (fun _ => 0) = fun _ => 0
  | 0, U => by funext q; simp [stageB, unitaryB, mulVec, dotProduct]
  | m + 1, U => by
      simp only [stageB, stageB_zero m]
      funext q
      simp [unitaryB, fpoQuery, mulVec, dotProduct]

/-- A stage in way (a) with registers acts on the register of `B`, controlled by the table;
the oracle's registers are untouched. -/
lemma runA_stageOps {R : ℕ} :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (v : JA X Y E R → ℂ)
      (q : JA X Y E R), runA (stageOps m U) v q = stageA q.2.1 m U (fun r => v (r, q.2)) q.1
  | 0, U, v, q => rfl
  | m + 1, U, v, q => by
      simp only [stageOps, runA_append, runA_cons, runA_nil, stageA]
      have ih := runA_stageOps (R := R) m (fun k => U k.castSucc) v
      simp only [stepA, ih]

/-- A stage in way (b) with registers acts on the register of `B` and the table registers; the
fresh registers are untouched. -/
lemma runB_stageOps {R : ℕ} :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (w : JB X Y E R → ℂ)
      (q : JB X Y E R),
      runB (stageOps m U) w q = stageB m U (fun q' => w (q'.1, q'.2, q.2.2)) (q.1, q.2.1)
  | 0, U, w, q => rfl
  | m + 1, U, w, q => by
      simp only [stageOps, runB_append, runB_cons, runB_nil, stageB]
      have ih := runB_stageOps (R := R) m (fun k => U k.castSucc) w
      simp only [stepB, ih]

/-! ### Fresh registers that are not touched again -/

omit [Fintype X] in
lemma swapT_succ_cons {Z : Type*} {R : ℕ} (x : X) (k : Fin R) (H : X → Z) (f₀ : Z)
    (F : Fin R → Z) :
    swapT x k.succ (H, Fin.cons f₀ F) =
      ((swapT x k (H, F)).1, Fin.cons f₀ (swapT x k (H, F)).2) := by
  simp [swapT, Fin.cons_update]

/-- The register `𝖥_0` split off a joint state. -/
def consJ {Z : Type*} {R : ℕ} :
    Z × (Reg X Y E × ((X → Z) × (Fin R → Z))) ≃ Reg X Y E × ((X → Z) × (Fin (R + 1) → Z)) where
  toFun a := (a.2.1, a.2.2.1, Fin.cons a.1 a.2.2.2)
  invFun q := (q.2.2 0, q.1, q.2.1, Fin.tail q.2.2)
  left_inv a := by simp
  right_inv q := by simp

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
/-- The output probability is the sum, over the content of `𝖥_0`, of the output probabilities of
the branches. -/
lemma outP_split {Z : Type*} [Fintype Z] {R : ℕ} (acc : Reg X Y E → Bool)
    (v : Reg X Y E × ((X → Z) × (Fin (R + 1) → Z)) → ℂ) :
    outP acc v = ∑ f₀ : Z,
      outP acc (fun q : Reg X Y E × ((X → Z) × (Fin R → Z)) =>
        v (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  unfold outP
  rw [← Fintype.sum_equiv consJ (fun a => if acc a.2.1 then ‖v (consJ a)‖ ^ 2 else 0) _
    (fun _ => rfl), Fintype.sum_prod_type]
  rfl

lemma stepA_lift {R : ℕ} (f₀ : Y) (op : Op X Y E R) (v : JA X Y E (R + 1) → ℂ) :
    (fun q : JA X Y E R => stepA op.lift v (q.1, q.2.1, Fin.cons f₀ q.2.2)) =
      stepA op (fun q => v (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  cases op with
  | unitary U => rfl
  | query => rfl
  | proj req o => rfl
  | exch x k =>
      funext q
      simp only [Op.lift, stepA, swapT_succ_cons]

/-- Operations that do not touch `𝖥_0` (way (a)). -/
lemma runA_map_lift {R : ℕ} (f₀ : Y) (L : List (Op X Y E R)) (v : JA X Y E (R + 1) → ℂ) :
    (fun q : JA X Y E R => runA (L.map Op.lift) v (q.1, q.2.1, Fin.cons f₀ q.2.2)) =
      runA L (fun q => v (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  induction L generalizing v with
  | nil => rfl
  | cons op L ih => simp only [List.map_cons, runA_cons, ih, stepA_lift]

lemma outP_runA_map_lift {R : ℕ} (acc : Reg X Y E → Bool) (L : List (Op X Y E R))
    (v : JA X Y E (R + 1) → ℂ) :
    outP acc (runA (L.map Op.lift) v) =
      ∑ f₀ : Y, outP acc (runA L (fun q => v (q.1, q.2.1, Fin.cons f₀ q.2.2))) := by
  rw [outP_split]
  exact sum_congr rfl fun f₀ _ => by rw [runA_map_lift]

/-! ### Step 2: way (a) with registers -/

/-- The register of `B` in `ψ`, the oracle's registers in the basis state `a`. -/
def deltaA {R : ℕ} (a : (X → Y) × (Fin R → Y)) (ψ : Reg X Y E → ℂ) : JA X Y E R → ℂ :=
  fun q => if q.2 = a then ψ q.1 else 0

lemma runA_stageOps_delta {R : ℕ} (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ)
    (a : (X → Y) × (Fin R → Y)) (ψ : Reg X Y E → ℂ) :
    runA (stageOps m U) (deltaA a ψ) = deltaA a (stageA a.1 m U ψ) := by
  funext q
  rw [runA_stageOps]
  unfold deltaA
  by_cases h : q.2 = a
  · subst h; simp
  · simp [h, stageA_zero]

lemma stepA_proj_delta {R : ℕ} (req : Reg X Y E → Option X) (o : Option X)
    (a : (X → Y) × (Fin R → Y)) (ψ : Reg X Y E → ℂ) :
    stepA (.proj req o) (deltaA a ψ) = deltaA a (projReq req o ψ) := by
  funext q
  simp only [stepA, deltaA, projReq]
  split_ifs <;> simp

/-- The `k`-th request at `x` moves the basis state of the oracle's registers: the old value of
`H x` goes to `𝖥_k`, the value of `𝖥_k` to `𝖧_x`. -/
lemma stepA_exch_delta {R : ℕ} (x : X) (k : Fin R) (a : (X → Y) × (Fin R → Y))
    (ψ : Reg X Y E → ℂ) :
    stepA (.exch x k) (deltaA a ψ) = deltaA (swapT x k a) ψ := by
  funext q
  have h : swapT x k q.2 = a ↔ q.2 = swapT x k a := by
    constructor
    · intro h; rw [← h, swapT_swapT]
    · intro h; rw [h, swapT_swapT]
  simp only [stepA, deltaA, h]

omit [DecidableEq X] [Fintype Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] in
lemma deltaA_cons {R : ℕ} (a : (X → Y) × (Fin (R + 1) → Y)) (ψ : Reg X Y E → ℂ) (f₀ : Y) :
    (fun q : JA X Y E R => deltaA a ψ (q.1, q.2.1, Fin.cons f₀ q.2.2)) =
      if f₀ = a.2 0 then deltaA (a.1, Fin.tail a.2) ψ else fun _ => 0 := by
  funext q
  obtain ⟨A, B⟩ := a
  have hB : Fin.cons f₀ q.2.2 = B ↔ f₀ = B 0 ∧ q.2.2 = Fin.tail B := by
    conv_lhs => rw [← Fin.cons_self_tail B]
    exact Fin.cons_inj
  have h : ((q.2.1, Fin.cons f₀ q.2.2) = (A, B)) ↔ (f₀ = B 0 ∧ q.2 = (A, Fin.tail B)) := by
    rw [Prod.mk.injEq, hB, Prod.ext_iff]
    tauto
  simp only [deltaA, h]
  by_cases hf : f₀ = B 0 <;> simp [deltaA, hf]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
lemma outP_zero {S : Type*} [Fintype S] (acc : Reg X Y E → Bool) :
    outP acc (fun _ : Reg X Y E × S => (0 : ℂ)) = 0 := by
  simp [outP]

omit [AddCommGroup Y] [DecidableEq E] in
lemma outP_deltaA {R : ℕ} (acc : Reg X Y E → Bool) (a : (X → Y) × (Fin R → Y))
    (ψ : Reg X Y E → ℂ) :
    outP acc (deltaA a ψ) = ∑ r : Reg X Y E, if acc r then ‖ψ r‖ ^ 2 else 0 := by
  unfold outP deltaA
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (mem_univ _)).elim

lemma sum_outP_deltaA_cons {R : ℕ} (acc : Reg X Y E → Bool) (L : List (Op X Y E R))
    (a : (X → Y) × (Fin (R + 1) → Y)) (ψ : Reg X Y E → ℂ) :
    ∑ f₀ : Y, outP acc (runA L (fun q => deltaA a ψ (q.1, q.2.1, Fin.cons f₀ q.2.2))) =
      outP acc (runA L (deltaA (a.1, Fin.tail a.2) ψ)) := by
  simp_rw [deltaA_cons]
  rw [sum_eq_single (a.2 0)]
  · simp
  · intro b _ hb; simp [hb, runA_zero, outP_zero]
  · intro h; exact (h (mem_univ _)).elim

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] in
lemma sum_fun_fin_succ {Z : Type*} [Fintype Z] {n : ℕ} (g : (Fin (n + 1) → Z) → ℝ) :
    ∑ F : Fin (n + 1) → Z, g F = ∑ z : Z, ∑ F : Fin n → Z, g (Fin.cons z F) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Z) (fun a => g (Fin.cons a.1 a.2)) g
    (fun _ => rfl), Fintype.sum_prod_type]

/-- A request step of way (a) with registers, without reprogramming: the projection acts on the
register of `B` only. -/
lemma registersA_none {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (req : Reg X Y E → Option X)
    (H : X → Y) (ψ : Reg X Y E → ℂ) (F : Fin R → Y) :
    outP acc (runA (stageOps m stage ++ [.proj req none] ++ L) (deltaA (H, F) ψ)) =
      outP acc (runA L (deltaA (H, F) (projReq req none (stageA H m stage ψ)))) := by
  simp only [runA_append, runA_stageOps_delta, runA_cons, runA_nil, stepA_proj_delta]

/-- A request step of way (a) with registers, with a request at `x`: the exchange of `𝖧_x`
with `𝖥_0` is the resampling of `H(x)`, with the fresh value read from `𝖥_0`, and the old value
of `H(x)` sitting in `𝖥_0`, never read again (it is summed out). -/
lemma registersA_some {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (req : Reg X Y E → Option X)
    (x : X) (H : X → Y) (ψ : Reg X Y E → ℂ) :
    (Fintype.card (Fin (R + 1) → Y) : ℝ)⁻¹ * ∑ F : Fin (R + 1) → Y,
      outP acc (runA (stageOps m stage ++ [.proj req (some x), .exch x 0] ++ L.map Op.lift)
        (deltaA (H, F) ψ)) =
    (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, (Fintype.card (Fin R → Y) : ℝ)⁻¹ * ∑ F : Fin R → Y,
      outP acc (runA L (deltaA (Function.update H x y, F)
        (projReq req (some x) (stageA H m stage ψ)))) := by
  simp only [runA_append, runA_stageOps_delta, runA_cons, runA_nil, stepA_proj_delta,
    stepA_exch_delta, outP_runA_map_lift, sum_outP_deltaA_cons]
  rw [sum_fun_fin_succ]
  simp only [swapT, Fin.cons_zero, Fin.tail_update_zero, Fin.tail_cons]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, pow_succ, Nat.cast_mul, mul_inv,
    ← mul_sum, Fintype.card_fin]
  ring

/-- **Way (a) with registers** ("Keep the truth table of `H` in the registers `𝖧_u`, and the
fresh value of the `k`-th reprogramming request in a further register `𝖥_k` ... Resampling
`H(x)` at the `k`-th reprogramming request is then the same as exchanging `𝖧_x` with `𝖥_k`:
afterwards `𝖧_x` holds the fresh value, and the old value of `H(x)` sits in `𝖥_k`, which is
never read again"). For a fixed path with `R` requests, the path contribution of way (a) with
table `H` is the average over uniformly random classical contents `F` of the fresh registers of
the output probability of the straight-line run, from the basis state `(H, F)`. -/
theorem contribA_eq_registers {prog : Prog X Y E} (p : Path X Y E prog) (H : X → Y)
    (ψ : Reg X Y E → ℂ) :
    contribA p H ψ = (Fintype.card (Fin p.nreq → Y) : ℝ)⁻¹ *
      ∑ F : Fin p.nreq → Y, outP p.acc (runA p.ops (deltaA (H, F) ψ)) := by
  induction p generalizing H ψ with
  | @done m stage accept =>
      show _ = (Fintype.card (Fin 0 → Y) : ℝ)⁻¹ * ∑ F : Fin 0 → Y,
        outP accept (runA (stageOps m stage) (deltaA (H, F) ψ))
      simp [contribA, runA_stageOps_delta, outP_deltaA]
  | @step m stage req cont o p ih =>
      cases o with
      | none =>
          rw [contribA, ih]
          exact congrArg _ (sum_congr rfl fun F _ =>
            (registersA_none p.ops p.acc m stage req H ψ F).symm)
      | some x =>
          simp only [contribA, ih]
          exact (registersA_some p.ops p.acc m stage req x H ψ).symm

/-! ### Step 6: way (b) with explicit fresh registers -/

/-- The joint state of way (b) in which all fresh registers hold the trivial character `0`. -/
noncomputable def deltaB0 {R : ℕ} (w : FState X Y E → ℂ) : JB X Y E R → ℂ :=
  fun q => if q.2.2 = 0 then w (q.1, q.2.1) else 0

lemma runB_stageOps_delta0 {R : ℕ} (m : ℕ)
    (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (w : FState X Y E → ℂ) :
    runB (stageOps m U) (deltaB0 (R := R) w) = deltaB0 (stageB m U w) := by
  funext q
  rw [runB_stageOps]
  unfold deltaB0
  by_cases h : q.2.2 = 0
  · simp [h]
  · simp [h, stageB_zero]

lemma stepB_proj_delta0 {R : ℕ} (req : Reg X Y E → Option X) (o : Option X)
    (w : FState X Y E → ℂ) :
    stepB (.proj req o) (deltaB0 (R := R) w) = deltaB0 (projReqB req o w) := by
  funext q
  simp only [stepB, deltaB0, projReqB]
  split_ifs <;> simp

lemma stepB_lift {R : ℕ} (f₀ : AddChar Y ℂ) (op : Op X Y E R) (w : JB X Y E (R + 1) → ℂ) :
    (fun q : JB X Y E R => stepB op.lift w (q.1, q.2.1, Fin.cons f₀ q.2.2)) =
      stepB op (fun q => w (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  cases op with
  | unitary U => rfl
  | query => rfl
  | proj req o => rfl
  | exch x k =>
      funext q
      simp only [Op.lift, stepB, swapT_succ_cons]

/-- Operations that do not touch `𝖥_0` (way (b)). -/
lemma runB_map_lift {R : ℕ} (f₀ : AddChar Y ℂ) (L : List (Op X Y E R))
    (w : JB X Y E (R + 1) → ℂ) :
    (fun q : JB X Y E R => runB (L.map Op.lift) w (q.1, q.2.1, Fin.cons f₀ q.2.2)) =
      runB L (fun q => w (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  induction L generalizing w with
  | nil => rfl
  | cons op L ih => simp only [List.map_cons, runB_cons, ih, stepB_lift]

lemma outP_runB_map_lift {R : ℕ} (acc : Reg X Y E → Bool) (L : List (Op X Y E R))
    (w : JB X Y E (R + 1) → ℂ) :
    outP acc (runB (L.map Op.lift) w) =
      ∑ χ : AddChar Y ℂ, outP acc (runB L (fun q => w (q.1, q.2.1, Fin.cons χ q.2.2))) := by
  rw [outP_split]
  exact sum_congr rfl fun χ _ => by rw [runB_map_lift]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] in
lemma fin_cons_eq_zero_iff {Z : Type*} [Zero Z] {n : ℕ} (a : Z) (G : Fin n → Z) :
    (Fin.cons a G : Fin (n + 1) → Z) = 0 ↔ a = 0 ∧ G = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The `k`-th request at `x` in way (b), in the branch in which the fresh register `𝖥_0` holds
`χ` after the exchange: this is `resetBranch x χ` (afterwards `𝖧_x` holds `0`, and the
components are those in which `𝖧_x` held `χ`). -/
lemma exch_deltaB0_cons {R : ℕ} (x : X) (w : FState X Y E → ℂ) (χ : AddChar Y ℂ) :
    (fun q : JB X Y E R =>
        stepB (.exch x 0) (deltaB0 (R := R + 1) w) (q.1, q.2.1, Fin.cons χ q.2.2)) =
      deltaB0 (resetBranch x χ w) := by
  funext q
  simp only [stepB, deltaB0, swapT, resetBranch, Fin.cons_zero, Fin.update_cons_zero,
    fin_cons_eq_zero_iff]
  by_cases h1 : q.2.1 x = 0 <;> by_cases h2 : q.2.2 = 0 <;> simp [h1, h2]

omit [DecidableEq Y] [DecidableEq E] in
lemma outP_deltaB0 {R : ℕ} (acc : Reg X Y E → Bool) (w : FState X Y E → ℂ) :
    outP acc (deltaB0 (R := R) w) =
      ∑ q : FState X Y E, if acc q.1 then ‖w q‖ ^ 2 else 0 := by
  unfold outP deltaB0
  rw [← Fintype.sum_equiv (Equiv.prodAssoc _ _ _)
    (fun a => if acc a.1.1 then ‖if a.2 = 0 then w a.1 else 0‖ ^ 2 else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single 0]
  · simp
  · intro G _ hG; simp [hG]
  · intro h; exact (h (mem_univ _)).elim

lemma registersB_done {R : ℕ} (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (w : FState X Y E → ℂ) :
    outP acc (runB (stageOps m stage) (deltaB0 (R := R) w)) =
      ∑ q : FState X Y E, if acc q.1 then ‖stageB m stage w q‖ ^ 2 else 0 := by
  rw [runB_stageOps_delta0, outP_deltaB0]

lemma registersB_none {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (req : Reg X Y E → Option X)
    (w : FState X Y E → ℂ) :
    outP acc (runB (stageOps m stage ++ [.proj req none] ++ L) (deltaB0 w)) =
      outP acc (runB L (deltaB0 (projReqB req none (stageB m stage w)))) := by
  simp only [runB_append, runB_stageOps_delta0, runB_cons, runB_nil, stepB_proj_delta0]

lemma registersB_some {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (m : ℕ)
    (stage : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (req : Reg X Y E → Option X)
    (x : X) (w : FState X Y E → ℂ) :
    outP acc (runB (stageOps m stage ++ [.proj req (some x), .exch x 0] ++ L.map Op.lift)
        (deltaB0 w)) =
      ∑ χ : AddChar Y ℂ,
        outP acc (runB L
          (deltaB0 (resetBranch x χ (projReqB req (some x) (stageB m stage w))))) := by
  simp only [runB_append, runB_stageOps_delta0, runB_cons, runB_nil, stepB_proj_delta0,
    outP_runB_map_lift, exch_deltaB0_cons]

/-- **Step 6: back to `probB`** (the encoding of way (b): "exchange `𝖧_x` with a fresh register
in the state `|0ⁿ⟩` that is not used again"). The run of way (b) with explicit fresh registers
`𝖥_k`, all starting at the trivial character `0`, the `k`-th request exchanging `𝖧_x` with
`𝖥_k`, gives the path contribution of `probB`: tracing out `𝖥_k` (summing over its content `χ`)
is exactly the `∑ χ, … resetBranch x χ …` of `probB`. This justifies the encoding of `probB`
(the sum over branches for a fresh register that is never used again). -/
theorem outP_registersB_eq_contribB {prog : Prog X Y E} (p : Path X Y E prog)
    (w : FState X Y E → ℂ) :
    outP p.acc (runB p.ops (deltaB0 w)) = contribB p w := by
  induction p generalizing w with
  | @done m stage accept =>
      rw [contribB]
      exact registersB_done (R := 0) accept m stage w
  | @step m stage req cont o p ih =>
      cases o with
      | none =>
          rw [contribB, ← ih]
          exact registersB_none p.ops p.acc m stage req w
      | some x =>
          rw [contribB]
          simp only [← ih]
          exact registersB_some p.ops p.acc m stage req x w

/-! ## Hybrid 1: uniform superposition instead of uniformly random values -/

/-- The permutation of the contents of the oracle's registers made by an operation: the exchange
for a request, the identity otherwise. -/
def permOp {R : ℕ} : Op X Y E R → Equiv.Perm ((X → Y) × (Fin R → Y))
  | .exch x k => Function.Involutive.toPerm (swapT x k) (swapT_involutive x k)
  | _ => Equiv.refl _

/-- The permutation of the contents of the oracle's registers made by a run. -/
def permL {R : ℕ} : List (Op X Y E R) → Equiv.Perm ((X → Y) × (Fin R → Y))
  | [] => Equiv.refl _
  | op :: L => (permOp op).trans (permL L)

/-- The block of a joint state in which the oracle's registers hold the basis state `a`. -/
def blk {R : ℕ} (a : (X → Y) × (Fin R → Y)) (v : JA X Y E R → ℂ) : JA X Y E R → ℂ :=
  fun q => if q.2 = a then v q else 0

/-- Each operation of way (a) with registers is block-diagonal in the computational basis of the
oracle's registers, up to the permutation `permOp`: these registers are only exchanged, by
exchanges fixed by the outcome, or used as controls of the queries. -/
lemma stepA_blk {R : ℕ} (op : Op X Y E R) (a : (X → Y) × (Fin R → Y)) (v : JA X Y E R → ℂ) :
    stepA op (blk a v) = blk (permOp op a) (stepA op v) := by
  funext q
  cases op with
  | unitary U =>
      simp only [stepA, blk, permOp, Equiv.refl_apply]
      by_cases h : q.2 = a <;> simp [h, mulVec, dotProduct]
  | query => rfl
  | proj req o =>
      simp only [stepA, blk, permOp, Equiv.refl_apply]
      split_ifs <;> simp
  | exch x k =>
      have h : swapT x k q.2 = a ↔ q.2 = swapT x k a := by
        constructor
        · intro h; rw [← h, swapT_swapT]
        · intro h; rw [h, swapT_swapT]
      simp only [stepA, blk, permOp, h]
      rfl

lemma runA_blk {R : ℕ} (L : List (Op X Y E R)) (a : (X → Y) × (Fin R → Y))
    (v : JA X Y E R → ℂ) : runA L (blk a v) = blk (permL L a) (runA L v) := by
  induction L generalizing a v with
  | nil => rfl
  | cons op L ih => simp only [runA_cons, stepA_blk, ih, permL, Equiv.trans_apply]

omit [AddCommGroup Y] [DecidableEq E] in
lemma sum_outP_blk {R : ℕ} (acc : Reg X Y E → Bool) (π : Equiv.Perm ((X → Y) × (Fin R → Y)))
    (W : JA X Y E R → ℂ) : ∑ a, outP acc (blk (π a) W) = outP acc W := by
  unfold outP blk
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (π.symm q.2)]
  · simp
  · intro b _ hb
    have hq : q.2 ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [hq]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] in
lemma outP_smul {S : Type*} [Fintype S] (acc : Reg X Y E → Bool) (c : ℂ)
    (v : Reg X Y E × S → ℂ) :
    outP acc (fun q => c * v q) = ‖c‖ ^ 2 * outP acc v := by
  unfold outP
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp [mul_pow]

omit [DecidableEq Y] [AddCommGroup Y] in
lemma norm_cellAmp_pow_sq (n : ℕ) :
    ‖cellAmp Y ^ n‖ ^ 2 = ((Fintype.card Y : ℝ) ^ n)⁻¹ := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, ← inv_pow]
  congr 1
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Hybrid 1** ("First, `𝖧_u` and `𝖥_k` start in the Hadamard transform of all-zero strings,
that is, in the uniform superposition. Since these registers are only exchanged with each other,
by exchanges fixed by the outcome, or used as controls of the quantum queries, measuring them at
the start does not change the probability that the outcome occurs and `B` outputs `1`, and after
this measurement the run is (a)"). Starting the table and fresh registers in uniformly random
classical values `a` (left) or in the uniform superposition `cellAmp Y ^ (|X| + R) · ∑ₐ |a⟩`
(right) gives the same output probability. -/
theorem hybrid1 {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (ψ : Reg X Y E → ℂ) :
    (Fintype.card ((X → Y) × (Fin R → Y)) : ℝ)⁻¹ *
        ∑ a : (X → Y) × (Fin R → Y), outP acc (runA L (deltaA a ψ)) =
      outP acc (runA L (fun q => cellAmp Y ^ (Fintype.card X + R) * ψ q.1)) := by
  have h1 : ∀ a, runA L (deltaA a ψ) = blk (permL L a) (runA L (fun q => ψ q.1)) :=
    fun a => runA_blk L a (fun q => ψ q.1)
  simp_rw [h1, runA_smul, outP_smul, sum_outP_blk, norm_cellAmp_pow_sq]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  push_cast
  rfl

/-! ## Hybrid 2: the queries and the exchanges in the Fourier basis ([Jaeger, Lemma 1]) -/

/-- The amplitude `∏ₖ fEntry (D k) (H k)` of the coordinatewise Fourier transform. -/
noncomputable def pw {K : Type*} [Fintype K] (D : K → AddChar Y ℂ) (H : K → Y) : ℂ :=
  ∏ k : K, fEntry (D k) (H k)

/-- The amplitude of the Fourier transform `Hd` of the table and fresh registers. -/
noncomputable def wt {R : ℕ} (d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ))
    (h : (X → Y) × (Fin R → Y)) : ℂ :=
  pw d.1 h.1 * pw d.2 h.2

/-- The Hadamard (Fourier) transform `Hd` applied to all table and fresh registers. -/
noncomputable def ftT {R : ℕ} (v : JA X Y E R → ℂ) : JB X Y E R → ℂ :=
  fun q => ∑ h : (X → Y) × (Fin R → Y), wt q.2 h * v (q.1, h)

/-- The inverse transform `Hd†`, on all table and fresh registers. -/
noncomputable def iftT {R : ℕ} (w : JB X Y E R → ℂ) : JA X Y E R → ℂ :=
  fun q => ∑ d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ), star (wt d q.2) * w (q.1, d)

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
lemma sum_pw_conj_mul {K : Type*} [Fintype K] [DecidableEq K] (H₁ H₂ : K → Y) :
    ∑ D : K → AddChar Y ℂ, star (pw D H₁) * pw D H₂ = if H₁ = H₂ then 1 else 0 := by
  unfold pw
  simp_rw [star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : K => AddChar Y ℂ)
    (f := fun k χ => star (fEntry χ (H₁ k)) * fEntry χ (H₂ k))]
  simp_rw [sum_fourier_conj_mul]
  by_cases hEq : H₁ = H₂
  · subst hEq; simp
  · rw [ite_eq_right hEq]
    obtain ⟨k, hk⟩ : ∃ k, H₁ k ≠ H₂ k := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma sum_pw_mul_conj {K : Type*} [Fintype K] [DecidableEq K] (D₁ D₂ : K → AddChar Y ℂ) :
    ∑ H : K → Y, pw D₁ H * star (pw D₂ H) = if D₁ = D₂ then 1 else 0 := by
  unfold pw
  simp_rw [star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : K => Y)
    (f := fun k y => fEntry (D₁ k) y * star (fEntry (D₂ k) y))]
  simp_rw [sum_fourier_mul_conj]
  by_cases hEq : D₁ = D₂
  · subst hEq; simp
  · rw [ite_eq_right hEq]
    obtain ⟨k, hk⟩ : ∃ k, D₁ k ≠ D₂ k := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

omit [Fintype E] [DecidableEq E] in
lemma sum_wt_conj_mul {R : ℕ} (h₁ h₂ : (X → Y) × (Fin R → Y)) :
    ∑ d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ), star (wt d h₁) * wt d h₂ =
      if h₁ = h₂ then 1 else 0 := by
  have e : ∀ d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ), star (wt d h₁) * wt d h₂ =
      (star (pw d.1 h₁.1) * pw d.1 h₂.1) * (star (pw d.2 h₁.2) * pw d.2 h₂.2) := by
    intro d; unfold wt; rw [star_mul']; ring
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, sum_pw_conj_mul, sum_pw_conj_mul]
  by_cases h1 : h₁.1 = h₂.1 <;> by_cases h2 : h₁.2 = h₂.2 <;> simp [h1, h2, Prod.ext_iff]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma sum_wt_mul_conj {R : ℕ} (d₁ d₂ : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ)) :
    ∑ h : (X → Y) × (Fin R → Y), wt d₁ h * star (wt d₂ h) = if d₁ = d₂ then 1 else 0 := by
  have e : ∀ h : (X → Y) × (Fin R → Y), wt d₁ h * star (wt d₂ h) =
      (pw d₁.1 h.1 * star (pw d₂.1 h.1)) * (pw d₁.2 h.2 * star (pw d₂.2 h.2)) := by
    intro h; unfold wt; rw [star_mul']; ring
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, sum_pw_mul_conj, sum_pw_mul_conj]
  by_cases h1 : d₁.1 = d₂.1 <;> by_cases h2 : d₁.2 = d₂.2 <;> simp [h1, h2, Prod.ext_iff]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- `Hd ∘ Hd† = 1` on the table and fresh registers. -/
lemma ftT_iftT {R : ℕ} (w : JB X Y E R → ℂ) : ftT (iftT w) = w := by
  funext q
  simp only [ftT, iftT, mul_sum]
  rw [sum_comm]
  trans ∑ d, (∑ h, wt q.2 h * star (wt d h)) * w (q.1, d)
  · exact sum_congr rfl fun d _ => by rw [sum_mul]; exact sum_congr rfl fun h _ => by ring
  · simp_rw [sum_wt_mul_conj]
    simp

omit [Fintype E] [DecidableEq E] in
/-- `Hd† ∘ Hd = 1` on the table and fresh registers. -/
lemma iftT_ftT {R : ℕ} (v : JA X Y E R → ℂ) : iftT (ftT v) = v := by
  funext q
  simp only [ftT, iftT, mul_sum]
  rw [sum_comm]
  trans ∑ h, (∑ d, star (wt d q.2) * wt d h) * v (q.1, h)
  · exact sum_congr rfl fun h _ => by rw [sum_mul]; exact sum_congr rfl fun d _ => by ring
  · simp_rw [sum_wt_conj_mul]
    simp

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma pw_update_right {K : Type*} [Fintype K] [DecidableEq K] (D : K → AddChar Y ℂ)
    (H : K → Y) (x : K) (a : Y) :
    pw D (Function.update H x a) = fEntry (D x) a * ∏ u ∈ univ.erase x, fEntry (D u) (H u) := by
  unfold pw
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  congr 1
  exact prod_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma pw_update_left {K : Type*} [Fintype K] [DecidableEq K] (D : K → AddChar Y ℂ)
    (H : K → Y) (x : K) (χ : AddChar Y ℂ) :
    pw (Function.update D x χ) H = fEntry χ (H x) * ∏ u ∈ univ.erase x, fEntry (D u) (H u) := by
  unfold pw
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  congr 1
  exact prod_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma pw_update_mul {K : Type*} [Fintype K] [DecidableEq K] (D : K → AddChar Y ℂ)
    (H : K → Y) (x : K) (χ : AddChar Y ℂ) :
    pw (Function.update D x (D x * χ)) H = χ (H x) * pw D H := by
  rw [pw_update_left, pw, ← mul_prod_erase univ _ (mem_univ x)]
  simp only [fEntry, fourierMatrix_apply, mul_apply]
  ring

omit [DecidableEq Y] in
/-- The amplitudes of `Hd` are invariant under exchanging `𝖧_x` with `𝖥_k` on both sides. -/
lemma wt_swapT {R : ℕ} (d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ))
    (h : (X → Y) × (Fin R → Y)) (x : X) (k : Fin R) :
    wt d (swapT x k h) = wt (swapT x k d) h := by
  unfold wt swapT
  dsimp only
  rw [pw_update_right, pw_update_right, pw_update_left, pw_update_left]
  ring

omit [DecidableEq Y] in
lemma wt_update_mul {R : ℕ} (d : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ))
    (h : (X → Y) × (Fin R → Y)) (x : X) (χ : AddChar Y ℂ) :
    wt (Function.update d.1 x (d.1 x * χ), d.2) h = χ (h.1 x) * wt d h := by
  unfold wt
  dsimp only
  rw [pw_update_mul]
  ring

omit [Fintype X] [DecidableEq X] in
lemma sum_fourier_shift (g : Y → ℂ) (a y₀ : Y) :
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
    exact sum_congr rfl fun χ _ => by ring
  · simp_rw [sum_fourier_conj_mul]
    simp

/-- `Hd` on the table and fresh registers commutes with a unitary of `B` (which acts on neither
the table nor the fresh registers). -/
lemma ftT_unitary {R : ℕ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (v : JA X Y E R → ℂ) :
    ftT (stepA (.unitary U) v) = stepB (.unitary U) (ftT v) := by
  funext q
  simp only [ftT, stepA, stepB, unitaryB, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun h _ => by ring

/-- `Hd` on the table and fresh registers commutes with the projection onto a request outcome
(which acts on the register of `B` only). -/
lemma ftT_proj {R : ℕ} (req : Reg X Y E → Option X) (o : Option X) (v : JA X Y E R → ℂ) :
    ftT (stepA (.proj req o) v) = stepB (.proj req o) (ftT v) := by
  funext q
  simp only [ftT, stepA, stepB]
  by_cases h : req q.1 = o <;> simp [h]

/-- The exchange of `𝖧_x` with `𝖥_k` commutes with `Hd` applied to both registers. -/
lemma ftT_exch {R : ℕ} (x : X) (k : Fin R) (v : JA X Y E R → ℂ) :
    ftT (stepA (.exch x k) v) = stepB (.exch x k) (ftT v) := by
  funext q
  simp only [ftT, stepA, stepB]
  rw [← Fintype.sum_equiv (Function.Involutive.toPerm (swapT x k) (swapT_involutive x k))
    (fun h => wt q.2 (swapT x k h) * v (q.1, h)) _
    (fun h => by simp only [Function.Involutive.coe_toPerm, swapT_swapT])]
  exact sum_congr rfl fun h _ => by rw [wt_swapT]

/-- `Hd ∘ FPO ∘ Hd` (with `Hd` on `𝖸` and on the table) intertwines with the standard query
under `Hd` on the table and fresh registers. -/
lemma ftT_query {R : ℕ} (v : JA X Y E R → ℂ) :
    ftT (stepA .query v) = stepB .query (ftT v) := by
  funext q
  obtain ⟨⟨⟨x, y₀⟩, e⟩, d⟩ := q
  simp only [ftT, stepA, stepB, queryA, fpoQuery, wt_update_mul]
  have hB : ∀ h : (X → Y) × (Fin R → Y), v (((x, y₀ - h.1 x), e), h) =
      ∑ χ : AddChar Y ℂ, star (fEntry χ y₀) *
        ∑ y : Y, fEntry χ y * (χ (h.1 x) * v (((x, y), e), h)) :=
    fun h => (sum_fourier_shift (fun y => v (((x, y), e), h)) (h.1 x) y₀).symm
  simp_rw [hB, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun h _ => by ring

/-- Every operation intertwines with `Hd` on the table and fresh registers. -/
lemma ftT_stepA {R : ℕ} (op : Op X Y E R) (v : JA X Y E R → ℂ) :
    ftT (stepA op v) = stepB op (ftT v) := by
  cases op with
  | unitary U => exact ftT_unitary U v
  | query => exact ftT_query v
  | proj req o => exact ftT_proj req o v
  | exch x k => exact ftT_exch x k v

/-- **Hybrid 2, queries** ([Jaeger, Lemma 1]: "adding a table entry to `𝖸` equals
`Hd ∘ (adding 𝖸 to that entry) ∘ Hd`"). The standard query `|x, y⟩|H⟩ ↦ |x, y + H x⟩|H⟩`
equals `Hd† ∘ (Hd ∘ FPO ∘ Hd) ∘ Hd`, with the outer `Hd` on all table (and fresh) registers and
the inner one (inside `fpoQuery`) on the output register `𝖸`. -/
theorem hybrid2_query {R : ℕ} (v : JA X Y E R → ℂ) :
    stepA .query v = iftT (stepB .query (ftT v)) := by
  rw [← ftT_query, iftT_ftT]

/-- **Hybrid 2, reprogramming requests** ([Jaeger, Lemma 1]: "an exchange of two registers is
unchanged when the same unitary is applied to both before and after it"). The exchange `S` of
`𝖧_x` with `𝖥_k` equals `Hd† ∘ S ∘ Hd`, with `Hd` on the table and fresh registers. -/
theorem hybrid2_exch {R : ℕ} (x : X) (k : Fin R) (v : JA X Y E R → ℂ) :
    stepA (.exch x k) v = iftT (stepB (.exch x k) (ftT v)) := by
  rw [← ftT_exch, iftT_ftT]

/-- **Hybrid 2** ("each quantum query is written as `Hd ∘ FPO ∘ Hd`, with the Hadamard transform
`Hd` applied to `𝖸` and to the table registers, and each reprogramming request `S` as
`Hd ∘ S ∘ Hd`, with `Hd` applied to the table and fresh registers. By [Jaeger, Lemma 1] these are
the same operators"). Every operation of way (a) with registers is the conjugate by `Hd` (on the
table and fresh registers) of the corresponding operation of way (b): for queries and requests
this is `hybrid2_query` and `hybrid2_exch`; the unitaries of `B` and the outcome projections
commute with `Hd` (`ftT_unitary`, `ftT_proj`). -/
theorem hybrid2 {R : ℕ} (op : Op X Y E R) (v : JA X Y E R → ℂ) :
    stepA op v = iftT (stepB op (ftT v)) := by
  rw [← ftT_stepA, iftT_ftT]

/-! ## Hybrid 3: the transforms cancel in pairs -/

/-- **Hybrid 3, cancellation** ("the Hadamard transforms of the table and fresh registers cancel
in pairs ... so between two consecutive oracle operations, and between the initial state and the
first one, two equal transforms become adjacent and cancel"). Writing each operation as in
`hybrid2` and cancelling `Hd ∘ Hd† = 1` (`ftT_iftT`) between consecutive operations, the run of
way (a) with registers is `Hd†` after the run of way (b) with registers on `Hd` of the initial
state. -/
theorem hybrid3_cancel {R : ℕ} (L : List (Op X Y E R)) (v : JA X Y E R → ℂ) :
    runA L v = iftT (runB L (ftT v)) := by
  induction L generalizing v with
  | nil => exact (iftT_ftT v).symm
  | cons op L ih => rw [runA_cons, ih, hybrid2 op v, ftT_iftT, runB_cons]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma sum_pw_cellAmp {K : Type*} [Fintype K] [DecidableEq K] (D : K → AddChar Y ℂ) :
    ∑ H : K → Y, pw D H * cellAmp Y ^ Fintype.card K = if D = 0 then 1 else 0 := by
  have h1 : ∀ H : K → Y, pw D H * cellAmp Y ^ Fintype.card K =
      ∏ k : K, (fEntry (D k) (H k) * cellAmp Y) := by
    intro H
    rw [pw, prod_mul_distrib, prod_const, card_univ]
  simp_rw [h1]
  rw [← Fintype.prod_sum (κ := fun _ : K => Y) (f := fun k y => fEntry (D k) y * cellAmp Y)]
  simp_rw [sum_fourier_mul_cellAmp]
  by_cases hD : D = 0
  · subst hD; simp
  · rw [ite_eq_right hD]
    obtain ⟨k, hk⟩ : ∃ k, D k ≠ 0 := by
      by_contra hall; push Not at hall; exact hD (funext hall)
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

omit [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- **Hybrid 3, initial state**: `Hd` maps the uniform superposition of the table and fresh
registers to the all-zero state `|0⟩` (all registers at the trivial character). -/
theorem hybrid3_init {R : ℕ} (ψ : Reg X Y E → ℂ) :
    ftT (fun q : JA X Y E R => cellAmp Y ^ (Fintype.card X + R) * ψ q.1) =
      fun q => if q.2 = 0 then ψ q.1 else 0 := by
  funext q
  have h1 : ∀ h : (X → Y) × (Fin R → Y),
      wt q.2 h * (cellAmp Y ^ (Fintype.card X + R) * ψ q.1) =
        (pw q.2.1 h.1 * cellAmp Y ^ Fintype.card X) *
          (pw q.2.2 h.2 * cellAmp Y ^ Fintype.card (Fin R)) * ψ q.1 := by
    intro h; rw [wt, Fintype.card_fin, pow_add]; ring
  simp only [ftT]
  simp_rw [h1]
  rw [← sum_mul, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, sum_pw_cellAmp, sum_pw_cellAmp]
  by_cases h1 : q.2.1 = 0 <;> by_cases h2 : q.2.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

omit [DecidableEq Y] [DecidableEq E] in
/-- **Hybrid 3, final measurement** ("That transform does not affect the probability that the
outcome occurs and `B` outputs `1`, since the final measurement of `B` does not act on these
registers"): `Hd†` on the table and fresh registers does not change the output probability. -/
theorem hybrid3_final {R : ℕ} (acc : Reg X Y E → Bool) (w : JB X Y E R → ℂ) :
    outP acc (iftT w) = outP acc w := by
  unfold outP
  rw [Fintype.sum_prod_type (f := fun q : JA X Y E R => if acc q.1 then ‖iftT w q‖ ^ 2 else 0),
    Fintype.sum_prod_type (f := fun q : JB X Y E R => if acc q.1 then ‖w q‖ ^ 2 else 0)]
  refine sum_congr rfl fun r _ => ?_
  by_cases ha : acc r
  · simp only [ha, ite_true]
    have h : cInner (fun h => iftT w (r, h)) (fun h => iftT w (r, h)) =
        cInner (fun d => w (r, d)) (fun d => w (r, d)) := by
      simp only [cInner, iftT, star_sum, star_mul', star_star]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      trans ∑ d₁ : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ),
        ∑ d₂ : (X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ),
          (∑ h : (X → Y) × (Fin R → Y), wt d₁ h * star (wt d₂ h)) *
            (star (w (r, d₁)) * w (r, d₂))
      · refine sum_congr rfl fun d₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d₂ _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun h _ => by ring
      · simp_rw [sum_wt_mul_conj]
        refine sum_congr rfl fun d₁ _ => ?_
        rw [sum_eq_single d₁]
        · simp
        · intro d₂ _ hne; simp [Ne.symm hne]
        · intro h; exact (h (mem_univ _)).elim
    rw [cInner_self, cInner_self] at h
    exact Complex.ofReal_injective h
  · simp [ha]

/-- **Hybrid 3** ("What remains is the run of (b), followed by one Hadamard transform of the
table and fresh registers. That transform does not affect the probability ..."). The run of way
(a) with registers, from the uniform superposition of the table and fresh registers, has the same
output probability as the run of way (b) with explicit fresh registers, from the state in which
all table and fresh registers hold the trivial character `0`. -/
theorem hybrid3 {R : ℕ} (L : List (Op X Y E R)) (acc : Reg X Y E → Bool) (ψ : Reg X Y E → ℂ) :
    outP acc (runA L (fun q => cellAmp Y ^ (Fintype.card X + R) * ψ q.1)) =
      outP acc (runB L (fun q => if q.2 = 0 then ψ q.1 else 0)) := by
  rw [hybrid3_cancel, hybrid3_final, hybrid3_init]

/-! ## Summing over the outcome paths -/

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma deltaB0_init {R : ℕ} (init : Reg X Y E → ℂ) :
    deltaB0 (R := R) (fun q : FState X Y E => if q.2 = 0 then init q.1 else 0) =
      fun q => if q.2 = 0 then init q.1 else 0 := by
  funext q
  unfold deltaB0
  by_cases h1 : q.2.1 = 0 <;> by_cases h2 : q.2.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

/-- One outcome path ("from now on fix one outcome of these measurements"): the path
contribution of way (a), averaged over `H`, equals the path contribution of way (b). The chain
is: way (a) with registers (`contribA_eq_registers`), Hybrid 1 (`hybrid1`), Hybrids 2 and 3
(`hybrid3`, which rests on `hybrid2` through `hybrid3_cancel`), and the encoding of way (b)
(`outP_registersB_eq_contribB`). -/
theorem path_eq {prog : Prog X Y E} (p : Path X Y E prog) (init : Reg X Y E → ℂ) :
    (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, contribA p H init =
      contribB p (fun q => if q.2 = 0 then init q.1 else 0) := by
  rw [← outP_registersB_eq_contribB, deltaB0_init, ← hybrid3, ← hybrid1]
  simp_rw [contribA_eq_registers]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv, ← mul_sum]
  ring

/-- **Lemma `lem:fourier` (Fourier representation with reprogramming), following the note's
proof.** For every algorithm with classical reprogramming requests, the output distribution is
the same in way (a) and in way (b) ("Summing over the outcomes of the measurements gives the
claim"). -/
theorem lem_fourier_jaeger (prog : Prog X Y E) (init : Reg X Y E → ℂ) :
    outProbA prog init = outProbB prog init := by
  unfold outProbA outProbB
  simp_rw [probA_eq_pathSum, probB_eq_pathSum]
  rw [← pathSum_sum, ← pathSum_mul]
  congr 1
  funext p
  exact path_eq p init

end ShrincsSecurity.ReproNote.FourierJaeger
