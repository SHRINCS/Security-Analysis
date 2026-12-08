module

public import ShrincsSecurity.ReproNote.VariablePaper

/-!
# Reprogramming note, Section 2: unitary oracle algorithms ("measurement as copy", Fact 1)

Source: `Reprogramming-note/paper/sections/preliminaries.tex`, lines 25–32 (the unitary quantum
oracle algorithm; "Any quantum oracle algorithm can be transformed into a unitary one with the same
number of queries [LiaGeXue25, Fact 1]: intermediate measurements are replaced by copies of the
measured register into fresh registers. This changes neither the output distribution nor the
distribution of the outcome of a computational-basis measurement of any register that is used only
as a control afterwards"), and `sets.tex`, line 41 (proof of `rem:abelian`: "a measurement of a
register with basis labelled by a finite set is replaced by the copy `|v⟩|0⟩ ↦ |v⟩|v⟩` into a fresh
register, which extends to a permutation of the basis (for instance, exchange the labels `0` and `v`
of the second register, controlled on `v`)"), version of 2026-12-08.

* **The copy over a finite set** (`copyPerm`, `copyPerm_zero`, `copyPerm_involutive`,
  `copyPerm_unitary`): `(v, w) ↦ (v, swap(0, v)(w))` is a permutation of the basis of `V × V`
  sending `(v, 0)` to `(v, v)`; its basis matrix is unitary. For bits it is the XOR
  (`copyPerm_bool`).
* **Deferred measurement of a multi-outcome computational-basis measurement** (`defState_eq`,
  `deferred_measurement`, `deferred_joint`, `deferred_outcome`): measuring `V` of a state on
  `V × R` (outcome `v`) and applying a unitary `U v` on `V × R`, then a computational-basis
  measurement, has the acceptance probability of: copy `V` into a fresh register in `0`, apply `U`
  controlled on the copy (`ctrlMat`, unitary by `ctrlMat_unitary`), measure. The copy, measured at
  the end, has the distribution of the intermediate outcome, jointly with every final predicate.
* **Fact 1 for the adversaries of `ReproNote/Variable.lean`** (`toUnitary`, `fact1_game`,
  `fact1_msg_from`, `fact1_pMax`): for a program tree `A` whose stage `i` makes exactly `q i`
  queries on every path (`QExact A 0 q`), `toUnitary A q` is an adversary of Definition `def:ghhm`
  (`Ghhm.Adv`, no measurement besides the stage's message and the final output) with *exactly*
  the query numbers `q` on the register `E × record`. Every measurement of `A` is replaced by a
  copy of its outcome into a fresh record bit (`cpyG`, `micro`); the operations of `A` between two
  queries, along all branches, form one record-controlled unitary (`segOp`, `stageU`); the
  messages and the output are measured controlled by the record (`leafAt`). Both games output `1`
  with the probabilities of `A` (`fact1_game`), and every function of every message has the same
  expectation (`fact1_msg_from`), so the message distributions and `p^{j+1}_{max,b}` are the same.
* **The record is used only as a control after it is written** (`micro_projRec`,
  `segOp_projBlk`, `stageU_projBlk`, `micro_projSlot`, `queryA_projRec`): every later step, segment
  unitary and query commutes with the computational-basis projection on every value of a block or
  bit already written.
* **The record, measured at the end, has the distribution of the outcomes** (`fact1_record`,
  `fact1_record_one`, `fact1_record_zero`, `fact1_record_marg`): game `b` run with `toUnitary A q`,
  its final measurement refined to `F ∧ (record = ρ)` (`mapAcc`, `recAcc`), accepts with the
  probability `vRec` that game `b` run with `A` has the intermediate outcomes `ρ` and then `F`;
  `vRec` is defined on `A` by its own recursion (`vRecFrom`), the slot `(g, k)` of a measurement
  being read off the path (`g`: queries and messages so far, `k`: nodes so far in the segment).
  Summing over `ρ` gives back `fact1_game` (`sum_fact1_record_left`, `sum_fact1_record_right`,
  `fact1_game_of_record`; the right sum is proved on `A` alone, `sum_vRecFrom`).
* **Trees whose paths make different numbers of queries** (`fact1_dummy_game`, `fact1_dummy_msg`,
  `fact1_dummy_realQ`): the variant of `VariablePaper.toFixed`, with `N = depth A` query slots per
  stage, part of them dummy queries, the messages extended by the record (`extP`), and the real
  queries bounded along every record by `VAdv.QBound`. Exact counts without dummy queries are
  proved only under `QExact`.

## Construction

The record has one block of `N = depth A` bits for each *segment* (the operations of a stage
between two consecutive queries; stage `i` has `q i + 1` segments, `nSeg q` in all). Step `k` of
segment `g` reads the node reached along the earlier blocks and the first `k` bits of block `g`
(`nodeG`), applies the node's unitary and copies a measurement outcome into bit `k` of block `g`.
After `N` steps every branch has reached the next query (or the stage's end, `seg_leaf`), so the
queries of the unitary algorithm are the queries of every branch (`stage_canon`); this is where the
exact counts are used. The proof writes the state as `∑_ρ φ ρ ⊗ |ρ⟩` (`canonK`), with `φ ρ` the
branch of the original program along the outcomes recorded in `ρ` (`segSt`, `branchSt`), and the
probabilities of `A` as sums over the same records (`seg_path_sum`, `seg_sum`, `stage_sum`).
Unlike `VariablePaper.toFixed`, the record is never reset and never sent with the messages.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Unitary

open Finset Matrix Quantum
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.GhhmPaper
open ShrincsSecurity.ReproNote.VariablePaper

noncomputable section

section Copy

variable {V : Type*} [DecidableEq V]

/-- **The copy over a finite set** (proof of `rem:abelian`): on two registers labelled by `V`,
`|v⟩|w⟩ ↦ |v⟩|swap(z, v)(w)⟩`, i.e. exchange the labels `z` (the note's `0`) and `v` of the second
register, controlled on the first. -/
def copyPerm (z : V) : Equiv.Perm (V × V) :=
  Function.Involutive.toPerm (fun p => (p.1, Equiv.swap z p.1 p.2)) (fun p => by simp)

/-- The copy, pointwise. -/
theorem copyPerm_apply (z : V) (p : V × V) : copyPerm z p = (p.1, Equiv.swap z p.1 p.2) := rfl

/-- **The copy into a fresh register**: `|v⟩|0⟩ ↦ |v⟩|v⟩`. -/
theorem copyPerm_zero (z v : V) : copyPerm z (v, z) = (v, v) := by
  simp [copyPerm_apply]

/-- The copy is its own inverse (so it is a permutation of the basis). -/
theorem copyPerm_involutive (z : V) : Function.Involutive (copyPerm z) := fun p => by
  simp [copyPerm_apply]

/-- For bits with `z = false` the copy is the XOR `|v⟩|w⟩ ↦ |v⟩|w ⊕ v⟩` (the copy into a record
slot, `VariablePaper.Rec.flip`, used below). -/
theorem copyPerm_bool (v w : Bool) : copyPerm false (v, w) = (v, Bool.xor w v) := by
  revert v w; decide

/-- **The copy is unitary**: the basis matrix of a permutation is unitary. -/
theorem copyPerm_unitary [Fintype V] (z : V) :
    basisMatrix (copyPerm z) ∈ unitaryGroup (V × V) ℂ :=
  basisMatrix_perm_mem_unitaryGroup _

end Copy

section Deferred

variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]

/-- The copy of the register `V` of `V × R` into a fresh register `V` (the last component):
`|v, r⟩|w⟩ ↦ |v, r⟩|swap(z, v)(w)⟩`. -/
def copyReg (z : V) : Equiv.Perm ((V × R) × V) :=
  Function.Involutive.toPerm (fun p => (p.1, Equiv.swap z p.1.1 p.2)) (fun p => by simp)

/-- `ψ ⊗ |z⟩`: the state with the fresh register in `z`. -/
def ext0 (z : V) (ψ : V × R → ℂ) : (V × R) × V → ℂ := fun p => if p.2 = z then ψ p.1 else 0

/-- The (unnormalised) post-measurement state of outcome `v` of `V`: `(|v⟩⟨v| ⊗ 1) ψ`. -/
def projV (v : V) (ψ : V × R → ℂ) : V × R → ℂ := fun p => if p.1 = v then ψ p else 0

/-- The operation controlled on the copy: `U w` on `V × R` in the block where the copy holds
`w` (`Matrix.blockDiagonal`). -/
def ctrlMat (U : V → Matrix.unitaryGroup (V × R) ℂ) : Matrix ((V × R) × V) ((V × R) × V) ℂ :=
  blockDiagonal fun w => (U w).1

/-- The controlled operation is unitary. -/
theorem ctrlMat_unitary (U : V → Matrix.unitaryGroup (V × R) ℂ) :
    ctrlMat U ∈ unitaryGroup ((V × R) × V) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ctrlMat, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul]
  have h : ∀ w, ((U w).1)ᴴ * (U w).1 = 1 := fun w => by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.mp (U w).2)
  simp only [← star_eq_conjTranspose] at h ⊢
  simp_rw [h]
  exact blockDiagonal_one

omit [Fintype V] [Fintype R] in
/-- A basis permutation acts on amplitudes by `f ↦ f ∘ σ⁻¹`. -/
theorem basisMatrix_perm_mulVec {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω)
    (f : Ω → ℂ) : basisMatrix σ *ᵥ f = fun ω => f (σ.symm ω) := by
  funext ω
  simp only [mulVec, dotProduct, basisMatrix_apply]
  rw [sum_eq_single (σ.symm ω)]
  · simp
  · intro a _ ha
    rw [ite_eq_right_iff.mpr (fun h => absurd (by rw [h, Equiv.symm_apply_apply]) ha), zero_mul]
  · intro h; exact (h (mem_univ _)).elim

/-- **The copy of `V`**: `copy (ψ ⊗ |z⟩) = ∑_v (|v⟩⟨v| ψ) ⊗ |v⟩`. -/
theorem copy_ext0 (z : V) (ψ : V × R → ℂ) :
    basisMatrix (copyReg z) *ᵥ ext0 z ψ = fun p => projV p.2 ψ p.1 := by
  rw [basisMatrix_perm_mulVec]
  funext p
  obtain ⟨⟨v, r⟩, w⟩ := p
  show ext0 z ψ ((v, r), Equiv.swap z v w) = projV w ψ (v, r)
  simp only [ext0, projV]
  by_cases h : w = v
  · subst h; simp
  · simp [h, Ne.symm h, Equiv.swap_apply_eq_iff]

/-- The controlled operation acts blockwise on the copy. -/
theorem ctrlMat_mulVec (U : V → Matrix.unitaryGroup (V × R) ℂ) (f : (V × R) × V → ℂ) :
    ctrlMat U *ᵥ f = fun p => ((U p.2).1 *ᵥ fun p' => f (p', p.2)) p.1 := by
  funext p
  simp only [ctrlMat, mulVec, dotProduct, blockDiagonal_apply]
  rw [Fintype.sum_prod_type, sum_comm, sum_eq_single p.2]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · intro h; exact (h (mem_univ _)).elim

/-- The final state of the deferred version: copy `V` into a fresh register in `z`, then apply
`U` controlled on the copy. -/
def defState (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ) (ψ : V × R → ℂ) :
    (V × R) × V → ℂ :=
  ctrlMat U *ᵥ (basisMatrix (copyReg z) *ᵥ ext0 z ψ)

/-- **The deferred state is the sum over outcomes of the measured branches**:
`(ctrl U ∘ copy)(ψ ⊗ |z⟩) = ∑_v (U v (|v⟩⟨v| ψ)) ⊗ |v⟩`. -/
theorem defState_eq (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ) (ψ : V × R → ℂ) :
    defState z U ψ = fun p => ((U p.2).1 *ᵥ projV p.2 ψ) p.1 := by
  rw [defState, copy_ext0, ctrlMat_mulVec]

/-- Measured version: measure `V` (outcome `v`), apply `U v`, then measure the predicate
`acc (·, v)` in the computational basis (the final measurement may use the outcome `v`).
The probability of `acc`. -/
def measProb (U : V → Matrix.unitaryGroup (V × R) ℂ) (acc : (V × R) × V → Bool)
    (ψ : V × R → ℂ) : ℝ :=
  ∑ v : V, ∑ p : V × R, if acc (p, v) then ‖((U v).1 *ᵥ projV v ψ) p‖ ^ 2 else 0

/-- Deferred version: copy, controlled operation, then measure `acc` on the enlarged basis (the
copy is read only by the final measurement). The probability of `acc`. -/
def defProb (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ) (acc : (V × R) × V → Bool)
    (ψ : V × R → ℂ) : ℝ :=
  ∑ q : (V × R) × V, if acc q then ‖defState z U ψ q‖ ^ 2 else 0

/-- **Deferred measurement for a multi-outcome computational-basis measurement**
(`preliminaries.tex`, "intermediate measurements are replaced by copies of the measured register
into fresh registers. This changes neither the output distribution ..."): the two versions accept
with the same probability, for every state `ψ` (normalised or not), every family of unitaries
`U v` on `V × R` and every computational-basis predicate `acc`. -/
theorem deferred_measurement (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ)
    (acc : (V × R) × V → Bool) (ψ : V × R → ℂ) :
    defProb z U acc ψ = measProb U acc ψ := by
  rw [defProb, measProb, defState_eq, Fintype.sum_prod_type, sum_comm]

/-- **The copy, measured at the end, jointly with the output** ("nor the distribution of the
outcome of a computational-basis measurement of any register that is used only as a control
afterwards"): for every outcome `v` and every computational-basis predicate `g` on `V × R`, the
probability that the copy reads `v` and `g` holds equals the probability that the intermediate
measurement gives `v` and then `g` holds. -/
theorem deferred_joint (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ) (ψ : V × R → ℂ)
    (v : V) (g : V × R → Bool) :
    ∑ p : V × R, (if g p then ‖defState z U ψ (p, v)‖ ^ 2 else 0) =
      ∑ p : V × R, if g p then ‖((U v).1 *ᵥ projV v ψ) p‖ ^ 2 else 0 := by
  rw [defState_eq]

/-- The distribution of the copy at the end is the distribution of the intermediate outcome:
`Pr[copy = v] = ∑_r |ψ(v, r)|²`. -/
theorem deferred_outcome (z : V) (U : V → Matrix.unitaryGroup (V × R) ℂ) (ψ : V × R → ℂ)
    (v : V) :
    ∑ p : V × R, ‖defState z U ψ (p, v)‖ ^ 2 = ∑ r : R, ‖ψ (v, r)‖ ^ 2 := by
  rw [defState_eq]
  have h := normSq_unitary_mulVec (U v) (projV v ψ)
  simp only [normSq] at h
  simp only [h, projV, Fintype.sum_prod_type]
  rw [sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact (h (mem_univ _)).elim

end Deferred

section Segment

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ}

/-- **Exact query counts**: on every path of the tree, with `k` queries issued so far in the
current stage, stage `i` (counted from the current one) issues exactly `q i` queries. The exact
analogue of `VAdv.QBound`; like it, it is required on every path of the tree. -/
def QExact : ∀ {r : ℕ}, VAdv X Y E M X' r → ℕ → (Fin (r + 1) → ℕ) → Prop
  | _, .unitary _ next, k, q => QExact next k q
  | _, .query next, k, q => QExact next (k + 1) q
  | _, .meas _ cont, k, q => ∀ o, QExact (cont o) k q
  | _, .call _ cont, k, q => k = q 0 ∧ ∀ d xx, QExact (cont d xx) 0 (Fin.tail q)
  | _, .done _, k, q => k = q 0

/-- The count so far never exceeds the stage's total. -/
lemma QExact.le {r : ℕ} {V : VAdv X Y E M X' r} :
    ∀ {k : ℕ} {q : Fin (r + 1) → ℕ}, QExact V k q → k ≤ q 0 := by
  induction V with
  | unitary U n ih => exact fun h => ih h
  | query n ih => exact fun h => Nat.le_of_succ_le (ih h)
  | meas f c ih => exact fun h => ih false (h false)
  | call m c _ => exact fun h => h.1.le
  | done a => exact fun h => le_of_eq h

/-- One step of a *segment* (the operations between two queries): unitaries and measurements
advance, while a query, a message and the output end the segment and stay. -/
def advS : ∀ {r : ℕ}, VAdv X Y E M X' r → Bool → VAdv X Y E M X' r
  | _, .unitary _ n, _ => n
  | _, .query n, _ => .query n
  | _, .meas _ c, o => c o
  | _, .call m c, _ => .call m c
  | _, .done a, _ => .done a

/-- The node of the segment after `k` steps along the record `τ`. -/
def nodeS {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) : ℕ → VAdv X Y E M X' r
  | 0 => V
  | k + 1 => advS (nodeS V τ k) (τ.get k)

/-- The node after `k` steps depends only on the slots `0, …, k-1`. -/
lemma nodeS_congr {r : ℕ} (V : VAdv X Y E M X' r) {τ τ' : Rec N} :
    ∀ k : ℕ, (∀ t < k, τ.get t = τ'.get t) → nodeS V τ k = nodeS V τ' k
  | 0, _ => rfl
  | k + 1, h => by
      simp only [nodeS]
      rw [nodeS_congr V k (fun t ht => h t (by omega)), h k (by omega)]

/-- Writing slot `k` does not change the node of step `k`. -/
lemma nodeS_flip {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) (k : ℕ) (c : Bool) :
    nodeS V (τ.flip k c) k = nodeS V τ k :=
  nodeS_congr V k fun t ht => by rw [Rec.get_flip]; simp [Nat.ne_of_lt ht]

/-- Clearing slot `k` does not change the node of step `k`. -/
lemma nodeS_clr {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) (k : ℕ) :
    nodeS V (τ.clr k) k = nodeS V τ k :=
  nodeS_congr V k fun t ht => by rw [Rec.get_clr]; simp [Nat.ne_of_lt ht]

/-- One step of the segment on a branch with outcome slot `o`: the unitary, or the projection of a
measurement on `o`; a step without measurement and `o = true` does not occur (the state `0`). -/
def sStep : ∀ {r : ℕ}, VAdv X Y E M X' r → Bool → (Reg X Y E → ℂ) → Reg X Y E → ℂ
  | _, .unitary U _, o, ψ => if o then 0 else U.1.mulVec ψ
  | _, .query _, o, ψ => if o then 0 else ψ
  | _, .meas f _, o, ψ => fun x => if f x = o then ψ x else 0
  | _, .call _ _, o, ψ => if o then 0 else ψ
  | _, .done _, o, ψ => if o then 0 else ψ

/-- A step maps `0` to `0`. -/
lemma sStep_zero {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool) : sStep V o 0 = 0 := by
  cases V <;> cases o <;> funext x <;> simp [sStep, Matrix.mulVec_zero]

/-- The branch of the segment along the record `τ` after `k` steps, from `ψ`: the original program
along the measurement outcomes recorded in `τ`. -/
def sSt {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) : Rec N → ℕ → Reg X Y E → ℂ
  | τ, 0 => if τ = Rec.zero then ψ else 0
  | τ, k + 1 => sStep (nodeS V τ k) (τ.get k) (sSt V ψ (τ.clr k) k)

/-- A record with an outcome written at or after step `k` has no branch after `k` steps. -/
lemma sSt_eq_zero {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) :
    ∀ (k : ℕ) (τ : Rec N), (∃ t, k ≤ t ∧ τ.get t = true) → sSt V ψ τ k = 0
  | 0, τ, ⟨t, _, ht⟩ => by
      have hne : τ ≠ Rec.zero := by
        rintro rfl
        simp [Rec.get, Rec.zero] at ht
      simp [sSt, hne]
  | k + 1, τ, ⟨t, hkt, ht⟩ => by
      simp only [sSt]
      rw [sSt_eq_zero V ψ k (τ.clr k) ⟨t, by omega, by
        rw [Rec.get_clr]; simp [show t ≠ k by omega, ht]⟩]
      exact sStep_zero _ _

/-- The branches of the state `0` are `0`. -/
lemma sSt_zero {r : ℕ} (V : VAdv X Y E M X' r) : ∀ (k : ℕ) (τ : Rec N), sSt V 0 τ k = 0
  | 0, τ => by simp [sSt]
  | k + 1, τ => by simp only [sSt]; rw [sSt_zero V k]; exact sStep_zero _ _

/-- **The measurements of a segment as sums over records**: a functional that follows the
unitaries and splits at the measurements is the sum over records of its values at the node and
branch reached after `k ≤ N` steps (the segment version of `VariablePaper.path_sum`). -/
theorem seg_path_sum {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ)
    (F : VAdv X Y E M X' r → (Reg X Y E → ℂ) → ℝ)
    (hU : ∀ U n φ, F (.unitary U n) φ = F n (U.1.mulVec φ))
    (hM : ∀ f c φ, F (.meas f c) φ = ∑ o, F (c o) (fun x => if f x = o then φ x else 0))
    (h0 : ∀ W, F W 0 = 0) :
    ∀ k ≤ N, ∑ τ : Rec N, F (nodeS V τ k) (sSt V ψ τ k) = F V ψ
  | 0, _ => by
      simp only [nodeS, sSt]
      rw [sum_eq_single Rec.zero]
      · simp
      · intro τ _ hτ; simp [hτ, h0]
      · intro h; exact (h (mem_univ _)).elim
  | k + 1, hk => by
      have step : ∀ (W : VAdv X Y E M X' r) (φ : Reg X Y E → ℂ),
          F W φ = ∑ o : Bool, F (advS W o) (sStep W o φ) := by
        intro W φ
        cases W with
        | unitary U n => simp [hU, advS, sStep, h0]
        | query n => simp [advS, sStep, h0]
        | meas f c => rw [hM]; rfl
        | call m c => simp [advS, sStep, h0]
        | done a => simp [advS, sStep, h0]
      rw [← seg_path_sum V ψ F hU hM h0 k (by omega)]
      simp only [nodeS, sSt]
      rw [sum_rec_split k (by omega)]
      refine sum_congr rfl fun τ _ => ?_
      split_ifs with hτ
      · rw [step]
        refine sum_congr rfl fun o _ => ?_
        have hc : (τ.flip k o).clr k = τ := by
          rw [Rec.clr_flip, Rec.clr_of_get τ k hτ]
        rw [nodeS_flip, Rec.get_flip_self _ k (by omega), hτ, Bool.false_xor, hc]
      · rw [sSt_eq_zero V ψ k τ ⟨k, le_rfl, by simpa using hτ⟩, h0]

/-- The depth of the segment that starts at a node (unitary and measurement nodes). -/
def depthS : ∀ {r : ℕ}, VAdv X Y E M X' r → ℕ
  | _, .unitary _ n => depthS n + 1
  | _, .query _ => 0
  | _, .meas _ c => max (depthS (c false)) (depthS (c true)) + 1
  | _, .call _ _ => 0
  | _, .done _ => 0

/-- A step lowers the segment depth (or stays at a segment end). -/
lemma depthS_advS {r : ℕ} (W : VAdv X Y E M X' r) (o : Bool) :
    depthS (advS W o) ≤ depthS W - 1 := by
  cases W with
  | unitary U n => simp [advS, depthS]
  | query n => simp [advS, depthS]
  | meas f c =>
      cases o
      · simp only [advS, depthS]; have := le_max_left (depthS (c false)) (depthS (c true)); omega
      · simp only [advS, depthS]; have := le_max_right (depthS (c false)) (depthS (c true)); omega
  | call m c => simp [advS, depthS]
  | done a => simp [advS, depthS]

/-- After `k` steps the segment depth has dropped by `k`. -/
lemma depthS_nodeS {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) :
    ∀ k, depthS (nodeS V τ k) ≤ depthS V - k
  | 0 => by simp [nodeS]
  | k + 1 => by
      have := depthS_advS (nodeS V τ k) (τ.get k)
      have := depthS_nodeS V τ k
      simp only [nodeS]; omega

/-- The segment depth is at most the depth of the tree. -/
lemma depthS_le_depth [Fintype M] [Fintype X'] {r : ℕ} (W : VAdv X Y E M X' r) :
    depthS W ≤ depth W := by
  induction W with
  | unitary U n ih => simp only [depthS, depth]; omega
  | query n _ => simp [depthS]
  | meas f c ih =>
      simp only [depthS, depth]
      have := ih false; have := ih true
      omega
  | call m c _ => simp [depthS]
  | done a => simp [depthS]

/-- A step does not raise the depth of the tree. -/
lemma depth_advS [Fintype M] [Fintype X'] {r : ℕ} (W : VAdv X Y E M X' r) (o : Bool) :
    depth (advS W o) ≤ depth W := by
  cases W with
  | unitary U n => simp [advS, depth]
  | query n => simp [advS]
  | meas f c =>
      cases o
      · exact (le_max_left _ _).trans (Nat.le_succ _)
      · exact (le_max_right _ _).trans (Nat.le_succ _)
  | call m c => simp [advS]
  | done a => simp [advS]

/-- The depth of the tree along a segment walk. -/
lemma depth_nodeS [Fintype M] [Fintype X'] {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) :
    ∀ k, depth (nodeS V τ k) ≤ depth V
  | 0 => le_rfl
  | k + 1 => (depth_advS _ _).trans (depth_nodeS V τ k)

/-- Exact counts are kept by a segment step. -/
lemma qExact_advS {r : ℕ} (W : VAdv X Y E M X' r) (o : Bool) {k : ℕ} {q : Fin (r + 1) → ℕ}
    (h : QExact W k q) : QExact (advS W o) k q := by
  cases W with
  | unitary U n => exact h
  | query n => exact h
  | meas f c => exact h o
  | call m c => exact h
  | done a => exact h

/-- Exact counts are kept along a segment walk. -/
lemma qExact_nodeS {r : ℕ} (V : VAdv X Y E M X' r) (τ : Rec N) {k : ℕ} {q : Fin (r + 1) → ℕ}
    (h : QExact V k q) : ∀ t, QExact (nodeS V τ t) k q
  | 0 => h
  | t + 1 => qExact_advS _ _ (qExact_nodeS V τ h t)

end Segment

section Blocks

variable {B N : ℕ}

/-- **The record register**: one block of `N` bits per segment (`B` segments in all); the
measurement of step `k` of segment `g` is copied into bit `k` of block `g`. -/
abbrev Recs (B N : ℕ) := Fin B → Rec N

/-- Block `g` of the record (empty if `g ≥ B`). -/
def blk (ρ : Recs B N) (g : ℕ) : Rec N := if h : g < B then ρ ⟨g, h⟩ else Rec.zero

/-- The record with block `g` replaced by `τ`. -/
def setBlk (ρ : Recs B N) (g : ℕ) (τ : Rec N) : Recs B N :=
  fun i => if (i : ℕ) = g then τ else ρ i

/-- The blocks before `g` (the later ones emptied). -/
def trunc (ρ : Recs B N) (g : ℕ) : Recs B N := fun i => if (i : ℕ) < g then ρ i else Rec.zero

/-- Blocks beyond the record are empty. -/
lemma blk_of_ge (ρ : Recs B N) {g : ℕ} (hg : ¬ g < B) : blk ρ g = Rec.zero := by
  simp [blk, hg]

/-- Reading a replaced block. -/
lemma blk_setBlk (ρ : Recs B N) (g : ℕ) (τ : Rec N) :
    blk (setBlk ρ g τ) g = if g < B then τ else Rec.zero := by
  unfold blk setBlk
  split_ifs <;> simp_all

/-- Reading a replaced block inside the record. -/
lemma blk_setBlk_self (ρ : Recs B N) {g : ℕ} (hg : g < B) (τ : Rec N) :
    blk (setBlk ρ g τ) g = τ := by
  simp [blk_setBlk, hg]

/-- Replacing a block does not change the other blocks. -/
lemma blk_setBlk_ne (ρ : Recs B N) {g g' : ℕ} (h : g' ≠ g) (τ : Rec N) :
    blk (setBlk ρ g τ) g' = blk ρ g' := by
  unfold blk setBlk
  split_ifs <;> simp_all

/-- Replacing a block twice. -/
lemma setBlk_setBlk (ρ : Recs B N) (g : ℕ) (τ τ' : Rec N) :
    setBlk (setBlk ρ g τ) g τ' = setBlk ρ g τ' := by
  funext i
  unfold setBlk
  split_ifs <;> rfl

/-- Replacing a block by itself. -/
lemma setBlk_blk (ρ : Recs B N) (g : ℕ) : setBlk ρ g (blk ρ g) = ρ := by
  funext i
  unfold setBlk blk
  split_ifs with h1 h2
  · subst h1; rfl
  · exact absurd (h1 ▸ i.2) h2
  · rfl

/-- Replacing a block beyond the record does nothing. -/
lemma setBlk_of_ge (ρ : Recs B N) {g : ℕ} (hg : ¬ g < B) (τ : Rec N) : setBlk ρ g τ = ρ := by
  funext i
  unfold setBlk
  split_ifs with h
  · exact absurd (h ▸ i.2) hg
  · rfl

/-- The blocks before `g` do not see a later block. -/
lemma trunc_setBlk (ρ : Recs B N) {g g' : ℕ} (h : g ≤ g') (τ : Rec N) :
    trunc (setBlk ρ g' τ) g = trunc ρ g := by
  funext i
  unfold trunc setBlk
  split_ifs <;> first | rfl | omega

/-- Truncating twice. -/
lemma trunc_trunc (ρ : Recs B N) {g g' : ℕ} (h : g ≤ g') :
    trunc (trunc ρ g') g = trunc ρ g := by
  funext i
  unfold trunc
  split_ifs with h1 h2 <;> first | rfl | omega

/-- A block before the truncation point is kept. -/
lemma blk_trunc (ρ : Recs B N) {g g' : ℕ} (h : g < g') : blk (trunc ρ g') g = blk ρ g := by
  unfold blk trunc
  split_ifs with h1 <;> simp_all

/-- The block at the truncation point is emptied. -/
lemma blk_trunc_self (ρ : Recs B N) (g : ℕ) : blk (trunc ρ g) g = Rec.zero := by
  unfold blk trunc
  split_ifs with h1 <;> simp_all

/-- `φ` vanishes unless all blocks from `g` on are empty (no segment `≥ g` has run). -/
def Supp {α : Type*} [Zero α] (g : ℕ) (φ : Recs B N → α) : Prop :=
  ∀ ρ, trunc ρ g ≠ ρ → φ ρ = 0

/-- Under `Supp g`, a record with a non-empty block `g` carries nothing. -/
lemma Supp.blk {α : Type*} [Zero α] {g : ℕ} {φ : Recs B N → α} (h : Supp g φ) (ρ : Recs B N)
    (hρ : blk ρ g ≠ Rec.zero) : φ ρ = 0 := by
  refine h ρ fun he => hρ ?_
  rw [← he, blk_trunc_self]

/-- Under `Supp g`, emptying block `g` of a record with a later non-empty block gives `0`. -/
lemma Supp.at_setBlk {α : Type*} [Zero α] {g : ℕ} {φ : Recs B N → α} (h : Supp g φ)
    (ρ : Recs B N) (hρ : trunc ρ (g + 1) ≠ ρ) : φ (setBlk ρ g Rec.zero) = 0 := by
  refine h _ fun he => hρ ?_
  funext i
  unfold trunc
  split_ifs with hi
  · rfl
  · have := congrFun he i
    unfold trunc setBlk at this
    simp only [show ¬ (i : ℕ) < g by omega, show (i : ℕ) ≠ g by omega, ite_false] at this
    exact this

/-- Regrouping the records by their block `g`. -/
lemma sum_setBlk {β : Type*} [AddCommMonoid β] {g : ℕ} (hg : g < B) (G : Recs B N → β) :
    ∑ ρ, G ρ = ∑ ρ : Recs B N, if blk ρ g = Rec.zero then ∑ τ, G (setBlk ρ g τ) else 0 := by
  rw [← Finset.sum_fiberwise univ (fun ρ => blk ρ g) G]
  simp_rw [← Finset.sum_filter, Finset.sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun τ _ => ?_
  symm
  refine Finset.sum_nbij' (fun x => setBlk x g τ) (fun x => setBlk x g Rec.zero) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro x _; simp [blk_setBlk_self _ hg]
  · intro x _; simp [blk_setBlk_self _ hg]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [setBlk_setBlk, ← hx, setBlk_blk]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [setBlk_setBlk, ← hx, setBlk_blk]

end Blocks

section Ops

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {B N : ℕ}

/-- The enlarged register as (record) × (register of the original algorithm). -/
def eK : Reg X Y (E × Recs B N) ≃ Recs B N × Reg X Y E where
  toFun ω := (ω.2.2, (ω.1, ω.2.1))
  invFun c := (c.2.1, (c.2.2, c.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The state with branch `φ ρ` for the record `ρ`: `∑_ρ φ ρ ⊗ |ρ⟩`. -/
def canonK (φ : Recs B N → Reg X Y E → ℂ) : Reg X Y (E × Recs B N) → ℂ :=
  fun ω => φ ω.2.2 (ω.1, ω.2.1)

/-- The node reached at step `k` of segment `g` on the record `ρ`: the family `W` gives the
node at the start of the segment from the earlier blocks, the walk follows block `g`. -/
def nodeG {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (ρ : Recs B N) (k : ℕ) :
    VAdv X Y E M X' r :=
  nodeS (W (trunc ρ g)) (blk ρ g) k

/-- The unitary of a node (the identity for the other nodes). -/
def opOf : ∀ {r : ℕ}, VAdv X Y E M X' r → UOp (Reg X Y E)
  | _, .unitary U _ => UOp.ofMat U
  | _, .query _ => UOp.id
  | _, .meas _ _ => UOp.id
  | _, .call _ _ => UOp.id
  | _, .done _ => UOp.id

/-- Step `k` of segment `g`, controlled by the record: the unitary of the node reached. -/
def uStep {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ) :
    UOp (Reg X Y (E × Recs B N)) :=
  UOp.ctrl eK (fun ρ => opOf (nodeG g W ρ k))

/-- The copy of the measurement outcome of step `k` of segment `g` into bit `k` of block `g`
(`copyPerm false` on that bit, `copyPerm_bool`); nothing for the other nodes. -/
def cpyG {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ)
    (ω : Reg X Y (E × Recs B N)) : Reg X Y (E × Recs B N) :=
  (ω.1, (ω.2.1, setBlk ω.2.2 g ((blk ω.2.2 g).flip k (mBit (nodeG g W ω.2.2 k) (ω.1, ω.2.1)))))

/-- The copy does not change the node that controls it. -/
lemma nodeG_setBlk_flip {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (ρ : Recs B N)
    (k : ℕ) (c : Bool) : nodeG g W (setBlk ρ g ((blk ρ g).flip k c)) k = nodeG g W ρ k := by
  unfold nodeG
  rw [trunc_setBlk _ le_rfl, blk_setBlk]
  split_ifs with hg
  · exact nodeS_flip _ _ _ _
  · rw [blk_of_ge ρ hg]

/-- The copy is an involution of the basis. -/
lemma cpyG_involutive {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ) :
    Function.Involutive (cpyG g W k) := by
  rintro ⟨xy, e, ρ⟩
  simp only [cpyG, nodeG_setBlk_flip]
  by_cases hg : g < B
  · rw [blk_setBlk_self _ hg, Rec.flip_flip, setBlk_setBlk, setBlk_blk]
  · rw [setBlk_of_ge _ hg, setBlk_of_ge _ hg]

/-- The copy as a unitary (a basis permutation). -/
def cStep {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ) :
    UOp (Reg X Y (E × Recs B N)) :=
  UOp.perm (Function.Involutive.toPerm _ (cpyG_involutive g W k))

/-- **Step `k` of segment `g`**: the node's unitary, then the copy of a measurement outcome; the
measurement made unitary ("intermediate measurements are replaced by copies"). -/
def micro {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ) :
    UOp (Reg X Y (E × Recs B N)) :=
  (cStep g W k).comp (uStep g W k)

/-- The first `k` steps of segment `g`. -/
def segUpTo {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) :
    ℕ → UOp (Reg X Y (E × Recs B N))
  | 0 => UOp.id
  | k + 1 => (micro g W k).comp (segUpTo g W k)

/-- **The unitary of segment `g`**: its `N` steps, i.e. all the operations between two queries
along every branch, combined into one record-controlled unitary. -/
def segOp {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) : UOp (Reg X Y (E × Recs B N)) :=
  segUpTo g W N

/-- The branches after `k` steps of segment `g`, from the state `φ` at the segment's start. -/
def segSt {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (φ : Recs B N → Reg X Y E → ℂ)
    (k : ℕ) (ρ : Recs B N) : Reg X Y E → ℂ :=
  sSt (W (trunc ρ g)) (φ (setBlk ρ g Rec.zero)) (blk ρ g) k

/-- The branch of a record depends on block `g` only through the walk. -/
lemma segSt_setBlk {r : ℕ} (W : Recs B N → VAdv X Y E M X' r)
    (φ : Recs B N → Reg X Y E → ℂ) (k : ℕ) (ρ : Recs B N) {g' : ℕ} (hg : g' < B) (τ : Rec N) :
    segSt g' W φ k (setBlk ρ g' τ) = sSt (W (trunc ρ g')) (φ (setBlk ρ g' Rec.zero)) τ k := by
  unfold segSt
  rw [trunc_setBlk _ le_rfl, setBlk_setBlk, blk_setBlk_self _ hg]

/-- One step on one branch: the node's unitary or the copy of its outcome. -/
lemma step_sSt {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) (τ : Rec N) {k : ℕ}
    (hk : k < N) (x : Reg X Y E) :
    (opOf (nodeS V τ k)).toFun (fun x' => sSt V ψ (τ.flip k (mBit (nodeS V τ k) x)) k x') x =
      sSt V ψ τ (k + 1) x := by
  have hz : τ.get k = true → sSt V ψ τ k = 0 := fun h => sSt_eq_zero V ψ k τ ⟨k, le_rfl, h⟩
  have hc : τ.get k = false → τ.clr k = τ := Rec.clr_of_get τ k
  simp only [sSt]
  generalize nodeS V τ k = nd
  cases nd with
  | unitary U n =>
      simp only [mBit, Rec.flip_false, opOf, sStep]
      cases h : τ.get k
      · rw [hc h]; rfl
      · rw [hz h]
        show U.1.mulVec (fun _ => 0) x = _
        rw [show (fun _ : Reg X Y E => (0 : ℂ)) = 0 from rfl, Matrix.mulVec_zero]
        simp
  | query n =>
      simp only [mBit, Rec.flip_false, opOf, sStep]
      cases h : τ.get k
      · rw [hc h]; rfl
      · rw [hz h]; rfl
  | meas f c =>
      simp only [mBit, opOf, sStep]
      show sSt V ψ (τ.flip k (f x)) k x = _
      by_cases h : f x = τ.get k
      · rw [h, Rec.flip_get τ k hk]; simp
      · rw [sSt_eq_zero V ψ k _ ⟨k, le_rfl, by
          rw [Rec.get_flip_self τ k hk]; revert h; cases f x <;> cases τ.get k <;> simp⟩]
        simp [h]
  | call m c =>
      simp only [mBit, Rec.flip_false, opOf, sStep]
      cases h : τ.get k
      · rw [hc h]; rfl
      · rw [hz h]; rfl
  | done a =>
      simp only [mBit, Rec.flip_false, opOf, sStep]
      cases h : τ.get k
      · rw [hc h]; rfl
      · rw [hz h]; rfl

/-- **One step of a segment**: from the state whose branch for each record is the original program
along that record after `k` steps, the step gives the branches after `k + 1` steps. -/
theorem micro_canon {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r)
    (φ : Recs B N → Reg X Y E → ℂ) {k : ℕ} (hk : k < N) :
    (micro g W k).toFun (canonK (segSt g W φ k)) = canonK (segSt g W φ (k + 1)) := by
  funext ω
  obtain ⟨xy, e, ρ⟩ := ω
  show (opOf (nodeG g W (setBlk ρ g ((blk ρ g).flip k (mBit (nodeG g W ρ k) (xy, e)))) k)).toFun
    (fun x' => segSt g W φ k (setBlk ρ g ((blk ρ g).flip k (mBit (nodeG g W ρ k) (xy, e)))) x')
      (xy, e) = segSt g W φ (k + 1) ρ (xy, e)
  rw [nodeG_setBlk_flip, segSt_setBlk W φ k ρ hg]
  exact step_sSt _ _ _ hk _

/-- The first `k` steps of a segment. -/
theorem segUpTo_canon {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r)
    (φ : Recs B N → Reg X Y E → ℂ) :
    ∀ k ≤ N, (segUpTo g W k).toFun (canonK (segSt g W φ 0)) = canonK (segSt g W φ k)
  | 0, _ => rfl
  | k + 1, hk => by
      show (micro g W k).toFun ((segUpTo g W k).toFun _) = _
      rw [segUpTo_canon hg W φ k (by omega), micro_canon hg W φ (by omega)]

/-- Before the segment runs, its block is empty. -/
lemma segSt_zero {r : ℕ} {g : ℕ} (W : Recs B N → VAdv X Y E M X' r) {φ : Recs B N → Reg X Y E → ℂ}
    (hφ : ∀ ρ, blk ρ g ≠ Rec.zero → φ ρ = 0) : segSt g W φ 0 = φ := by
  funext ρ
  unfold segSt
  simp only [sSt]
  split_ifs with h
  · rw [← h, setBlk_blk]
  · exact (hφ ρ h).symm

/-- **A whole segment**: the segment unitary maps `∑_ρ φ ρ ⊗ |ρ⟩` (block `g` empty) to the state
whose branch for each record is the original segment along the outcomes recorded in block `g`. -/
theorem segOp_canon {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r)
    {φ : Recs B N → Reg X Y E → ℂ} (hφ : ∀ ρ, blk ρ g ≠ Rec.zero → φ ρ = 0) :
    (segOp g W).toFun (canonK φ) = canonK (segSt g W φ N) := by
  have h := segUpTo_canon hg W φ N le_rfl
  rwa [segSt_zero W hφ] at h

/-- The node of a record with replaced block `g`. -/
lemma nodeG_setBlk {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r)
    (ρ : Recs B N) (τ : Rec N) (k : ℕ) :
    nodeG g W (setBlk ρ g τ) k = nodeS (W (trunc ρ g)) τ k := by
  unfold nodeG
  rw [trunc_setBlk _ le_rfl, blk_setBlk_self _ hg]

/-- **A segment as a sum over records**: a functional of the original program equals the sum over
records of its values at the segment end and branch reached along the record. -/
theorem seg_sum {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r)
    {φ : Recs B N → Reg X Y E → ℂ} (hφ : ∀ ρ, blk ρ g ≠ Rec.zero → φ ρ = 0)
    (F : VAdv X Y E M X' r → (Reg X Y E → ℂ) → ℝ)
    (hU : ∀ U n φ, F (.unitary U n) φ = F n (U.1.mulVec φ))
    (hM : ∀ f c φ, F (.meas f c) φ = ∑ o, F (c o) (fun x => if f x = o then φ x else 0))
    (h0 : ∀ W, F W 0 = 0) :
    ∑ ρ, F (W (trunc ρ g)) (φ ρ) = ∑ ρ, F (nodeG g W ρ N) (segSt g W φ N ρ) := by
  rw [sum_setBlk hg (fun ρ => F (nodeG g W ρ N) (segSt g W φ N ρ))]
  refine sum_congr rfl fun ρ _ => ?_
  split_ifs with h
  · simp only [nodeG_setBlk hg, segSt_setBlk W φ N ρ hg]
    rw [← h, setBlk_blk]
    exact (seg_path_sum _ _ F hU hM h0 N le_rfl).symm
  · rw [hφ ρ h, h0]

/-- After segment `g`, all blocks from `g + 1` on are still empty. -/
lemma segSt_supp {r : ℕ} {g : ℕ} (W : Recs B N → VAdv X Y E M X' r)
    {φ : Recs B N → Reg X Y E → ℂ} (hφ : Supp g φ) (k : ℕ) : Supp (g + 1) (segSt g W φ k) := by
  intro ρ hρ
  unfold segSt
  rw [hφ.at_setBlk ρ hρ, sSt_zero]

end Ops

section Control

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {B N : ℕ}

/-- The computational-basis projection on the records satisfying `c`. -/
def projRec (c : Recs B N → Prop) [DecidablePred c] (ψ : Reg X Y (E × Recs B N) → ℂ) :
    Reg X Y (E × Recs B N) → ℂ :=
  fun ω => if c ω.2.2 then ψ ω else 0

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] in
/-- An inner-product-preserving linear map sends `0` to `0`. -/
lemma UOp.toFun_zero {Ω : Type*} [Fintype Ω] (T : UOp Ω) : T.toFun 0 = 0 := by
  have h := T.map_smul 0 0
  simpa using h

/-- A step commutes with the projection on any property of the record that the step's copy does
not change: the record is used only as a control by the step. -/
theorem micro_projRec {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ)
    (c : Recs B N → Prop) [DecidablePred c] (hc : ∀ ω, c (cpyG g W k ω).2.2 ↔ c ω.2.2)
    (ψ : Reg X Y (E × Recs B N) → ℂ) :
    (micro g W k).toFun (projRec c ψ) = projRec c ((micro g W k).toFun ψ) := by
  funext ω
  show (uStep g W k).toFun (projRec c ψ) (cpyG g W k ω) =
    if c ω.2.2 then (uStep g W k).toFun ψ (cpyG g W k ω) else 0
  by_cases h : c ω.2.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    show (opOf _).toFun (fun x' => projRec c ψ (eK.symm ((cpyG g W k ω).2.2, x'))) _ =
      (opOf _).toFun (fun x' => ψ (eK.symm ((cpyG g W k ω).2.2, x'))) _
    congr 2
    funext x'
    exact ite_eq_left_of_eq_true _ _ (eq_true ((hc ω).mpr h))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    show (opOf _).toFun (fun x' => projRec c ψ (eK.symm ((cpyG g W k ω).2.2, x'))) _ = 0
    have h0 : (fun x' => projRec c ψ (eK.symm ((cpyG g W k ω).2.2, x'))) = 0 := by
      funext x'
      exact ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((hc ω).mp h')))
    rw [h0, UOp.toFun_zero]
    rfl

/-- The same for a whole segment. -/
theorem segOp_projRec {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r)
    (c : Recs B N → Prop) [DecidablePred c] (hc : ∀ k ω, c (cpyG g W k ω).2.2 ↔ c ω.2.2)
    (ψ : Reg X Y (E × Recs B N) → ℂ) :
    (segOp g W).toFun (projRec c ψ) = projRec c ((segOp g W).toFun ψ) := by
  suffices h : ∀ k, (segUpTo g W k).toFun (projRec c ψ) = projRec c ((segUpTo g W k).toFun ψ) from
    h N
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show (micro g W k).toFun ((segUpTo g W k).toFun _) = _
      rw [ih, micro_projRec g W k c (hc k)]
      rfl

/-- The copy of segment `g` does not change another block. -/
lemma cpyG_blk_ne {r : ℕ} {g g' : ℕ} (h : g' ≠ g) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ)
    (ω : Reg X Y (E × Recs B N)) : blk (cpyG g W k ω).2.2 g' = blk ω.2.2 g' :=
  blk_setBlk_ne _ h _

/-- The copy of step `k` does not change another bit of its block. -/
lemma cpyG_get_ne {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) {k t : ℕ} (h : t ≠ k)
    (ω : Reg X Y (E × Recs B N)) : (blk (cpyG g W k ω).2.2 g).get t = (blk ω.2.2 g).get t := by
  show (blk (setBlk ω.2.2 g _) g).get t = _
  rw [blk_setBlk]
  split_ifs with hg
  · rw [Rec.get_flip]; simp [h]
  · rw [blk_of_ge _ hg]

/-- **A block written by an earlier segment is used only as a control** by the unitary of any
other segment. -/
theorem segOp_projBlk {r : ℕ} {g g' : ℕ} (h : g' ≠ g) (W : Recs B N → VAdv X Y E M X' r)
    (τ : Rec N) (ψ : Reg X Y (E × Recs B N) → ℂ) :
    (segOp g W).toFun (projRec (fun ρ => blk ρ g' = τ) ψ) =
      projRec (fun ρ => blk ρ g' = τ) ((segOp g W).toFun ψ) :=
  segOp_projRec g W _ (fun k ω => by rw [cpyG_blk_ne h]) ψ

/-- **A slot is written once**: the micro-step of round `k` leaves every other slot `t` of its
block, and uses it only as a control. -/
theorem micro_projSlot {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) {k t : ℕ}
    (h : t ≠ k) (b : Bool) (ψ : Reg X Y (E × Recs B N) → ℂ) :
    (micro g W k).toFun (projRec (fun ρ => (blk ρ g).get t = b) ψ) =
      projRec (fun ρ => (blk ρ g).get t = b) ((micro g W k).toFun ψ) :=
  micro_projRec g W k _ (fun ω => by rw [cpyG_get_ne g W h]) ψ

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- A query uses the record only as a control (it does not touch it). -/
theorem queryA_projRec [AddCommGroup Y] (H : X → Y) (c : Recs B N → Prop) [DecidablePred c]
    (ψ : Reg X Y (E × Recs B N) → ℂ) :
    queryA H (projRec c ψ) = projRec c (queryA H ψ) := rfl

end Control


section Stage

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] {B N : ℕ}

/-- Past a query node (the query itself is made by the unitary algorithm). -/
def qChild : ∀ {r : ℕ}, VAdv X Y E M X' r → VAdv X Y E M X' r
  | _, .unitary U n => .unitary U n
  | _, .query n => n
  | _, .meas f c => .meas f c
  | _, .call m c => .call m c
  | _, .done a => .done a

/-- The node at the start of segment `g + j` of the stage, as a function of the record (the
earlier blocks): segment `g + j` ends at a query, whose child starts segment `g + j + 1`. -/
def famAt {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) : ℕ → Recs B N → VAdv X Y E M X' r
  | 0 => W
  | j + 1 => fun ρ => qChild (nodeG (g + j) (famAt g W j) ρ N)

/-- The branches after segment `g + j` of the stage, with oracle `H` (the queries between the
segments applied to every branch). -/
def branchSt (H : X → Y) {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r)
    (φ : Recs B N → Reg X Y E → ℂ) : ℕ → Recs B N → Reg X Y E → ℂ
  | 0 => segSt g W φ N
  | j + 1 => segSt (g + (j + 1)) (famAt g W (j + 1)) (fun ρ => queryA H (branchSt H g W φ j ρ)) N

/-- **The unitary `U_j` of the stage**: the unitary of segment `g + j`. -/
def stageU {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (j : ℕ) :
    UOp (Reg X Y (E × Recs B N)) :=
  segOp (g + j) (famAt g W j)

omit [AddCommGroup Y] in
/-- The node at the start of a segment depends only on the earlier blocks. -/
lemma famAt_trunc {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (j : ℕ) (ρ : Recs B N)
    {g' : ℕ} (h : g + j < g') : famAt g W (j + 1) (trunc ρ g') = famAt g W (j + 1) ρ := by
  simp only [famAt, nodeG]
  rw [trunc_trunc _ h.le, blk_trunc _ h]

/-- **A stage**: `U_0, query, U_1, …, query, U_j` maps `∑_ρ φ ρ ⊗ |ρ⟩` to the state whose branch
for each record is the original stage along the recorded outcomes, after `j` queries. -/
theorem stage_canon (H : X → Y) {r : ℕ} {g m : ℕ} (hB : g + m < B)
    (W : Recs B N → VAdv X Y E M X' r) {φ : Recs B N → Reg X Y E → ℂ} (hφ : Supp g φ) :
    ∀ j ≤ m, stageA H j (fun i => (stageU g W i).unitary) (canonK φ) = canonK (branchSt H g W φ j) ∧
      Supp (g + j + 1) (branchSt H g W φ j)
  | 0, _ => by
      refine ⟨?_, segSt_supp W hφ N⟩
      show (stageU g W 0).unitary.1.mulVec _ = _
      rw [UOp.unitary_mulVec]
      exact segOp_canon (by omega) W hφ.blk
  | j + 1, hj => by
      obtain ⟨ih, hs⟩ := stage_canon H hB W hφ j (by omega)
      refine ⟨?_, segSt_supp _ (fun ρ hρ => by rw [hs ρ hρ]; rfl) N⟩
      show (stageU g W (j + 1)).unitary.1.mulVec
        (queryA H (stageA H j (fun i => (stageU g W i).unitary) (canonK φ))) = _
      rw [UOp.unitary_mulVec, ih]
      exact segOp_canon (g := g + (j + 1)) (by omega) (famAt g W (j + 1))
        (φ := fun ρ => queryA H (branchSt H g W φ j ρ))
        (Supp.blk (fun ρ hρ => by rw [hs ρ hρ]; rfl))

omit [AddCommGroup Y] in
/-- **The record is used only as a control by the stage unitaries**: `U_j` commutes with the
projection on every value of a block other than its own segment's. -/
theorem stageU_projBlk {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (j : ℕ) {g' : ℕ}
    (h : g' ≠ g + j) (τ : Rec N) (ψ : Reg X Y (E × Recs B N) → ℂ) :
    (stageU g W j).toFun (projRec (fun ρ => blk ρ g' = τ) ψ) =
      projRec (fun ρ => blk ρ g' = τ) ((stageU g W j).toFun ψ) :=
  segOp_projBlk h _ τ ψ

end Stage


section Leaf

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype M] [Fintype X'] {N : ℕ}

/-- After `N ≥ depth` steps a segment has ended. -/
lemma seg_leaf {r : ℕ} {V : VAdv X Y E M X' r} {k : ℕ} {q : Fin (r + 1) → ℕ}
    (hV : QExact V k q) (hd : depth V ≤ N) (τ : Rec N) :
    depthS (nodeS V τ N) = 0 ∧ QExact (nodeS V τ N) k q ∧ depth (nodeS V τ N) ≤ N := by
  refine ⟨?_, qExact_nodeS V τ hV N, (depth_nodeS V τ N).trans hd⟩
  have := depthS_nodeS V τ N
  have := depthS_le_depth V
  omega

omit [Fintype M] [Fintype X'] in
/-- A segment that ends before the stage's last query ends at a query. -/
lemma eq_query {r : ℕ} {W : VAdv X Y E M X' r} {k : ℕ} {q : Fin (r + 1) → ℕ}
    (h0 : depthS W = 0) (hq : QExact W k q) (hk : k < q 0) :
    ∃ n, W = .query n ∧ QExact n (k + 1) q := by
  cases W with
  | unitary U n => simp [depthS] at h0
  | query n => exact ⟨n, rfl, hq⟩
  | meas f c => simp [depthS] at h0
  | call m c => exact absurd hq.1 (by omega)
  | done a => exact absurd (show k = q 0 from hq) (by omega)

omit [Fintype M] [Fintype X'] in
/-- The last segment of the last stage ends at the output. -/
lemma eq_done {W : VAdv X Y E M X' 0} {q : Fin 1 → ℕ} (h0 : depthS W = 0)
    (hq : QExact W (q 0) q) : ∃ a, W = .done a := by
  cases W with
  | unitary U n => simp [depthS] at h0
  | query n => have := QExact.le (V := n) hq; omega
  | meas f c => simp [depthS] at h0
  | done a => exact ⟨a, rfl⟩

omit [Fintype M] [Fintype X'] in
/-- The last segment of a stage with a message ends at the message. -/
lemma eq_call {r : ℕ} {W : VAdv X Y E M X' (r + 1)} {q : Fin (r + 2) → ℕ} (h0 : depthS W = 0)
    (hq : QExact W (q 0) q) : ∃ m c, W = .call m c := by
  cases W with
  | unitary U n => simp [depthS] at h0
  | query n => have := QExact.le (V := n) hq; omega
  | meas f c => simp [depthS] at h0
  | call m c => exact ⟨m, c, rfl⟩

end Leaf

section StageSum

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [Fintype X'] {B N : ℕ}

omit [AddCommGroup Y] in
/-- Exact counts and the depth bound at the start of each segment of the stage. -/
lemma famAt_good {r : ℕ} (g : ℕ) {W : Recs B N → VAdv X Y E M X' r} {q : Fin (r + 1) → ℕ}
    (hW : ∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N) :
    ∀ j ≤ q 0, ∀ ρ, QExact (famAt g W j ρ) j q ∧ depth (famAt g W j ρ) ≤ N
  | 0, _ => hW
  | j + 1, hj => fun ρ => by
      obtain ⟨hq, hd⟩ := famAt_good g hW j (by omega) (trunc ρ (g + j))
      obtain ⟨h0, hq', hd'⟩ := seg_leaf hq hd (blk ρ (g + j))
      obtain ⟨n, hn, hqn⟩ := eq_query h0 hq' (by omega)
      show QExact (qChild (nodeG (g + j) (famAt g W j) ρ N)) (j + 1) q ∧
        depth (qChild (nodeG (g + j) (famAt g W j) ρ N)) ≤ N
      rw [nodeG, hn]
      rw [hn] at hd'
      exact ⟨hqn, by simp only [depth] at hd'; simp only [qChild]; omega⟩

/-- **A stage as a sum over records**: a functional of the original program equals the sum over
records of its values at the node and branch reached after the first `j + 1` segments. -/
theorem stage_sum (H : X → Y) {r : ℕ} {g m : ℕ} (hB : g + m < B) {q : Fin (r + 1) → ℕ}
    (hm : m ≤ q 0) {W : Recs B N → VAdv X Y E M X' r}
    (hW : ∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N)
    {φ : Recs B N → Reg X Y E → ℂ} (hφ : Supp g φ)
    (F : VAdv X Y E M X' r → (Reg X Y E → ℂ) → ℝ)
    (hU : ∀ U n φ, F (.unitary U n) φ = F n (U.1.mulVec φ))
    (hQ : ∀ n φ, F (.query n) φ = F n (queryA H φ))
    (hM : ∀ f c φ, F (.meas f c) φ = ∑ o, F (c o) (fun x => if f x = o then φ x else 0))
    (h0 : ∀ W, F W 0 = 0) :
    ∀ j ≤ m, ∑ ρ, F (W (trunc ρ g)) (φ ρ) =
      ∑ ρ, F (nodeG (g + j) (famAt g W j) ρ N) (branchSt H g W φ j ρ)
  | 0, _ => seg_sum (by omega) W hφ.blk F hU hM h0
  | j + 1, hj => by
      rw [stage_sum H hB hm hW hφ F hU hQ hM h0 j (by omega)]
      have hs := (stage_canon H hB W hφ j (by omega)).2
      have e : ∀ ρ, F (nodeG (g + j) (famAt g W j) ρ N) (branchSt H g W φ j ρ) =
          F (famAt g W (j + 1) (trunc ρ (g + (j + 1)))) (queryA H (branchSt H g W φ j ρ)) := by
        intro ρ
        obtain ⟨hq, hd⟩ := famAt_good g hW j (by omega) (trunc ρ (g + j))
        obtain ⟨h0', hq', -⟩ := seg_leaf hq hd (blk ρ (g + j))
        obtain ⟨n, hn, -⟩ := eq_query h0' hq' (by omega)
        rw [famAt_trunc g W j ρ (by omega)]
        show _ = F (qChild (nodeG (g + j) (famAt g W j) ρ N)) _
        rw [nodeG, hn, hQ]
        rfl
      simp_rw [e]
      exact seg_sum (g := g + (j + 1)) (by omega) (famAt g W (j + 1))
        (φ := fun ρ => queryA H (branchSt H g W φ j ρ))
        (Supp.blk (fun ρ hρ => by rw [hs ρ hρ]; rfl))
        F hU hM h0

end StageSum


section Build

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {B N : ℕ}

/-- The vector `q` rebuilt by `Fin.cons` (the index of `build`); equal to `q` (`qCanon_eq`). -/
def qCanon : ∀ {r : ℕ}, (Fin (r + 1) → ℕ) → Fin (r + 1) → ℕ
  | 0, q => ![q 0]
  | _ + 1, q => Fin.cons (q 0) (qCanon (Fin.tail q))

/-- `qCanon q = q`. -/
lemma qCanon_eq : ∀ {r : ℕ} (q : Fin (r + 1) → ℕ), qCanon q = q
  | 0, q => by funext i; fin_cases i; rfl
  | _ + 1, q => by rw [qCanon, qCanon_eq]; exact Fin.cons_self_tail q

/-- The end of the stage (its message or output) reached on the record `ρ`. -/
def leafAt {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (m : ℕ) (ρ : Recs B N) :
    VAdv X Y E M X' r :=
  nodeG (g + m) (famAt g W m) ρ N

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- The end of the stage depends only on the blocks of the stage and before. -/
lemma leafAt_trunc {r : ℕ} (g : ℕ) (W : Recs B N → VAdv X Y E M X' r) (m : ℕ) (ρ : Recs B N)
    {g' : ℕ} (h : g + m < g') : leafAt g W m (trunc ρ g') = leafAt g W m ρ := by
  simp only [leafAt, nodeG]
  rw [trunc_trunc _ h.le, blk_trunc _ h]

/-- **The unitary algorithm** from segment `g` on: stage `i` has exactly `q i` queries and the
`q i + 1` segment unitaries between them; its message (or output) is measured on the register of
the original algorithm, controlled by the record; the next stage starts at the next segment, from
the original continuation reached along the record. -/
def build : ∀ {r : ℕ}, ℕ → (q : Fin (r + 1) → ℕ) → (Recs B N → VAdv X Y E M X' r) →
    Adv X Y (E × Recs B N) M X' r (qCanon q)
  | 0, g, q, W => .done (q 0) (fun i => (stageU g W i).unitary)
      (fun ω => accOf (leafAt g W (q 0) ω.2.2) (ω.1, ω.2.1))
  | r + 1, g, q, W => .call (q 0) (fun i => (stageU g W i).unitary)
      (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r) (ω.1, ω.2.1))
      (fun d xx => build (g + q 0 + 1) (Fin.tail q)
        (fun ρ => contOf (leafAt g W (q 0) ρ) d xx))

/-- **The output probability does not change** (from segment `g`, generic in the state). -/
theorem build_game (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (g : ℕ) (q : Fin (r + 1) → ℕ) (W : Recs B N → VAdv X Y E M X' r),
      (∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N) → g + ∑ i, (q i + 1) ≤ B →
      ∀ (H : X → Y) (φ : Recs B N → Reg X Y E → ℂ), Supp g φ →
      gameProbFrom b P (build g q W) H (canonK φ) =
        ∑ ρ, vProbFrom b P (W (trunc ρ g)) H (φ ρ)
  | 0, g, q, W, hW, hB, H, φ, hφ => by
      have hB' : g + q 0 < B := by simp at hB; omega
      show ∑ ω, (if accOf (leafAt g W (q 0) ω.2.2) (ω.1, ω.2.1) then
        ‖stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ) ω‖ ^ 2 else 0) = _
      rw [(stage_canon H hB' W hφ (q 0) le_rfl).1,
        stage_sum H hB' le_rfl hW hφ (fun V ψ => vProbFrom b P V H ψ) (fun _ _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun V => vProbFrom_zero b P V H) (q 0) le_rfl,
        ← Equiv.sum_comp eK.symm, Fintype.sum_prod_type]
      refine sum_congr rfl fun ρ _ => ?_
      obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
      obtain ⟨h0, hq', -⟩ := seg_leaf hq hd (blk ρ (g + q 0))
      obtain ⟨a, ha⟩ := eq_done h0 hq'
      show ∑ x : Reg X Y E, (if accOf (leafAt g W (q 0) ρ) x then
        ‖branchSt H g W φ (q 0) ρ x‖ ^ 2 else 0) = vProbFrom b P (leafAt g W (q 0) ρ) H _
      rw [leafAt, nodeG, ha]
      rfl
  | r + 1, g, q, W, hW, hB, H, φ, hφ => by
      have hsum : ∑ i, (q i + 1) = (q 0 + 1) + ∑ i, (Fin.tail q i + 1) :=
        Fin.sum_univ_succ _
      have hB' : g + q 0 < B := by omega
      obtain ⟨hst, hs⟩ := stage_canon H hB' W hφ (q 0) le_rfl
      show ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gameProbFrom b P (build (g + q 0 + 1) (Fin.tail q)
          (fun ρ => contOf (leafAt g W (q 0) ρ) d xx))
          (if b then Function.update H xx.1 y' else H)
          (projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r) (ω.1, ω.2.1)) d
            (stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ)))) = _
      rw [hst, stage_sum H hB' le_rfl hW hφ (fun V ψ => vProbFrom b P V H ψ) (fun _ _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun V => vProbFrom_zero b P V H) (q 0) le_rfl]
      have hleaf : ∀ ρ, ∃ m c, leafAt g W (q 0) ρ = .call m c ∧
          ∀ d xx, QExact (c d xx) 0 (Fin.tail q) ∧ depth (c d xx) ≤ N := by
        intro ρ
        obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
        obtain ⟨h0, hq', hd'⟩ := seg_leaf hq hd (blk ρ (g + q 0))
        obtain ⟨m, c, hmc⟩ := eq_call h0 hq'
        rw [hmc] at hq' hd'
        exact ⟨m, c, hmc, fun d xx => ⟨hq'.2 d xx, (depth_cont_le m c d xx).trans hd'⟩⟩
      have e : ∀ ρ, vProbFrom b P (nodeG (g + q 0) (famAt g W (q 0)) ρ N) H
          (branchSt H g W φ (q 0) ρ) = ∑ d : M, ∑ xx : X × X', P.p d xx *
            ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
              vProbFrom b P (contOf (leafAt g W (q 0) ρ) d xx)
                (if b then Function.update H xx.1 y' else H)
                (projMsg (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d
                  (branchSt H g W φ (q 0) ρ))) := by
        intro ρ
        obtain ⟨m, c, hmc, -⟩ := hleaf ρ
        show vProbFrom b P (leafAt g W (q 0) ρ) H _ = _
        rw [hmc]
        rfl
      simp_rw [e]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun xx _ => ?_
      conv_rhs => rw [← mul_sum, ← mul_sum, sum_comm]
      congr 2
      refine sum_congr rfl fun y' _ => ?_
      have hp : projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r) (ω.1, ω.2.1)) d
          (canonK (branchSt H g W φ (q 0))) = canonK (fun ρ =>
            projMsg (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d
              (branchSt H g W φ (q 0) ρ)) := rfl
      rw [hp, build_game b P (g + q 0 + 1) (Fin.tail q) _ (fun ρ => ?_) (by omega) _ _ ?_]
      · refine sum_congr rfl fun ρ _ => ?_
        rw [leafAt_trunc g W (q 0) ρ (by omega)]
      · intro ρ hρ
        funext x
        simp [projMsg, hs ρ hρ]
      · obtain ⟨m, c, hmc, hc⟩ := hleaf ρ
        rw [hmc]
        exact hc d xx

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq X] [DecidableEq E] [Fintype M] [DecidableEq M]
  [Fintype X'] in
/-- The norm of `∑_ρ φ ρ ⊗ |ρ⟩`. -/
lemma normSq_canonK (φ : Recs B N → Reg X Y E → ℂ) :
    normSq (canonK φ) = ∑ ρ, normSq (φ ρ) := by
  unfold normSq
  rw [← Equiv.sum_comp eK.symm, Fintype.sum_prod_type]
  rfl

/-- **The messages do not change** (from segment `g`, generic in the state): the expectation of
every function of the `(j+1)`-th message. -/
theorem build_msg (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (g : ℕ) (q : Fin (r + 1) → ℕ) (W : Recs B N → VAdv X Y E M X' r),
      (∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N) → g + ∑ i, (q i + 1) ≤ B →
      ∀ (H : X → Y) (φ : Recs B N → Reg X Y E → ℂ), Supp g φ → ∀ j : ℕ,
      msgExpFrom b P f (build g q W) H (canonK φ) j =
        ∑ ρ, vExpFrom b P f (W (trunc ρ g)) H (φ ρ) j
  | 0, g, q, W, hW, hB, H, φ, hφ, j => by
      have hB' : g + q 0 < B := by simp at hB; omega
      show 0 = _
      rw [stage_sum H hB' le_rfl hW hφ (fun V ψ => vExpFrom b P f V H ψ j) (fun _ _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun V => vExpFrom_zero b P f V H j) (q 0) le_rfl]
      symm
      refine sum_eq_zero fun ρ _ => ?_
      obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
      obtain ⟨h0, hq', -⟩ := seg_leaf hq hd (blk ρ (g + q 0))
      obtain ⟨a, ha⟩ := eq_done h0 hq'
      rw [nodeG, ha]
      rfl
  | r + 1, g, q, W, hW, hB, H, φ, hφ, j => by
      have hsum : ∑ i, (q i + 1) = (q 0 + 1) + ∑ i, (Fin.tail q i + 1) :=
        Fin.sum_univ_succ _
      have hB' : g + q 0 < B := by omega
      obtain ⟨hst, hs⟩ := stage_canon H hB' W hφ (q 0) le_rfl
      have hleaf : ∀ ρ, ∃ m c, leafAt g W (q 0) ρ = .call m c ∧
          ∀ d xx, QExact (c d xx) 0 (Fin.tail q) ∧ depth (c d xx) ≤ N := by
        intro ρ
        obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
        obtain ⟨h0, hq', hd'⟩ := seg_leaf hq hd (blk ρ (g + q 0))
        obtain ⟨m, c, hmc⟩ := eq_call h0 hq'
        rw [hmc] at hq' hd'
        exact ⟨m, c, hmc, fun d xx => ⟨hq'.2 d xx, (depth_cont_le m c d xx).trans hd'⟩⟩
      have hp : ∀ d, projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r)
          (ω.1, ω.2.1)) d (canonK (branchSt H g W φ (q 0))) = canonK (fun ρ =>
            projMsg (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d (branchSt H g W φ (q 0) ρ)) :=
        fun _ => rfl
      rw [stage_sum H hB' le_rfl hW hφ (fun V ψ => vExpFrom b P f V H ψ j) (fun _ _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun V => vExpFrom_zero b P f V H j) (q 0) le_rfl]
      cases j with
      | zero =>
          show ∑ d : M, normSq (projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2)
            (Nat.succ_pos r) (ω.1, ω.2.1)) d
              (stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ))) * f d = _
          have e : ∀ ρ, vExpFrom b P f (nodeG (g + q 0) (famAt g W (q 0)) ρ N) H
              (branchSt H g W φ (q 0) ρ) 0 = ∑ d : M, normSq (projMsg
                (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d
                  (branchSt H g W φ (q 0) ρ)) * f d := by
            intro ρ
            obtain ⟨m, c, hmc, -⟩ := hleaf ρ
            show vExpFrom b P f (leafAt g W (q 0) ρ) H _ 0 = _
            rw [hmc]
            rfl
          simp_rw [e, hst, hp, normSq_canonK, sum_mul]
          rw [sum_comm]
      | succ j =>
          show ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
            msgExpFrom b P f (build (g + q 0 + 1) (Fin.tail q)
              (fun ρ => contOf (leafAt g W (q 0) ρ) d xx))
              (if b then Function.update H xx.1 y' else H)
              (projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r)
                (ω.1, ω.2.1)) d
                (stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ))) j) = _
          have e : ∀ ρ, vExpFrom b P f (nodeG (g + q 0) (famAt g W (q 0)) ρ N) H
              (branchSt H g W φ (q 0) ρ) (j + 1) = ∑ d : M, ∑ xx : X × X', P.p d xx *
                ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
                  vExpFrom b P f (contOf (leafAt g W (q 0) ρ) d xx)
                    (if b then Function.update H xx.1 y' else H)
                    (projMsg (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d
                      (branchSt H g W φ (q 0) ρ)) j) := by
            intro ρ
            obtain ⟨m, c, hmc, -⟩ := hleaf ρ
            show vExpFrom b P f (leafAt g W (q 0) ρ) H _ (j + 1) = _
            rw [hmc]
            rfl
          simp_rw [e, hst]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun d _ => ?_
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun xx _ => ?_
          conv_rhs => rw [← mul_sum, ← mul_sum, sum_comm]
          congr 2
          refine sum_congr rfl fun y' _ => ?_
          rw [hp, build_msg b P f (g + q 0 + 1) (Fin.tail q) _ (fun ρ => ?_) (by omega) _ _ ?_]
          · refine sum_congr rfl fun ρ _ => ?_
            rw [leafAt_trunc g W (q 0) ρ (by omega)]
          · intro ρ hρ
            funext x
            simp [projMsg, hs ρ hρ]
          · obtain ⟨m, c, hmc, hc⟩ := hleaf ρ
            rw [hmc]
            exact hc d xx

end Build


section Fact1

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {B N : ℕ}

/-- The number of segments: `q i + 1` in stage `i`. -/
def nSeg {r : ℕ} (q : Fin (r + 1) → ℕ) : ℕ := ∑ i, (q i + 1)

/-- The empty record. -/
def recZero : Recs B N := fun _ => Rec.zero

/-- The initial state of the unitary algorithm: `init ⊗ |0⟩` (record empty). -/
def initK (init : Reg X Y E → ℂ) : Reg X Y (E × Recs B N) → ℂ :=
  canonK (fun ρ => if ρ = recZero then init else 0)

/-- Transport of an adversary along an equality of query vectors. -/
def castAdv {E' : Type*} [Fintype E'] [DecidableEq E'] {r : ℕ} {q q' : Fin (r + 1) → ℕ}
    (h : q = q') (A : Adv X Y E' M X' r q) : Adv X Y E' M X' r q' :=
  h ▸ A

/-- **Fact 1 of [LiaGeXue25], for the Lean adversary model**: the unitary algorithm of a program
tree `A` whose stage `i` makes exactly `q i` queries on every path. An adversary of Definition
`def:ghhm` (`Ghhm.Adv`) on the register `E × record` with exactly the query numbers `q`: every
measurement is a copy of its outcome into a fresh record bit, the branches are record-controlled
operations, and the operations between two queries along all branches form one unitary. -/
def toUnitary {r : ℕ} (A : VAdv X Y E M X' r) (q : Fin (r + 1) → ℕ) :
    Adv X Y (E × Recs (nSeg q) (depth A)) M X' r q :=
  castAdv (qCanon_eq q) (build 0 q (fun _ => A))

/-- `gameProbFrom` does not see the transport. -/
lemma gameProbFrom_cast {E' : Type*} [Fintype E'] [DecidableEq E'] (b : Bool)
    (P : MsgDist M X X') {r : ℕ} {q q' : Fin (r + 1) → ℕ} (h : q = q')
    (A : Adv X Y E' M X' r q) (H : X → Y) (ψ : Reg X Y E' → ℂ) :
    gameProbFrom b P (castAdv h A) H ψ = gameProbFrom b P A H ψ := by
  subst h; rfl

/-- `msgExpFrom` does not see the transport. -/
lemma msgExpFrom_cast {E' : Type*} [Fintype E'] [DecidableEq E'] (b : Bool)
    (P : MsgDist M X X') (f : M → ℝ) {r : ℕ} {q q' : Fin (r + 1) → ℕ} (h : q = q')
    (A : Adv X Y E' M X' r q) (H : X → Y) (ψ : Reg X Y E' → ℂ) (j : ℕ) :
    msgExpFrom b P f (castAdv h A) H ψ j = msgExpFrom b P f A H ψ j := by
  subst h; rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- The initial state has an empty record. -/
lemma supp_init (init : Reg X Y E → ℂ) :
    Supp (B := B) (N := N) 0 (fun ρ => if ρ = recZero then init else 0) := by
  intro ρ hρ
  have : ρ ≠ recZero := fun h => hρ (by subst h; funext i; simp [trunc, recZero])
  simp [this]

/-- The output probability for a fixed function `H`. -/
theorem fact1_game_from (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (H : X → Y) (init : Reg X Y E → ℂ) :
    gameProbFrom b P (toUnitary A q) H (initK init) = vProbFrom b P A H init := by
  rw [toUnitary, gameProbFrom_cast, initK,
    build_game b P 0 q _ (fun _ => ⟨hA, le_rfl⟩) (by simp [nSeg]) H _ (supp_init init)]
  rw [sum_eq_single recZero]
  · simp
  · intro ρ _ hρ; simp [hρ, vProbFrom_zero]
  · intro h; exact (h (mem_univ _)).elim

/-- **Fact 1: the output probability does not change**: game `b` of Definition `def:ghhm` run
with the unitary algorithm (from `init ⊗ |0⟩`) outputs `1` with the probability of game `b` run
with `A` (from `init`), for both games and every message distribution `P`. -/
theorem fact1_game (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ) :
    gameProb b P (toUnitary A q) (initK init) = vProb b P A init := by
  unfold gameProb vProb
  simp_rw [fact1_game_from b P A hA]

/-- **Fact 1: the messages do not change**: for every function `f` of the messages and every
`j`, the (unnormalised) expectation of `f` of the `(j+1)`-th message is the same; with `f` an
indicator this is the distribution of the messages. -/
theorem fact1_msg_from (b : Bool) (P : MsgDist M X X') (f : M → ℝ) {r : ℕ}
    (A : VAdv X Y E M X' r) {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (H : X → Y)
    (init : Reg X Y E → ℂ) (j : ℕ) :
    msgExpFrom b P f (toUnitary A q) H (initK init) j = vExpFrom b P f A H init j := by
  rw [toUnitary, msgExpFrom_cast, initK,
    build_msg b P f 0 q _ (fun _ => ⟨hA, le_rfl⟩) (by simp [nSeg]) H _ (supp_init init) j]
  rw [sum_eq_single recZero]
  · simp
  · intro ρ _ hρ; simp [hρ, vExpFrom_zero]
  · intro h; exact (h (mem_univ _)).elim

/-- Consequently every `p^{j+1}_{max,b}` is the same. -/
theorem fact1_pMax [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ)
    (j : Fin r) : pMax b P (toUnitary A q) (initK init) j = vpMax b P A init j := by
  unfold pMax vpMax
  simp_rw [fact1_msg_from b P _ A hA]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] [Fintype M]
  [DecidableEq M] [Fintype X'] in
/-- The initial state is normalised exactly when `init` is. -/
lemma normSq_initK (init : Reg X Y E → ℂ) :
    normSq (initK (B := B) (N := N) init) = normSq init := by
  unfold initK
  rw [normSq_canonK, sum_eq_single recZero]
  · simp
  · intro ρ _ hρ; simp [hρ, normSq]
  · intro h; exact (h (mem_univ _)).elim

end Fact1


section Dummy

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- **Variable numbers of queries** (through `VariablePaper.toFixed`): every tree, with
`N = depth A` rounds per stage of a unitary slot and a query slot, real or dummy; the output
probability does not change (`VariablePaper.game_fixed`). The messages carry the record
(`extP`). -/
theorem fact1_dummy_game (x₀ : X) (b : Bool) (P : MsgDist M X X') {r : ℕ}
    (A : VAdv X Y E M X' r) (init : Reg X Y E → ℂ) :
    gameProb b (extP P (depth A)) (toFixed (depth A) A Rec.zero)
        (canonA x₀ (fun ρ => if ρ = Rec.zero then init else 0)) = vProb b P A init := by
  unfold gameProb vProb
  simp_rw [game_fixed x₀ b P A le_rfl Rec.zero]

/-- The same for the messages (`VariablePaper.msg_fixed`). -/
theorem fact1_dummy_msg (x₀ : X) (b : Bool) (P : MsgDist M X X') (f : M → ℝ) {r : ℕ}
    (A : VAdv X Y E M X' r) (H : X → Y) (init : Reg X Y E → ℂ) (j : ℕ) :
    msgExpFrom b (extP P (depth A)) (fun d => f d.1) (toFixed (depth A) A Rec.zero) H
        (canonA x₀ (fun ρ => if ρ = Rec.zero then init else 0)) j = vExpFrom b P f A H init j :=
  msg_fixed x₀ b P f A le_rfl Rec.zero H init j

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- In that version the *real* queries along every record obey the bound `VAdv.QBound`
(`VariablePaper.qBound_nodeAt`): after `k` rounds, `realQ` real queries have been made and the
rest of the stage stays within the bound. -/
theorem fact1_dummy_realQ {r : ℕ} (A : VAdv X Y E M X' r) {qh : Fin r → ℕ}
    (hA : A.QBound 0 qh) {N : ℕ} (ρ : Rec N) (k : ℕ) :
    (nodeAt A ρ k).QBound (realQ A ρ k) qh := by
  simpa using qBound_nodeAt A ρ 0 qh hA k

end Dummy


section Record

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {B N : ℕ}

/-- The final measurement of an adversary of Definition `def:ghhm` replaced by the
computational-basis predicate `F (accept ω) ω`. -/
def mapAcc {E' : Type*} [Fintype E'] [DecidableEq E'] (F : Bool → Reg X Y E' → Bool) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ}, Adv X Y E' M X' r q → Adv X Y E' M X' r q
  | _, _, .done m stage accept => .done m stage (fun ω => F (accept ω) ω)
  | _, _, .call m stage msg cont => .call m stage msg (fun d xx => mapAcc F (cont d xx))

/-- The record with slot `k` of block `g` cleared. -/
def clrSlot (ρ : Recs B N) (g k : ℕ) : Recs B N := setBlk ρ g ((blk ρ g).clr k)

/-- The record with the blocks before `g` emptied. -/
def dropB (ρ : Recs B N) (g : ℕ) : Recs B N := fun i => if (i : ℕ) < g then Rec.zero else ρ i

/-- **Measurement outcomes equal to the slots of `ρ`, defined on the tree `A` itself**: game `b`
run with `A` (as `vProbFrom`), from the function `H` and the state `ψ`, keeping only the run whose
intermediate measurement outcomes are the slots of the record `ρ`. The position `(g, k)` is read
off the path: `g` counts the queries and messages so far (segment `g` is the part of the run
between the `g`-th and the `(g+1)`-th of them; under `QExact` stage `i` has `q i + 1` segments),
and `k` counts the unitary and measurement nodes so far in the segment. At a measurement node only
the branch whose outcome is bit `k` of block `g` of `ρ` is kept, and that slot is marked used
(cleared); at the output, the slots not used on the path must still hold their initial value
`false` (the remaining record is empty), and the predicate `F (accept x) x` is measured. -/
noncomputable def vRecFrom (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) :
    ∀ {r : ℕ}, VAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℕ → ℕ → Recs B N → ℝ
  | _, .unitary U next, H, ψ, g, k, ρ => vRecFrom b P F next H (U.1.mulVec ψ) g (k + 1) ρ
  | _, .query next, H, ψ, g, _, ρ => vRecFrom b P F next H (queryA H ψ) (g + 1) 0 ρ
  | _, .meas f cont, H, ψ, g, k, ρ =>
      vRecFrom b P F (cont ((blk ρ g).get k)) H
        (fun x => if f x = (blk ρ g).get k then ψ x else 0) g (k + 1) (clrSlot ρ g k)
  | _, .call msg cont, H, ψ, g, _, ρ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        vRecFrom b P F (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d ψ) (g + 1) 0 ρ)
  | _, .done accept, _, ψ, _, _, ρ =>
      if ρ = recZero then ∑ x : Reg X Y E, (if F (accept x) x then ‖ψ x‖ ^ 2 else 0) else 0

/-- The state `0` contributes nothing. -/
lemma vRecFrom_zero (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    (V : VAdv X Y E M X' r) (H : X → Y) (g k : ℕ) (ρ : Recs B N) :
    vRecFrom b P F V H 0 g k ρ = 0 := by
  induction V generalizing H g k ρ with
  | unitary U n ih => simp only [vRecFrom, Matrix.mulVec_zero]; exact ih H _ _ _
  | query n ih =>
      simp only [vRecFrom]
      exact ih H _ _ _
  | meas f c ih =>
      simp only [vRecFrom]
      have : (fun x : Reg X Y E => if f x = (blk ρ g).get k then (0 : Reg X Y E → ℂ) x else 0)
        = 0 := by funext x; simp
      rw [this]; exact ih _ H _ _ _
  | call m c ih =>
      simp only [vRecFrom]
      have : ∀ d, projMsg m d (0 : Reg X Y E → ℂ) = 0 := by
        intro d; funext x; simp [projMsg]
      simp [this, ih]
  | done a => simp [vRecFrom]

/-- The empty record has empty blocks. -/
lemma blk_recZero (g : ℕ) : blk (recZero : Recs B N) g = Rec.zero := by
  unfold blk recZero; split_ifs <;> rfl

/-- A record that is still non-empty at a position the run has passed. -/
def Passed (ρ : Recs B N) (g k : ℕ) : Prop :=
  (∃ g' < g, blk ρ g' ≠ Rec.zero) ∨ ∃ t < k, (blk ρ g).get t = true

/-- A passed record is not empty. -/
lemma Passed.ne_zero {ρ : Recs B N} {g k : ℕ} (h : Passed ρ g k) : ρ ≠ recZero := by
  rintro rfl
  rcases h with ⟨g', -, h⟩ | ⟨t, -, h⟩
  · exact h (blk_recZero g')
  · simp [blk_recZero, Rec.get, Rec.zero] at h

/-- A record passed at `(g, k)` is passed at the start of segment `g + 1`. -/
lemma Passed.succ {ρ : Recs B N} {g k : ℕ} (h : Passed ρ g k) : Passed ρ (g + 1) 0 := by
  refine Or.inl ?_
  rcases h with ⟨g', hg', h⟩ | ⟨t, -, h⟩
  · exact ⟨g', by omega, h⟩
  · refine ⟨g, by omega, fun h0 => ?_⟩
    simp [h0, Rec.get, Rec.zero] at h

/-- **A slot that the run has passed without using it is still set**: the run carries nothing. -/
lemma vRecFrom_passed (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    (V : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (g k : ℕ) (ρ : Recs B N)
    (h : Passed ρ g k) : vRecFrom b P F V H ψ g k ρ = 0 := by
  induction V generalizing H ψ g k ρ with
  | unitary U n ih =>
      refine ih H _ g (k + 1) ρ ?_
      rcases h with h | ⟨t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, h⟩
  | query n ih => exact ih H _ _ _ _ h.succ
  | meas f c ih =>
      refine ih _ H _ g (k + 1) _ ?_
      rcases h with ⟨g', hg', h⟩ | ⟨t, ht, h⟩
      · exact Or.inl ⟨g', hg', by rw [clrSlot, blk_setBlk_ne _ (by omega)]; exact h⟩
      · refine Or.inr ⟨t, by omega, ?_⟩
        rw [clrSlot, blk_setBlk]
        split_ifs with hg
        · rw [Rec.get_clr]; simp [show t ≠ k by omega, h]
        · rw [blk_of_ge _ hg] at h; simp [Rec.get, Rec.zero] at h
  | call m c ih =>
      simp only [vRecFrom]
      simp [ih _ _ _ _ _ _ _ h.succ]
  | done a => simp [vRecFrom, h.ne_zero]

/-- The first `k` bits of a block (the later ones cleared). -/
def loB (τ : Rec N) (k : ℕ) : Rec N := fun t => if (t : ℕ) < k then τ t else false

/-- The block with its first `k` bits cleared. -/
def hiB (τ : Rec N) (k : ℕ) : Rec N := fun t => if (t : ℕ) < k then false else τ t

lemma loB_zero (τ : Rec N) : loB τ 0 = Rec.zero := by funext t; simp [loB, Rec.zero]

lemma hiB_zero (τ : Rec N) : hiB τ 0 = τ := by funext t; simp [hiB]

lemma loB_N (τ : Rec N) : loB τ N = τ := by funext t; simp [loB, t.2]

lemma hiB_N (τ : Rec N) : hiB τ N = Rec.zero := by funext t; simp [hiB, Rec.zero, t.2]

lemma loB_get (τ : Rec N) (k t : ℕ) : (loB τ k).get t = if t < k then τ.get t else false := by
  unfold loB Rec.get
  split_ifs <;> simp_all

lemma hiB_get (τ : Rec N) (k t : ℕ) : (hiB τ k).get t = if t < k then false else τ.get t := by
  unfold hiB Rec.get
  split_ifs <;> simp_all

lemma loB_succ_clr (τ : Rec N) (k : ℕ) : (loB τ (k + 1)).clr k = loB τ k := by
  funext t
  simp only [loB, Rec.clr]
  split_ifs <;> first | rfl | omega

lemma hiB_clr (τ : Rec N) (k : ℕ) : (hiB τ k).clr k = hiB τ (k + 1) := by
  funext t
  simp only [hiB, Rec.clr]
  split_ifs <;> first | rfl | omega

lemma hiB_succ_of_get (τ : Rec N) {k : ℕ} (h : τ.get k = false) : hiB τ (k + 1) = hiB τ k := by
  funext t
  unfold hiB
  split_ifs with h1 h2 h2
  · rfl
  · have : (t : ℕ) = k := by omega
    simp only [Rec.get, show k < N from this ▸ t.2, dite_true] at h
    rw [← h]; congr; exact this.symm
  · omega
  · rfl

/-- One step of a segment for the record `ρ` (block `g` equal to `τ` up to step `k`): the run that
uses the slot `(g, k)` is the branch of `sStep` on that slot. -/
lemma vRecFrom_step (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    {g : ℕ} (hg : g < B) (ρ : Recs B N) (τ : Rec N) (k : ℕ)
    (nd : VAdv X Y E M X' r) (H : X → Y) (s : Reg X Y E → ℂ) :
    vRecFrom b P F nd H s g k (setBlk ρ g (hiB τ k)) =
      vRecFrom b P F (advS nd (τ.get k)) H (sStep nd (τ.get k) s) g (k + 1)
        (setBlk ρ g (hiB τ (k + 1))) := by
  have hb : blk (setBlk ρ g (hiB τ k)) g = hiB τ k := blk_setBlk_self _ hg _
  have hgk : (hiB τ k).get k = τ.get k := by rw [hiB_get]; simp
  have hP : τ.get k = true → Passed (setBlk ρ g (hiB τ k)) g (k + 1) := fun h =>
    Or.inr ⟨k, by omega, by rw [hb, hgk, h]⟩
  cases nd with
  | meas f c =>
      simp only [vRecFrom, advS, sStep, hb, hgk, clrSlot, setBlk_setBlk, hiB_clr]
  | unitary U n =>
      cases h : τ.get k
      · simp only [vRecFrom, advS, sStep, hiB_succ_of_get τ h]; rfl
      · simp only [vRecFrom, advS, sStep, ite_true, vRecFrom_zero]
        exact vRecFrom_passed _ _ _ _ _ _ _ _ _ (hP h)
  | query n =>
      cases h : τ.get k
      · simp only [vRecFrom, advS, sStep, hiB_succ_of_get τ h]; rfl
      · simp only [vRecFrom, advS, sStep, ite_true, vRecFrom_zero]
        exact vRecFrom_passed _ _ _ _ _ _ _ _ _ (hP h).succ
  | call m c =>
      cases h : τ.get k
      · simp only [vRecFrom, advS, sStep, hiB_succ_of_get τ h]; rfl
      · simp only [vRecFrom, advS, sStep, ite_true, vRecFrom_zero]
        simp [vRecFrom_passed _ _ _ _ _ _ _ _ _ (hP h).succ]
  | done a =>
      cases h : τ.get k
      · simp only [vRecFrom, advS, sStep, hiB_succ_of_get τ h]; rfl
      · simp only [vRecFrom, advS, sStep, ite_true, vRecFrom_zero]
        simp [(hP h).ne_zero]

/-- **A segment for the record `ρ`**: the run of `A` that uses block `g` of `ρ` for the outcomes
of segment `g` reaches, after `k` steps, the node and branch of `toUnitary`'s walk along that
block (`nodeS`, `sSt`), with the first `k` slots of the block used. -/
theorem seg_rec (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ} {g : ℕ}
    (hg : g < B) (V : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (ρ : Recs B N) :
    ∀ k ≤ N, vRecFrom b P F V H ψ g 0 ρ =
      vRecFrom b P F (nodeS V (blk ρ g) k) H (sSt V ψ (loB (blk ρ g) k) k) g k
        (setBlk ρ g (hiB (blk ρ g) k))
  | 0, _ => by simp [nodeS, sSt, loB_zero, hiB_zero, setBlk_blk]
  | k + 1, hk => by
      rw [seg_rec b P F hg V H ψ ρ k (by omega), vRecFrom_step b P F hg ρ (blk ρ g) k]
      have e : sSt V ψ (loB (blk ρ g) (k + 1)) (k + 1) =
          sStep (nodeS V (blk ρ g) k) ((blk ρ g).get k) (sSt V ψ (loB (blk ρ g) k) k) := by
        simp only [sSt]
        rw [nodeS_congr V k (τ' := blk ρ g)
            (fun t ht => by rw [loB_get]; simp [show t < k + 1 by omega]),
          loB_get, loB_succ_clr]
        simp
      rw [e]
      rfl

lemma setBlk_trunc_succ (ρ : Recs B N) (g : ℕ) :
    setBlk (trunc ρ (g + 1)) g Rec.zero = trunc ρ g := by
  funext i
  simp only [setBlk, trunc]
  split_ifs <;> first | rfl | omega

lemma setBlk_dropB (ρ : Recs B N) (g : ℕ) : setBlk (dropB ρ g) g Rec.zero = dropB ρ (g + 1) := by
  funext i
  simp only [setBlk, dropB]
  split_ifs <;> first | rfl | omega

lemma blk_dropB_self (ρ : Recs B N) (g : ℕ) : blk (dropB ρ g) g = blk ρ g := by
  unfold blk dropB
  split_ifs <;> simp_all

lemma trunc_at_zero (ρ : Recs B N) : trunc ρ 0 = recZero := by
  funext i; simp [trunc, recZero]

lemma dropB_at_zero (ρ : Recs B N) : dropB ρ 0 = ρ := by
  funext i; simp [dropB]

lemma dropB_eq_zero_iff (ρ : Recs B N) (g : ℕ) : dropB ρ g = recZero ↔ trunc ρ g = ρ := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [dropB, trunc, recZero] at this ⊢
    split_ifs with hi
    · rfl
    · simpa [hi] using this.symm
  · intro h
    funext i
    have := congrFun h i
    simp only [dropB, trunc, recZero] at this ⊢
    split_ifs with hi
    · rfl
    · simpa [hi] using this.symm

/-- **A stage for the record `ρ`**: the run of `A` that uses the blocks `g, …, g + j` of `ρ`
reaches the node and branch of `toUnitary`'s stage after `j` queries (`branchSt` at the record
truncated after block `g + j`), with those blocks used. -/
theorem stage_rec (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) (H : X → Y)
    {r : ℕ} {g m : ℕ} (hB : g + m < B) {q : Fin (r + 1) → ℕ} (hm : m ≤ q 0)
    {W : Recs B N → VAdv X Y E M X' r} (hW : ∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N)
    (φ : Recs B N → Reg X Y E → ℂ) (ρ : Recs B N) :
    ∀ j ≤ m, vRecFrom b P F (W (trunc ρ g)) H (φ (trunc ρ g)) g 0 (dropB ρ g) =
      vRecFrom b P F (nodeG (g + j) (famAt g W j) ρ N) H
        (branchSt H g W φ j (trunc ρ (g + j + 1))) (g + j) N (dropB ρ (g + j + 1))
  | 0, _ => by
      rw [seg_rec b P F (by omega) _ H _ _ N le_rfl, blk_dropB_self, loB_N, hiB_N,
        setBlk_dropB]
      show _ = vRecFrom b P F (nodeS (W (trunc ρ g)) (blk ρ g) N) H
        (sSt (W (trunc (trunc ρ (g + 1)) g)) (φ (setBlk (trunc ρ (g + 1)) g Rec.zero))
          (blk (trunc ρ (g + 1)) g) N) g N (dropB ρ (g + 1))
      rw [trunc_trunc _ (by omega), setBlk_trunc_succ, blk_trunc _ (by omega)]
  | j + 1, hj => by
      rw [stage_rec b P F H hB hm hW φ ρ j (by omega)]
      obtain ⟨hq, hd⟩ := famAt_good g hW j (by omega) (trunc ρ (g + j))
      obtain ⟨h0', hq', -⟩ := seg_leaf hq hd (blk ρ (g + j))
      obtain ⟨n, hn, -⟩ := eq_query h0' hq' (by omega)
      have hn' : nodeG (g + j) (famAt g W j) ρ N = .query n := hn
      have hfam : famAt g W (j + 1) (trunc ρ (g + (j + 1))) = n := by
        rw [famAt_trunc g W j ρ (by omega)]
        show qChild (nodeG (g + j) (famAt g W j) ρ N) = n
        rw [hn']; rfl
      rw [hn']
      show vRecFrom b P F n H _ (g + j + 1) 0 _ = _
      rw [show g + j + 1 = g + (j + 1) by omega, ← hfam,
        seg_rec b P F (g := g + (j + 1)) (by omega) _ H _ _ N le_rfl, blk_dropB_self,
        loB_N, hiB_N, setBlk_dropB]
      show _ = vRecFrom b P F (nodeS (famAt g W (j + 1) (trunc ρ (g + (j + 1))))
        (blk ρ (g + (j + 1))) N) H
        (sSt (famAt g W (j + 1) (trunc (trunc ρ (g + (j + 1) + 1)) (g + (j + 1))))
          (queryA H (branchSt H g W φ j
            (setBlk (trunc ρ (g + (j + 1) + 1)) (g + (j + 1)) Rec.zero)))
          (blk (trunc ρ (g + (j + 1) + 1)) (g + (j + 1))) N) (g + (j + 1)) N
        (dropB ρ (g + (j + 1) + 1))
      rw [trunc_trunc _ (by omega), setBlk_trunc_succ, blk_trunc _ (by omega)]

/-- The final measurement refined by the record: the predicate `F` of the output bit and the
register of `A`, and the record register equal to `ρ`. -/
def recAcc (F : Bool → Reg X Y E → Bool) (ρ : Recs B N) :
    Bool → Reg X Y (E × Recs B N) → Bool :=
  fun a ω => F a (ω.1, ω.2.1) && decide (ω.2.2 = ρ)

/-- **The record theorem from segment `g`** (generic in the state, the analogue of
`build_game`): the record register is measured at the end together with the output. -/
theorem build_rec (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) :
    ∀ {r : ℕ} (g : ℕ) (q : Fin (r + 1) → ℕ) (W : Recs B N → VAdv X Y E M X' r),
      (∀ ρ, QExact (W ρ) 0 q ∧ depth (W ρ) ≤ N) → g + ∑ i, (q i + 1) ≤ B →
      ∀ (H : X → Y) (φ : Recs B N → Reg X Y E → ℂ), Supp g φ → ∀ ρ : Recs B N,
      gameProbFrom b P (mapAcc (recAcc F ρ) (build g q W)) H (canonK φ) =
        vRecFrom b P F (W (trunc ρ g)) H (φ (trunc ρ g)) g 0 (dropB ρ g)
  | 0, g, q, W, hW, hB, H, φ, hφ, ρ => by
      have hB' : g + q 0 < B := by simp at hB; omega
      show ∑ ω, (if recAcc F ρ (accOf (leafAt g W (q 0) ω.2.2) (ω.1, ω.2.1)) ω then
        ‖stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ) ω‖ ^ 2 else 0) = _
      rw [(stage_canon H hB' W hφ (q 0) le_rfl).1,
        stage_rec b P F H hB' le_rfl hW φ ρ (q 0) le_rfl,
        ← Equiv.sum_comp eK.symm, Fintype.sum_prod_type]
      rw [sum_eq_single ρ (fun ρ' _ hρ' => by
        refine sum_eq_zero fun x _ => ?_
        simp [recAcc, eK, hρ']) (fun h => (h (mem_univ _)).elim)]
      obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
      obtain ⟨h0, hq', -⟩ := seg_leaf hq hd (blk ρ (g + q 0))
      obtain ⟨a, ha⟩ := eq_done h0 hq'
      show ∑ x : Reg X Y E, (if (F (accOf (leafAt g W (q 0) ρ) x) x && decide (ρ = ρ)) then
        ‖branchSt H g W φ (q 0) ρ x‖ ^ 2 else 0) = _
      have ha' : leafAt g W (q 0) ρ = .done a := ha
      rw [show nodeG (g + q 0) (famAt g W (q 0)) ρ N = .done a from ha, ha']
      simp only [accOf, vRecFrom, decide_true, Bool.and_true, dropB_eq_zero_iff]
      split_ifs with hρ
      · rw [hρ]
      · refine sum_eq_zero fun x _ => ?_
        simp [(stage_canon H hB' W hφ (q 0) le_rfl).2 ρ hρ]
  | r + 1, g, q, W, hW, hB, H, φ, hφ, ρ => by
      have hsum : ∑ i, (q i + 1) = (q 0 + 1) + ∑ i, (Fin.tail q i + 1) :=
        Fin.sum_univ_succ _
      have hB' : g + q 0 < B := by omega
      obtain ⟨hst, hs⟩ := stage_canon H hB' W hφ (q 0) le_rfl
      have hleaf : ∀ ρ, ∃ m c, leafAt g W (q 0) ρ = .call m c ∧
          ∀ d xx, QExact (c d xx) 0 (Fin.tail q) ∧ depth (c d xx) ≤ N := by
        intro ρ
        obtain ⟨hq, hd⟩ := famAt_good g hW (q 0) le_rfl (trunc ρ (g + q 0))
        obtain ⟨h0, hq', hd'⟩ := seg_leaf hq hd (blk ρ (g + q 0))
        obtain ⟨m, c, hmc⟩ := eq_call h0 hq'
        rw [hmc] at hq' hd'
        exact ⟨m, c, hmc, fun d xx => ⟨hq'.2 d xx, (depth_cont_le m c d xx).trans hd'⟩⟩
      obtain ⟨m, c, hmc, -⟩ := hleaf ρ
      show ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        gameProbFrom b P (mapAcc (recAcc F ρ) (build (g + q 0 + 1) (Fin.tail q)
          (fun ρ => contOf (leafAt g W (q 0) ρ) d xx)))
          (if b then Function.update H xx.1 y' else H)
          (projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r) (ω.1, ω.2.1)) d
            (stageA H (q 0) (fun i => (stageU g W i).unitary) (canonK φ)))) = _
      rw [hst, stage_rec b P F H hB' le_rfl hW φ ρ (q 0) le_rfl,
        show nodeG (g + q 0) (famAt g W (q 0)) ρ N = .call m c from hmc]
      simp only [vRecFrom]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => ?_
      congr 2
      refine sum_congr rfl fun y' _ => ?_
      have hp : projMsg (fun ω => msgOf (leafAt g W (q 0) ω.2.2) (Nat.succ_pos r) (ω.1, ω.2.1)) d
          (canonK (branchSt H g W φ (q 0))) = canonK (fun ρ =>
            projMsg (msgOf (leafAt g W (q 0) ρ) (Nat.succ_pos r)) d
              (branchSt H g W φ (q 0) ρ)) := rfl
      rw [hp, build_rec b P F (g + q 0 + 1) (Fin.tail q) _ (fun ρ => ?_) (by omega) _ _ ?_ ρ]
      · rw [leafAt_trunc g W (q 0) ρ (by omega), hmc]
        rfl
      · intro ρ hρ
        funext x
        simp [projMsg, hs ρ hρ]
      · obtain ⟨m, c, hmc, hc⟩ := hleaf ρ
        rw [hmc]
        exact hc d xx

/-- **`Pr_{G_b}[the outcomes of A's intermediate measurements form ρ ∧ F]`**, defined on `A`
alone (`vRecFrom` from position `(0, 0)`): `H ←$ (X → Y)`, initial state `init`. -/
noncomputable def vRec (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    (A : VAdv X Y E M X' r) (init : Reg X Y E → ℂ) (ρ : Recs B N) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, vRecFrom b P F A H init 0 0 ρ

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
lemma mapAcc_cast {E' : Type*} [Fintype E'] [DecidableEq E'] (G : Bool → Reg X Y E' → Bool)
    {r : ℕ} {q q' : Fin (r + 1) → ℕ} (h : q = q') (A : Adv X Y E' M X' r q) :
    mapAcc G (castAdv h A) = castAdv h (mapAcc G A) := by
  subst h; rfl

/-- The record theorem for a fixed function `H`. -/
theorem fact1_record_from (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    (A : VAdv X Y E M X' r) {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (H : X → Y)
    (init : Reg X Y E → ℂ) (ρ : Recs (nSeg q) (depth A)) :
    gameProbFrom b P (mapAcc (recAcc F ρ) (toUnitary A q)) H (initK init) =
      vRecFrom b P F A H init 0 0 ρ := by
  rw [toUnitary, mapAcc_cast, gameProbFrom_cast, initK,
    build_rec b P F 0 q _ (fun _ => ⟨hA, le_rfl⟩) (by simp [nSeg]) H _ (supp_init init) ρ]
  simp [trunc_at_zero, dropB_at_zero]

/-- **Fact 1, the record measured at the end** (`preliminaries.tex`: "This changes neither the
output distribution nor the distribution of the outcome of a computational-basis measurement of
any register that is used only as a control afterwards"): for every record value `ρ` and every
computational-basis predicate `F` of the output bit and the register of `A`, game `b` run with
`toUnitary A q`, whose final measurement is refined to `F ∧ (record = ρ)`, accepts with the
probability that game `b` run with `A` has outcomes `ρ` at its intermediate measurements (in the
slots where `toUnitary` copies them) and `F` at the end. -/
theorem fact1_record (b : Bool) (P : MsgDist M X X') (F : Bool → Reg X Y E → Bool) {r : ℕ}
    (A : VAdv X Y E M X' r) {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q)
    (init : Reg X Y E → ℂ) (ρ : Recs (nSeg q) (depth A)) :
    gameProb b P (mapAcc (recAcc F ρ) (toUnitary A q)) (initK init) = vRec b P F A init ρ := by
  unfold gameProb vRec
  simp_rw [fact1_record_from b P F A hA]

/-- Refining the final measurement by every value of a computational-basis function `key` and
summing gives back the unrefined probability. -/
theorem sum_gameProbFrom_mapAcc {E' κ : Type*} [Fintype E'] [DecidableEq E'] [Fintype κ]
    [DecidableEq κ] (b : Bool) (P : MsgDist M X X')
    (F : Bool → Reg X Y E' → Bool) (key : Reg X Y E' → κ) {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E' M X' r q) (H : X → Y) (ψ : Reg X Y E' → ℂ) :
    ∑ c : κ, gameProbFrom b P (mapAcc (fun a ω => F a ω && decide (key ω = c)) A) H ψ =
      gameProbFrom b P (mapAcc F A) H ψ := by
  induction A generalizing H ψ with
  | done m st acc =>
      simp only [mapAcc, gameProbFrom]
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      simp [ite_and]
  | call m st msg cont ih =>
      simp only [mapAcc, gameProbFrom]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun xx _ => ?_
      rw [← mul_sum, ← mul_sum, sum_comm]
      simp_rw [ih]

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- The identity refinement. -/
theorem mapAcc_id {E' : Type*} [Fintype E'] [DecidableEq E'] {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E' M X' r q) : mapAcc (fun a _ => a) A = A := by
  induction A with
  | done m st acc => rfl
  | call m st msg cont ih => simp only [mapAcc, ih]

/-- Every measurement reached from `V`, at position `(g, k)` (segment `g`, step `k`), has its slot
inside a record with `B` blocks of `N` bits. -/
def SlotsIn (B N : ℕ) : ∀ {r : ℕ}, VAdv X Y E M X' r → ℕ → ℕ → Prop
  | _, .unitary _ n, g, k => SlotsIn B N n g (k + 1)
  | _, .query n, g, _ => SlotsIn B N n (g + 1) 0
  | _, .meas _ c, g, k => g < B ∧ k < N ∧ ∀ o, SlotsIn B N (c o) g (k + 1)
  | _, .call _ c, g, _ => ∀ d xx, SlotsIn B N (c d xx) (g + 1) 0
  | _, .done _, _, _ => True

omit [AddCommGroup Y] [DecidableEq M] in
/-- Under exact query counts, every slot of `A` is inside `Recs (nSeg q) (depth A)`. -/
lemma slotsIn_of {r : ℕ} (V : VAdv X Y E M X' r) :
    ∀ {g k c : ℕ} {q : Fin (r + 1) → ℕ}, QExact V c q → depth V ≤ N → k + depthS V ≤ N →
      g + ∑ i, (q i + 1) ≤ B + c → SlotsIn B N V g k := by
  induction V with
  | unitary U n ih =>
      intro g k c q hq hd hk hB
      simp only [depth, depthS] at hd hk
      exact ih hq (by omega) (by omega) hB
  | query n ih =>
      intro g k c q hq hd _ hB
      simp only [depth] at hd
      exact ih hq (by omega) (by have := depthS_le_depth n; omega) (by omega)
  | meas f c' ih =>
      intro g k c q hq hd hk hB
      have hc := QExact.le (hq false)
      have h0 : q 0 + 1 ≤ ∑ i, (q i + 1) :=
        Finset.single_le_sum (f := fun i => q i + 1) (fun _ _ => Nat.zero_le _) (mem_univ 0)
      simp only [depth, depthS] at hd hk
      refine ⟨by omega, by omega, fun o => ih o (hq o) ?_ ?_ hB⟩
      · cases o
        · have := le_max_left (depth (c' false)) (depth (c' true)); omega
        · have := le_max_right (depth (c' false)) (depth (c' true)); omega
      · cases o
        · have := le_max_left (depthS (c' false)) (depthS (c' true)); omega
        · have := le_max_right (depthS (c' false)) (depthS (c' true)); omega
  | call m c' ih =>
      intro g k c q hq hd _ hB
      have hsum : ∑ i, (q i + 1) = (q 0 + 1) + ∑ i, (Fin.tail q i + 1) := Fin.sum_univ_succ _
      intro d xx
      have hdc := (depth_cont_le m c' d xx).trans hd
      exact ih d xx (hq.2 d xx) hdc (by have := depthS_le_depth (c' d xx); omega)
        (by have := hq.1; omega)
  | done a => intros; trivial

/-- **Regrouping the records by the outcome in slot `(g, k)`**: a function that vanishes when the
slot is set, applied to the slot's value and the record with the slot cleared, sums to the sum
over both outcomes. -/
lemma sum_clrSlot {β : Type*} [AddCommMonoid β] {g k : ℕ} (hg : g < B) (hk : k < N)
    (G : Bool → Recs B N → β) (hG : ∀ o ρ, (blk ρ g).get k = true → G o ρ = 0) :
    ∑ ρ, G ((blk ρ g).get k) (clrSlot ρ g k) = ∑ o, ∑ ρ, G o ρ := by
  rw [sum_setBlk hg]
  simp_rw [sum_setBlk hg (G _)]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  split_ifs with h
  · simp only [clrSlot, blk_setBlk_self _ hg, setBlk_setBlk]
    rw [sum_rec_split k hk]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs with hτ
    · refine sum_congr rfl fun o _ => ?_
      rw [Rec.get_flip_self _ k hk, hτ, Bool.false_xor, Rec.clr_flip, Rec.clr_of_get τ k hτ]
    · symm
      refine sum_eq_zero fun o _ => hG o _ ?_
      rw [blk_setBlk_self _ hg]
      simpa using hτ
  · simp

/-- **The right side sums to the output probability of `A`** (proved on `A` alone, without
`toUnitary`): summing `vRecFrom` over all records gives `vProbFrom`, when every slot is inside
the record. -/
theorem sum_vRecFrom (b : Bool) (P : MsgDist M X X') {r : ℕ} (V : VAdv X Y E M X' r)
    (H : X → Y) (ψ : Reg X Y E → ℂ) (g k : ℕ) (hS : SlotsIn B N V g k) :
    ∑ ρ : Recs B N, vRecFrom b P (fun a _ => a) V H ψ g k ρ = vProbFrom b P V H ψ := by
  induction V generalizing H ψ g k with
  | unitary U n ih => exact ih H _ g (k + 1) hS
  | query n ih => exact ih H _ (g + 1) 0 hS
  | meas f c ih =>
      obtain ⟨hg, hk, hc⟩ := hS
      simp only [vRecFrom, vProbFrom]
      rw [sum_clrSlot hg hk (fun o ρ => vRecFrom b P (fun a _ => a) (c o) H
        (fun x => if f x = o then ψ x else 0) g (k + 1) ρ)
        (fun o ρ h => vRecFrom_passed _ _ _ _ _ _ _ _ _ (Or.inr ⟨k, by omega, h⟩))]
      exact sum_congr rfl fun o _ => ih o H _ g (k + 1) (hc o)
  | call m c ih =>
      simp only [vRecFrom, vProbFrom]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun xx _ => ?_
      rw [← mul_sum, ← mul_sum, sum_comm]
      simp_rw [ih _ _ _ _ _ _ (hS _ _)]
  | done a => simp [vRecFrom, vProbFrom]

/-- Output `1` and record `ρ`. -/
theorem fact1_record_one (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ)
    (ρ : Recs (nSeg q) (depth A)) :
    gameProb b P (mapAcc (fun a ω => a && decide (ω.2.2 = ρ)) (toUnitary A q)) (initK init) =
      vRec b P (fun a _ => a) A init ρ :=
  fact1_record b P (fun a _ => a) A hA init ρ

/-- Output `0` and record `ρ`. -/
theorem fact1_record_zero (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ)
    (ρ : Recs (nSeg q) (depth A)) :
    gameProb b P (mapAcc (fun a ω => !a && decide (ω.2.2 = ρ)) (toUnitary A q)) (initK init) =
      vRec b P (fun a _ => !a) A init ρ :=
  fact1_record b P (fun a _ => !a) A hA init ρ

/-- The marginal: record `ρ`. -/
theorem fact1_record_marg (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ)
    (ρ : Recs (nSeg q) (depth A)) :
    gameProb b P (mapAcc (fun _ ω => decide (ω.2.2 = ρ)) (toUnitary A q)) (initK init) =
      vRec b P (fun _ _ => true) A init ρ :=
  fact1_record b P (fun _ _ => true) A hA init ρ

/-- The left sides summed over the records: the output probability of `toUnitary`. -/
theorem sum_fact1_record_left (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    (q : Fin (r + 1) → ℕ) (init : Reg X Y E → ℂ) :
    ∑ ρ : Recs (nSeg q) (depth A),
        gameProb b P (mapAcc (fun a ω => a && decide (ω.2.2 = ρ)) (toUnitary A q)) (initK init) =
      gameProb b P (toUnitary A q) (initK init) := by
  unfold gameProb
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun H _ => ?_
  have h := sum_gameProbFrom_mapAcc b P (fun a _ => a) (fun ω => ω.2.2) (toUnitary A q) H
    (initK init)
  rw [mapAcc_id] at h
  exact h

/-- The right sides summed over the records (on `A` alone): the output probability of `A`. -/
theorem sum_fact1_record_right (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ) :
    ∑ ρ : Recs (nSeg q) (depth A), vRec b P (fun a _ => a) A init ρ = vProb b P A init := by
  unfold vRec vProb
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun H _ => ?_
  exact sum_vRecFrom b P A H init 0 0
    (slotsIn_of A hA le_rfl (by have := depthS_le_depth A; omega) (by simp [nSeg]))

/-- **Sanity check: summing the target over all records gives back `fact1_game`**. -/
theorem fact1_game_of_record (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {q : Fin (r + 1) → ℕ} (hA : QExact A 0 q) (init : Reg X Y E → ℂ) :
    gameProb b P (toUnitary A q) (initK init) = vProb b P A init := by
  rw [← sum_fact1_record_left, ← sum_fact1_record_right b P A hA]
  exact sum_congr rfl fun ρ _ => fact1_record_one b P A hA init ρ

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- **The slot `toUnitary` writes**: step `k` of segment `g` adds the outcome of the measurement
at the node reached (`mBit`; `false` at a node without measurement) to bit `k` of block `g`; the
other blocks are unchanged (`cpyG_blk_ne`). -/
lemma cpyG_slot {r : ℕ} {g : ℕ} (hg : g < B) (W : Recs B N → VAdv X Y E M X' r) (k : ℕ)
    (ω : Reg X Y (E × Recs B N)) :
    blk (cpyG g W k ω).2.2 g = (blk ω.2.2 g).flip k (mBit (nodeG g W ω.2.2 k) (ω.1, ω.2.1)) :=
  blk_setBlk_self _ hg _

end Record

end

end ShrincsSecurity.ReproNote.Unitary
