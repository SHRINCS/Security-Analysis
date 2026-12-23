module

public import ShrincsSecurity.ReproNote.VariablePaper
public import ShrincsSecurity.ReproNote.Reads

/-!
# Reprogramming note, Lemma `lem:repro-reads`: the note's proof (return queries, `D`, O2H)

Source: `Reprogramming-note/paper/sections/reads.tex` (Definition `def:ghhm-ret` and the proof of
Lemma `lem:repro-reads`: "Encoding", "Fixed schedule", "Simulating the reprogramming", "The
games", "The algorithm `D` and the O2H lemma", Claim `claim:reads-count`, "Proof of
`eq:reads-target`"), version of 2026-12-08.

This file is a second, independent proof of `Reads.lem_repro_reads` (same statement, same
definitions `RAdv`, `retProb`, `RAdv.KBound` of `ReproNote/Reads.lean`) that follows the note's
argument: the experiment `Repro_b^ret` is encoded as a reprogramming game whose stages receive
the returned value from a return query, the stages are rebuilt on the fixed schedule of
`VariablePaper`, and the bound is `O2H.o2h` applied to the algorithm `D` of `GhhmPaper`
(`algD`) for this adversary, with the count of `claim:reads-count`. It does not use the overlap
(fidelity) induction of `Ghhm.lean`, `Variable.lean` and `Reads.lean`.

## Structure (note step ↦ Lean declaration)

* **Encoding** ("the `j`-th call `Reprogram(x₂⁽ʲ⁾)` becomes the message `d_j := x₂⁽ʲ⁾`, which
  describes the uniform distribution `p^j` on `X₁ × {x₂⁽ʲ⁾}`, with empty side information"):
  the message distribution is `Repro.reproDist` (domain `X₁ × X₂`, messages `X₂`, side
  information `Unit`); `enc` (the encoded algorithm, an adversary of `def:ghhm` in the form
  `Variable.VAdv`, whose stage after a call starts with the return query), `liftS`,
  `enc_game`, `encoding` (`Pr[Repro_b^ret(A)] = Pr[G^{ghhm,ret}_b]`).
* **Simulating the reprogramming with the return queries** ("the game copies `v_i` from `𝖷_i`
  into a fresh input register, makes one query to its random oracle with this input register and
  a fresh output register `𝖸''_i` in the state `|0ⁿ⟩`, uncomputes the copy of `v_i`, and gives a
  copy of `𝖸''_i` to `A_i`"): `E2` (the register of `A` with the input register and `𝖸''`),
  `uL`, `uU` (copy and uncompute, exchange with the query registers), `casc` (the measurement of
  `𝖸''`), `uR` (reset of `𝖸''` to `0ⁿ`), `retQ`; `retQ_state`, `return_query` (the return query
  gives `H_b(v_i)`).
* **Fixed schedule** ("we ... reduce to an adversary with a fixed schedule of queries as in the
  proof of `lem:ghhm-variable`"; "the returned values are computed by the game, not by the
  stages, so the schedule of the stages is built as before"): `VariablePaper.toFixed` applied to
  `enc`, `fixed_schedule`.
* **The games `G₀`–`G₃` with return queries**: `G0_ret`, `G1_ret`, `G2_ret`, `G3_ret`.
* **The algorithm `D` and the O2H lemma**: `algDR` (`GhhmPaper.algD` for the fixed-schedule
  encoded adversary, through `VariablePaper.algD'`), `hiding_DR` (`p_b = Pr[1 ← Repro_b^ret]`).
* **Claim `claim:reads-count`**: `nOut` (non-zero table entries outside the points `U_j` of the
  earlier calls), the invariant `JJ` (with `Good0`, `Good1`), `claim_reads_count_step` (one
  step: a real query adds at most one entry, the return query at `v_i ∈ U` none, every other
  step none), `jj_stAt`, `jj_leaf`, and `claim_reads_count` (along the run of `D`: at most `c`
  non-zero entries outside `U_j`, with `c + #{i < j : x₂⁽ⁱ⁾ = x₂⁽ʲ⁾} ≤ q̂_j`, `c` the counter of
  the real queries in `RAdv.KBound`).
* **Proof of `eq:reads-target`**: `card_split` (the union bound split at `U_j`),
  `union_bound_R`, `slot_bound_R`, `oneWay_le_j_R`, `eq_reads_target`
  (`Pr[y_{v_j} ≠ 0ⁿ just before the j-th query of D] ≤ q̂_j / |X₁|`), `oneWay_DR_le`
  (`r ω_b ≤ ∑_j q̂_j / |X₁|`).
* **The lemma**: `lem_repro_reads_paper` (`O2H.o2h` applied to `algDR`; the additive bounds as in
  the proof of `cor:repro-half`).

## Encoding notes and departures from the note

* **Where the return query sits.** `D` is `GhhmPaper.algD` for the fixed-schedule version of
  `enc x₀ A`, so the `i`-th return query is made in the first query slots of the stage `A_i`
  (after the `i`-th query of `D` to the oracle on `W` and the emptying of `𝖱`, before the first
  operation of `A_i`), not as a separate step of `D` between the stages; the operations are the
  note's: the unitary `uL` copies `v_i` into the input register (which holds `x₀`, the note's
  `0^m`; the copy is the transposition `x₀ ↔ v_i`) and exchanges the input register and `𝖸''`
  (which holds `0ⁿ`) with the query registers of `A`; the query; `uU` exchanges back and
  uncomputes the copy. The query is answered like every other query: `Hd ∘ FPO ∘ Hd` in `D`, the
  random oracle after the reprogramming in `G₀` and `G₃`. The fixed schedule turns each of these
  steps into a round with a real or a dummy query slot; the count `claim:reads-count` charges
  only the queries of `A` (the counter of `RAdv.KBound`), not the return queries.
* **The returned value** is measured by `casc` (one binary measurement "`𝖸'' = y`" per `y ∈ Y`;
  the fixed schedule copies the outcomes into the record, which the next message carries, so the
  returned values are part of the record of `D`), and `𝖸''` is then reset to `0ⁿ` (`uR`) instead
  of using a fresh register `𝖸''_i` for every call.
* **`G^{ghhm,ret}_b`** is not a separate definition: it is the game `G^{ghhm}_b` of
  `def:ghhm` (`Variable.vProb` with `Repro.reproDist`) for the encoded adversary `enc x₀ A`,
  whose stage `A_i` starts with the return query, so that it receives `(v_i, H_b(v_i))`
  (`encoding`).
* **The record has the distribution of the reprogramming games** (the paragraph "It remains to
  see that `k_j ≤ q̂_j` on every basis state in the support"): not needed, since the count
  hypothesis `RAdv.KBound` holds on every path of the tree (DEVIATIONS.md §8.5), so
  `k_j ≤ q̂_j` holds for every record, of positive probability or not.
* **Halting and the completing calls** (the hypothesis `|X₂| ≥ R`): not needed, as in
  `Reads.lean` (bounded program trees, every branch makes exactly `R` calls; DEVIATIONS.md
  §8.5).
* The one-way bound per query goes through `p^{j+1}_{max,b}` of `GhhmPaper` (`oneWay_le_j_R`);
  `max_u p_d(u) = 1/|X₁|` for every message (`maxMarg_repro_le`, `Variable.vpMax_le`) gives
  `eq:reads-target`. `x₀` is an arbitrary point of `X₁ × X₂`; `X₂` is non-empty since the
  initial state is a unit vector.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.ReadsPaper

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.GhhmPaper
open ShrincsSecurity.ReproNote.VariablePaper
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.Repro

noncomputable section

/-! ## 1. Encoding, and the return queries -/

section Encoding

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y]

variable (X₁ X₂ Y E) in
/-- The register `E` of `A` together with the registers of the return query: the input register
(`x₀` when empty) and the output register `𝖸''` (`0ⁿ` when empty). -/
abbrev E2 := E × ((X₁ × X₂) × Y)

variable (X₁ X₂ Y E) in
/-- An algorithm of the game `def:ghhm` with domain `X₁ × X₂`, messages `x₂ ∈ X₂` and empty side
information, on the register of `A` and the return-query registers. -/
abbrev VB (r : ℕ) := VAdv (X₁ × X₂) Y (E2 X₁ X₂ Y E) X₂ Unit r

/-- The register of `A` inside the register of the encoded algorithm. -/
def projA (ω : Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) : Reg (X₁ × X₂) Y E := (ω.1, ω.2.1)

/-- The registers as (return-query registers) × (register of `A`). -/
def eA : Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) ≃ ((X₁ × X₂) × Y) × Reg (X₁ × X₂) Y E where
  toFun ω := (ω.2.2, projA ω)
  invFun c := (c.2.1, (c.2.2, c.1))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [AddCommGroup Y] in
lemma eA_symm_apply (c : (X₁ × X₂) × Y) (s : Reg (X₁ × X₂) Y E) :
    (eA (E := E)).symm (c, s) = (s.1, (s.2, c)) := rfl

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [AddCommGroup Y] in
@[simp] lemma projA_mk (s : Reg (X₁ × X₂) Y E) (c : (X₁ × X₂) × Y) :
    projA ((s.1, (s.2, c)) : Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) = s := rfl

/-- A unitary of `A`, on the register of the encoded algorithm (the identity on the return-query
registers). -/
def liftU (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) :
    Matrix.unitaryGroup (Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) ℂ :=
  (UOp.ctrl eA (fun _ => UOp.ofMat U)).unitary

/-- The basis permutation of `uL`: copy `v` into the input register (`x₀ ↔ v`) and exchange the
input register and `𝖸''` with the query registers of `A`. -/
def ldE (x₀ v : X₁ × X₂) :
    Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) ≃ Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) where
  toFun ω := (ω.2.2, (ω.2.1, (Equiv.swap x₀ v ω.1.1, ω.1.2)))
  invFun ω := ((Equiv.swap x₀ v ω.2.2.1, ω.2.2.2), (ω.2.1, ω.1))
  left_inv ω := by simp
  right_inv ω := by simp

/-- The basis permutation of `uR y`: add `y` to `𝖸''`. -/
def rsE (y : Y) :
    Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) ≃ Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) where
  toFun ω := (ω.1, (ω.2.1, (ω.2.2.1, ω.2.2.2 + y)))
  invFun ω := (ω.1, (ω.2.1, (ω.2.2.1, ω.2.2.2 - y)))
  left_inv ω := by simp
  right_inv ω := by simp

/-- **The return query, before the query** ("the game copies `v_i` from `𝖷_i` into a fresh
input register"): copy `v` into the input register and move the input register and `𝖸''` (in
`|0ⁿ⟩`) to the query registers. -/
def uL (x₀ v : X₁ × X₂) : Matrix.unitaryGroup (Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) ℂ :=
  (UOp.perm (ldE x₀ v)).unitary

/-- **The return query, after the query** ("uncomputes the copy of `v_i`"): move the query
registers back and uncompute the copy of `v`. -/
def uU (x₀ v : X₁ × X₂) : Matrix.unitaryGroup (Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) ℂ :=
  (UOp.perm (ldE x₀ v).symm).unitary

/-- The reset of `𝖸''` to `0ⁿ` after its measurement with outcome `y`. -/
def uR (y : Y) : Matrix.unitaryGroup (Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E)) ℂ :=
  (UOp.perm (rsE y)).unitary

variable (Y) in
/-- The values of `𝖸''`. -/
def ylist : List Y := (univ : Finset Y).toList

/-- **The measurement of `𝖸''`** ("The register `𝖸''_i` is used only as a control afterwards, so
measuring it right after the return query changes no output distribution, and the game hands
`A_i` a classical value"): one binary measurement "`𝖸'' = y`" for each `y` of the list, then the
continuation `K y`. -/
def casc {r : ℕ} (K : Y → VB X₁ X₂ Y E r) : List Y → VB X₁ X₂ Y E r
  | [] => K 0
  | y₀ :: ys => .meas (fun ω => decide (ω.2.2.2 = y₀)) (fun o => cond o (K y₀) (casc K ys))

/-- **The `i`-th return query** at the point `v` (the note's `v_i`), followed by the measurement
of `𝖸''` and the continuation on the returned value. -/
def retQ {r : ℕ} (x₀ v : X₁ × X₂) (K : Y → VB X₁ X₂ Y E r) : VB X₁ X₂ Y E r :=
  .unitary (uL x₀ v) (.query (.unitary (uU x₀ v) (casc K (ylist Y))))

/-- **Encoding** ("A query to `O_b` becomes one query to `H`, and the `j`-th call
`Reprogram(x₂⁽ʲ⁾)` becomes the message `d_j := x₂⁽ʲ⁾` ... The game samples the point `v_j` and
returns `(v_j, H_b(v_j))`, from which the encoded adversary reads off `(x₁⁽ʲ⁾, H_b(v_j))`"): the
stage after a call receives the point `v = (x₁, x₂)` from the game, makes the return query at
`v`, resets `𝖸''` and continues with `A` on `(x₂, x₁, H_b(v))`. -/
def enc (x₀ : X₁ × X₂) : ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → VB X₁ X₂ Y E r
  | _, .unitary U n => .unitary (liftU U) (enc x₀ n)
  | _, .query n => .query (enc x₀ n)
  | _, .meas f c => .meas (fun ω => f (projA ω)) (fun o => enc x₀ (c o))
  | _, .call msg c => .call (fun ω => msg (projA ω))
      (fun d xx => retQ x₀ xx.1 (fun y => .unitary (uR y) (enc x₀ (c d xx.1.1 y))))
  | _, .done a => .done (fun ω => a (projA ω))

/-- A state of `A`, with the input register at `x₀` and `𝖸''` at `y`. -/
def liftS (x₀ : X₁ × X₂) (y : Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) → ℂ :=
  fun ω => if ω.2.2 = (x₀, y) then ψ (projA ω) else 0

omit [AddCommGroup Y] in
lemma liftU_liftS (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) (x₀ : X₁ × X₂) (y : Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    (liftU U).1.mulVec (liftS x₀ y ψ) = liftS x₀ y (U.1.mulVec ψ) := by
  funext ω
  rw [liftU, UOp.unitary_mulVec]
  by_cases h : ω.2.2 = (x₀, y)
  · simp [UOp.ctrl, ofMat_apply, liftS, eA, h, projA, mulVec, dotProduct]
  · simp [UOp.ctrl, ofMat_apply, liftS, eA, h, projA]

omit [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype E] [DecidableEq E] in
lemma queryA_liftS (H : X₁ × X₂ → Y) (x₀ : X₁ × X₂) (y : Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    queryA H (liftS x₀ y ψ) = liftS x₀ y (queryA H ψ) := rfl

omit [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] in
lemma projMsg_liftS {M : Type*} [DecidableEq M] (msg : Reg (X₁ × X₂) Y E → M) (d : M)
    (x₀ : X₁ × X₂) (y : Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    projMsg (fun ω => msg (projA ω)) d (liftS x₀ y ψ) = liftS x₀ y (projMsg msg d ψ) := by
  funext ω
  simp only [projMsg, liftS]
  split_ifs <;> simp_all

/-- Copy, query, uncompute: the return-query registers end in `|x₀⟩|H(v)⟩`. -/
lemma retQ_state (x₀ v : X₁ × X₂) (H : X₁ × X₂ → Y) (φ : Reg (X₁ × X₂) Y E → ℂ) :
    (uU x₀ v).1.mulVec (queryA H ((uL x₀ v).1.mulVec (liftS x₀ 0 φ))) = liftS x₀ (H v) φ := by
  funext ω
  obtain ⟨⟨x, y⟩, e, xi, yi⟩ := ω
  simp only [uU, uL, UOp.unitary_mulVec, UOp.perm, queryA, ldE, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, liftS, projA]
  by_cases hx : xi = x₀
  · subst hx
    simp [sub_eq_zero]
  · simp [hx]

lemma uR_liftS (x₀ : X₁ × X₂) (y : Y) (φ : Reg (X₁ × X₂) Y E → ℂ) :
    (uR y).1.mulVec (liftS x₀ y φ) = liftS x₀ 0 φ := by
  funext ω
  simp only [uR, UOp.unitary_mulVec]
  show liftS x₀ y φ (rsE y ω) = _
  simp [rsE, liftS, projA, Prod.ext_iff]

variable [Nonempty X₁]

lemma vProbFrom_casc (b : Bool) {r : ℕ} (K : Y → VB X₁ X₂ Y E r) (H : X₁ × X₂ → Y)
    (g : Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) → ℂ) (y₁ : Y) (hg : ∀ ω, ω.2.2.2 ≠ y₁ → g ω = 0) :
    ∀ ys : List Y, y₁ ∈ ys →
      vProbFrom b (reproDist X₁ X₂) (casc K ys) H g = vProbFrom b (reproDist X₁ X₂) (K y₁) H g
  | [], h => absurd h List.not_mem_nil
  | y₀ :: ys, h => by
      simp only [casc, vProbFrom, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      by_cases hy : y₀ = y₁
      · subst hy
        have h1 : (fun ω => if decide (ω.2.2.2 = y₀) = true then g ω else 0) = g := by
          funext ω
          by_cases h' : ω.2.2.2 = y₀
          · simp [h']
          · simp [h', hg ω h']
        have h2 : (fun ω => if decide (ω.2.2.2 = y₀) = false then g ω else 0) = 0 := by
          funext ω
          by_cases h' : ω.2.2.2 = y₀
          · simp [h']
          · simp [h', hg ω h']
        rw [h1, h2, vProbFrom_zero, add_zero]
      · have h1 : (fun ω => if decide (ω.2.2.2 = y₀) = true then g ω else 0) = 0 := by
          funext ω
          by_cases h' : ω.2.2.2 = y₀
          · simp only [h', decide_true, ite_true, Pi.zero_apply]
            exact hg ω (by rw [h']; exact hy)
          · simp [h']
        have h2 : (fun ω => if decide (ω.2.2.2 = y₀) = false then g ω else 0) = g := by
          funext ω
          by_cases h' : ω.2.2.2 = y₀
          · simp only [h', decide_true, Bool.true_eq_false, ite_false]
            exact (hg ω (by rw [h']; exact hy)).symm
          · simp [h']
        rw [h1, h2, vProbFrom_zero, zero_add]
        exact vProbFrom_casc b K H g y₁ hg ys
          (List.mem_of_ne_of_mem (fun e => hy e.symm) h)

/-- **The return query** ("the `i`-th return query ... is answered like every other query"): in
the game, with the random oracle `H` after the reprogramming, the stage continues on the
returned value `H(v)`. -/
lemma return_query (b : Bool) {r : ℕ} (x₀ v : X₁ × X₂) (K : Y → VB X₁ X₂ Y E r)
    (H : X₁ × X₂ → Y) (φ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (retQ x₀ v K) H (liftS x₀ 0 φ) =
      vProbFrom b (reproDist X₁ X₂) (K (H v)) H (liftS x₀ (H v) φ) := by
  simp only [retQ, vProbFrom]
  rw [retQ_state]
  refine vProbFrom_casc b K H _ (H v) (fun ω hω => ?_) _ (Finset.mem_toList.mpr (mem_univ _))
  simp only [liftS]
  rw [ite_eq_right_iff]
  intro h
  exact absurd (by rw [h]) hω

/-- The encoded algorithm in the game `def:ghhm` with `reproDist` is the experiment
`Repro_b^ret`, from every oracle `H` and state of `A`. -/
lemma enc_game (b : Bool) (x₀ : X₁ × X₂) :
    ∀ {r : ℕ} (V : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (φ : Reg (X₁ × X₂) Y E → ℂ),
      vProbFrom b (reproDist X₁ X₂) (enc x₀ V) H (liftS x₀ 0 φ) = retProbFrom b V H φ
  | _, .unitary U n, H, φ => by
      simp only [enc, vProbFrom, retProbFrom]
      rw [liftU_liftS, enc_game b x₀ n]
  | _, .query n, H, φ => by
      simp only [enc, vProbFrom, retProbFrom]
      rw [queryA_liftS, enc_game b x₀ n]
  | _, .meas f c, H, φ => by
      simp only [enc, vProbFrom, retProbFrom]
      refine sum_congr rfl fun o _ => ?_
      have e : (fun ω => if f (projA ω) = o then liftS x₀ 0 φ ω else 0) =
          liftS x₀ 0 (fun ρ => if f ρ = o then φ ρ else 0) := by
        funext ω
        simp only [liftS]
        split_ifs <;> simp_all
      rw [e, enc_game b x₀ (c o)]
  | _, .call msg c, H, φ => by
      simp only [enc, vProbFrom, retProbFrom]
      refine sum_congr rfl fun d _ => ?_
      rw [projMsg_liftS]
      simp_rw [return_query]
      simp only [vProbFrom, uR_liftS, enc_game b x₀]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun x₁ _ => ?_
      rw [sum_eq_single d]
      · simp [reproDist]
      · intro x₂ _ hx
        simp [reproDist, hx]
      · intro h; exact (h (mem_univ _)).elim
  | _, .done a, H, φ => by
      simp only [enc, vProbFrom, retProbFrom]
      rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
      rw [sum_eq_single (x₀, (0 : Y))]
      · simp only [eA_symm_apply, liftS, projA_mk, ite_true]
      · intro c _ hc
        refine sum_eq_zero fun s _ => ?_
        simp [eA_symm_apply, liftS, hc]
      · intro h; exact (h (mem_univ _)).elim

end Encoding

/-! ## 2. Claim `claim:reads-count` -/

section Count

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y]

open FourierJaeger

/-- The number of non-zero table registers (in the Fourier representation) outside the points `L`
of the calls made so far. -/
def nOut (L : List (X₁ × X₂)) (D : X₁ × X₂ → AddChar Y ℂ) : ℕ :=
  (univ.filter fun u => D u ≠ 0 ∧ u ∉ L).card

omit [Fintype Y] [DecidableEq Y] in
lemma nOut_le_of_agree {L : List (X₁ × X₂)} {D D' : X₁ × X₂ → AddChar Y ℂ} (x : X₁ × X₂)
    (h : ∀ u, u ≠ x → D u = D' u) : nOut L D ≤ nOut L D' + (if x ∈ L then 0 else 1) := by
  unfold nOut
  split_ifs with hx
  · refine card_le_card fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    have hux : u ≠ x := fun e => hu.2 (e ▸ hx)
    exact ⟨h u hux ▸ hu.1, hu.2⟩
  · calc (univ.filter fun u => D u ≠ 0 ∧ u ∉ L).card
        ≤ (insert x (univ.filter fun u => D' u ≠ 0 ∧ u ∉ L)).card := by
          refine card_le_card fun u hu => ?_
          simp only [mem_filter, mem_univ, true_and] at hu
          by_cases hux : u = x
          · rw [hux]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (by simp [← h u hux, hu.1, hu.2])
      _ ≤ _ := card_insert_le _ _

omit [Fintype Y] [DecidableEq Y] in
lemma nOut_mono {L L' : List (X₁ × X₂)} (hL : ∀ u ∈ L, u ∈ L') (D : X₁ × X₂ → AddChar Y ℂ) :
    nOut L' D ≤ nOut L D := by
  refine card_le_card fun u hu => ?_
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, fun h => hu.2 (hL u h)⟩

variable {R : ℕ}

/-- Away from a return query: at most `c` non-zero entries outside `L`, and the input register of
the return query holds `x₀`. -/
def Good0 (x₀ : X₁ × X₂) (c : ℕ) (L : List (X₁ × X₂))
    (w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) : Prop :=
  ∀ q, w q ≠ 0 → nOut L q.2.1 ≤ c ∧ q.1.2.2.1 = x₀

/-- During a return query at `v`: at most `c` non-zero entries outside `L`, and the query input
holds `v`. -/
def Good1 (c : ℕ) (L : List (X₁ × X₂)) (v : X₁ × X₂)
    (w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) : Prop :=
  ∀ q, w q ≠ 0 → nOut L q.2.1 ≤ c ∧ q.1.1.1 = v

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma Good0.sub {x₀ : X₁ × X₂} {c : ℕ} {L : List (X₁ × X₂)}
    {w w' : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ} (h : Good0 x₀ c L w)
    (hs : ∀ q, w' q ≠ 0 → w q ≠ 0) : Good0 x₀ c L w' := fun q hq => h q (hs q hq)

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma Good1.sub {c : ℕ} {L : List (X₁ × X₂)} {v : X₁ × X₂}
    {w w' : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ} (h : Good1 c L v w)
    (hs : ∀ q, w' q ≠ 0 → w q ≠ 0) : Good1 c L v w' := fun q hq => h q (hs q hq)

/-- The continuation after the measurement of `𝖸''`: reset `𝖸''`, continue with `A`. -/
abbrev kont (x₀ : X₁ × X₂) {r : ℕ} (K : Y → RAdv X₁ X₂ Y E r) (y : Y) : VB X₁ X₂ Y E r :=
  .unitary (uR y) (enc x₀ (K y))

/-- **The invariant of `claim:reads-count`** on a node `nd` of a stage of the encoded algorithm
and the state `w` of `D` along a record ("We therefore count the registers at the points
`v_1, …, v_{j-1}` of the earlier calls apart from the others"): for some count `c` of real
queries, the remaining program has the count bound `RAdv.KBound c prev qh` and every basis state
in the support has at most `c` non-zero table entries outside the points `L` of the calls made so
far; away from a return query the input register holds `x₀` (`Good0`), during the return query
at `v ∈ L` the query input holds `v` (`Good1`). The constructors are the node shapes of a stage:
a node of `A` (`jEnc`), the reset of `𝖸''` (`jRst`), the measurement of `𝖸''` (`jCasc`), and the
three steps of the return query (`jPre`, `jQry`, `jUnl`). -/
inductive JJ (x₀ : X₁ × X₂) (L : List (X₁ × X₂)) (prev : List X₂) {r : ℕ} (qh : Fin r → ℕ) :
    VB X₁ X₂ Y E r → (JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) → Prop
  | jEnc (c : ℕ) (V : RAdv X₁ X₂ Y E r) {w} (hK : V.KBound c prev qh) (hw : Good0 x₀ c L w) :
      JJ x₀ L prev qh (enc x₀ V) w
  | jRst (c : ℕ) (y : Y) (V : RAdv X₁ X₂ Y E r) {w} (hK : V.KBound c prev qh)
      (hw : Good0 x₀ c L w) : JJ x₀ L prev qh (.unitary (uR y) (enc x₀ V)) w
  | jCasc (c : ℕ) (K : Y → RAdv X₁ X₂ Y E r) (ys : List Y) {w}
      (hK : ∀ y, (K y).KBound c prev qh) (hw : Good0 x₀ c L w) :
      JJ x₀ L prev qh (casc (kont x₀ K) ys) w
  | jPre (c : ℕ) (v : X₁ × X₂) (K : Y → RAdv X₁ X₂ Y E r) {w} (hv : v ∈ L)
      (hK : ∀ y, (K y).KBound c prev qh) (hw : Good0 x₀ c L w) :
      JJ x₀ L prev qh (retQ x₀ v (kont x₀ K)) w
  | jQry (c : ℕ) (v : X₁ × X₂) (K : Y → RAdv X₁ X₂ Y E r) {w} (hv : v ∈ L)
      (hK : ∀ y, (K y).KBound c prev qh) (hw : Good1 c L v w) :
      JJ x₀ L prev qh (.query (.unitary (uU x₀ v) (casc (kont x₀ K) (ylist Y)))) w
  | jUnl (c : ℕ) (v : X₁ × X₂) (K : Y → RAdv X₁ X₂ Y E r) {w} (hv : v ∈ L)
      (hK : ∀ y, (K y).KBound c prev qh) (hw : Good1 c L v w) :
      JJ x₀ L prev qh (.unitary (uU x₀ v) (casc (kont x₀ K) (ylist Y))) w

/-! ### Support of one step -/

/-- A unitary of `A` does not touch the table or the return-query registers. -/
lemma supp_liftU (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ)
    (w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) (q : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R)
    (hq : apU (UOp.ofMat (liftU U)) w q ≠ 0) :
    ∃ s : Reg (X₁ × X₂) Y E, w ((s.1, (s.2, q.1.2.2)), q.2) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hq
  show (liftU U).1.mulVec (fun ω => w (ω, q.2)) q.1 = 0
  rw [liftU, UOp.unitary_mulVec]
  simp only [UOp.ctrl, ofMat_apply]
  exact sum_eq_zero fun s _ => by rw [mul_eq_zero]; exact Or.inr (hc s)

/-- A basis permutation of the register, on a state of `D`. -/
lemma apU_perm (σ : Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E) ≃ Reg (X₁ × X₂) Y (E2 X₁ X₂ Y E))
    (w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) (q : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R) :
    apU (UOp.ofMat (UOp.perm σ).unitary) w q = w (σ q.1, q.2) := by
  show (UOp.perm σ).unitary.1.mulVec (fun ω => w (ω, q.2)) q.1 = _
  rw [UOp.unitary_mulVec]
  rfl

omit [Fintype X₁] [Fintype X₂] [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- A query `Hd ∘ FPO ∘ Hd` changes only the table register at its input (`sec:prelims:oracles`).
-/
lemma supp_query (w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ)
    (q : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R) (hq : liftQ QB w q ≠ 0) :
    ∃ (χ : AddChar Y ℂ) (y : Y), w (((q.1.1.1, y), q.1.2),
      (Function.update q.2.1 q.1.1.1 (q.2.1 q.1.1.1 * χ), q.2.2)) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hq
  simp only [liftQ, QB]
  exact sum_eq_zero fun χ _ => by
    rw [sum_eq_zero fun y _ => by rw [hc χ y, mul_zero], mul_zero]

omit [Fintype X₁] [Fintype X₂] [Fintype Y] [DecidableEq Y] in
lemma agree_update (D : X₁ × X₂ → AddChar Y ℂ) (x : X₁ × X₂) (χ : AddChar Y ℂ) :
    ∀ u, u ≠ x → D u = Function.update D x χ u := fun u hu => by
  rw [Function.update_of_ne hu]

/-- **Claim `claim:reads-count`, one step** ("it suffices to show that every step maps every
basis state in the support with `N ≤ Q` to a superposition of basis states with `N ≤ Q`"): a
round of the fixed schedule along a record maps the invariant `JJ` to `JJ`. A real query (a query
of `A`) "changes at most one table register, so `N` grows by at most `1` and `Q` by `1`" (the
counter of `RAdv.KBound` grows by `1`); the return query "comes after the `i`-th call, and its
input register holds `v_i`, so it changes at most the register at `v_i`. This register is no
longer counted in `N`"; all other steps "act on no table register". The dummy query slots are
handled by `VariablePaper.stage_canon` (`qok_B`). -/
lemma claim_reads_count_step {x₀ : X₁ × X₂} {L : List (X₁ × X₂)} {prev : List X₂} {r : ℕ}
    {qh : Fin r → ℕ}
    {nd : VB X₁ X₂ Y E r} {w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ}
    (h : JJ x₀ L prev qh nd w) (o : Bool) :
    JJ x₀ L prev qh (adv nd o) (nStep QB nd o w) := by
  cases h with
  | jEnc c V hK hw =>
      cases V with
      | unitary U n =>
          refine JJ.jEnc c n hK ?_
          cases o
          · intro q hq
            obtain ⟨s, hs⟩ := supp_liftU U w q hq
            exact hw ((s.1, (s.2, q.1.2.2)), q.2) hs
          · intro q hq; exact absurd rfl hq
      | query n =>
          refine JJ.jEnc (c + 1) n hK ?_
          cases o
          · intro q hq
            obtain ⟨χ, y, hy⟩ := supp_query w q hq
            obtain ⟨h1, h2⟩ := hw _ hy
            refine ⟨?_, h2⟩
            have e := nOut_le_of_agree (L := L) q.1.1.1
              (agree_update q.2.1 q.1.1.1 (q.2.1 q.1.1.1 * χ))
            simp only at h1
            split_ifs at e <;> omega
          · intro q hq; exact absurd rfl hq
      | meas f cn =>
          refine JJ.jEnc c (cn o) (hK o) (hw.sub fun q hq => ?_)
          simp only [enc, nStep] at hq
          split_ifs at hq
          · exact hq
          · exact absurd rfl hq
      | call msg cn =>
          refine JJ.jEnc c (.call msg cn) hK (hw.sub fun q hq => ?_)
          cases o
          · exact hq
          · exact absurd rfl hq
      | done a =>
          refine JJ.jEnc c (.done a) hK (hw.sub fun q hq => ?_)
          cases o
          · exact hq
          · exact absurd rfl hq
  | jRst c y V hK hw =>
      refine JJ.jEnc c V hK ?_
      cases o
      · intro q hq
        have hq' : w (rsE y q.1, q.2) ≠ 0 := by
          rw [← apU_perm (rsE y) w q]; exact hq
        exact hw (rsE y q.1, q.2) hq'
      · intro q hq; exact absurd rfl hq
  | jCasc c K ys hK hw =>
      cases ys with
      | nil =>
          refine JJ.jEnc c (K 0) (hK 0) ?_
          cases o
          · intro q hq
            have hq' : w (rsE 0 q.1, q.2) ≠ 0 := by
              rw [← apU_perm (rsE 0) w q]; exact hq
            exact hw (rsE 0 q.1, q.2) hq'
          · intro q hq; exact absurd rfl hq
      | cons y₀ ys =>
          have hs : ∀ q, nStep QB (casc (kont x₀ K) (y₀ :: ys)) o w q ≠ 0 → w q ≠ 0 := by
            intro q hq
            simp only [casc, nStep] at hq
            split_ifs at hq
            · exact hq
            · exact absurd rfl hq
          cases o
          · exact JJ.jCasc c K ys hK (hw.sub hs)
          · exact JJ.jRst c y₀ (K y₀) (hK y₀) (hw.sub hs)
  | jPre c v K hv hK hw =>
      refine JJ.jQry c v K hv hK ?_
      cases o
      · intro q hq
        have hq' : w (ldE x₀ v q.1, q.2) ≠ 0 := by
          rw [← apU_perm (ldE x₀ v) w q]; exact hq
        obtain ⟨h1, h2⟩ := hw (ldE x₀ v q.1, q.2) hq'
        refine ⟨h1, ?_⟩
        simp only [ldE, Equiv.coe_fn_mk] at h2
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h2
        exact h2
      · intro q hq; exact absurd rfl hq
  | jQry c v K hv hK hw =>
      refine JJ.jUnl c v K hv hK ?_
      cases o
      · intro q hq
        obtain ⟨χ, y, hy⟩ := supp_query w q hq
        obtain ⟨h1, h2⟩ := hw _ hy
        refine ⟨?_, h2⟩
        have e := nOut_le_of_agree (L := L) q.1.1.1
          (agree_update q.2.1 q.1.1.1 (q.2.1 q.1.1.1 * χ))
        have hx : q.1.1.1 ∈ L := h2 ▸ hv
        simp only [hx, ite_true, add_zero] at e
        exact e.trans h1
      · intro q hq; exact absurd rfl hq
  | jUnl c v K hv hK hw =>
      refine JJ.jCasc c K (ylist Y) hK ?_
      cases o
      · intro q hq
        have hq' : w ((ldE x₀ v).symm q.1, q.2) ≠ 0 := by
          rw [← apU_perm (ldE x₀ v).symm w q]; exact hq
        obtain ⟨h1, h2⟩ := hw ((ldE x₀ v).symm q.1, q.2) hq'
        refine ⟨h1, ?_⟩
        simp only [ldE, Equiv.coe_fn_symm_mk] at h2
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h2
        exact h2
      · intro q hq; exact absurd rfl hq

/-- The invariant holds for the zero state (a branch that does not occur). -/
lemma jj_zero {x₀ : X₁ × X₂} {L : List (X₁ × X₂)} {prev : List X₂} {r : ℕ} {qh : Fin r → ℕ}
    {nd : VB X₁ X₂ Y E r} {w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ}
    (h : JJ x₀ L prev qh nd w) :
    JJ x₀ L prev qh nd (0 : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ) := by
  cases h with
  | jEnc c V hK hw => exact JJ.jEnc c V hK (hw.sub fun q hq => absurd rfl hq)
  | jRst c y V hK hw => exact JJ.jRst c y V hK (hw.sub fun q hq => absurd rfl hq)
  | jCasc c K ys hK hw => exact JJ.jCasc c K ys hK (hw.sub fun q hq => absurd rfl hq)
  | jPre c v K hv hK hw => exact JJ.jPre c v K hv hK (hw.sub fun q hq => absurd rfl hq)
  | jQry c v K hv hK hw => exact JJ.jQry c v K hv hK (hw.sub fun q hq => absurd rfl hq)
  | jUnl c v K hv hK hw => exact JJ.jUnl c v K hv hK (hw.sub fun q hq => absurd rfl hq)

/-- **The count along a record** (`claim:reads-count` within a stage). -/
lemma jj_stAt {x₀ : X₁ × X₂} {L : List (X₁ × X₂)} {prev : List X₂} {r : ℕ} {qh : Fin r → ℕ}
    {N : ℕ} (V : VB X₁ X₂ Y E r) {w₀ : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ}
    (h : JJ x₀ L prev qh V w₀) :
    ∀ (k : ℕ) (ρ : Rec N), JJ x₀ L prev qh (nodeAt V ρ k) (stAt QB V w₀ ρ k)
  | 0, ρ => by
      simp only [nodeAt, stAt]
      split_ifs
      · exact h
      · exact jj_zero h
  | k + 1, ρ => by
      simp only [nodeAt, stAt]
      have := claim_reads_count_step (jj_stAt V h k (ρ.clr k)) (ρ.get k)
      rwa [nodeAt_clr] at this

/-- At the end of a stage (a call), the node is the call of `A` and the invariant holds with the
count bound of that call. -/
lemma jj_leaf {x₀ : X₁ × X₂} {L : List (X₁ × X₂)} {prev : List X₂} {r : ℕ}
    {qh : Fin (r + 1) → ℕ} {nd : VB X₁ X₂ Y E (r + 1)} {w : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) R → ℂ}
    (h : JJ x₀ L prev qh nd w) (hl : IsLeaf nd) :
    ∃ c msg cont, nd = enc x₀ (.call msg cont) ∧ (RAdv.call msg cont).KBound c prev qh ∧
      Good0 x₀ c L w := by
  cases h with
  | jEnc c V hK hw =>
      cases V with
      | call msg cont => exact ⟨c, msg, cont, rfl, hK, hw⟩
      | unitary U n => simp [enc, IsLeaf] at hl
      | query n => simp [enc, IsLeaf] at hl
      | meas f cn => simp [enc, IsLeaf] at hl
  | jRst => simp [IsLeaf] at hl
  | jCasc c K ys hK hw => cases ys <;> simp [casc, IsLeaf] at hl
  | jPre => simp [retQ, IsLeaf] at hl
  | jQry => simp [IsLeaf] at hl
  | jUnl => simp [IsLeaf] at hl

/-- The points of the calls before the call `j` recorded in `h` (`U_j`). -/
def pts {M : Type*} : ∀ {r : ℕ}, Hist M (X₁ × X₂) Unit Y r → ℕ → List (X₁ × X₂)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | _ + 1, h, j + 1 =>
      pts (Fin.tail h) j ++ (match h 0 with
        | some s => [s.2.1.1]
        | none => [])

omit [Fintype Y] [DecidableEq Y] in
/-- The count of one basis state at the input `d`, split at `L`. -/
lemma card_split (L : List (X₁ × X₂)) (D : X₁ × X₂ → AddChar Y ℂ) (d : X₂) :
    (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0).card ≤ nOut L D + (L.map Prod.snd).count d := by
  have hmem : ∀ L' : List (X₁ × X₂),
      (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L').card ≤ (L'.map Prod.snd).count d := by
    intro L'
    induction L' with
    | nil => simp
    | cons a L' ih =>
        rw [List.map_cons, List.count_cons]
        by_cases ha : a.2 = d
        · have hsub : (univ.filter fun x₁ : X₁ => (x₁, d) ∈ a :: L') ⊆
              insert a.1 (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L') := by
            intro x₁ hx
            simp only [mem_filter, mem_univ, true_and, List.mem_cons] at hx
            rcases hx with h | h
            · rw [← h]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
          refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
          simp only [ha, beq_self_eq_true, ↓reduceIte]
          omega
        · have heq : (univ.filter fun x₁ : X₁ => (x₁, d) ∈ a :: L') =
              univ.filter fun x₁ : X₁ => (x₁, d) ∈ L' := by
            refine filter_congr fun x₁ _ => ?_
            simp only [List.mem_cons, or_iff_right_iff_imp]
            intro h
            exact absurd (congrArg Prod.snd h).symm ha
          rw [heq]
          have hb : (a.2 == d) = false := by simpa using ha
          simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ih
  calc (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0).card
      ≤ (univ.filter fun x₁ : X₁ => D (x₁, d) ≠ 0 ∧ (x₁, d) ∉ L).card +
          (univ.filter fun x₁ : X₁ => (x₁, d) ∈ L).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro x₁ hx
        simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
        by_cases h : (x₁, d) ∈ L
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
    _ ≤ nOut L D + (L.map Prod.snd).count d := by
        refine Nat.add_le_add ?_ (hmem L)
        refine card_le_card_of_injOn (fun x₁ => (x₁, d)) ?_ ?_
        · intro x₁ hx
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
          exact hx
        · intro a _ b _ h
          exact congrArg Prod.fst h

/-- `DecidableEq` of the registers of the fixed-schedule adversary (direct, to keep the instance
search small). -/
instance instDecEqEF2 {N : ℕ} : DecidableEq (EF (X₁ × X₂) Y (E2 X₁ X₂ Y E) N) :=
  instDecidableEqProd

/-- **Claim `claim:reads-count`** ("Just before the `j`-th query of `D`, with either oracle, every
basis state in the support has at most `a_j` indices `u ∉ U_j` with `y_u ≠ 0ⁿ`"), with the count
`k_j` of the record: in the run of `D` along the record `h` (the stages of the fixed-schedule
encoded adversary, the projections onto the messages and, for `b = true`, the exchanges `P'`),
every basis state in the support just before the query `j` has at most `c` non-zero table
entries outside the points `U_j = pts h j` of the earlier calls, where `c` is the number of real
queries counted by `RAdv.KBound`, and `c + #{i < j : x₂⁽ⁱ⁾ = x₂⁽ʲ⁾} = k_j ≤ q̂_j`. The statement
is for a sub-tree `V` entered with the points `L` and inputs `prev` of the earlier calls. -/
theorem claim_reads_count (x₀ : X₁ × X₂) (b : Bool) {N : ℕ} :
    ∀ {r : ℕ} (V : VB X₁ X₂ Y E r), depth V ≤ N → ∀ (ℓ : Rec N) (L : List (X₁ × X₂))
      (prev : List X₂) (qh : Fin r → ℕ), L.map Prod.snd = prev →
      ∀ (h : Hist (X₂ × Rec N) (X₁ × X₂) Unit Y r) (j : ℕ) (hj : j < r),
      (∀ i : Fin r, (i : ℕ) < j → ∃ s, h i = some s ∧ s.2.1.1.2 = s.1.1) →
      ∀ (w₀ : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r → ℂ), JJ x₀ L prev qh V w₀ →
      ∀ q, runB (opsTo x₀ b (toFixed N V ℓ) h j) (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0))
        q ≠ 0 → ∀ s, h ⟨j, hj⟩ = some s →
        ∃ c, nOut (pts h j ++ L) q.2.1 ≤ c ∧
          c + ((pts h j ++ L).map Prod.snd).count s.1.1 ≤ qh ⟨j, hj⟩
  | 0, _, _, _, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | r + 1, V, hd, ℓ, L, prev, qh, hL, h, j, hj, hv, w₀, hw, q => by
      have hst : runB (stageOps N (fun i => (stU V ℓ i).unitary))
          (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0)) =
          canon x₀ (fun ρ => stAt QB V w₀ ρ N) := by
        rw [runB_stageOps_eq, stage_canon x₀ (qok_B x₀)]
      rcases j with _ | j
      · intro hq s hs
        simp only [toFixed, opsTo, runB_append, hst, runB_cons, runB_nil] at hq
        simp only [stepB] at hq
        split_ifs at hq with hm
        swap
        · exact absurd rfl hq
        have hs0 : h 0 = some s := hs
        simp only [mreq, hs0, Option.map_some, Option.some.injEq, ite_eq_left_iff,
          reduceCtorEq, imp_false, not_not] at hm
        have hφ : stAt QB V w₀ q.1.2.2 N (q.1.2.1, q.2) ≠ 0 := by
          intro h0; apply hq; simp [canon, h0]
        obtain ⟨c, msg, cont, heq, hK, hG⟩ :=
          jj_leaf (jj_stAt V hw N q.1.2.2) (leaf_nodeAt V hd q.1.2.2)
        have hmsg : msg (projA q.1.2.1) = s.1.1 := by
          have := congrArg Prod.fst hm
          simp only [msgT, heq] at this
          exact this
        have h1 := (hG _ hφ).1
        have h2 := (hK (projA q.1.2.1)).1
        rw [hmsg, ← hL] at h2
        exact ⟨c, by simpa [pts] using h1, by simpa [pts] using h2⟩
      · obtain ⟨⟨⟨d, ℓ'⟩, xx, y⟩, h0, hx2⟩ := hv 0 (Nat.succ_pos j)
        simp only at hx2
        intro hq s hs
        have hops : opsTo x₀ b (toFixed N V ℓ) h (j + 1) = opsTo x₀ b
            (Adv.call N (fun i => (stU V ℓ i).unitary) (msgT V)
              (fun d xx => toFixed N (contOf (nodeAt V d.2 N) d.1 xx) d.2)) h (j + 1) := rfl
        rw [hops] at hq
        simp only [opsTo, h0, runB_append, hst, runB_cons, runB_nil] at hq
        set W : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) (r + 1) → ℂ := runB (exchIf b xx.1) (fun p =>
          if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p else 0)
          with hW
        have hproj : stepB (.proj (mreq x₀ (fun ω => some (msgT V ω)) (some ((d, ℓ'), xx, y)))
            none) (canon x₀ (fun ρ => stAt QB V w₀ ρ N)) =
            canon x₀ (fun ρ => if ρ = ℓ' then (fun p =>
              if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
                else 0) else 0) := by
          funext p
          obtain ⟨⟨qq, o, ρ⟩, s⟩ := p
          simp only [stepB, mreq, msgT, canon, Option.map_some, Option.some.injEq,
            Prod.mk.injEq]
          by_cases hρ : ρ = ℓ'
          · subst hρ
            by_cases hm : msgOf (nodeAt V ρ N) (Nat.succ_pos r) o = d <;> simp [hm]
          · simp [hρ]
        rw [hproj, runB_exchIf_canon] at hq
        have hlift := congrFun (runB_map_lift (q.2.2 0)
          (opsTo x₀ b (toFixed N (contOf (nodeAt V ℓ' N) d xx) ℓ') (Fin.tail h) j)
          (canon x₀ (fun ρ => runB (exchIf b xx.1) (if ρ = ℓ' then (fun p =>
            if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
              else 0) else 0)))) (q.1, q.2.1, Fin.tail q.2.2)
        simp only [Fin.cons_self_tail] at hlift
        have hq2 := hlift ▸ hq
        have hcanon : (fun q' : JB (X₁ × X₂) Y (EF (X₁ × X₂) Y (E2 X₁ X₂ Y E) N) r =>
            canon x₀ (fun ρ => runB (exchIf b xx.1)
            (if ρ = ℓ' then (fun p =>
              if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
                else 0) else 0)) (q'.1, q'.2.1, Fin.cons (q.2.2 0) q'.2.2)) =
            canon x₀ (fun ρ => if ρ = ℓ' then
              (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r =>
                W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) else 0) := by
          funext q'
          simp only [canon, hW]
          by_cases hρ : q'.1.2.2 = ℓ'
          · simp [hρ]
          · simp only [hρ, ite_false]
            unfold exchIf
            cases b <;> simp [runB_cons, runB_nil, stepB]
        have hq3 : runB (opsTo x₀ b (toFixed N (contOf (nodeAt V ℓ' N) d xx) ℓ') (Fin.tail h) j)
            (canon x₀ (fun ρ => if ρ = ℓ' then
              (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r =>
                W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) else 0))
            (q.1, q.2.1, Fin.tail q.2.2) ≠ 0 := by
          convert hq2 using 2
          exact hcanon.symm
        -- the leaf of the stage along `ℓ'`
        obtain ⟨c, msg, cont, heq, hK, hG⟩ :=
          jj_leaf (jj_stAt V hw N ℓ') (leaf_nodeAt V hd ℓ')
        -- a register content with the message `d`
        by_cases hex : ∃ ρ₀, msg ρ₀ = d
        swap
        · exfalso
          push Not at hex
          have hW0 : W = fun _ => 0 := by
            rw [hW]
            have : (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) (r + 1) =>
                if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
                  else 0) = fun _ => 0 := by
              funext p
              rw [heq]
              exact ite_eq_right_iff.mpr fun e => absurd e (hex _)
            rw [this, runB_zero]
          apply hq3
          have hz : canon x₀ (fun ρ => if ρ = ℓ' then
              (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r =>
                W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) else 0) = fun _ => 0 := by
            funext p
            simp only [canon, hW0]
            split_ifs <;> simp
          rw [hz]
          exact congrFun (runB_zero _) _
        obtain ⟨ρ₀, hρ₀⟩ := hex
        have hK' : ∀ y', (cont d xx.1.1 y').KBound c (d :: prev) (Fin.tail qh) := by
          intro y'
          have := (hK ρ₀).2 xx.1.1 y'
          rwa [hρ₀] at this
        -- the invariant at the start of the next stage
        have hGood : Good0 x₀ c (xx.1 :: L)
            (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r =>
              W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) := by
          intro p hp
          simp only [hW] at hp
          unfold exchIf at hp
          cases b
          · simp only [Bool.false_eq_true, ite_false, runB_nil] at hp
            split_ifs at hp
            · obtain ⟨h1, h2⟩ := hG _ hp
              exact ⟨(nOut_mono (fun u hu => List.mem_cons_of_mem _ hu) _).trans h1, h2⟩
            · exact absurd rfl hp
          · simp only [ite_true, runB_cons, runB_nil, stepB] at hp
            split_ifs at hp
            · obtain ⟨h1, h2⟩ := hG _ hp
              refine ⟨?_, h2⟩
              have e := nOut_le_of_agree (L := xx.1 :: L) xx.1
                (agree_update p.2.1 xx.1 (q.2.2 0))
              simp only [List.mem_cons_self, ite_true, add_zero] at e
              refine e.trans ((nOut_mono (fun u hu => List.mem_cons_of_mem _ hu) _).trans ?_)
              simpa [swapT] using h1
            · exact absurd rfl hp
        have hJ' : JJ x₀ (xx.1 :: L) (d :: prev) (Fin.tail qh) (contOf (nodeAt V ℓ' N) d xx)
            (fun p : JB (X₁ × X₂) Y (E2 X₁ X₂ Y E) r =>
              W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) := by
          rw [heq]
          exact JJ.jPre c xx.1 (fun y' => cont d xx.1.1 y') List.mem_cons_self hK' hGood
        have hs' : Fin.tail h ⟨j, by omega⟩ = some s := hs
        obtain ⟨c', h1, h2⟩ := claim_reads_count x₀ b (contOf (nodeAt V ℓ' N) d xx)
          (depth_contOf V hd ℓ' d xx) ℓ' (xx.1 :: L) (d :: prev) (Fin.tail qh)
          (by simp [hL, hx2]) (Fin.tail h) j (by omega)
          (fun i hi => hv i.succ (by simp; omega)) _ hJ' (q.1, q.2.1, Fin.tail q.2.2) hq3 s hs'
        have eq : Fin.tail qh ⟨j, by omega⟩ = qh ⟨j + 1, hj⟩ := rfl
        rw [eq] at h2
        refine ⟨c', ?_, ?_⟩
        · simpa [pts, h0, List.append_assoc] using h1
        · simpa [pts, h0, List.append_assoc] using h2

end Count

/-! ## 3. The fixed schedule, the games `G₀`–`G₃`, the algorithm `D` and the one-way bound -/

section Main

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] [Nonempty X₁]
  {R : ℕ}

open FourierJaeger

omit [DecidableEq E] [AddCommGroup Y] [Nonempty X₁] in
lemma normSq_liftS (x₀ : X₁ × X₂) (y : Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    normSq (liftS x₀ y ψ) = normSq ψ := by
  unfold normSq
  rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type, sum_eq_single (x₀, y)]
  · simp [eA_symm_apply, liftS]
  · intro c _ hc
    refine sum_eq_zero fun s _ => ?_
    simp [eA_symm_apply, liftS, hc]
  · intro h; exact (h (mem_univ _)).elim

/-- **Encoding** ("Hence `Repro_b^ret(A)` is the game `G^{ghhm,ret}_b` of `def:ghhm-ret` for the
encoded adversary, with `r = R`, the same output distribution, the same numbers of queries before
each message, and the same inputs `x₂⁽ʲ⁾ = d_j`"): `Pr[1 ← Repro_b^ret(A)]` is the output
probability of the game `def:ghhm` (messages `x₂`, uniform points on `X₁ × {x₂}`) for the
encoded adversary, whose stages receive `(v_j, H_b(v_j))` through the return query. -/
theorem encoding (b : Bool) (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    retProb b A init = vProb b (reproDist X₁ X₂) (enc x₀ A) (liftS x₀ 0 init) := by
  unfold retProb vProb
  simp only [enc_game]

/-- **The algorithm `D`** ("The algorithm `D` runs the stages of the fixed-schedule adversary,
answers their queries and the return queries with `Hd ∘ FPO ∘ Hd` on the table registers, and,
between the stages `A_{i-1}` and `A_i`, applies `V_i`, writes `(i, v_i, y'_i)` into `𝖱`, makes
its `i`-th query to an in-place oracle on `W`, empties `𝖱`, makes the `i`-th return query, and
gives `v_i` and the returned value to `A_i`"): `GhhmPaper.algD` for the fixed-schedule encoded
adversary (`VariablePaper.algD'` of `enc x₀ A`, from `A`'s initial state with the return-query
registers empty). It makes `R` queries to the oracle on `W`; the return query of the call `i` is
made in the first query slots of the stage `A_i`. -/
noncomputable def algDR (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R) (init : Reg (X₁ × X₂) Y E → ℂ)
    (hinit : normSq init = 1) :
    O2H.Alg (WReg (X₁ × X₂) Y R) (EReg (X₁ × X₂) Y (EF (X₁ × X₂) Y (E2 X₁ X₂ Y E)
      (depth (enc x₀ A))) (X₂ × Rec (depth (enc x₀ A))) Unit R) Unit R :=
  algD' (reproDist X₁ X₂) x₀ (enc x₀ A) (liftS x₀ 0 init) (by rw [normSq_liftS, hinit])

/-- **Fixed schedule** ("These two changes leave the output distribution and the distributions
of the messages unchanged ... The returned values are computed by the game, not by the stages, so
the schedule of the stages is built as before"): the fixed-schedule encoded adversary has the
output probability of `Repro_b^ret(A)` (`VariablePaper.game_fixed`, `encoding`). -/
theorem fixed_schedule (b : Bool) (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    gameProb b (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) = retProb b A init := by
  rw [encoding b x₀]
  unfold gameProb vProb initF
  congr 1
  exact sum_congr rfl fun H _ => game_fixed x₀ b _ _ le_rfl Rec.zero H _

/-- **Game `G₀`** ("`G₀` is `G^{ghhm,ret}_0(A)` with the random oracle simulated by the standard
oracle `StO'` on the truth table of `H` in the registers `𝖧_u`, and with every reprogramming made
by a query to `O_P`. Since `O_P` is the identity, the return query gives `H(v_i) = H_0(v_i)`, and
`Pr[G₀] = Pr[1 ← G^{ghhm,ret}_0(A)]`"). -/
theorem G0_ret (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R) (init : Reg (X₁ × X₂) Y E → ℂ) :
    probGa x₀ false (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) = retProb false A init := by
  rw [G0, fixed_schedule]

/-- **Game `G₁`** ("`G₁` is `G₀` with the table registers initialized to `|0ⁿ⟩` and the Fourier
oracle `Hd ∘ FPO ∘ Hd` in place of `StO'`. `lem:fourier` without reprogramming ... gives
`Pr[G₁] = Pr[G₀]`; the return queries are quantum queries of this algorithm like the others"):
the run of `D` with oracle `O_P` (`GhhmPaper.G1`). -/
theorem G1_ret (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R) (init : Reg (X₁ × X₂) Y E → ℂ)
    (hinit : normSq init = 1) :
    (algDR x₀ A init hinit).acceptProb (permB false) () =
      probGa x₀ false (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) :=
  G1 _ _ _ _ (by rw [normSq_initF, normSq_liftS, hinit])

/-- **Game `G₂`** ("`G₂` is `G₁` with `O_{P'}` in place of `O_P`, so the `i`-th reprogramming
exchanges `𝖧_{v_i}` with `𝖹_i`"): the run of `D` with oracle `O_{P'}` (`GhhmPaper.G2`). -/
theorem G2_ret (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R) (init : Reg (X₁ × X₂) Y E → ℂ)
    (hinit : normSq init = 1) :
    (algDR x₀ A init hinit).acceptProb (permB true) () =
      probGa x₀ true (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) :=
  G2 _ _ _ _ (by rw [normSq_initF, normSq_liftS, hinit])

/-- **Game `G₃`** ("`G₃` is `G^{ghhm,ret}_1(A)`. As in the proof of `thm:ghhm`, `lem:fourier`
turns the exchange of `𝖧_{v_i}` with `𝖹_i` in `G₂` into the reprogramming of `H_1` at `v_i` to a
fresh uniform `y'_i`, and the `i`-th return query, which follows it, then gives
`H_1(v_i) = y'_i` ... So `Pr[G₂] = Pr[G₃]`"): `GhhmPaper.G3` and the fixed schedule. -/
theorem G3_ret (x₀ : X₁ × X₂) (A : RAdv X₁ X₂ Y E R) (init : Reg (X₁ × X₂) Y E → ℂ) :
    probGa x₀ true (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) = retProb true A init := by
  rw [G3, fixed_schedule]

/-- **The hiding probabilities of `D`** ("with oracle `O_P` its run is `G₁`, and with oracle
`O_{P'}` it is `G₂`. So, for the fixed permutations `P₀ := P` and `P₁ := P'` and the empty input,
the hiding probabilities of `D` are `Pr[G₁]` and `Pr[G₂]`"), with `Pr[G₁] = Pr[G₀]` and
`Pr[G₂] = Pr[G₃]`: `p_b = Pr[1 ← Repro_b^ret(A)]`. -/
theorem hiding_DR (x₀ : X₁ × X₂) (b : Bool) (A : RAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) (hinit : normSq init = 1) :
    O2H.hidingProb (algDR x₀ A init hinit) distD b = retProb b A init := by
  unfold O2H.hidingProb
  rw [Fintype.sum_unique]
  have hp : (distD (X := X₁ × X₂) (Y := Y) (r := R)).perm b default = permB b := by
    cases b <;> rfl
  have hμ : (distD (X := X₁ × X₂) (Y := Y) (r := R)).μ default = 1 := rfl
  have hz : (distD (X := X₁ × X₂) (Y := Y) (r := R)).z default = () := rfl
  rw [hμ, hp, hz, one_mul]
  cases b
  · rw [G1_ret, G0_ret]
  · rw [G2_ret, G3_ret]

variable [Nonempty X₂]

omit [DecidableEq X₁] in
/-- `max_u p_{x₂}(u) ≤ 1/|X₁|` for the distribution described by the message `x₂`. -/
lemma maxMarg_repro_le (d : X₂) : (reproDist X₁ X₂).maxMarg d ≤ (Fintype.card X₁ : ℝ)⁻¹ := by
  refine Finset.sup'_le _ _ fun u _ => ?_
  simp only [MsgDist.marg, reproDist, Finset.univ_unique, Finset.sum_singleton]
  split_ifs
  · exact le_rfl
  · positivity

omit [DecidableEq X₁] in
/-- `max_u p_d(u) ≥ 1/|X₁|` for the messages `(x₂, ℓ)` of the fixed-schedule adversary. -/
lemma maxMarg_extP_ge {N : ℕ} (d : X₂ × Rec N) :
    (Fintype.card X₁ : ℝ)⁻¹ ≤ (extP (reproDist X₁ X₂) N).maxMarg d := by
  obtain ⟨x₁⟩ := (inferInstance : Nonempty X₁)
  refine le_trans ?_ (Finset.le_sup' (f := (extP (reproDist X₁ X₂) N).marg d)
    (mem_univ (x₁, d.1)))
  simp [MsgDist.marg, extP, reproDist]

omit [DecidableEq X₁] [Nonempty X₂] in
/-- The average over the point `v_j`, uniform on `X₁ × {x₂}`. -/
lemma sum_p_extP {N : ℕ} (d : X₂ × Rec N) (F : X₁ × X₂ → ℝ) :
    ∑ xx : (X₁ × X₂) × Unit, (extP (reproDist X₁ X₂) N).p d xx * F xx.1 =
      (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ : X₁, F (x₁, d.1) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [sum_eq_single d.1]
  · simp [extP, reproDist]
  · intro x₂ _ hx
    simp [extP, reproDist, hx]
  · intro h; exact (h (mem_univ _)).elim

omit [DecidableEq Y] in
/-- The union bound over `T(c)` for the outcomes `c` with at most `n` non-zero entries at the
points `(x₁, x₂⁽ʲ⁾)`, weighted by the distribution of `v_j` ("given the contents of the registers
other than `𝖷_j 𝖸'_j` and `𝖱`, the point `v_j` is sampled from `p_{d_j}`"). -/
lemma union_bound_R {N : ℕ} (d : X₂ × Rec N) {E' : Type*} [Fintype E'] [DecidableEq E']
    {R' : ℕ} (n : ℕ) (φ : JB (X₁ × X₂) Y E' R' → ℂ)
    (hφ : ∀ w, φ w ≠ 0 → (univ.filter fun x₁ : X₁ => w.2.1 (x₁, d.1) ≠ 0).card ≤ n) :
    ∑ xx : (X₁ × X₂) × Unit, (extP (reproDist X₁ X₂) N).p d xx *
        ∑ w : JB (X₁ × X₂) Y E' R', (if w.2.1 xx.1 ≠ 0 then ‖φ w‖ ^ 2 else 0) ≤
      n * (extP (reproDist X₁ X₂) N).maxMarg d * normSq φ := by
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold normSq
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : φ w = 0
  · simp [hw]
  rw [sum_p_extP d (fun x => if w.2.1 x ≠ 0 then ‖φ w‖ ^ 2 else 0)]
  have hc : ∑ x₁ : X₁, (if w.2.1 (x₁, d.1) ≠ 0 then ‖φ w‖ ^ 2 else 0) =
      (univ.filter fun x₁ : X₁ => w.2.1 (x₁, d.1) ≠ 0).card * ‖φ w‖ ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hc]
  have hn : ((univ.filter fun x₁ : X₁ => w.2.1 (x₁, d.1) ≠ 0).card : ℝ) ≤ n := by
    exact_mod_cast hφ w hw
  have hm := maxMarg_extP_ge (X₁ := X₁) d
  have h0 : (0 : ℝ) ≤ (Fintype.card X₁ : ℝ)⁻¹ := by positivity
  calc (Fintype.card X₁ : ℝ)⁻¹ *
        (((univ.filter fun x₁ : X₁ => w.2.1 (x₁, d.1) ≠ 0).card : ℝ) * ‖φ w‖ ^ 2)
      ≤ (Fintype.card X₁ : ℝ)⁻¹ * ((n : ℝ) * ‖φ w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) h0
    _ ≤ (extP (reproDist X₁ X₂) N).maxMarg d * ((n : ℝ) * ‖φ w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

omit [DecidableEq Y] in
/-- The union bound for one record slot, averaged over the sampled point and `y'` (the branch does
not depend on them). -/
lemma slot_bound_R {N : ℕ} (d : X₂ × Rec N) {E' : Type*} [Fintype E'] [DecidableEq E']
    {R' : ℕ} (W : ℝ) (hW : 0 ≤ W) (n : ℕ) (Φ : ((X₁ × X₂) × Unit) × Y → JB (X₁ × X₂) Y E' R' → ℂ)
    (hconst : ∀ t t', Φ t = Φ t')
    (hsupp : W ≠ 0 → ∀ t w, Φ t w ≠ 0 →
      (univ.filter fun x₁ : X₁ => w.2.1 (x₁, d.1) ≠ 0).card ≤ n) :
    ∑ xx : (X₁ × X₂) × Unit, ∑ y : Y,
        ((extP (reproDist X₁ X₂) N).p d xx / Fintype.card Y * W) *
        ∑ w : JB (X₁ × X₂) Y E' R', (if w.2.1 xx.1 ≠ 0 then ‖Φ (xx, y) w‖ ^ 2 else 0) ≤
      ∑ xx : (X₁ × X₂) × Unit, ∑ y : Y, (n : ℝ) *
        (((extP (reproDist X₁ X₂) N).p d xx / Fintype.card Y * W) *
          (extP (reproDist X₁ X₂) N).maxMarg d * normSq (Φ (xx, y))) := by
  set P := extP (reproDist X₁ X₂) N
  obtain ⟨x₁⟩ := (inferInstance : Nonempty X₁)
  obtain ⟨y₁⟩ := (inferInstance : Nonempty Y)
  set t₁ : ((X₁ × X₂) × Unit) × Y := (((x₁, d.1), ()), y₁)
  by_cases hW0 : W = 0
  · simp [hW0]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [fun t => hconst t t₁]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hub := union_bound_R d n (Φ t₁) (hsupp hW0 t₁)
  have e1 : ∀ xx : (X₁ × X₂) × Unit, (Fintype.card Y : ℝ) * ((P.p d xx / Fintype.card Y * W) *
      ∑ w : JB (X₁ × X₂) Y E' R', (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)) =
      W * (P.p d xx * ∑ w : JB (X₁ × X₂) Y E' R',
        (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)) := by
    intro xx; field_simp
  have e2 : ∀ xx : (X₁ × X₂) × Unit, (Fintype.card Y : ℝ) * ((n : ℝ) *
      ((P.p d xx / Fintype.card Y * W) * P.maxMarg d * normSq (Φ t₁))) =
      P.p d xx * (n * W * P.maxMarg d * normSq (Φ t₁)) := by
    intro xx; field_simp
  simp_rw [e1, e2, ← mul_sum, ← sum_mul, P.sum_p d, one_mul]
  calc W * ∑ xx : (X₁ × X₂) × Unit, P.p d xx *
        ∑ w : JB (X₁ × X₂) Y E' R', (if w.2.1 xx.1 ≠ 0 then ‖Φ t₁ w‖ ^ 2 else 0)
      ≤ W * (n * P.maxMarg d * normSq (Φ t₁)) := mul_le_mul_of_nonneg_left hub hW
    _ = _ := by ring

omit [Fintype Y] [Fintype E] [DecidableEq E] [Nonempty X₁] [Nonempty X₂] in
/-- The invariant at the start of `D`: all table registers hold `0ⁿ`, no query has been made,
and the return-query registers are empty. -/
lemma good0_init (x₀ : X₁ × X₂) (init : Reg (X₁ × X₂) Y E → ℂ) :
    Good0 x₀ 0 [] (deltaB0 (R := R) (w0 (liftS x₀ 0 init))) := by
  intro q hq
  rw [deltaB0_w0] at hq
  by_cases h : q.2 = 0
  · simp only [h, ite_true, liftS] at hq
    split_ifs at hq with h2
    · refine ⟨?_, by rw [h2]⟩
      rw [show q.2.1 = 0 from congrArg Prod.fst h]
      simp [nOut]
    · exact absurd rfl hq
  · exact absurd (by simp [h]) hq

/-- **The one-way probability of the query `j` of `D`** ("By `claim:ghhm-count`, just before the
`j`-th query of `D` every basis state in the support has `𝖱 = (j, v_j, y'_j)` and `z_j = 0ⁿ`, so
`P(w) ≠ P'(w)` if and only if `y_{v_j} ≠ 0ⁿ`", then the union bound split at `U_j` with
`claim:reads-count`): at most `q̂_j · p^{j+1}_{max,b}`. -/
theorem oneWay_le_j_R (x₀ : X₁ × X₂) (b : Bool) (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hk : A.KBound 0 [] qh) (init : Reg (X₁ × X₂) Y E → ℂ) (j : Fin R) :
    O2H.diffMass (Equiv.refl _) permP' (PsiD (extP (reproDist X₁ X₂) (depth (enc x₀ A))) x₀ b
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) j) ≤
      qh j * pMax b (extP (reproDist X₁ X₂) (depth (enc x₀ A)))
        (toFixed (depth (enc x₀ A)) (enc x₀ A) Rec.zero)
        (initF x₀ (depth (enc x₀ A)) (liftS x₀ 0 init)) j := by
  set N := depth (enc x₀ A)
  set P' := extP (reproDist X₁ X₂) N
  set A' := toFixed N (enc x₀ A) Rec.zero
  set init' := initF x₀ N (liftS x₀ 0 init)
  rw [diffMass_PsiD, pMax_eq x₀ b P' A' init' j, mul_sum]
  calc ∑ h : Hist (X₂ × Rec N) (X₁ × X₂) Unit Y R, wtH P' (j + 1) h *
        ∑ w : JB (X₁ × X₂) Y (EF (X₁ × X₂) Y (E2 X₁ X₂ Y E) N) R,
        (if (Rof x₀ j (h j), w.2) ≠ permP' (Rof x₀ j (h j), w.2) then
          ‖phiB x₀ b A' init' h j w‖ ^ 2 else 0)
      ≤ ∑ h : Hist (X₂ × Rec N) (X₁ × X₂) Unit Y R, wtH P' (j + 1) h *
        ∑ w : JB (X₁ × X₂) Y (EF (X₁ × X₂) Y (E2 X₁ X₂ Y E) N) R,
        (if w.2.1 (xOf x₀ (h j)) ≠ 0 then ‖phiB x₀ b A' init' h j w‖ ^ 2 else 0) := by
        refine sum_le_sum fun h _ => ?_
        by_cases hw : wtH P' (j + 1) h = 0
        · simp [hw]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (wtH_nonneg _ _ _)
        have hv := valid_of_wtH hw
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hv j (Nat.lt_succ_self _))
        by_cases hφ : phiB x₀ b A' init' h j w = 0
        · simp [hφ]
        have hz := (claim_ghhm_count x₀ b A' init' h j j.2 (fun i hi => hv i (by omega)) w
          hφ).2 j le_rfl
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso
          rw [hs] at h1
          exact ne_permP' x₀ j s w.2 h1 (by rw [hz]; simpa [hs, xOf] using h2)
        · exact sq_nonneg _
        · exact le_rfl
    _ ≤ _ := by
        rw [← Fintype.sum_equiv (splitE j).symm _ _ (fun _ => rfl),
          ← Fintype.sum_equiv (splitE j).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Fintype.sum_prod_type, sum_comm,
          sum_comm (s := (univ : Finset (Slot (X₂ × Rec N) (X₁ × X₂) Unit Y)))]
        refine sum_le_sum fun g _ => ?_
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [wtH_splitE, splitE_symm_self, wt_lt_none P' (Nat.lt_succ_self j),
          wt_lt_some P' (Nat.lt_succ_self j), zero_mul, mul_zero, zero_add]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine sum_le_sum fun d _ => ?_
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp only [xOf, fOf, outP_true]
        refine slot_bound_R d (∏ k : {k // k ≠ j}, wt P' (j + 1) k (g k))
          (prod_nonneg fun k _ => wt_nonneg _ _ _ _) _
          (fun t => phiB x₀ b A' init' ((splitE j).symm (some (d, t), g)) j) ?_ ?_
        · intro t t'
          unfold phiB
          rw [opsTo_congr x₀ b A' _ ((splitE j).symm (some (d, t'), g)) j
            (fun i hi => by
              have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
              rw [splitE_symm_ne _ _ _ i hij, splitE_symm_ne _ _ _ i hij])
            (fun i hi => by
              have hij : i = j := Fin.ext hi
              subst hij
              rw [splitE_symm_self, splitE_symm_self]; rfl)]
        · intro hW t w hφ
          -- **Proof of `eq:reads-target`.** The earlier slots are written, with the point on
          -- the input of the call.
          have hv : ∀ i : Fin R, (i : ℕ) < j → ∃ s,
              (splitE j).symm (some (d, t), g) i = some s ∧ s.2.1.1.2 = s.1.1 := by
            intro i hi
            have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
            rw [splitE_symm_ne _ _ _ i hij]
            have hne : wt P' (j + 1) i (g ⟨i, hij⟩) ≠ 0 :=
              (prod_ne_zero_iff.mp hW) ⟨i, hij⟩ (mem_univ _)
            cases hg : g ⟨i, hij⟩ with
            | none =>
                rw [hg] at hne
                exact absurd (wt_lt_none P' (by omega)) hne
            | some s =>
                refine ⟨s, rfl, ?_⟩
                rw [hg, wt_lt_some P' (by omega)] at hne
                by_contra hc
                apply hne
                simp [P', extP, reproDist, hc]
          have hs : (splitE j).symm (some (d, t), g) ⟨j, j.2⟩ = some (d, t) :=
            splitE_symm_self _ _ _
          have hφ' := hφ
          unfold phiB at hφ'
          rw [deltaB0_initF] at hφ'
          obtain ⟨c, h1, h2⟩ := claim_reads_count x₀ b (enc x₀ A) le_rfl Rec.zero [] [] qh rfl
            _ j j.2 hv _ (JJ.jEnc 0 A hk (good0_init x₀ init)) w hφ' (d, t) hs
          -- The union bound split at `U_j`: `a_j + #{i < j : x₂⁽ⁱ⁾ = x₂⁽ʲ⁾} = k_j ≤ q̂_j`.
          have h3 := card_split (pts ((splitE j).symm (some (d, t), g)) j ++ []) w.2.1 d.1
          simp only [Fin.eta] at h2
          omega

/-- **`eq:reads-target`** ("`Pr[y_{v_j} ≠ 0ⁿ just before the j-th query of D] ≤ q̂_j/|X₁|`",
in both runs and for every `j`): the probability that measuring `W` just before the query `j` of
`D` gives `w` with `P(w) ≠ P'(w)` is at most `q̂_j / |X₁|`. -/
theorem eq_reads_target (x₀ : X₁ × X₂) (b : Bool) (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hk : A.KBound 0 [] qh) (init : Reg (X₁ × X₂) Y E → ℂ) (hinit : normSq init = 1)
    (j : Fin R) :
    O2H.diffMass (Equiv.refl _) permP' ((algDR x₀ A init hinit).stateAt (permB b) () j) ≤
      qh j / Fintype.card X₁ := by
  have hinit' : normSq (liftS x₀ 0 init) = 1 := by rw [normSq_liftS, hinit]
  unfold algDR algD'
  rw [stateAt_eq _ x₀ b _ _ _ j j.2.le, dite_eq_left j.2]
  refine (oneWay_le_j_R x₀ b A hk init j).trans ?_
  rw [pMax_fixed, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (vpMax_le b _ _ hinit' (by positivity) maxMarg_repro_le j) (Nat.cast_nonneg _)

/-- **The one-way probabilities of `D`** ("then `ω_b ≤ ∑_j q̂_j/(r|X₁|)`"):
`r ω_b ≤ ∑ⱼ q̂ⱼ / |X₁|`. -/
theorem oneWay_DR_le (x₀ : X₁ × X₂) (b : Bool) (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hk : A.KBound 0 [] qh) (init : Reg (X₁ × X₂) Y E → ℂ) (hinit : normSq init = 1) :
    (R : ℝ) * O2H.oneWayProb (algDR x₀ A init hinit) distD b ≤
      (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by
  unfold O2H.oneWayProb O2H.oneWayProbAt
  rw [Fintype.sum_unique]
  have hμ : (distD (X := X₁ × X₂) (Y := Y) (r := R)).μ default = 1 := rfl
  have h0 : (distD (X := X₁ × X₂) (Y := Y) (r := R)).P₀ default = Equiv.refl _ := rfl
  have h1 : (distD (X := X₁ × X₂) (Y := Y) (r := R)).P₁ default = permP' := rfl
  have hz : (distD (X := X₁ × X₂) (Y := Y) (r := R)).z default = () := rfl
  have hP : (if b then (permP' : Equiv.Perm (WReg (X₁ × X₂) Y R)) else Equiv.refl _) =
      permB b := rfl
  rw [hμ, h0, h1, hz, one_mul, hP]
  have hS : ∑ i : Fin R, O2H.diffMass (Equiv.refl _) permP'
      ((algDR x₀ A init hinit).stateAt (permB b) () i) ≤
        (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by
    rw [sum_div]
    exact sum_le_sum fun i _ => eq_reads_target x₀ b A hk init hinit i
  rcases Nat.eq_zero_or_pos R with hr | hr
  · subst hr
    simp only [Nat.cast_zero, zero_mul]
    exact le_trans (by simp) hS
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]
    exact hS

end Main

/-! ## 4. The lemma -/

section Lemma

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [AddCommGroup Y] {R : ℕ}

/-- **Lemma `lem:repro-reads` (reads at other inputs are free), the note's proof.** If
`k_j ≤ q̂_j` on every path, then for `e ∈ {1/2, 1}`
`|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`, and
`Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 ∑ⱼ q̂ⱼ / |X₁|`, also with the experiments exchanged. The
bound is `O2H.o2h` applied to the algorithm `D` (`algDR`), whose hiding probabilities are
`Pr[1 ← Repro_b^ret(A)]` (`hiding_DR`) and whose one-way probabilities satisfy
`r ω_b ≤ ∑ⱼ q̂ⱼ / |X₁|` (`oneWay_DR_le`, from `claim:reads-count` and `eq:reads-target`); "the
second bound follows from the first with `e = 1/2` as in the proof of `cor:repro-half`". -/
theorem lem_repro_reads_paper [Nonempty X₁] (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hk : A.KBound 0 [] qh) {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    retProb false A init ≤
        2 * retProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      retProb true A init ≤
        2 * retProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  classical
  -- `X₂` is non-empty: the register of `A` carries a unit vector.
  have : Nonempty X₂ := by
    obtain ⟨ω, -, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show normSq init ≠ 0 by rw [hinit]; exact one_ne_zero)
    exact ⟨ω.1.1.2⟩
  set x₀ : X₁ × X₂ := Classical.arbitrary _
  have hS0 : 0 ≤ (∑ j, (qh j : ℝ)) / Fintype.card X₁ := by positivity
  -- Theorem `thm:o2h` applied to `D` with `q = R`.
  obtain ⟨h1, h2⟩ := O2H.o2h (algDR x₀ A init hinit) distD
  rw [hiding_DR, hiding_DR] at h1 h2
  have hw : ∀ b, Real.sqrt (R * O2H.oneWayProb (algDR x₀ A init hinit) distD b) ≤
      Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) :=
    fun b => Real.sqrt_le_sqrt (oneWay_DR_le x₀ b A hk init hinit)
  have hle := add_le_add (hw false) (hw true)
  have hA : |Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
      2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by linarith
  -- The additive bounds, as in the proof of `cor:repro-half`.
  have hp : ∀ b, 0 ≤ retProb b A init := fun b => by
    rw [← hiding_DR x₀ b A init hinit]
    unfold O2H.hidingProb O2H.Alg.acceptProb normSq
    exact sum_nonneg fun t _ => mul_nonneg (distD.μ_nonneg t)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hp₀ := hp false
  have hp₁ := hp true
  have hsq : 2 * (2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ^ 2 =
      8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
    rw [mul_pow, Real.sq_sqrt hS0]
    ring
  refine ⟨⟨hA, by linarith⟩, ?_, ?_⟩
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₀ hp₁ hA
    linarith
  · have h' := Undetectability.ReproHalf.le_two_mul_add_of_abs_sqrt_sub_le hp₁ hp₀
      ((abs_sub_comm _ _).trans_le hA)
    linarith

/-- The statement is that of `Reads.lem_repro_reads`. -/
example [Nonempty X₁] (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    type_of% (Reads.lem_repro_reads A hk hinit) := lem_repro_reads_paper A hk hinit

end Lemma

end

end ShrincsSecurity.ReproNote.ReadsPaper
