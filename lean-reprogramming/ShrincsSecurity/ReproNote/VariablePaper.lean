module

public import ShrincsSecurity.ReproNote.GhhmPaper
public import ShrincsSecurity.ReproNote.Variable

/-!
# Reprogramming note, Lemma `lem:ghhm-variable`: the note's proof (fixed schedule, dummy queries)

Source: `Reprogramming-note/paper/sections/application.tex` (proof of `lem:ghhm-variable`:
"Fixed numbers of queries", "Dummy queries are free") and `ghhm.tex` (proof of `thm:ghhm`),
version of 2026-12-08.

This file is a second, independent proof of `Variable.lem_ghhm_variable` (same statement, same
definitions `VAdv`, `vProb`, `vpMax`, `vSigma`, `VAdv.QBound` of `ReproNote/Variable.lean`) that
follows the note's argument: every stage of the adversary is rebuilt to follow one fixed schedule
of rounds, and the proof of `thm:ghhm` of `GhhmPaper` (the algorithm `D`, `O2H.o2h`) is run on the
rebuilt adversary, with the count of `claim:ghhm-count` taken over the real queries. It does not
use the overlap induction of `Ghhm.lean` and `Variable.lean`.

## Structure (note step ↦ Lean declaration)

* **The record** ("We replace every measurement by a copy of its outcome into a fresh register
  ... the *record*; the record is written once and afterwards used only as a control"): `Rec N`
  (slot `k` holds the outcome copied in round `k`), `Rec.flip` (the copy), `nodeAt` (the node of
  the original stage reached after `k` rounds along a record), `nodeAt_congr` (it depends only on
  the earlier slots), `realQ` (the real queries recorded in the first `k` rounds).
* **Fixed numbers of queries** ("The new stage alternates between a *unitary slot* ... and a
  *query slot* ...; a unitary slot followed by a query slot is a *round*"): `EF` (the registers:
  `𝖰` is the query pair of the adversary's register, then the register of `A` and the record),
  `nodeOp`, `blkOp`, `copyOp`, `postOp`, `rstOp`, `prepOp`, `stU` (the record-controlled unitary
  slots, built with `GhhmPaper.UOp`), `toFixed` (the fixed-schedule adversary, an `Adv` of
  `def:ghhm` with `q_i = N`, `qN`), `depth` and `leaf_nodeAt` ("`T` rounds hold all steps of the
  stage in every execution", with `N = depth A`).
* **One round, one stage** (the table `tab:round`): `round_canon` (a real query exchanges the query
  registers with `𝖰`, queries and exchanges back; a dummy query leaves `𝖰 = |x₀⟩|+⟩` unchanged),
  `stage_canon` (after the `N` rounds the branch of every record is the original stage along the
  recorded outcomes, `stAt`); both generic in the oracle (`QOK`).
* **The output probability and the messages do not change**: `game_fixed`, `msg_fixed` (with
  `stageA_fixed` for the random oracle `QA`, and `path_sum`: the measurements of `A` as sums over
  the records).
* **Dummy queries are free**: `qok_A`, `qok_B` (in the Fourier representation `Hd ∘ FPO ∘ Hd` adds
  the trivial character to the table, so a dummy query changes no register `𝖧_u`),
  `suppInv_nStep` and `suppInv_stAt` (a round adds a non-zero table entry only for a real query),
  `count_fixed` and `claim_count_real` (`claim:ghhm-count` with the real queries, at most `qh j`
  by `VAdv.QBound` along the path of the record, `qBound_nodeAt`).
* **The rest of the proof of `thm:ghhm`**: `algD'` (`GhhmPaper.algD` for `toFixed`), `hiding_D'`
  (`p_b = Pr[1 ← G^{ghhm}_b(A)]`), `pMax_fixed`, `oneWay_le_j'`, `oneWay_D'_le` (`r ω_b ≤ Σ_b`),
  and `lem_ghhm_variable_paper` (`O2H.o2h` applied to `D'`).

## Encoding notes and departures from the note

* The message of a fixed-schedule stage is `(d, ℓ)`: the original message together with the
  record `ℓ` of the stage, measured with it; the game ignores `ℓ` (`extP`: `p_{(d, ℓ)} = p_d`, so
  every `p^j_{max,b}` is unchanged, `pMax_fixed`). The next stage receives `ℓ` classically, resets
  the record register (`rstOp`) and continues with the original stage reached along `ℓ`. The note
  keeps the record of every stage and uses it as a control; here the records of the earlier
  stages are classical in `D` (part of its message records `𝖣ᵢ`), and measuring a register that
  is used only as a control changes no output distribution (`game_fixed`, `msg_fixed`).
* All stages have the same number `N = depth A` of rounds, `depth A` the largest number of
  unitary, query and measurement nodes on a path of the tree; round `k` processes one node of the
  original stage along the record, and the unitary slot `k` is the exchange back of round `k - 1`
  followed by the operation of round `k` (`stU`).
* `𝖰 = |x₀⟩|+⟩` is part of the initial state (`initF`) instead of being prepared by the first
  stage; `x₀` is an arbitrary point of `X` (the note's `0^m`) and `|+⟩` the uniform
  superposition over `Y`.
* As in `Variable.lean` (DEVIATIONS.md §8): bounded program trees (the note's "Halting" step is
  not formalised) and the query bound on every path of the tree.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.VariablePaper

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.GhhmPaper

noncomputable section

/-! ## 1. The record of a stage -/

section Rec

/-- The record of a stage: the copied outcome of the measurement of round `k` in slot `k`
(`false` for a round without measurement). -/
abbrev Rec (N : ℕ) := Fin N → Bool

variable {N : ℕ}

/-- The empty record. -/
def Rec.zero : Rec N := fun _ => false

/-- Slot `k` of a record (`false` after the end of the schedule). -/
def Rec.get (ρ : Rec N) (k : ℕ) : Bool := if h : k < N then ρ ⟨k, h⟩ else false

/-- The record with slot `k` cleared. -/
def Rec.clr (ρ : Rec N) (k : ℕ) : Rec N := fun t => if (t : ℕ) = k then false else ρ t

/-- The record with `c` added (XOR) to slot `k`: the copy of an outcome `c` into slot `k`. -/
def Rec.flip (ρ : Rec N) (k : ℕ) (c : Bool) : Rec N :=
  fun t => if (t : ℕ) = k then Bool.xor (ρ t) c else ρ t

/-- The slotwise XOR of two records. -/
def Rec.xor (ρ ℓ : Rec N) : Rec N := fun t => Bool.xor (ρ t) (ℓ t)

lemma Rec.get_clr (ρ : Rec N) (k t : ℕ) :
    (ρ.clr k).get t = if t = k then false else ρ.get t := by
  unfold Rec.get Rec.clr
  by_cases ht : t < N
  · simp only [ht, dite_true]
  · simp [ht]

lemma Rec.get_flip (ρ : Rec N) (k t : ℕ) (c : Bool) :
    (ρ.flip k c).get t = if t = k ∧ t < N then Bool.xor (ρ.get t) c else ρ.get t := by
  unfold Rec.get Rec.flip
  by_cases ht : t < N
  · by_cases htk : t = k
    · subst htk; simp [ht]
    · simp [ht, htk]
  · simp [ht]

lemma Rec.flip_flip (ρ : Rec N) (k : ℕ) (c : Bool) : (ρ.flip k c).flip k c = ρ := by
  funext t
  unfold Rec.flip
  by_cases ht : (t : ℕ) = k <;> simp [ht]

/-- The copy into slot `k` as a permutation of the records. -/
def Rec.flipPerm (k : ℕ) (c : Bool) : Equiv.Perm (Rec N) where
  toFun ρ := ρ.flip k c
  invFun ρ := ρ.flip k c
  left_inv ρ := Rec.flip_flip ρ k c
  right_inv ρ := Rec.flip_flip ρ k c

@[simp] lemma Rec.flipPerm_apply (k : ℕ) (c : Bool) (ρ : Rec N) :
    Rec.flipPerm k c ρ = ρ.flip k c := rfl

lemma Rec.flip_false (ρ : Rec N) (k : ℕ) : ρ.flip k false = ρ := by
  funext t
  unfold Rec.flip
  by_cases ht : (t : ℕ) = k <;> simp [ht]

lemma Rec.xor_xor (ρ ℓ : Rec N) : (ρ.xor ℓ).xor ℓ = ρ := by
  funext t
  simp [Rec.xor]

lemma Rec.xor_eq_zero (ρ ℓ : Rec N) : ρ.xor ℓ = Rec.zero ↔ ρ = ℓ := by
  constructor
  · intro h
    funext t
    have := congrFun h t
    simp only [Rec.xor, Rec.zero] at this
    cases hρ : ρ t <;> cases hℓ : ℓ t <;> simp_all
  · rintro rfl
    funext t
    simp [Rec.xor, Rec.zero]

lemma Rec.xor_eq_right (ρ ℓ : Rec N) : ρ.xor ℓ = ℓ ↔ ρ = Rec.zero := by
  constructor
  · intro h
    funext t
    have := congrFun h t
    simp only [Rec.xor, Rec.zero] at this ⊢
    cases hρ : ρ t <;> cases hℓ : ℓ t <;> simp_all
  · rintro rfl
    funext t
    simp [Rec.xor, Rec.zero]

lemma Rec.clr_of_get (ρ : Rec N) (k : ℕ) (h : ρ.get k = false) : ρ.clr k = ρ := by
  funext t
  unfold Rec.clr
  by_cases ht : (t : ℕ) = k
  · subst ht
    simp only [Rec.get, t.2, dite_true] at h
    simp [h]
  · simp [ht]

lemma Rec.flip_clr (ρ : Rec N) (k : ℕ) (hk : k < N) :
    (ρ.clr k).flip k (ρ.get k) = ρ := by
  funext t
  unfold Rec.flip Rec.clr Rec.get
  by_cases ht : (t : ℕ) = k
  · subst ht; simp
  · simp [ht]

lemma Rec.clr_flip (ρ : Rec N) (k : ℕ) (c : Bool) : (ρ.flip k c).clr k = ρ.clr k := by
  funext t
  unfold Rec.flip Rec.clr
  by_cases ht : (t : ℕ) = k <;> simp [ht]

lemma Rec.flip_get (ρ : Rec N) (k : ℕ) (hk : k < N) : ρ.flip k (ρ.get k) = ρ.clr k := by
  funext t
  unfold Rec.flip Rec.clr Rec.get
  by_cases ht : (t : ℕ) = k
  · subst ht; simp
  · simp [ht]

lemma Rec.get_flip_self (ρ : Rec N) (k : ℕ) (hk : k < N) (c : Bool) :
    (ρ.flip k c).get k = Bool.xor (ρ.get k) c := by
  rw [Rec.get_flip]
  simp [hk]

end Rec

/-! ## 2. Walking a stage of the program tree along a record -/

section Tree

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ}

/-- One step of a stage: the next node after the outcome `o` (only measurements use it; a
message or the output is the end of the stage and stays). -/
def adv : ∀ {r : ℕ}, VAdv X Y E M X' r → Bool → VAdv X Y E M X' r
  | _, .unitary _ n, _ => n
  | _, .query n, _ => n
  | _, .meas _ c, o => c o
  | _, .call m c, _ => .call m c
  | _, .done a, _ => .done a

/-- The node of the stage after `k` rounds along the record `ρ`. -/
def nodeAt {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) : ℕ → VAdv X Y E M X' r
  | 0 => V
  | k + 1 => adv (nodeAt V ρ k) (ρ.get k)

/-- The node after `k` rounds depends only on the slots `0, …, k-1` of the record. -/
lemma nodeAt_congr {r : ℕ} (V : VAdv X Y E M X' r) {ρ ρ' : Rec N} :
    ∀ k : ℕ, (∀ t < k, ρ.get t = ρ'.get t) → nodeAt V ρ k = nodeAt V ρ' k
  | 0, _ => rfl
  | k + 1, h => by
      simp only [nodeAt]
      rw [nodeAt_congr V k (fun t ht => h t (by omega)), h k (by omega)]

lemma nodeAt_flip {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) (k : ℕ) (c : Bool) :
    nodeAt V (ρ.flip k c) k = nodeAt V ρ k :=
  nodeAt_congr V k fun t ht => by rw [Rec.get_flip]; simp [Nat.ne_of_lt ht]

lemma nodeAt_clr {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) (k : ℕ) :
    nodeAt V (ρ.clr k) k = nodeAt V ρ k :=
  nodeAt_congr V k fun t ht => by rw [Rec.get_clr]; simp [Nat.ne_of_lt ht]

/-- A query node. -/
def isQ : ∀ {r : ℕ}, VAdv X Y E M X' r → Bool
  | _, .query _ => true
  | _, _ => false

/-- The measured predicate of a measurement node (`false` for the other nodes). -/
def mBit : ∀ {r : ℕ}, VAdv X Y E M X' r → Reg X Y E → Bool
  | _, .meas f _ => f
  | _, _ => fun _ => false

/-- The end of a stage: a message or the output. -/
def IsLeaf : ∀ {r : ℕ}, VAdv X Y E M X' r → Prop
  | _, .call _ _ => True
  | _, .done _ => True
  | _, _ => False

/-- The number of real queries in the first `k` rounds along `ρ`. -/
def realQ {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) : ℕ → ℕ
  | 0 => 0
  | k + 1 => realQ V ρ k + if isQ (nodeAt V ρ k) then 1 else 0

lemma realQ_clr {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) (k : ℕ) :
    ∀ t ≤ k, realQ V (ρ.clr k) t = realQ V ρ t
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [realQ]
      rw [realQ_clr V ρ k t (by omega), nodeAt_congr V t (ρ := ρ.clr k) (ρ' := ρ)
        (fun s hs => by rw [Rec.get_clr]; simp [show s ≠ k by omega])]

/-- The continuation of the message that ends the stage (descending to the first message). -/
def contOf : ∀ {r : ℕ}, VAdv X Y E M X' r → M → X × X' → VAdv X Y E M X' (r - 1)
  | _, .unitary _ n => contOf n
  | _, .query n => contOf n
  | _, .meas _ c => contOf (c false)
  | _, .call _ c => c
  | _, .done a => fun _ _ => .done a

/-- The message that ends the stage. -/
def msgOf : ∀ {r : ℕ}, VAdv X Y E M X' r → 0 < r → Reg X Y E → M
  | _, .unitary _ n, h => msgOf n h
  | _, .query n, h => msgOf n h
  | _, .meas _ c, h => msgOf (c false) h
  | _, .call m _, _ => m
  | _, .done _, h => absurd h (lt_irrefl 0)

/-- The output measurement that ends the last stage. -/
def accOf : ∀ {r : ℕ}, VAdv X Y E M X' r → Reg X Y E → Bool
  | _, .done a => a
  | _, _ => fun _ => false

lemma qBound_adv {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool) (c : ℕ) (qh : Fin r → ℕ)
    (h : V.QBound c qh) : (adv V o).QBound (c + if isQ V then 1 else 0) qh := by
  cases V with
  | unitary U n => simpa [adv, isQ, VAdv.QBound] using h
  | query n => simpa [adv, isQ, VAdv.QBound] using h
  | meas f c' => simpa [adv, isQ, VAdv.QBound] using h o
  | call m c' => simpa [adv, isQ] using h
  | done a => simpa [adv, isQ] using h

/-- **The query bound along a record**: after `k` rounds the bound holds with the real queries of
these rounds added to the count. -/
lemma qBound_nodeAt {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) (c : ℕ) (qh : Fin r → ℕ)
    (h : V.QBound c qh) : ∀ k, (nodeAt V ρ k).QBound (c + realQ V ρ k) qh
  | 0 => by simpa [nodeAt, realQ] using h
  | k + 1 => by
      have := qBound_adv _ (ρ.get k) _ qh (qBound_nodeAt V ρ c qh h k)
      simpa [nodeAt, realQ, Nat.add_assoc] using this

lemma leaf_zero {V : VAdv X Y E M X' 0} (h : IsLeaf V) : ∃ a, V = .done a := by
  cases V with
  | unitary U n => exact h.elim
  | query n => exact h.elim
  | meas f c => exact h.elim
  | done a => exact ⟨a, rfl⟩

lemma leaf_succ {r : ℕ} {V : VAdv X Y E M X' (r + 1)} (h : IsLeaf V) :
    ∃ m c, V = .call m c := by
  cases V with
  | unitary U n => exact h.elim
  | query n => exact h.elim
  | meas f c => exact h.elim
  | call m c => exact ⟨m, c, rfl⟩

end Tree

section Depth

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype M] [Fintype X'] {N : ℕ}

/-- The depth of the program tree: the largest number of unitary, query and measurement nodes
on a path. -/
def depth : ∀ {r : ℕ}, VAdv X Y E M X' r → ℕ
  | _, .unitary _ n => depth n + 1
  | _, .query n => depth n + 1
  | _, .meas _ c => max (depth (c false)) (depth (c true)) + 1
  | _, .call _ c => univ.sup fun p : M × (X × X') => depth (c p.1 p.2)
  | _, .done _ => 0

lemma depth_adv_le {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool) : depth (adv V o) ≤ depth V := by
  cases V with
  | unitary U n => simp [adv, depth]
  | query n => simp [adv, depth]
  | meas f c =>
      cases o
      · exact (le_max_left _ _).trans (Nat.le_succ _)
      · exact (le_max_right _ _).trans (Nat.le_succ _)
  | call m c => simp [adv]
  | done a => simp [adv]

lemma depth_nodeAt_le {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) :
    ∀ k, depth (nodeAt V ρ k) ≤ depth V
  | 0 => le_rfl
  | k + 1 => (depth_adv_le _ _).trans (depth_nodeAt_le V ρ k)

lemma leaf_or {r : ℕ} (V : VAdv X Y E M X' r) (ρ : Rec N) :
    ∀ k, IsLeaf (nodeAt V ρ k) ∨ depth (nodeAt V ρ k) + k ≤ depth V
  | 0 => Or.inr (by simp [nodeAt])
  | k + 1 => by
      rcases leaf_or V ρ k with h | h
      · left
        simp only [nodeAt]
        revert h
        cases nodeAt V ρ k with
        | unitary U n => simp [IsLeaf]
        | query n => simp [IsLeaf]
        | meas f c => simp [IsLeaf]
        | call m c => simp [adv, IsLeaf]
        | done a => simp [adv, IsLeaf]
      · simp only [nodeAt]
        revert h
        cases nodeAt V ρ k with
        | unitary U n => intro h; right; simp only [adv, depth] at h ⊢; omega
        | query n => intro h; right; simp only [adv, depth] at h ⊢; omega
        | meas f c =>
            intro h; right
            simp only [adv, depth] at h ⊢
            cases ρ.get k
            · have := le_max_left (depth (c false)) (depth (c true)); omega
            · have := le_max_right (depth (c false)) (depth (c true)); omega
        | call m c => intro _; left; simp [adv, IsLeaf]
        | done a => intro _; left; simp [adv, IsLeaf]

/-- **`N` rounds hold every stage**: if the tree has depth at most `N`, every record reaches the
end of the stage within `N` rounds. -/
lemma leaf_nodeAt {r : ℕ} (V : VAdv X Y E M X' r) (hd : depth V ≤ N) (ρ : Rec N) :
    IsLeaf (nodeAt V ρ N) := by
  rcases leaf_or V ρ N with h | h
  · exact h
  · revert h
    cases nodeAt V ρ N with
    | unitary U n => simp only [depth]; omega
    | query n => simp only [depth]; omega
    | meas f c => simp only [depth]; omega
    | call m c => intro _; trivial
    | done a => intro _; trivial

lemma depth_cont_le {r : ℕ} (m : Reg X Y E → M) (c : M → X × X' → VAdv X Y E M X' r)
    (d : M) (xx : X × X') : depth (c d xx) ≤ depth (VAdv.call m c) := by
  simp only [depth]
  exact Finset.le_sup (f := fun p : M × (X × X') => depth (c p.1 p.2)) (mem_univ (d, xx))

end Depth

/-! ## 3. The fixed schedule: rounds of a unitary slot and a query slot -/

section Schedule

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ}

variable (X Y E) in
/-- The registers of the fixed-schedule adversary besides the query pair `𝖰`: the register of
`A` and the record. -/
abbrev EF (N : ℕ) := Reg X Y E × Rec N

/-- The registers as (record) × (`𝖰`, register of `A`). -/
def eR : Reg X Y (EF X Y E N) ≃ Rec N × ((X × Y) × Reg X Y E) where
  toFun ω := (ω.2.2, (ω.1, ω.2.1))
  invFun c := (c.2.1, (c.2.2, c.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of `𝖰` with the query registers `𝖷𝖸` of `A`. -/
def swQ : Equiv.Perm ((X × Y) × Reg X Y E) :=
  Function.Involutive.toPerm (fun s => (s.2.1, (s.1, s.2.2))) (fun _ => rfl)

/-- A unitary of `A`, on its register. -/
def onA (U : Matrix.unitaryGroup (Reg X Y E) ℂ) : UOp ((X × Y) × Reg X Y E) :=
  UOp.ctrl (Equiv.refl _) (fun _ => UOp.ofMat U)

/-- What a node does in the unitary slot of its round, on `𝖰` and the register of `A`: a
unitary node its unitary; a query node the exchange of its query registers with `𝖰` (the real
query follows in the query slot); every other node nothing. -/
def nodeOp : ∀ {r : ℕ}, VAdv X Y E M X' r → UOp ((X × Y) × Reg X Y E)
  | _, .unitary U _ => onA U
  | _, .query _ => UOp.perm swQ
  | _, _ => UOp.id

/-- The node operations of round `k`, controlled by the record. -/
def blkOp {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) : UOp (Reg X Y (EF X Y E N)) :=
  UOp.ctrl eR (fun ρ => nodeOp (nodeAt V ρ k))

/-- The copy of the outcome of a measurement node of round `k` into slot `k` of the record. -/
def cpy {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) (ω : Reg X Y (EF X Y E N)) :
    Reg X Y (EF X Y E N) :=
  (ω.1, (ω.2.1, ω.2.2.flip k (mBit (nodeAt V ω.2.2 k) ω.2.1)))

lemma cpy_involutive {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) :
    Function.Involutive (cpy (N := N) V k) := by
  intro ω
  simp only [cpy, nodeAt_flip, Rec.flip_flip]

/-- **The measurement, made unitary**: "We replace every measurement by a copy of its outcome
into a fresh register". -/
def copyOp {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) : UOp (Reg X Y (EF X Y E N)) :=
  UOp.perm (Function.Involutive.toPerm _ (cpy_involutive V k))

/-- The exchange back after the query slot of round `k`, controlled by the record. -/
def postOp {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) : UOp (Reg X Y (EF X Y E N)) :=
  UOp.ctrl eR (fun ρ => if isQ (nodeAt V ρ k) then UOp.perm swQ else UOp.id)

/-- The reset of the record of the previous stage (known classically from its message). -/
def rst (ℓ : Rec N) (ω : Reg X Y (EF X Y E N)) : Reg X Y (EF X Y E N) :=
  (ω.1, (ω.2.1, ω.2.2.xor ℓ))

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma rst_involutive (ℓ : Rec N) : Function.Involutive (rst (X := X) (Y := Y) (E := E) ℓ) := by
  intro ω
  simp only [rst, Rec.xor_xor]

/-- The reset of the record as a unitary. -/
def rstOp (ℓ : Rec N) : UOp (Reg X Y (EF X Y E N)) :=
  UOp.perm (Function.Involutive.toPerm _ (rst_involutive ℓ))

/-- The unitary slot of round `k` (before its query slot): the node operation and the copy of a
measurement outcome; the identity after the last round. -/
def prepOp {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) : UOp (Reg X Y (EF X Y E N)) :=
  if k < N then (copyOp V k).comp (blkOp V k) else UOp.id

/-- What precedes the unitary slot of round `k`: the reset of the record for `k = 0`, the
exchange back of round `k - 1` otherwise. -/
def preOp {r : ℕ} (V : VAdv X Y E M X' r) (ℓ : Rec N) : ℕ → UOp (Reg X Y (EF X Y E N))
  | 0 => rstOp ℓ
  | k + 1 => postOp V k

/-- **The unitary `U_k` of the fixed-schedule stage** (`k = 0, …, N`): the stage alternates
between unitary slots `U_k` and query slots. -/
def stU {r : ℕ} (V : VAdv X Y E M X' r) (ℓ : Rec N) (k : ℕ) : UOp (Reg X Y (EF X Y E N)) :=
  (prepOp V k).comp (preOp V ℓ k)

/-! ### Runs of a stage, generic in the oracle -/

variable {S : Type*}

/-- A unitary on the registers `Ω` of the adversary, on a joint state with oracle registers
`S`. -/
def apU {Ω : Type*} [Fintype Ω] (T : UOp Ω) (w : Ω × S → ℂ) : Ω × S → ℂ :=
  fun p => T.toFun (fun ω => w (ω, p.2)) p.1

/-- A query acting on `𝖷𝖸` and the oracle registers, through `Q₀`. -/
def liftQ {E₁ : Type*} (Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ) (w : Reg X Y E₁ × S → ℂ) :
    Reg X Y E₁ × S → ℂ :=
  fun p => Q₀ (fun p' => w ((p'.1, p.1.2), p'.2)) (p.1.1, p.2)

/-- A stage with `m` queries: `T 0`, then `m` pairs (query, `T (k + 1)`). -/
def genStage {Ω : Type*} [Fintype Ω] (apQ : (Ω × S → ℂ) → Ω × S → ℂ) :
    ℕ → (ℕ → UOp Ω) → (Ω × S → ℂ) → Ω × S → ℂ
  | 0, T, w => apU (T 0) w
  | m + 1, T, w => apU (T (m + 1)) (apQ (genStage apQ m T w))

/-- One round of the original stage along the record, with outcome slot `o`: the node's
unitary, query or measurement projection; a round with `o = true` and no measurement does not
occur (the state `0`). -/
def nStep (Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ) :
    ∀ {r : ℕ}, VAdv X Y E M X' r → Bool → (Reg X Y E × S → ℂ) → Reg X Y E × S → ℂ
  | _, .unitary U _, o, w => if o then 0 else apU (UOp.ofMat U) w
  | _, .query _, o, w => if o then 0 else liftQ Q₀ w
  | _, .meas f _, o, w => fun p => if f p.1 = o then w p else 0
  | _, .call _ _, o, w => if o then 0 else w
  | _, .done _, o, w => if o then 0 else w

/-- The state of the original stage after `k` rounds along the record `ρ` (the branch of the
measurement outcomes recorded in `ρ`), from `w₀`. -/
def stAt (Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ) {r : ℕ} (V : VAdv X Y E M X' r)
    (w₀ : Reg X Y E × S → ℂ) : Rec N → ℕ → Reg X Y E × S → ℂ
  | ρ, 0 => if ρ = Rec.zero then w₀ else 0
  | ρ, k + 1 => nStep Q₀ (nodeAt V ρ k) (ρ.get k) (stAt Q₀ V w₀ (ρ.clr k) k)

/-- The state of the fixed-schedule adversary at the start and end of every round: `𝖰` holds
`|x₀⟩|+⟩`, and the branch of the record `ρ` is `φ ρ`. -/
def canon (x₀ : X) (φ : Rec N → Reg X Y E × S → ℂ) : Reg X Y (EF X Y E N) × S → ℂ :=
  fun p => (if p.1.1.1 = x₀ then Quantum.cellAmp Y else 0) * φ p.1.2.2 (p.1.2.1, p.2)

/-- The two properties of the oracle used by the schedule: it is homogeneous, and it does not
change `|x₀⟩|+⟩` ("a dummy query changes nothing"). -/
structure QOK (x₀ : X) (Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ) : Prop where
  smul : ∀ (a : ℂ) (f : (X × Y) × S → ℂ), Q₀ (fun p => a * f p) = fun p => a * Q₀ f p
  park : ∀ g : S → ℂ,
    Q₀ (fun p => (if p.1.1 = x₀ then Quantum.cellAmp Y else 0) * g p.2) =
      fun p => (if p.1.1 = x₀ then Quantum.cellAmp Y else 0) * g p.2

omit [Fintype X] [DecidableEq Y] in
lemma QOK.zero {x₀ : X} {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (h : QOK x₀ Q₀) :
    Q₀ 0 = 0 := by
  have := h.smul 0 0
  simp only [zero_mul] at this
  exact this.trans (funext fun _ => rfl)

omit [Fintype X] [DecidableEq Y] in
lemma QOK.park' {x₀ : X} {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : QOK x₀ Q₀)
    (g : S → ℂ) (F : (X × Y) × S → ℂ)
    (hF : ∀ p, F p = (if p.1.1 = x₀ then Quantum.cellAmp Y else 0) * g p.2) (p : (X × Y) × S) :
    Q₀ F p = (if p.1.1 = x₀ then Quantum.cellAmp Y else 0) * g p.2 := by
  rw [show F = _ from funext hF, hQ.park]

omit [Fintype X] [DecidableEq Y] in
lemma QOK.smul' {x₀ : X} {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : QOK x₀ Q₀)
    (a : ℂ) (f F : (X × Y) × S → ℂ) (hF : ∀ p, F p = a * f p) (p : (X × Y) × S) :
    Q₀ F p = a * Q₀ f p := by
  rw [show F = _ from funext hF, hQ.smul]

lemma nStep_zero {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : Q₀ 0 = 0) {r : ℕ}
    (V : VAdv X Y E M X' r) (o : Bool) : nStep Q₀ V o 0 = 0 := by
  cases V with
  | unitary U n =>
      cases o
      · funext p
        show U.1.mulVec (fun _ => 0) p.1 = 0
        exact congrFun (Matrix.mulVec_zero _) _
      · simp [nStep]
  | query n =>
      funext p
      cases o
      · simp only [nStep, liftQ, Bool.false_eq_true, ite_false]
        exact congrFun hQ _
      · simp [nStep]
  | meas f c => funext p; simp [nStep]
  | call m c => cases o <;> simp [nStep]
  | done a => cases o <;> simp [nStep]

lemma stAt_eq_zero {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : Q₀ 0 = 0) {r : ℕ}
    (V : VAdv X Y E M X' r) (w₀ : Reg X Y E × S → ℂ) :
    ∀ (k : ℕ) (ρ : Rec N), (∃ t, k ≤ t ∧ ρ.get t = true) → stAt Q₀ V w₀ ρ k = 0
  | 0, ρ, ⟨t, _, ht⟩ => by
      have hne : ρ ≠ Rec.zero := by
        rintro rfl
        simp [Rec.get, Rec.zero] at ht
      simp [stAt, hne]
  | k + 1, ρ, ⟨t, hkt, ht⟩ => by
      simp only [stAt]
      rw [stAt_eq_zero hQ V w₀ k (ρ.clr k) ⟨t, by omega, by
        rw [Rec.get_clr]; simp [show t ≠ k by omega, ht]⟩]
      exact nStep_zero hQ _ _

end Schedule

/-! ## 4. One round, and one stage, on the record-indexed states -/

section Round

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ} {S : Type*}

lemma prep_apply {r : ℕ} (V : VAdv X Y E M X' r) {k : ℕ} (hk : k < N)
    (f : Reg X Y (EF X Y E N) → ℂ) (q : X × Y) (o : Reg X Y E) (ρ : Rec N) :
    (prepOp V k).toFun f (q, (o, ρ)) = (nodeOp (nodeAt V ρ k)).toFun
      (fun t => f (t.1, (t.2, ρ.flip k (mBit (nodeAt V ρ k) o)))) (q, o) := by
  unfold prepOp
  simp only [hk, ite_true]
  show (blkOp V k).toFun f (cpy V k (q, (o, ρ))) = _
  simp only [cpy]
  show (nodeOp (nodeAt V (ρ.flip k (mBit (nodeAt V ρ k) o)) k)).toFun _ _ = _
  rw [nodeAt_flip]
  rfl

lemma post_apply {r : ℕ} (V : VAdv X Y E M X' r) (k : ℕ) (f : Reg X Y (EF X Y E N) → ℂ)
    (q : X × Y) (o : Reg X Y E) (ρ : Rec N) :
    (postOp V k).toFun f (q, (o, ρ)) =
      if isQ (nodeAt V ρ k) then f (o.1, ((q, o.2), ρ)) else f (q, (o, ρ)) := by
  show (if isQ (nodeAt V ρ k) then UOp.perm swQ else UOp.id).toFun
    (fun s => f (s.1, (s.2, ρ))) (q, o) = _
  split_ifs <;> rfl

/-- **One round** (table `tab:round`): from the state with `𝖰 = |x₀⟩|+⟩` and branch `φ ρ` for
the record `ρ`, the unitary slot, the query slot and the exchange back give the state with
`𝖰 = |x₀⟩|+⟩` and, for each record, the branch after the node of the round. "For a real query
the stage exchanges its query registers with `𝖰` before the slot and exchanges them back after
it. For a dummy query it leaves `𝖰` as it is; the oracle then adds a value to `|+⟩`, which leaves
it unchanged, so a dummy query changes nothing." A measurement copies its outcome into slot `k`
of the record (the branch of the record is projected onto that outcome). -/
theorem round_canon (x₀ : X) {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : QOK x₀ Q₀)
    {r : ℕ} (V : VAdv X Y E M X' r) {k : ℕ} (hk : k < N) (φ : Rec N → Reg X Y E × S → ℂ)
    (hφ : ∀ ρ : Rec N, ρ.get k = true → φ ρ = 0) :
    apU (postOp V k) (liftQ Q₀ (apU (prepOp V k) (canon x₀ φ))) =
      canon x₀ (fun ρ => nStep Q₀ (nodeAt V ρ k) (ρ.get k) (φ (ρ.clr k))) := by
  funext p
  obtain ⟨⟨q, o, ρ⟩, s⟩ := p
  have hpre : ∀ (q' : X × Y) (o' : Reg X Y E) (s' : S),
      apU (prepOp V k) (canon x₀ φ) ((q', (o', ρ)), s') =
        (nodeOp (nodeAt V ρ k)).toFun (fun t => (if t.1.1 = x₀ then Quantum.cellAmp Y else 0) *
          φ (ρ.flip k (mBit (nodeAt V ρ k) o')) (t.2, s')) (q', o') :=
    fun q' o' s' => prep_apply V hk _ q' o' ρ
  show (postOp V k).toFun (fun ω => liftQ Q₀ (apU (prepOp V k) (canon x₀ φ)) (ω, s))
    (q, (o, ρ)) = _
  rw [post_apply]
  simp only [liftQ, hpre, canon]
  generalize nodeAt V ρ k = nd
  cases nd with
  | unitary U n =>
      simp only [isQ, Bool.false_eq_true, ite_false, mBit, Rec.flip_false, nodeOp, nStep]
      refine (hQ.park' (fun s' => U.1.mulVec (fun o' => φ ρ (o', s')) o) _ (by
        intro p'
        exact congrFun (Matrix.mulVec_smul U.1 (if p'.1.1 = x₀ then Quantum.cellAmp Y else 0)
          (fun o' => φ ρ (o', p'.2))) o) (q, s)).trans ?_
      cases hg : ρ.get k
      · rw [Rec.clr_of_get ρ k hg]
        rfl
      · rw [hφ ρ hg]
        simp only [ite_true, Pi.zero_apply, mul_zero]
        rw [show (U.1.mulVec fun _ => 0) = 0 from Matrix.mulVec_zero _]
        simp
  | query n =>
      simp only [isQ, ite_true, mBit, Rec.flip_false, nodeOp, nStep]
      refine (hQ.smul' (if q.1 = x₀ then Quantum.cellAmp Y else 0)
        (fun p' => φ ρ ((p'.1, o.2), p'.2)) _ (by intro p'; rfl) (o.1, s)).trans ?_
      cases hg : ρ.get k
      · rw [Rec.clr_of_get ρ k hg]
        rfl
      · rw [hφ ρ hg]
        simp only [ite_true, Pi.zero_apply, mul_zero]
        rw [show (fun _ : (X × Y) × S => (0 : ℂ)) = 0 from rfl, hQ.zero]
        simp
  | meas f c =>
      simp only [isQ, Bool.false_eq_true, ite_false, mBit, nodeOp, nStep]
      refine (hQ.park' (fun s' => φ (ρ.flip k (f o)) (o, s')) _ (fun p' => rfl) (q, s)).trans ?_
      by_cases h : f o = ρ.get k
      · rw [h, Rec.flip_get ρ k hk]
        simp
      · rw [hφ _ (by rw [Rec.get_flip_self ρ k hk]; revert h; cases f o <;> cases ρ.get k <;>
          simp)]
        simp [h]
  | call m c =>
      simp only [isQ, Bool.false_eq_true, ite_false, mBit, Rec.flip_false, nodeOp, nStep]
      refine (hQ.park' (fun s' => φ ρ (o, s')) _ (fun p' => rfl) (q, s)).trans ?_
      cases hg : ρ.get k
      · rw [Rec.clr_of_get ρ k hg]
        rfl
      · rw [hφ ρ hg]
        simp
  | done a =>
      simp only [isQ, Bool.false_eq_true, ite_false, mBit, Rec.flip_false, nodeOp, nStep]
      refine (hQ.park' (fun s' => φ ρ (o, s')) _ (fun p' => rfl) (q, s)).trans ?_
      cases hg : ρ.get k
      · rw [Rec.clr_of_get ρ k hg]
        rfl
      · rw [hφ ρ hg]
        simp

end Round

section Stage

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ} {S : Type*}

/-- After `m ≤ N` rounds the fixed-schedule stage, started on the record `ℓ` of the previous
stage, is in the state `canon` of the original stage's branches along the records, followed by
the unitary slot of round `m`. -/
theorem stage_canon_le (x₀ : X) {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : QOK x₀ Q₀)
    {r : ℕ} (V : VAdv X Y E M X' r) (ℓ : Rec N) (w₀ : Reg X Y E × S → ℂ) :
    ∀ m, m ≤ N → genStage (liftQ Q₀) m (stU V ℓ) (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0)) =
      apU (prepOp V m) (canon x₀ (fun ρ => stAt Q₀ V w₀ ρ m))
  | 0, _ => by
      show apU (prepOp V 0) (apU (rstOp ℓ) _) = _
      congr 1
      funext p
      obtain ⟨⟨q, o, ρ⟩, s⟩ := p
      show canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0) ((q, (o, ρ.xor ℓ)), s) =
        canon x₀ (fun ρ => stAt Q₀ V w₀ ρ 0) ((q, (o, ρ)), s)
      simp only [canon, stAt, Rec.xor_eq_right]
  | m + 1, hm => by
      show apU (prepOp V (m + 1)) (apU (postOp V m)
        (liftQ Q₀ (genStage (liftQ Q₀) m (stU V ℓ) _))) = _
      rw [stage_canon_le x₀ hQ V ℓ w₀ m (by omega),
        round_canon x₀ hQ V (by omega) _
          (fun ρ hρ => stAt_eq_zero hQ.zero V w₀ m ρ ⟨m, le_rfl, hρ⟩)]
      rfl

/-- **The fixed schedule computes the original stage**: after its `N` rounds, the
fixed-schedule stage holds `𝖰 = |x₀⟩|+⟩` and, in the branch of each record `ρ`, the state of the
original stage along the measurement outcomes recorded in `ρ`. -/
theorem stage_canon (x₀ : X) {Q₀ : ((X × Y) × S → ℂ) → (X × Y) × S → ℂ} (hQ : QOK x₀ Q₀)
    {r : ℕ} (V : VAdv X Y E M X' r) (ℓ : Rec N) (w₀ : Reg X Y E × S → ℂ) :
    genStage (liftQ Q₀) N (stU V ℓ) (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0)) =
      canon x₀ (fun ρ => stAt Q₀ V w₀ ρ N) := by
  rw [stage_canon_le x₀ hQ V ℓ w₀ N le_rfl]
  unfold prepOp
  simp only [lt_irrefl, ite_false]
  rfl

end Stage

/-! ## 5. The two oracles: the random oracle (way (a)) and `Hd ∘ FPO ∘ Hd` (way (b)) -/

section Oracles

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The query `|x, y⟩ ↦ |x, y + H x⟩` to the random oracle `H`. -/
def QA (H : X → Y) : ((X × Y) × Unit → ℂ) → (X × Y) × Unit → ℂ :=
  fun f p => f ((p.1.1, p.1.2 - H p.1.1), p.2)

omit [Fintype X] [DecidableEq Y] in
/-- **A dummy query to `H` changes nothing**: `|x₀⟩|+⟩` is invariant. -/
lemma qok_A (x₀ : X) (H : X → Y) : QOK x₀ (QA H) := ⟨fun _ _ => rfl, fun _ => rfl⟩

omit [DecidableEq E] in
lemma stageA_eq (H : X → Y) {E₁ : Type*} [Fintype E₁] [DecidableEq E₁] :
    ∀ (m : ℕ) (T : ℕ → UOp (Reg X Y E₁)) (ψ : Reg X Y E₁ → ℂ),
      stageA H m (fun i => (T i).unitary) ψ =
        fun ω => genStage (liftQ (QA H)) m T (fun p => ψ p.1) (ω, ())
  | 0, T, ψ => by
      funext ω
      simp only [stageA, genStage, apU, UOp.unitary_mulVec]
      rfl
  | m + 1, T, ψ => by
      funext ω
      simp only [stageA, genStage, apU, UOp.unitary_mulVec]
      have ih := stageA_eq H m T ψ
      simp only [Fin.val_last]
      congr 1
      funext ω'
      simp only [Fin.val_castSucc] at ih ⊢
      rw [ih]
      rfl

/-- One query `Hd ∘ FPO ∘ Hd` of way (b), on `𝖷𝖸` and the table and fresh registers. -/
def QB {R : ℕ} :
    ((X × Y) × ((X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ)) → ℂ) →
      (X × Y) × ((X → AddChar Y ℂ) × (Fin R → AddChar Y ℂ)) → ℂ :=
  fun f p => ∑ χ : AddChar Y ℂ, star (fEntry χ p.1.2) * ∑ y : Y, fEntry χ y *
    f ((p.1.1, y), (Function.update p.2.1 p.1.1 (p.2.1 p.1.1 * χ), p.2.2))

lemma stepB_query_eq {R : ℕ} {E₁ : Type*} [Fintype E₁] [DecidableEq E₁]
    (w : FourierJaeger.JB X Y E₁ R → ℂ) :
    FourierJaeger.stepB .query w = liftQ QB w := rfl

omit [Fintype X] [DecidableEq Y] in
/-- **A dummy query to `Hd ∘ FPO ∘ Hd` changes no table register** ("In the Fourier
representation, a dummy query sends `|0^m⟩|+⟩` through `Hd` to `|0^m⟩|0^n⟩`, and `FPO` adds `0ⁿ`
to `𝖧_{0^m}`, so a dummy query changes no register `𝖧_u`"): the state `|x₀⟩|+⟩ ⊗ g` is
invariant. -/
lemma qok_B (x₀ : X) {R : ℕ} : QOK x₀ (QB (X := X) (Y := Y) (R := R)) := by
  refine ⟨fun a f => ?_, fun g => ?_⟩
  · funext p
    simp only [QB, mul_sum]
    refine sum_congr rfl fun χ _ => sum_congr rfl fun y _ => by ring
  · funext p
    simp only [QB]
    by_cases hx : p.1.1 = x₀
    · simp only [hx, ite_true]
      have h1 : ∀ χ : AddChar Y ℂ, ∑ y : Y, fEntry χ y * (Quantum.cellAmp Y *
          g (Function.update p.2.1 x₀ (p.2.1 x₀ * χ), p.2.2)) =
          (if χ = 0 then 1 else 0) * g (Function.update p.2.1 x₀ (p.2.1 x₀ * χ), p.2.2) := by
        intro χ
        rw [← sum_fourier_mul_cellAmp χ, sum_mul]
        exact sum_congr rfl fun y _ => by ring
      simp_rw [h1]
      rw [sum_eq_single (0 : AddChar Y ℂ)]
      · have h0 : p.2.1 x₀ * (0 : AddChar Y ℂ) = p.2.1 x₀ := mul_one _
        simp only [ite_true, one_mul, h0, Function.update_eq_self]
        congr 1
        simp [fEntry, Quantum.fourierMatrix_apply, Quantum.star_cellAmp]
      · intro χ _ hχ; simp [hχ]
      · intro h; exact (h (mem_univ _)).elim
    · simp [hx]

omit [DecidableEq E] in
lemma runB_stageOps_eq {R : ℕ} {E₁ : Type*} [Fintype E₁] [DecidableEq E₁] :
    ∀ (m : ℕ) (T : ℕ → UOp (Reg X Y E₁)) (w : FourierJaeger.JB X Y E₁ R → ℂ),
      FourierJaeger.runB (FourierJaeger.stageOps m (fun i => (T i).unitary)) w =
        genStage (liftQ QB) m T w
  | 0, T, w => by
      funext q
      simp only [FourierJaeger.stageOps, FourierJaeger.runB_cons, FourierJaeger.runB_nil,
        genStage, apU]
      show (T 0).unitary.1.mulVec _ q.1 = _
      rw [UOp.unitary_mulVec]
  | m + 1, T, w => by
      funext q
      simp only [FourierJaeger.stageOps, FourierJaeger.runB_append, FourierJaeger.runB_cons,
        FourierJaeger.runB_nil, genStage, apU]
      have ih := runB_stageOps_eq (R := R) m T w
      rw [show (fun k : Fin (m + 1) => (T (k.castSucc : ℕ)).unitary) =
        fun i : Fin (m + 1) => (T i).unitary from rfl, ih]
      show (T (m + 1)).unitary.1.mulVec _ q.1 = _
      rw [UOp.unitary_mulVec]
      rfl

end Oracles

/-! ## 6. The fixed-schedule adversary -/

section Transform

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] {N : ℕ}

/-- `N` query slots in every stage. -/
def qN (N : ℕ) : (r : ℕ) → Fin (r + 1) → ℕ
  | 0 => ![N]
  | r + 1 => Fin.cons N (qN N r)

/-- The message of a fixed-schedule stage, computed at the end of the schedule from the record:
the message of the original stage along the record, sent together with the record. -/
def msgT {r : ℕ} (V : VAdv X Y E M X' (r + 1)) (ω : Reg X Y (EF X Y E N)) : M × Rec N :=
  (msgOf (nodeAt V ω.2.2 N) (Nat.succ_pos r) ω.2.1, ω.2.2)

/-- The output measurement of the last fixed-schedule stage. -/
def accT {r : ℕ} (V : VAdv X Y E M X' r) (ω : Reg X Y (EF X Y E N)) : Bool :=
  accOf (nodeAt V ω.2.2 N) ω.2.1

/-- **The fixed-schedule adversary** ("We rebuild every stage so that all its executions follow
the same schedule of query slots"): every stage has `N` rounds (a unitary slot and a query slot)
and the unitaries `stU`; the stage that follows a message `(d, ℓ)` resets the record `ℓ` and
continues with the original stage after the message `d` reached along `ℓ`. An adversary of
Definition `def:ghhm` with `q_i = N`. -/
def toFixed (N : ℕ) : ∀ {r : ℕ}, VAdv X Y E M X' r → Rec N →
    Adv X Y (EF X Y E N) (M × Rec N) X' r (qN N r)
  | 0, V, ℓ => .done N (fun i => (stU V ℓ i).unitary) (accT V)
  | _ + 1, V, ℓ => .call N (fun i => (stU V ℓ i).unitary) (msgT V)
      (fun d xx => toFixed N (contOf (nodeAt V d.2 N) d.1 xx) d.2)

variable [Fintype X']

/-- The distributions of the messages `(d, ℓ)` of the fixed-schedule adversary: those of `d`. -/
def extP (P : MsgDist M X X') (N : ℕ) : MsgDist (M × Rec N) X X' where
  p d xx := P.p d.1 xx
  p_nonneg d xx := P.p_nonneg d.1 xx
  sum_p d := P.sum_p d.1

end Transform

section Paths

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] {N : ℕ}

/-- The branch of the original stage along `ρ` after `k` rounds, with oracle `H`. -/
def stA (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) (ρ : Rec N) (k : ℕ) :
    Reg X Y E → ℂ :=
  fun o => stAt (QA H) V (fun p => ψ p.1) ρ k (o, ())

/-- One round on a state of the register of `A`. -/
def nStepA (H : X → Y) : ∀ {r : ℕ}, VAdv X Y E M X' r → Bool → (Reg X Y E → ℂ) →
    Reg X Y E → ℂ
  | _, .unitary U _, o, ψ => if o then 0 else U.1.mulVec ψ
  | _, .query _, o, ψ => if o then 0 else queryA H ψ
  | _, .meas f _, o, ψ => fun r => if f r = o then ψ r else 0
  | _, .call _ _, o, ψ => if o then 0 else ψ
  | _, .done _, o, ψ => if o then 0 else ψ

lemma nStep_QA (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool)
    (w : Reg X Y E × Unit → ℂ) :
    (fun x => nStep (QA H) V o w (x, ())) = nStepA H V o (fun x => w (x, ())) := by
  funext x
  cases V <;> cases o <;> rfl

lemma stA_zero (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) (ρ : Rec N) :
    stA H V ψ ρ 0 = if ρ = Rec.zero then ψ else 0 := by
  funext x
  unfold stA stAt
  split_ifs <;> rfl

lemma stA_succ (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) (ρ : Rec N)
    (k : ℕ) : stA H V ψ ρ (k + 1) = nStepA H (nodeAt V ρ k) (ρ.get k) (stA H V ψ (ρ.clr k) k) :=
  nStep_QA H _ _ _

lemma stA_eq_zero (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ) (k : ℕ)
    (ρ : Rec N) (h : ρ.get k = true) : stA H V ψ ρ k = 0 := by
  funext x
  unfold stA
  rw [stAt_eq_zero (Q₀ := QA H) rfl V _ k ρ ⟨k, le_rfl, h⟩]
  rfl

lemma nStepA_zero (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool) :
    nStepA H V o 0 = 0 := by
  cases V <;> cases o <;> funext x <;> simp [nStepA, queryA, Matrix.mulVec_zero]

/-- Regrouping the records by their slot `k`. -/
lemma sum_rec_split {β : Type*} [AddCommMonoid β] (k : ℕ) (hk : k < N) (G : Rec N → β) :
    ∑ ρ, G ρ = ∑ ρ : Rec N, if ρ.get k = false then ∑ o : Bool, G (ρ.flip k o) else 0 := by
  have h1 : ∀ o : Bool, ∑ ρ : Rec N, (if ρ.get k = false then G (ρ.flip k o) else 0) =
      ∑ ρ : Rec N, if ρ.get k = o then G ρ else 0 := by
    intro o
    refine Fintype.sum_equiv (Rec.flipPerm k o) _ _ (fun ρ => ?_)
    simp only [Rec.flipPerm_apply, Rec.get_flip_self _ k hk]
    cases ρ.get k <;> cases o <;> simp
  calc ∑ ρ, G ρ = ∑ ρ : Rec N, ∑ o : Bool, if ρ.get k = o then G ρ else 0 := by
        refine sum_congr rfl fun ρ _ => ?_
        rw [Fintype.sum_bool]
        cases ρ.get k <;> simp
    _ = ∑ o : Bool, ∑ ρ : Rec N, if ρ.get k = o then G ρ else 0 := sum_comm
    _ = ∑ o : Bool, ∑ ρ : Rec N, (if ρ.get k = false then G (ρ.flip k o) else 0) :=
        sum_congr rfl fun o _ => (h1 o).symm
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ => ?_
        split_ifs <;> simp

/-- **The measurements as sums over records**: a functional `F` of a node and a state that
follows the original program (unitary, query, and the sum over the outcomes of a measurement) is
the sum over the records of its values at the node and branch reached after `k ≤ N` rounds. -/
theorem path_sum (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ψ : Reg X Y E → ℂ)
    (F : VAdv X Y E M X' r → (Reg X Y E → ℂ) → ℝ)
    (hU : ∀ U n φ, F (.unitary U n) φ = F n (U.1.mulVec φ))
    (hQ : ∀ n φ, F (.query n) φ = F n (queryA H φ))
    (hM : ∀ f c φ, F (.meas f c) φ = ∑ o, F (c o) (fun x => if f x = o then φ x else 0))
    (h0 : ∀ W, F W 0 = 0) :
    ∀ k ≤ N, ∑ ρ : Rec N, F (nodeAt V ρ k) (stA H V ψ ρ k) = F V ψ
  | 0, _ => by
      simp only [nodeAt, stA_zero]
      rw [sum_eq_single Rec.zero]
      · simp
      · intro ρ _ hρ; simp [hρ, h0]
      · intro h; exact (h (mem_univ _)).elim
  | k + 1, hk => by
      have step : ∀ (W : VAdv X Y E M X' r) (φ : Reg X Y E → ℂ),
          F W φ = ∑ o : Bool, F (adv W o) (nStepA H W o φ) := by
        intro W φ
        cases W with
        | unitary U n => simp [hU, adv, nStepA, h0]
        | query n => simp [hQ, adv, nStepA, h0]
        | meas f c => rw [hM]; rfl
        | call m c => simp [adv, nStepA, h0]
        | done a => simp [adv, nStepA, h0]
      rw [← path_sum H V ψ F hU hQ hM h0 k (by omega)]
      simp only [nodeAt, stA_succ]
      rw [sum_rec_split k (by omega)]
      refine sum_congr rfl fun ρ _ => ?_
      split_ifs with hρ
      · rw [step]
        refine sum_congr rfl fun o _ => ?_
        have hc : (ρ.flip k o).clr k = ρ := by
          rw [Rec.clr_flip, Rec.clr_of_get ρ k hρ]
        rw [nodeAt_flip, Rec.get_flip_self _ k (by omega), hρ, Bool.false_xor, hc]
      · rw [stA_eq_zero H V ψ k ρ (by simpa using hρ), h0]

end Paths

/-! ## 7. The fixed-schedule adversary has the output probabilities and messages of `A` -/

section Game

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {N : ℕ}

/-- A state of the fixed-schedule adversary in register form: `𝖰 = |x₀⟩|+⟩`, branch `φ ρ` for
the record `ρ`. -/
def canonA (x₀ : X) (φ : Rec N → Reg X Y E → ℂ) : Reg X Y (EF X Y E N) → ℂ :=
  fun ω => (if ω.1.1 = x₀ then Quantum.cellAmp Y else 0) * φ ω.2.2 ω.2.1

lemma vProbFrom_zero (b : Bool) (P : MsgDist M X X') {r : ℕ} (V : VAdv X Y E M X' r) :
    ∀ H : X → Y, vProbFrom b P V H 0 = 0 := by
  induction V with
  | unitary U n ih =>
      intro H
      simp only [vProbFrom]
      rw [Matrix.mulVec_zero, ih]
  | query n ih => intro H; exact ih H
  | meas f c ih =>
      intro H
      simp only [vProbFrom]
      refine sum_eq_zero fun o _ => ?_
      rw [show (fun x => if f x = o then (0 : Reg X Y E → ℂ) x else 0) = 0 from by
        funext x; simp]
      exact ih o H
  | call msg c ih =>
      intro H
      simp only [vProbFrom]
      refine sum_eq_zero fun d _ => sum_eq_zero fun xx _ => ?_
      rw [show projMsg msg d (0 : Reg X Y E → ℂ) = 0 from by funext x; simp [projMsg]]
      simp [ih]
  | done a => intro H; simp [vProbFrom]

lemma vExpFrom_zero (b : Bool) (P : MsgDist M X X') (f : M → ℝ) {r : ℕ}
    (V : VAdv X Y E M X' r) : ∀ (H : X → Y) (j : ℕ), vExpFrom b P f V H 0 j = 0 := by
  induction V with
  | unitary U n ih =>
      intro H j
      simp only [vExpFrom]
      rw [Matrix.mulVec_zero, ih]
  | query n ih => intro H j; exact ih H j
  | meas g c ih =>
      intro H j
      simp only [vExpFrom]
      refine sum_eq_zero fun o _ => ?_
      rw [show (fun x => if g x = o then (0 : Reg X Y E → ℂ) x else 0) = 0 from by
        funext x; simp]
      exact ih o H j
  | call msg c ih =>
      intro H j
      have hp : ∀ d, projMsg msg d (0 : Reg X Y E → ℂ) = 0 := fun d => by
        funext x; simp [projMsg]
      cases j with
      | zero => simp [vExpFrom, hp, normSq]
      | succ j => simp [vExpFrom, hp, ih]
  | done a => intro H j; simp [vExpFrom]

omit [Fintype M] [DecidableEq M] [Fintype X'] in
lemma stageA_fixed (x₀ : X) (H : X → Y) {r : ℕ} (V : VAdv X Y E M X' r) (ℓ : Rec N)
    (ψ : Reg X Y E → ℂ) :
    stageA H N (fun i => (stU V ℓ i).unitary) (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0)) =
      canonA x₀ (fun ρ => stA H V ψ ρ N) := by
  rw [stageA_eq]
  have e : (fun p : Reg X Y (EF X Y E N) × Unit =>
      canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0) p.1) =
      canon x₀ (fun ρ => if ρ = ℓ then (fun p : Reg X Y E × Unit => ψ p.1) else 0) := by
    funext p
    simp only [canonA, canon]
    split_ifs <;> rfl
  rw [e, stage_canon x₀ (qok_A x₀ H)]
  rfl

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] in
lemma sum_canonA (x₀ : X) (φ : Rec N → Reg X Y E → ℂ) (c : Reg X Y E → Rec N → Bool) :
    ∑ ω : Reg X Y (EF X Y E N), (if c ω.2.1 ω.2.2 then ‖canonA x₀ φ ω‖ ^ 2 else 0) =
      ∑ ρ : Rec N, ∑ o : Reg X Y E, if c o ρ then ‖φ ρ o‖ ^ 2 else 0 := by
  have hq : ∑ q : X × Y, ‖(if q.1 = x₀ then Quantum.cellAmp Y else 0)‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, sum_eq_single x₀]
    · have hc : ‖Quantum.cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
        rw [sq, ← norm_mul, Quantum.cellAmp_mul_self, norm_inv, Complex.norm_natCast]
      simp only [ite_true, hc, sum_const, card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card Y : ℝ) ≠ 0)
    · intro x _ hx; simp [hx]
    · intro h; exact (h (mem_univ _)).elim
  rw [Fintype.sum_prod_type]
  calc ∑ q : X × Y, ∑ e : Reg X Y E × Rec N,
        (if c e.1 e.2 then ‖canonA x₀ φ (q, e)‖ ^ 2 else 0)
      = ∑ q : X × Y, ‖(if q.1 = x₀ then Quantum.cellAmp Y else 0)‖ ^ 2 *
          ∑ e : Reg X Y E × Rec N, (if c e.1 e.2 then ‖φ e.2 e.1‖ ^ 2 else 0) := by
        refine sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp only [canonA, norm_mul, mul_pow]
        split_ifs <;> simp
    _ = _ := by rw [← Finset.sum_mul, hq, one_mul, Fintype.sum_prod_type, sum_comm]

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] in
lemma normSq_canonA (x₀ : X) (φ : Rec N → Reg X Y E → ℂ) :
    normSq (canonA x₀ φ) = ∑ ρ, normSq (φ ρ) := by
  have := sum_canonA x₀ φ (fun _ _ => true)
  simpa [normSq] using this

omit [AddCommGroup Y] [Fintype M] [Fintype X'] in
lemma projMsg_canonA (x₀ : X) {r : ℕ} (V : VAdv X Y E M X' (r + 1)) (φ : Rec N → Reg X Y E → ℂ)
    (d : M) (ℓ : Rec N) :
    projMsg (msgT V) (d, ℓ) (canonA x₀ φ) = canonA x₀ (fun ρ => if ρ = ℓ then
      projMsg (msgOf (nodeAt V ℓ N) (Nat.succ_pos r)) d (φ ℓ) else 0) := by
  funext ω
  obtain ⟨q, o, ρ⟩ := ω
  simp only [projMsg, msgT, canonA, Prod.mk.injEq]
  by_cases hρ : ρ = ℓ
  · subst hρ
    by_cases hm : msgOf (nodeAt V ρ N) (Nat.succ_pos r) o = d <;> simp [hm, projMsg]
  · simp [hρ]

omit [AddCommGroup Y] [DecidableEq M] in
lemma depth_contOf {r : ℕ} (V : VAdv X Y E M X' (r + 1)) (hd : depth V ≤ N) (ℓ : Rec N)
    (d : M) (xx : X × X') : depth (contOf (nodeAt V ℓ N) d xx) ≤ N := by
  obtain ⟨m, c, hmc⟩ := leaf_succ (leaf_nodeAt V hd ℓ)
  have h1 := depth_nodeAt_le V ℓ N
  rw [hmc] at h1 ⊢
  exact (depth_cont_le m c d xx).trans (h1.trans hd)

/-- **The output probability does not change** ("We show that the output probability and the
distributions of the messages do not change"): game `b` run with the fixed-schedule adversary
(from `𝖰 = |x₀⟩|+⟩`, record `ℓ`) has the output probability of game `b` run with `A`. -/
theorem game_fixed (x₀ : X) (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (V : VAdv X Y E M X' r), depth V ≤ N → ∀ (ℓ : Rec N) (H : X → Y)
      (ψ : Reg X Y E → ℂ),
      gameProbFrom b (extP P N) (toFixed N V ℓ) H (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0)) =
        vProbFrom b P V H ψ
  | 0, V, hd, ℓ, H, ψ => by
      rw [← path_sum H V ψ (fun W φ => vProbFrom b P W H φ) (fun _ _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ => rfl) (fun W => vProbFrom_zero b P W H) N le_rfl]
      show ∑ ω, (if accT V ω then ‖stageA H N _ _ ω‖ ^ 2 else 0) = _
      rw [stageA_fixed]
      refine (sum_canonA x₀ _ (fun o ρ => accOf (nodeAt V ρ N) o)).trans ?_
      refine sum_congr rfl fun ρ _ => ?_
      obtain ⟨a, ha⟩ := leaf_zero (leaf_nodeAt V hd ρ)
      rw [ha]
      rfl
  | r + 1, V, hd, ℓ, H, ψ => by
      rw [← path_sum H V ψ (fun W φ => vProbFrom b P W H φ) (fun _ _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ => rfl) (fun W => vProbFrom_zero b P W H) N le_rfl]
      show ∑ dl : M × Rec N, ∑ xx : X × X', P.p dl.1 xx * ((Fintype.card Y : ℝ)⁻¹ *
        ∑ y' : Y, gameProbFrom b (extP P N) (toFixed N (contOf (nodeAt V dl.2 N) dl.1 xx) dl.2)
          (if b then Function.update H xx.1 y' else H)
          (projMsg (msgT V) dl (stageA H N (fun i => (stU V ℓ i).unitary)
            (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0))))) = _
      rw [stageA_fixed, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun ℓ' _ => ?_
      simp_rw [projMsg_canonA, game_fixed x₀ b P _ (depth_contOf V hd ℓ' _ _)]
      obtain ⟨m, c, hmc⟩ := leaf_succ (leaf_nodeAt V hd ℓ')
      rw [hmc]
      rfl

/-- **The messages do not change**: the expectation of `f` of the `(j+1)`-th message `d` is the
same for the fixed-schedule adversary (whose messages are `(d, ℓ)`) as for `A`. -/
theorem msg_fixed (x₀ : X) (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (V : VAdv X Y E M X' r), depth V ≤ N → ∀ (ℓ : Rec N) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ),
      msgExpFrom b (extP P N) (fun d => f d.1) (toFixed N V ℓ) H
          (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0)) j = vExpFrom b P f V H ψ j
  | 0, V, hd, ℓ, H, ψ, j => by
      rw [← path_sum H V ψ (fun W φ => vExpFrom b P f W H φ j) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun W => vExpFrom_zero b P f W H j) N le_rfl]
      symm
      refine sum_eq_zero fun ρ _ => ?_
      obtain ⟨a, ha⟩ := leaf_zero (leaf_nodeAt V hd ρ)
      rw [ha]
      rfl
  | r + 1, V, hd, ℓ, H, ψ, 0 => by
      rw [← path_sum H V ψ (fun W φ => vExpFrom b P f W H φ 0) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun W => vExpFrom_zero b P f W H 0) N le_rfl]
      show ∑ dl : M × Rec N, normSq (projMsg (msgT V) dl (stageA H N
        (fun i => (stU V ℓ i).unitary) (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0)))) *
          f dl.1 = _
      rw [stageA_fixed, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun ℓ' _ => ?_
      simp_rw [projMsg_canonA, normSq_canonA]
      obtain ⟨m, c, hmc⟩ := leaf_succ (leaf_nodeAt V hd ℓ')
      rw [hmc]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_eq_single ℓ']
      · simp only [ite_true]
        rfl
      · intro ρ _ hρ; simp [hρ, normSq]
      · intro h; exact (h (mem_univ _)).elim
  | r + 1, V, hd, ℓ, H, ψ, j + 1 => by
      rw [← path_sum H V ψ (fun W φ => vExpFrom b P f W H φ (j + 1)) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun W => vExpFrom_zero b P f W H (j + 1)) N le_rfl]
      show ∑ dl : M × Rec N, ∑ xx : X × X', P.p dl.1 xx * ((Fintype.card Y : ℝ)⁻¹ *
        ∑ y' : Y, msgExpFrom b (extP P N) (fun d => f d.1)
          (toFixed N (contOf (nodeAt V dl.2 N) dl.1 xx) dl.2)
          (if b then Function.update H xx.1 y' else H)
          (projMsg (msgT V) dl (stageA H N (fun i => (stU V ℓ i).unitary)
            (canonA x₀ (fun ρ => if ρ = ℓ then ψ else 0)))) j) = _
      rw [stageA_fixed, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun ℓ' _ => ?_
      simp_rw [projMsg_canonA, msg_fixed x₀ b P f _ (depth_contOf V hd ℓ' _ _)]
      obtain ⟨m, c, hmc⟩ := leaf_succ (leaf_nodeAt V hd ℓ')
      rw [hmc]
      rfl

end Game

/-! ## 8. Dummy queries are free: the count of `claim:ghhm-count` over real queries -/

section Count

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] {N : ℕ}

open FourierJaeger

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma suppInv_zero {R n K : ℕ} : SuppInv (X := X) (Y := Y) (E := E) (R := R) n K 0 :=
  fun _ hq => absurd rfl hq

/-- One round of the original stage in way (b) adds at most one non-zero table entry, and only
for a query node. -/
lemma suppInv_nStep {R n K : ℕ} {r : ℕ} (V : VAdv X Y E M X' r) (o : Bool)
    {w : JB X Y E R → ℂ} (h : SuppInv n K w) :
    SuppInv (n + if isQ V then 1 else 0) K (nStep QB V o w) := by
  cases V with
  | unitary U nx =>
      cases o
      · exact suppInv_unitary U h
      · exact suppInv_zero
  | query nx =>
      cases o
      · exact suppInv_query h
      · exact suppInv_zero
  | meas f c =>
      intro q hq
      simp only [nStep] at hq
      split_ifs at hq
      · exact h q hq
      · exact absurd rfl hq
  | call m c =>
      cases o
      · simpa [nStep, isQ] using h
      · simpa [nStep, isQ] using (suppInv_zero : SuppInv (R := R) n K 0)
  | done a =>
      cases o
      · simpa [nStep, isQ] using h
      · simpa [nStep, isQ] using (suppInv_zero : SuppInv (R := R) n K 0)

/-- **The count along a record**: in the branch of the record `ρ`, every basis state in the
support has at most `n` plus the number of real queries of the first `k` rounds non-zero table
entries. -/
lemma suppInv_stAt {R n K : ℕ} {r : ℕ} (V : VAdv X Y E M X' r) {w₀ : JB X Y E R → ℂ}
    (h : SuppInv n K w₀) : ∀ (k : ℕ) (ρ : Rec N),
      SuppInv (n + realQ V ρ k) K (stAt QB V w₀ ρ k)
  | 0, ρ => by
      simp only [stAt, realQ, add_zero]
      split_ifs
      · exact h
      · exact suppInv_zero
  | k + 1, ρ => by
      simp only [stAt, realQ]
      have := suppInv_nStep (nodeAt V ρ k) (ρ.get k) (suppInv_stAt V h k (ρ.clr k))
      rwa [realQ_clr V ρ k k le_rfl, add_assoc] at this

lemma runB_exchIf_canon (x₀ : X) {R : ℕ} (b : Bool) (x : X)
    (φ : Rec N → JB X Y E (R + 1) → ℂ) :
    runB (exchIf b x) (canon x₀ φ) = canon x₀ (fun ρ => runB (exchIf b x) (φ ρ)) := by
  unfold exchIf
  cases b
  · rfl
  · rfl

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] in
lemma suppInv_slice {R n : ℕ} {w : JB X Y E (R + 1) → ℂ} (h : SuppInv n 1 w)
    (f₀ : AddChar Y ℂ) : SuppInv n 0 (fun q : JB X Y E R => w (q.1, q.2.1, Fin.cons f₀ q.2.2)) := by
  intro q hq
  obtain ⟨h1, h2⟩ := h _ hq
  exact ⟨h1, fun k _ => by simpa using h2 k.succ (by simp)⟩

/-- **Claim `claim:ghhm-count` with the real queries** ("a dummy query changes no register
`𝖧_u`. The argument of `claim:ghhm-count` therefore shows that every basis state in the support
has at most as many non-zero entries as real queries recorded in it"): in the run of the
algorithm `D` of `GhhmPaper` for the fixed-schedule adversary, along the records `h` of the
messages, every basis state in the support just before the message `j` has at most `qh j`
non-zero table entries, when `A` (here the stage `V`, with `c` queries made before it) meets the
query bound `qh` on every path. -/
theorem count_fixed [Fintype M] [DecidableEq M] [Fintype X'] (x₀ : X) (b : Bool) :
    ∀ {r : ℕ} (V : VAdv X Y E M X' r), depth V ≤ N → ∀ (ℓ : Rec N) (c : ℕ) (qh : Fin r → ℕ),
      V.QBound c qh → ∀ (h : Hist (M × Rec N) X X' Y r) (j : ℕ) (hj : j < r),
      (∀ i : Fin r, (i : ℕ) < j → h i ≠ none) → ∀ (w₀ : JB X Y E r → ℂ), SuppInv c 0 w₀ →
      ∀ q, runB (opsTo x₀ b (toFixed N V ℓ) h j) (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0))
        q ≠ 0 → (univ.filter fun u => q.2.1 u ≠ 0).card ≤ qh ⟨j, hj⟩
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | r + 1, V, hd, ℓ, c, qh, hQ, h, j, hj, hv, w₀, hw, q => by
      have hst : runB (stageOps N (fun i => (stU V ℓ i).unitary))
          (canon x₀ (fun ρ => if ρ = ℓ then w₀ else 0)) =
          canon x₀ (fun ρ => stAt QB V w₀ ρ N) := by
        rw [runB_stageOps_eq, stage_canon x₀ (qok_B x₀)]
      -- the leaf reached along a record, and the bound there
      have hleaf : ∀ ρ : Rec N, ∃ m cn, nodeAt V ρ N = .call m cn :=
        fun ρ => leaf_succ (leaf_nodeAt V hd ρ)
      have hQρ : ∀ ρ : Rec N, (nodeAt V ρ N).QBound (c + realQ V ρ N) qh :=
        fun ρ => qBound_nodeAt V ρ c qh hQ N
      rcases j with _ | j
      · -- the message `0`: the stage, then the projection onto the message
        intro hq
        simp only [toFixed, opsTo, runB_append, hst, runB_cons, runB_nil] at hq
        have hq' : canon x₀ (fun ρ => stAt QB V w₀ ρ N) q ≠ 0 := by
          intro h0
          apply hq
          simp only [stepB, h0, ite_self]
        have hφ : stAt QB V w₀ q.1.2.2 N (q.1.2.1, q.2) ≠ 0 := by
          intro h0; apply hq'; simp [canon, h0]
        have h1 := ((suppInv_stAt V hw N q.1.2.2) _ hφ).1
        obtain ⟨m, cn, hmc⟩ := hleaf q.1.2.2
        have h2 := hQρ q.1.2.2
        rw [hmc] at h2
        exact h1.trans h2.1
      · -- the message `j + 1`: the stage, the projection onto the recorded message `(d, ℓ')`,
        -- the exchange (game `1`), and the following stages
        obtain ⟨⟨⟨d, ℓ'⟩, xx, y⟩, h0⟩ :=
          Option.ne_none_iff_exists'.mp (hv 0 (Nat.succ_pos j))
        intro hq
        have hops : opsTo x₀ b (toFixed N V ℓ) h (j + 1) = opsTo x₀ b
            (Adv.call N (fun i => (stU V ℓ i).unitary) (msgT V)
              (fun d xx => toFixed N (contOf (nodeAt V d.2 N) d.1 xx) d.2)) h (j + 1) := rfl
        rw [hops] at hq
        simp only [opsTo, h0, runB_append, hst, runB_cons, runB_nil] at hq
        -- the projection onto `(d, ℓ')`
        set W : JB X Y E (r + 1) → ℂ := runB (exchIf b xx.1) (fun p =>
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
        -- the following stages, on the register `𝖹₀` sliced off
        have hlift := congrFun (runB_map_lift (q.2.2 0)
          (opsTo x₀ b (toFixed N (contOf (nodeAt V ℓ' N) d xx) ℓ') (Fin.tail h) j)
          (canon x₀ (fun ρ => runB (exchIf b xx.1) (if ρ = ℓ' then (fun p =>
            if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
              else 0) else 0)))) (q.1, q.2.1, Fin.tail q.2.2)
        simp only [Fin.cons_self_tail] at hlift
        have hq2 := hlift ▸ hq
        have hcanon : (fun q' : JB X Y (EF X Y E N) r => canon x₀ (fun ρ => runB (exchIf b xx.1)
            (if ρ = ℓ' then (fun p =>
              if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
                else 0) else 0)) (q'.1, q'.2.1, Fin.cons (q.2.2 0) q'.2.2)) =
            canon x₀ (fun ρ => if ρ = ℓ' then
              (fun p : JB X Y E r => W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) else 0) := by
          funext q'
          simp only [canon, hW]
          by_cases hρ : q'.1.2.2 = ℓ'
          · simp [hρ]
          · simp only [hρ, ite_false]
            unfold exchIf
            cases b <;> simp [runB_cons, runB_nil, stepB]
        have hq3 : runB (opsTo x₀ b (toFixed N (contOf (nodeAt V ℓ' N) d xx) ℓ') (Fin.tail h) j)
            (canon x₀ (fun ρ => if ρ = ℓ' then
              (fun p : JB X Y E r => W (p.1, p.2.1, Fin.cons (q.2.2 0) p.2.2)) else 0))
            (q.1, q.2.1, Fin.tail q.2.2) ≠ 0 := by
          convert hq2 using 2
          exact hcanon.symm
        -- the count of the following stages
        obtain ⟨m, cn, hmc⟩ := hleaf ℓ'
        have hQ' : (contOf (nodeAt V ℓ' N) d xx).QBound (c + realQ V ℓ' N) (Fin.tail qh) := by
          have h2 := hQρ ℓ'
          rw [hmc] at h2 ⊢
          exact h2.2 d xx
        have hW1 : SuppInv (c + realQ V ℓ' N) 1 W := by
          have hP : SuppInv (c + realQ V ℓ' N) 0 (fun p : JB X Y E (r + 1) =>
              if msgOf (nodeAt V ℓ' N) (Nat.succ_pos r) p.1 = d then stAt QB V w₀ ℓ' N p
                else 0) := by
            intro p hp
            dsimp only at hp
            split_ifs at hp
            · exact suppInv_stAt V hw N ℓ' p hp
            · exact absurd rfl hp
          rw [hW]
          unfold exchIf
          cases b
          · exact hP.mono le_rfl (Nat.zero_le _)
          · exact suppInv_exch xx.1 (Nat.succ_pos r) hP
        have := count_fixed x₀ b (contOf (nodeAt V ℓ' N) d xx) (depth_contOf V hd ℓ' d xx) ℓ'
          (c + realQ V ℓ' N) (Fin.tail qh) hQ' (Fin.tail h) j (by omega)
          (fun i hi => hv i.succ (by simp; omega)) _ (suppInv_slice hW1 (q.2.2 0))
          (q.1, q.2.1, Fin.tail q.2.2) hq3
        exact this

end Count

/-! ## 9. The algorithm `D` for the fixed-schedule adversary, and the lemma -/

section Main

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {r : ℕ}

/-- The initial state of the fixed-schedule adversary: `𝖰 = |x₀⟩|+⟩` ("The first stage prepares
`𝖰` in the state `|0^m⟩|+⟩`"), the empty record, and `A`'s initial state. -/
def initF (x₀ : X) (N : ℕ) (init : Reg X Y E → ℂ) : Reg X Y (EF X Y E N) → ℂ :=
  canonA x₀ (fun ρ => if ρ = Rec.zero then init else 0)

omit [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] in
lemma normSq_initF (x₀ : X) (N : ℕ) (init : Reg X Y E → ℂ) :
    normSq (initF x₀ N init) = normSq init := by
  unfold initF
  rw [normSq_canonA, sum_eq_single Rec.zero]
  · simp
  · intro ρ _ hρ; simp [hρ, normSq]
  · intro h; exact (h (mem_univ _)).elim

variable [DecidableEq X']

/-- **The algorithm `D'`**: the algorithm `D` of the proof of `thm:ghhm` (`GhhmPaper.algD`) for
the fixed-schedule adversary `toFixed (depth A) A`, from its initial state `initF`. It makes `r`
queries to the in-place oracle on `W`. -/
noncomputable def algD' (P : MsgDist M X X') (x₀ : X) (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    O2H.Alg (WReg X Y r) (EReg X Y (EF X Y E (depth A)) (M × Rec (depth A)) X' r) Unit r :=
  algD (extP P (depth A)) x₀ (toFixed (depth A) A Rec.zero) (initF x₀ (depth A) init)
    (by rw [normSq_initF, hinit])

/-- **The hiding probabilities of `D'`**: `p_b = Pr[1 ← G^{ghhm}_b(A)]` (the hiding
probabilities of `D` for the fixed-schedule adversary, `GhhmPaper.hiding_D`, and the fixed
schedule does not change the output probability, `game_fixed`). -/
theorem hiding_D' (P : MsgDist M X X') (x₀ : X) (b : Bool) (A : VAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) (hinit : normSq init = 1) :
    O2H.hidingProb (algD' P x₀ A init hinit) distD b = vProb b P A init := by
  unfold algD'
  rw [hiding_D]
  unfold gameProb vProb initF
  congr 1
  exact sum_congr rfl fun H _ => game_fixed x₀ b P A le_rfl Rec.zero H init

omit [DecidableEq X'] in
/-- The messages of the fixed-schedule adversary have the distribution of those of `A`:
`p^{j+1}_{max,b}` is the same. -/
theorem pMax_fixed [Nonempty X] (P : MsgDist M X X') (x₀ : X) (b : Bool)
    (A : VAdv X Y E M X' r) (init : Reg X Y E → ℂ) (j : Fin r) :
    pMax b (extP P (depth A)) (toFixed (depth A) A Rec.zero) (initF x₀ (depth A) init) j =
      vpMax b P A init j := by
  unfold pMax vpMax initF
  congr 1
  exact sum_congr rfl fun H _ => msg_fixed x₀ b P P.maxMarg A le_rfl Rec.zero H init j

omit [DecidableEq Y] [Fintype E] [DecidableEq E] [DecidableEq X'] in
lemma deltaB0_initF (x₀ : X) (N : ℕ) (init : Reg X Y E → ℂ) {R : ℕ} :
    FourierJaeger.deltaB0 (R := R) (w0 (initF x₀ N init)) =
      canon x₀ (fun ρ => if ρ = Rec.zero then FourierJaeger.deltaB0 (w0 init) else 0) := by
  funext q
  simp only [FourierJaeger.deltaB0, w0, initF, canonA, canon]
  by_cases hρ : q.1.2.2 = Rec.zero <;> by_cases h2 : q.2.2 = 0 <;> by_cases h1 : q.2.1 = 0 <;>
    simp [hρ, h1, h2, FourierJaeger.deltaB0, w0]

omit [DecidableEq X'] in
/-- **Claim `claim:ghhm-count` for `D'`, counting real queries only** ("With
`claim:ghhm-count` established for these `q̂_j`"): just before the query `j` of `D'`, in the
branch of the records `h`, every basis state in the support has at most `qh j` non-zero table
entries (`count_fixed`, from `A.QBound 0 qh`). -/
theorem claim_count_real (x₀ : X) (b : Bool) (A : VAdv X Y E M X' r) {qh : Fin r → ℕ}
    (hq : A.QBound 0 qh) (init : Reg X Y E → ℂ) (h : Hist (M × Rec (depth A)) X X' Y r)
    (j : Fin r) (hv : ∀ i : Fin r, (i : ℕ) < j → h i ≠ none)
    (w : FourierJaeger.JB X Y (EF X Y E (depth A)) r)
    (hw : phiB x₀ b (toFixed (depth A) A Rec.zero) (initF x₀ (depth A) init) h j w ≠ 0) :
    (univ.filter fun u => w.2.1 u ≠ 0).card ≤ qh j := by
  unfold phiB at hw
  rw [deltaB0_initF] at hw
  exact count_fixed x₀ b A le_rfl Rec.zero 0 qh hq h j j.2 hv _ (suppInv_deltaB0 init) w hw

/-- **The one-way probability of the query `j` of `D'`**: at most `qh j · p^{j+1}_{max,b}`.
The proof of `GhhmPaper.oneWay_le_j` with the count of real queries (`claim_count_real`) in
place of `q̂_j`. -/
theorem oneWay_le_j' [Nonempty X] (P : MsgDist M X X') (x₀ : X) (b : Bool)
    (A : VAdv X Y E M X' r) {qh : Fin r → ℕ} (hq : A.QBound 0 qh) (init : Reg X Y E → ℂ)
    (j : Fin r) :
    O2H.diffMass (Equiv.refl _) permP' (PsiD (extP P (depth A)) x₀ b
        (toFixed (depth A) A Rec.zero) (initF x₀ (depth A) init) j) ≤
      qh j * pMax b (extP P (depth A)) (toFixed (depth A) A Rec.zero)
        (initF x₀ (depth A) init) j := by
  set N := depth A
  set P' := extP P N
  set A' := toFixed N A Rec.zero
  set init' := initF x₀ N init
  rw [diffMass_PsiD, pMax_eq x₀ b P' A' init' j, mul_sum]
  calc ∑ h : Hist (M × Rec N) X X' Y r, wtH P' (j + 1) h *
        ∑ w : FourierJaeger.JB X Y (EF X Y E N) r,
        (if (Rof x₀ j (h j), w.2) ≠ permP' (Rof x₀ j (h j), w.2) then
          ‖phiB x₀ b A' init' h j w‖ ^ 2 else 0)
      ≤ ∑ h : Hist (M × Rec N) X X' Y r, wtH P' (j + 1) h *
        ∑ w : FourierJaeger.JB X Y (EF X Y E N) r,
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
          sum_comm (s := (univ : Finset (Slot (M × Rec N) X X' Y)))]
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
        refine slot_bound P' d (∏ k : {k // k ≠ j}, wt P' (j + 1) k (g k))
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
          -- **Dummy queries are free**: the count of real queries, at most `qh j`.
          refine claim_count_real x₀ b A hq init _ j (fun i hi => ?_) w hφ
          have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
          rw [splitE_symm_ne _ _ _ i hij]
          intro hn
          apply hW
          refine prod_eq_zero (mem_univ ⟨i, hij⟩) ?_
          rw [hn]
          simp [wt]
          omega

/-- **The one-way bound for `D'`** ("the rest of the proof of `thm:ghhm` applies unchanged"):
`r ω_b ≤ ∑_j qh_j p^j_{max,b} = Σ_b`, with the running bounds `qh` of the real queries. -/
theorem oneWay_D'_le [Nonempty X] (P : MsgDist M X X') (x₀ : X) (b : Bool)
    (A : VAdv X Y E M X' r) {qh : Fin r → ℕ} (hq : A.QBound 0 qh) (init : Reg X Y E → ℂ)
    (hinit : normSq init = 1) :
    (r : ℝ) * O2H.oneWayProb (algD' P x₀ A init hinit) distD b ≤ vSigma b P A init qh := by
  unfold O2H.oneWayProb O2H.oneWayProbAt
  rw [Fintype.sum_unique]
  have hμ : (distD (X := X) (Y := Y) (r := r)).μ default = 1 := rfl
  have h0 : (distD (X := X) (Y := Y) (r := r)).P₀ default = Equiv.refl _ := rfl
  have h1 : (distD (X := X) (Y := Y) (r := r)).P₁ default = permP' := rfl
  have hz : (distD (X := X) (Y := Y) (r := r)).z default = () := rfl
  have hP : (if b then (permP' : Equiv.Perm (WReg X Y r)) else Equiv.refl _) = permB b := rfl
  rw [hμ, h0, h1, hz, one_mul, hP]
  have hS : ∑ i : Fin r, O2H.diffMass (Equiv.refl _) permP'
      ((algD' P x₀ A init hinit).stateAt (permB b) () i) ≤ vSigma b P A init qh := by
    unfold vSigma
    refine sum_le_sum fun i _ => ?_
    unfold algD'
    rw [stateAt_eq _ x₀ b _ _ _ i i.2.le, dite_eq_left i.2, ← pMax_fixed P x₀ b A init i]
    exact oneWay_le_j' P x₀ b A hq init i
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [Nat.cast_zero, zero_mul]
    exact le_trans (by simp) hS
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]
    exact hS

end Main

section Lemma

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']
  {r : ℕ}

/-- **Lemma `lem:ghhm-variable` (variable numbers of queries), the note's proof**: for
`e ∈ {1/2, 1}`, `|Pr[G₀]^e - Pr[G₁]^e| ≤ √Σ₀ + √Σ₁ ≤ 2 √(∑ⱼ q̂ⱼ p^j_max)` with the running
bounds `q̂ⱼ = qh j` of the real queries. The bound is `O2H.o2h` applied to the algorithm `D'`
(`algD'`: the algorithm `D` of the proof of `thm:ghhm` for the fixed-schedule adversary
`toFixed`); its hiding probabilities are `Pr[1 ← G^{ghhm}_b(A)]` (`hiding_D'`), and its one-way
probabilities are bounded with the count of real queries (`oneWay_D'_le`). -/
theorem lem_ghhm_variable_paper [Nonempty X] (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {qh : Fin r → ℕ} (hq : A.QBound 0 qh) {init : Reg X Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (vProb false P A init) - Real.sqrt (vProb true P A init)| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ∧
      |vProb false P A init - vProb true P A init| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh)) ∧
    Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ≤
      2 * Real.sqrt (∑ j : Fin r,
        (qh j : ℝ) * max (vpMax false P A init j) (vpMax true P A init j)) := by
  classical
  -- The algorithm `D'` and Theorem `thm:o2h` applied to it with `q = r`.
  obtain ⟨h1, h2⟩ := O2H.o2h (algD' P (Classical.arbitrary X) A init hinit) distD
  rw [hiding_D', hiding_D'] at h1 h2
  -- The one-way probabilities: `r ω_b ≤ Σ_b`, counting real queries only.
  have hw : ∀ b, Real.sqrt (r * O2H.oneWayProb (algD' P (Classical.arbitrary X) A init hinit)
      distD b) ≤ Real.sqrt (vSigma b P A init qh) :=
    fun b => Real.sqrt_le_sqrt (oneWay_D'_le P _ b A hq init hinit)
  have hle := add_le_add (hw false) (hw true)
  -- `p^j_{max,b} ≤ p^j_max`.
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

end Lemma

end

end ShrincsSecurity.ReproNote.VariablePaper
