module

public import ShrincsSecurity.ReproNote.ReadsCor

/-!
# Reprogramming note: query bounds over executions

The note bounds the queries (and, in Section 6, the counts `k_j`) "over all executions of" the two
games. `Variable.VAdv.QBound`, `Reads.RAdv.KBound`, `ReadsCor.RAdv.QBefore` and
`ReadsCor.RAdv.InputsOK` require their bounds on every path of the program tree, also on paths of
probability zero. This file states the bounds over executions and proves the lemmas under them:

* `VAdv.QBoundOn b P H ψ k qh`: in game `b` from the oracle `H` and the state `ψ`, the bound is
  required only at calls whose message `d` has a non-zero projected state, and only along sampled
  points `xx` of positive probability. An *execution* is a path reached in this way, in either game
  and from any initial oracle: the hypothesis is `∀ b H, A.QBoundOn b P H init 0 qh`.
* `RAdv.KBoundOn`, `RAdv.QBeforeOn`, `RAdv.InputsOKOn`: the same for `Repro^ret`.
* Every path bound implies the execution bound (`QBound.toOn`, `KBound.toOn`, …), and the lemmas of
  Sections 5 and 6 hold under the execution bounds (`lem_ghhm_variable_exec`, `lem_repro_exec`,
  `cor_repro_half_exec`, `lem_repro_reads_exec`, `cor_reads_distinct_exec`,
  `cor_reads_attempts_exec`).

Route: pruning. From `A` the proofs build a tree that meets the bound on every path and has the
same game values: a subtree reached only with zero states (in both games, from every initial
oracle) is replaced by a query-free one with the same remaining calls, and the input of a call
is redefined outside the support of the live states; zero states contribute nothing, so
`vProb`, `vpMax` and `retProb` do not change. The path-based lemmas then apply.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Exec

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.Repro
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.ReadsCor

/-! ## Pruning

The proofs prune the tree: a subtree that every execution reaches with the zero state is replaced
by a subtree that satisfies the bound on every path and reaches the same (zero) contribution. The
pruning follows the set of all current game states `(b, H, ψ)` (game, oracle, state). -/

section Prune

/-- A game, the current oracle and the current (unnormalised) state. -/
private abbrev StV (X Y E : Type*) := Bool × (X → Y) × (Reg X Y E → ℂ)

variable {X Y E : Type*}

/-- Every state of `S` vanishes. -/
private def Dead (S : Set (StV X Y E)) : Prop := ∀ e ∈ S, e.2.2 = 0

/-- The states after a unitary. -/
private def stU [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    [DecidableEq E] (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (S : Set (StV X Y E)) :
    Set (StV X Y E) :=
  (fun e => (e.1, e.2.1, U.1.mulVec e.2.2)) '' S

/-- The states after a query. -/
private def stQ [AddCommGroup Y] (S : Set (StV X Y E)) : Set (StV X Y E) :=
  (fun e => (e.1, e.2.1, queryA e.2.1 e.2.2)) '' S

/-- The states after a measurement with outcome `o`. -/
private def stMeas (f : Reg X Y E → Bool) (o : Bool) (S : Set (StV X Y E)) : Set (StV X Y E) :=
  (fun e => (e.1, e.2.1, fun r => if f r = o then e.2.2 r else 0)) '' S

private lemma queryA_zero [AddCommGroup Y] (H : X → Y) :
    queryA H (0 : Reg X Y E → ℂ) = 0 := rfl

private lemma meas_zero {α : Type*} [DecidableEq α] (f : Reg X Y E → α) (o : α) :
    (fun r => if f r = o then (0 : Reg X Y E → ℂ) r else 0) = 0 := by
  funext r; simp

private lemma mulVec_ne_zero [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    [DecidableEq E] (U : Matrix.unitaryGroup (Reg X Y E) ℂ) {ψ : Reg X Y E → ℂ} (h : ψ ≠ 0) :
    U.1.mulVec ψ ≠ 0 := by
  intro h0
  apply h
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  calc ψ = (U.1ᴴ * U.1).mulVec ψ := by rw [hU, Matrix.one_mulVec]
    _ = U.1ᴴ.mulVec (U.1.mulVec ψ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

private lemma queryA_ne_zero [AddCommGroup Y] (H : X → Y) {ψ : Reg X Y E → ℂ} (h : ψ ≠ 0) :
    queryA H ψ ≠ 0 := by
  intro h0
  apply h
  funext s
  have := congrFun h0 ((s.1.1, s.1.2 + H s.1.1), s.2)
  simpa [queryA] using this

private lemma exists_proj_ne_zero {α : Type*} [DecidableEq α] (f : Reg X Y E → α)
    {ψ : Reg X Y E → ℂ} (h : ψ ≠ 0) : ∃ a, (fun r => if f r = a then ψ r else 0) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := Function.ne_iff.mp h
  refine ⟨f ρ, fun h0 => hρ ?_⟩
  simpa using congrFun h0 ρ

end Prune

/-! ## Section 5 -/

section Variable

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- The query bound over the executions of game `b` from the oracle `H` and the state `ψ`: at a
call, for every message with a non-zero projected state, at most `qh 0` queries so far, and the
same for the continuations along sampled points of positive probability. -/
def _root_.ShrincsSecurity.ReproNote.Variable.VAdv.QBoundOn (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ}, VAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℕ → (Fin r → ℕ) → Prop
  | _, .unitary U next, H, ψ, k, qh => next.QBoundOn b P H (U.1.mulVec ψ) k qh
  | _, .query next, H, ψ, k, qh => next.QBoundOn b P H (queryA H ψ) (k + 1) qh
  | _, .meas f cont, H, ψ, k, qh =>
      ∀ o, (cont o).QBoundOn b P H (fun r => if f r = o then ψ r else 0) k qh
  | _, .call msg cont, H, ψ, k, qh =>
      ∀ d, projMsg msg d ψ ≠ 0 → k ≤ qh 0 ∧
        ∀ xx, P.p d xx ≠ 0 → ∀ y' : Y,
          (cont d xx).QBoundOn b P (if b then Function.update H xx.1 y' else H)
            (projMsg msg d ψ) k (Fin.tail qh)
  | _, .done _, _, _, _, _ => True

omit [Fintype M] in
/-- A bound on every path is a bound over the executions. -/
theorem QBound.toOn {r : ℕ} (A : VAdv X Y E M X' r) {k : ℕ} {qh : Fin r → ℕ}
    (h : A.QBound k qh) (b : Bool) (P : MsgDist M X X') (H : X → Y) (ψ : Reg X Y E → ℂ) :
    A.QBoundOn b P H ψ k qh := by
  induction A generalizing k H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ih h H _
  | meas f cont ih => exact fun o => ih o (h o) H _
  | call msg cont ih =>
      exact fun d _ => ⟨h.1, fun xx _ y' => ih d xx (h.2 d xx) _ _⟩
  | done accept => trivial

/-! ### Pruning a `VAdv` -/

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_zero (msg : Reg X Y E → M) (d : M) :
    projMsg msg d (0 : Reg X Y E → ℂ) = 0 :=
  meas_zero msg d

private lemma vProbFrom_zero (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y), vProbFrom b P A H 0 = 0
  | _, .unitary U next, H => by rw [vProbFrom, Matrix.mulVec_zero, vProbFrom_zero]
  | _, .query next, H => by rw [vProbFrom, queryA_zero, vProbFrom_zero]
  | _, .meas f cont, H => by simp only [vProbFrom, meas_zero, vProbFrom_zero, sum_const_zero]
  | _, .call msg cont, H => by
      simp only [vProbFrom, projMsg_zero, vProbFrom_zero, sum_const_zero, mul_zero]
  | _, .done a, H => by simp [vProbFrom]

private lemma vExpFrom_zero (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (j : ℕ), vExpFrom b P f A H 0 j = 0
  | _, .unitary U next, H, j => by rw [vExpFrom, Matrix.mulVec_zero, vExpFrom_zero]
  | _, .query next, H, j => by rw [vExpFrom, queryA_zero, vExpFrom_zero]
  | _, .meas g cont, H, j => by simp only [vExpFrom, meas_zero, vExpFrom_zero, sum_const_zero]
  | _, .call msg cont, H, 0 => by simp [vExpFrom, projMsg, normSq]
  | _, .call msg cont, H, j + 1 => by
      simp only [vExpFrom, projMsg_zero, vExpFrom_zero, sum_const_zero, mul_zero]
  | _, .done a, H, j => by simp [vExpFrom]

omit [Fintype M] in
private lemma qBoundOn_zero (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (k : ℕ) (qh : Fin r → ℕ),
      A.QBoundOn b P H 0 k qh
  | _, .unitary U next, H, k, qh => by
      rw [VAdv.QBoundOn, Matrix.mulVec_zero]; exact qBoundOn_zero b P next H k qh
  | _, .query next, H, k, qh => by
      rw [VAdv.QBoundOn, queryA_zero]; exact qBoundOn_zero b P next H (k + 1) qh
  | _, .meas f cont, H, k, qh => by
      rw [VAdv.QBoundOn]; intro o; rw [meas_zero]; exact qBoundOn_zero b P (cont o) H k qh
  | _, .call msg cont, H, k, qh => by
      rw [VAdv.QBoundOn]; intro d hd; exact absurd (meas_zero msg d) hd
  | _, .done _, _, _, _ => trivial

omit [Fintype M] in
/-- A non-zero state over the executions bounds the count by every later `qh j`. -/
private lemma le_of_qBoundOn (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (k : ℕ)
      (qh : Fin r → ℕ), A.QBoundOn b P H ψ k qh → ψ ≠ 0 → ∀ j, k ≤ qh j
  | _, .unitary U next, H, ψ, k, qh, h, hψ =>
      le_of_qBoundOn b P next H _ k qh h (mulVec_ne_zero U hψ)
  | _, .query next, H, ψ, k, qh, h, hψ => fun j =>
      (Nat.le_succ k).trans (le_of_qBoundOn b P next H _ (k + 1) qh h (queryA_ne_zero H hψ) j)
  | _, .meas f cont, H, ψ, k, qh, h, hψ => by
      obtain ⟨o, ho⟩ := exists_proj_ne_zero f hψ
      exact le_of_qBoundOn b P (cont o) H _ k qh (h o) ho
  | _, .call msg cont, H, ψ, k, qh, h, hψ => by
      obtain ⟨d, hd⟩ := exists_proj_ne_zero msg hψ
      obtain ⟨hk, hc⟩ := h d hd
      have hs : ∑ xx, P.p d xx ≠ 0 := by rw [P.sum_p d]; exact one_ne_zero
      obtain ⟨xx, -, hxx⟩ := exists_ne_zero_of_sum_ne_zero hs
      intro j
      exact Fin.cases (motive := fun j => k ≤ qh j) hk
        (fun j => le_of_qBoundOn b P (cont d xx) _ _ k _ (hc xx hxx 0) hd j) j
  | _, .done _, _, _, _, _, _, _ => fun j => j.elim0

/-- Delete the queries of a tree. -/
private def stripV : ∀ {r : ℕ}, VAdv X Y E M X' r → VAdv X Y E M X' r
  | _, .unitary U next => .unitary U (stripV next)
  | _, .query next => stripV next
  | _, .meas f cont => .meas f fun o => stripV (cont o)
  | _, .call msg cont => .call msg fun d xx => stripV (cont d xx)
  | _, .done a => .done a

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
private lemma qBound_stripV :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (k : ℕ) (qh : Fin r → ℕ), (∀ j, k ≤ qh j) →
      (stripV A).QBound k qh
  | _, .unitary U next, k, qh, h => by
      rw [stripV, VAdv.QBound]; exact qBound_stripV next k qh h
  | _, .query next, k, qh, h => by
      rw [stripV]; exact qBound_stripV next k qh h
  | _, .meas f cont, k, qh, h => by
      rw [stripV, VAdv.QBound]; exact fun o => qBound_stripV (cont o) k qh h
  | _, .call msg cont, k, qh, h => by
      rw [stripV, VAdv.QBound]
      exact ⟨h 0, fun d xx => qBound_stripV (cont d xx) k _ fun j => h j.succ⟩
  | _, .done a, _, _, _ => by rw [stripV, VAdv.QBound]; trivial

/-- The states after the message `d` and the sampled point `xx`. -/
private def stCallV (P : MsgDist M X X') (msg : Reg X Y E → M) (d : M) (xx : X × X')
    (S : Set (StV X Y E)) : Set (StV X Y E) :=
  {e' | ∃ e ∈ S, P.p d xx ≠ 0 ∧ ∃ y' : Y,
    e' = (e.1, if e.1 then Function.update e.2.1 xx.1 y' else e.2.1, projMsg msg d e.2.2)}

open Classical in
/-- Prune the subtrees that every state of `S` reaches with the zero state. -/
private noncomputable def pruneV (P : MsgDist M X X') :
    ∀ {r : ℕ}, VAdv X Y E M X' r → Set (StV X Y E) → VAdv X Y E M X' r
  | _, .unitary U next, S => .unitary U (pruneV P next (stU U S))
  | _, .query next, S => .query (pruneV P next (stQ S))
  | _, .meas f cont, S => .meas f fun o =>
      if Dead (stMeas f o S) then stripV (cont o) else pruneV P (cont o) (stMeas f o S)
  | _, .call msg cont, S => .call msg fun d xx =>
      if Dead (stCallV P msg d xx S) then stripV (cont d xx)
      else pruneV P (cont d xx) (stCallV P msg d xx S)
  | _, .done a, _ => .done a

private lemma vProbFrom_pruneV (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (S : Set (StV X Y E)) (H : X → Y)
      (ψ : Reg X Y E → ℂ), (b, H, ψ) ∈ S → vProbFrom b P (pruneV P A S) H ψ = vProbFrom b P A H ψ
  | _, .unitary U next, S, H, ψ, h => by
      rw [pruneV, vProbFrom, vProbFrom]
      exact vProbFrom_pruneV b P next _ H _ (Set.mem_image_of_mem _ h)
  | _, .query next, S, H, ψ, h => by
      rw [pruneV, vProbFrom, vProbFrom]
      exact vProbFrom_pruneV b P next _ H _ (Set.mem_image_of_mem _ h)
  | _, .meas f cont, S, H, ψ, h => by
      rw [pruneV, vProbFrom, vProbFrom]
      refine sum_congr rfl fun o _ => ?_
      have hm : (b, H, fun r => if f r = o then ψ r else 0) ∈ stMeas f o S :=
        Set.mem_image_of_mem _ h
      split_ifs with hd
      · have h0 : (fun r => if f r = o then ψ r else 0) = 0 := hd _ hm
        rw [h0, vProbFrom_zero, vProbFrom_zero]
      · exact vProbFrom_pruneV b P (cont o) _ H _ hm
  | _, .call msg cont, S, H, ψ, h => by
      rw [pruneV, vProbFrom, vProbFrom]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => ?_
      by_cases hp : P.p d xx = 0
      · rw [hp, zero_mul, zero_mul]
      congr 2
      refine sum_congr rfl fun y' _ => ?_
      have hm : (b, (if b then Function.update H xx.1 y' else H), projMsg msg d ψ) ∈
          stCallV P msg d xx S := ⟨(b, H, ψ), h, hp, y', rfl⟩
      by_cases hd : Dead (stCallV P msg d xx S)
      · have h0 : projMsg msg d ψ = 0 := hd _ hm
        rw [ite_eq_left hd, h0, vProbFrom_zero, vProbFrom_zero]
      · rw [ite_eq_right hd]
        exact vProbFrom_pruneV b P (cont d xx) _ _ _ hm
  | _, .done a, S, H, ψ, _ => by rw [pruneV]

private lemma vExpFrom_pruneV (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (S : Set (StV X Y E)) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), (b, H, ψ) ∈ S →
      vExpFrom b P f (pruneV P A S) H ψ j = vExpFrom b P f A H ψ j
  | _, .unitary U next, S, H, ψ, j, h => by
      rw [pruneV, vExpFrom, vExpFrom]
      exact vExpFrom_pruneV b P f next _ H _ j (Set.mem_image_of_mem _ h)
  | _, .query next, S, H, ψ, j, h => by
      rw [pruneV, vExpFrom, vExpFrom]
      exact vExpFrom_pruneV b P f next _ H _ j (Set.mem_image_of_mem _ h)
  | _, .meas g cont, S, H, ψ, j, h => by
      rw [pruneV, vExpFrom, vExpFrom]
      refine sum_congr rfl fun o _ => ?_
      have hm : (b, H, fun r => if g r = o then ψ r else 0) ∈ stMeas g o S :=
        Set.mem_image_of_mem _ h
      split_ifs with hd
      · have h0 : (fun r => if g r = o then ψ r else 0) = 0 := hd _ hm
        rw [h0, vExpFrom_zero, vExpFrom_zero]
      · exact vExpFrom_pruneV b P f (cont o) _ H _ j hm
  | _, .call msg cont, S, H, ψ, 0, _ => by rw [pruneV, vExpFrom, vExpFrom]
  | _, .call msg cont, S, H, ψ, j + 1, h => by
      rw [pruneV, vExpFrom, vExpFrom]
      refine sum_congr rfl fun d _ => sum_congr rfl fun xx _ => ?_
      by_cases hp : P.p d xx = 0
      · rw [hp, zero_mul, zero_mul]
      congr 2
      refine sum_congr rfl fun y' _ => ?_
      have hm : (b, (if b then Function.update H xx.1 y' else H), projMsg msg d ψ) ∈
          stCallV P msg d xx S := ⟨(b, H, ψ), h, hp, y', rfl⟩
      by_cases hd : Dead (stCallV P msg d xx S)
      · have h0 : projMsg msg d ψ = 0 := hd _ hm
        rw [ite_eq_left hd, h0, vExpFrom_zero, vExpFrom_zero]
      · rw [ite_eq_right hd]
        exact vExpFrom_pruneV b P f (cont d xx) _ _ _ j hm
  | _, .done a, S, H, ψ, j, _ => by rw [pruneV]

omit [Fintype M] in
/-- The pruned tree satisfies the bound on every path. -/
private lemma qBound_pruneV (P : MsgDist M X X') :
    ∀ {r : ℕ} (A : VAdv X Y E M X' r) (S : Set (StV X Y E)) (k : ℕ) (qh : Fin r → ℕ),
      (∀ e ∈ S, A.QBoundOn e.1 P e.2.1 e.2.2 k qh) → (∃ e ∈ S, e.2.2 ≠ 0) →
      (pruneV P A S).QBound k qh
  | _, .unitary U next, S, k, qh, hS, hl => by
      rw [pruneV, VAdv.QBound]
      refine qBound_pruneV P next _ k qh ?_ ?_
      · rintro _ ⟨e, he, rfl⟩
        exact hS e he
      · obtain ⟨e, he, hne⟩ := hl
        exact ⟨_, Set.mem_image_of_mem _ he, mulVec_ne_zero U hne⟩
  | _, .query next, S, k, qh, hS, hl => by
      rw [pruneV, VAdv.QBound]
      refine qBound_pruneV P next _ (k + 1) qh ?_ ?_
      · rintro _ ⟨e, he, rfl⟩
        exact hS e he
      · obtain ⟨e, he, hne⟩ := hl
        exact ⟨_, Set.mem_image_of_mem _ he, queryA_ne_zero _ hne⟩
  | _, .meas f cont, S, k, qh, hS, hl => by
      rw [pruneV, VAdv.QBound]
      intro o
      obtain ⟨e₀, he₀, hne₀⟩ := hl
      split_ifs with hd
      · exact qBound_stripV _ k qh (le_of_qBoundOn _ P _ _ _ k qh (hS e₀ he₀) hne₀)
      · refine qBound_pruneV P (cont o) _ k qh ?_ ?_
        · rintro _ ⟨e, he, rfl⟩
          exact hS e he o
        · simp only [Dead, not_forall] at hd
          obtain ⟨e, he, hne⟩ := hd
          exact ⟨e, he, hne⟩
  | _, .call msg cont, S, k, qh, hS, hl => by
      rw [pruneV, VAdv.QBound]
      obtain ⟨e₀, he₀, hne₀⟩ := hl
      have hall := le_of_qBoundOn _ P _ _ _ k qh (hS e₀ he₀) hne₀
      refine ⟨hall 0, fun d xx => ?_⟩
      split_ifs with hd
      · exact qBound_stripV _ k _ fun j => hall j.succ
      · refine qBound_pruneV P (cont d xx) _ k _ ?_ ?_
        · rintro _ ⟨e, he, hp, y', rfl⟩
          by_cases hz : projMsg msg d e.2.2 = 0
          · rw [hz]; exact qBoundOn_zero _ P _ _ k _
          · exact (hS e he d hz).2 xx hp y'
        · simp only [Dead, not_forall] at hd
          obtain ⟨e, he, hne⟩ := hd
          exact ⟨e, he, hne⟩
  | _, .done a, _, _, _, _, _ => by rw [pruneV, VAdv.QBound]; trivial

/-- The pruned tree of an adversary with the bounds over executions. -/
private lemma exists_pruneV (P : MsgDist M X X') {r : ℕ} (A : VAdv X Y E M X' r)
    {qh : Fin r → ℕ} {init : Reg X Y E → ℂ} (hq : ∀ b H, A.QBoundOn b P H init 0 qh)
    (hinit : normSq init = 1) :
    ∃ A' : VAdv X Y E M X' r, A'.QBound 0 qh ∧
      (∀ b H, vProbFrom b P A' H init = vProbFrom b P A H init) ∧
      ∀ b f H j, vExpFrom b P f A' H init j = vExpFrom b P f A H init j := by
  have hne : init ≠ 0 := by
    rintro rfl
    simp [normSq] at hinit
  let S : Set (StV X Y E) := {e | e.2.2 = init}
  refine ⟨pruneV P A S, qBound_pruneV P A S 0 qh ?_ ?_, fun b H => ?_, fun b f H j => ?_⟩
  · rintro e (he : e.2.2 = init)
    rw [he]; exact hq e.1 e.2.1
  · exact ⟨(true, fun _ => 0, init), rfl, hne⟩
  · exact vProbFrom_pruneV b P A S H init rfl
  · exact vExpFrom_pruneV b P f A S H init j rfl

variable [Nonempty X] {r : ℕ}

/-- **Lemma `lem:ghhm-variable` with the bounds over executions** (the note's hypothesis). -/
theorem lem_ghhm_variable_exec (P : MsgDist M X X') (A : VAdv X Y E M X' r) {qh : Fin r → ℕ}
    {init : Reg X Y E → ℂ} (hq : ∀ b H, A.QBoundOn b P H init 0 qh) (hinit : normSq init = 1) :
    (|Real.sqrt (vProb false P A init) - Real.sqrt (vProb true P A init)| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ∧
      |vProb false P A init - vProb true P A init| ≤
        Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh)) ∧
    Real.sqrt (vSigma false P A init qh) + Real.sqrt (vSigma true P A init qh) ≤
      2 * Real.sqrt (∑ j : Fin r,
        (qh j : ℝ) * max (vpMax false P A init j) (vpMax true P A init j)) := by
  obtain ⟨A', hA', hp, he⟩ := exists_pruneV P A hq hinit
  have hprob : ∀ b, vProb b P A' init = vProb b P A init := fun b => by
    simp only [vProb, hp]
  have hmax : ∀ b j, vpMax b P A' init j = vpMax b P A init j := fun b j => by
    simp only [vpMax, he]
  have hsig : ∀ b, vSigma b P A' init qh = vSigma b P A init qh := fun b => by
    simp only [vSigma, hmax]
  have h := lem_ghhm_variable P A' hA' hinit
  simp only [hprob, hsig, hmax] at h
  exact h

end Variable

section Repro

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂]
  [DecidableEq X₂] [Nonempty X₂] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] {R : ℕ}

/-- **Lemma `lem:repro` with the bounds over executions.** -/
theorem lem_repro_exec (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 qh)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨A', hA', hp, -⟩ := exists_pruneV (reproDist X₁ X₂) A hq hinit
  have hprob : ∀ b, reproProb b A' init = reproProb b A init := fun b => by
    simp only [Repro.reproProb, vProb, hp]
  have h := lem_repro A' hA' hinit
  simp only [hprob] at h
  exact h

/-- **Corollary `cor:repro-half` with the bounds over executions.** -/
theorem cor_repro_half_exec (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 qh)
    (hinit : normSq init = 1) :
    reproProb false A init ≤
        2 * reproProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      reproProb true A init ≤
        2 * reproProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨A', hA', hp, -⟩ := exists_pruneV (reproDist X₁ X₂) A hq hinit
  have hprob : ∀ b, reproProb b A' init = reproProb b A init := fun b => by
    simp only [Repro.reproProb, vProb, hp]
  have h := cor_repro_half A' hA' hinit
  simp only [hprob] at h
  exact h

end Repro

/-! ## Section 6 -/

section Reads

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The count `k_j ≤ qh j` over the executions of `Repro_b^ret` from `H` and `ψ`: at a call, for
every input with a non-zero projected state. -/
def _root_.ShrincsSecurity.ReproNote.Reads.RAdv.KBoundOn (b : Bool) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → List X₂ →
      (Fin r → ℕ) → Prop
  | _, .unitary U next, H, ψ, k, prev, qh => next.KBoundOn b H (U.1.mulVec ψ) k prev qh
  | _, .query next, H, ψ, k, prev, qh => next.KBoundOn b H (queryA H ψ) (k + 1) prev qh
  | _, .meas f cont, H, ψ, k, prev, qh =>
      ∀ o, (cont o).KBoundOn b H (fun r => if f r = o then ψ r else 0) k prev qh
  | _, .call msg cont, H, ψ, k, prev, qh =>
      ∀ d, projMsg msg d ψ ≠ 0 → k + prev.count d ≤ qh 0 ∧
        ∀ x₁ (y' : Y),
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).KBoundOn b
            (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) k (d :: prev)
            (Fin.tail qh)
  | _, .done _, _, _, _, _, _ => True

/-- At most `q` queries before every call, over the executions. -/
def _root_.ShrincsSecurity.ReproNote.Reads.RAdv.QBeforeOn (b : Bool) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → ℕ → Prop
  | _, .unitary U next, H, ψ, k, q => next.QBeforeOn b H (U.1.mulVec ψ) k q
  | _, .query next, H, ψ, k, q => next.QBeforeOn b H (queryA H ψ) (k + 1) q
  | _, .meas f cont, H, ψ, k, q =>
      ∀ o, (cont o).QBeforeOn b H (fun r => if f r = o then ψ r else 0) k q
  | _, .call msg cont, H, ψ, k, q =>
      ∀ d, projMsg msg d ψ ≠ 0 → k ≤ q ∧
        ∀ x₁ (y' : Y),
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).QBeforeOn b
            (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) k q
  | _, .done _, _, _, _, _ => True

/-- The inputs of the calls satisfy `ok`, over the executions. -/
def _root_.ShrincsSecurity.ReproNote.Reads.RAdv.InputsOKOn (b : Bool)
    (ok : List X₂ → X₂ → Prop) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → List X₂ → Prop
  | _, .unitary U next, H, ψ, prev => next.InputsOKOn b ok H (U.1.mulVec ψ) prev
  | _, .query next, H, ψ, prev => next.InputsOKOn b ok H (queryA H ψ) prev
  | _, .meas f cont, H, ψ, prev =>
      ∀ o, (cont o).InputsOKOn b ok H (fun r => if f r = o then ψ r else 0) prev
  | _, .call msg cont, H, ψ, prev =>
      ∀ d, projMsg msg d ψ ≠ 0 → ok prev d ∧
        ∀ x₁ (y' : Y),
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).InputsOKOn b ok
            (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) (d :: prev)
  | _, .done _, _, _, _ => True

/-- A count bound on every path is a count bound over the executions. -/
theorem KBound.toOn {r : ℕ} (A : RAdv X₁ X₂ Y E r) {k : ℕ} {prev : List X₂}
    {qh : Fin r → ℕ} (h : A.KBound k prev qh) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    A.KBoundOn b H ψ k prev qh := by
  induction A generalizing k prev H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ih h H _
  | meas f cont ih => exact fun o => ih o (h o) H _
  | call msg cont ih =>
      intro d hd
      obtain ⟨ρ, hρ⟩ := Function.ne_iff.mp hd
      have hmsg : msg ρ = d := by
        by_contra hne
        exact hρ (by simp [projMsg, hne])
      subst hmsg
      exact ⟨(h ρ).1, fun x₁ y' => ih _ _ _ ((h ρ).2 x₁ _) _ _⟩
  | done accept => trivial

/-! ### Pruning a `RAdv` -/

private lemma retProbFrom_zero (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y), retProbFrom b A H 0 = 0
  | _, .unitary U next, H => by rw [retProbFrom, Matrix.mulVec_zero, retProbFrom_zero]
  | _, .query next, H => by rw [retProbFrom, queryA_zero, retProbFrom_zero]
  | _, .meas f cont, H => by
      simp only [retProbFrom, meas_zero, retProbFrom_zero, sum_const_zero]
  | _, .call msg cont, H => by
      simp only [retProbFrom, projMsg_zero, retProbFrom_zero, sum_const_zero, mul_zero]
  | _, .done a, H => by simp [retProbFrom]

private lemma kBoundOn_zero (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (k : ℕ) (prev : List X₂)
      (qh : Fin r → ℕ), A.KBoundOn b H 0 k prev qh
  | _, .unitary U next, H, k, prev, qh => by
      rw [RAdv.KBoundOn, Matrix.mulVec_zero]; exact kBoundOn_zero b next H k prev qh
  | _, .query next, H, k, prev, qh => by
      rw [RAdv.KBoundOn, queryA_zero]; exact kBoundOn_zero b next H (k + 1) prev qh
  | _, .meas f cont, H, k, prev, qh => by
      rw [RAdv.KBoundOn]; intro o; rw [meas_zero]; exact kBoundOn_zero b (cont o) H k prev qh
  | _, .call msg cont, H, k, prev, qh => by
      rw [RAdv.KBoundOn]; intro d hd; exact absurd (projMsg_zero msg d) hd
  | _, .done _, _, _, _, _ => trivial

/-- A tree without queries whose calls have the inputs `ds`. -/
private def dummyR : ∀ r : ℕ, (Fin r → X₂) → RAdv X₁ X₂ Y E r
  | 0, _ => .done fun _ => false
  | r + 1, ds => .call (fun _ => ds 0) fun _ _ _ => dummyR r (Fin.tail ds)

omit [AddCommGroup Y] in
private lemma kBound_dummyR_mono :
    ∀ (r : ℕ) (ds : Fin r → X₂) (k k' : ℕ) (prev : List X₂) (qh : Fin r → ℕ), k ≤ k' →
      (dummyR r ds : RAdv X₁ X₂ Y E r).KBound k' prev qh →
      (dummyR r ds : RAdv X₁ X₂ Y E r).KBound k prev qh
  | 0, _, _, _, _, _, _, _ => by rw [dummyR, RAdv.KBound]; trivial
  | r + 1, ds, k, k', prev, qh, hk, h => by
      rw [dummyR, RAdv.KBound] at h ⊢
      intro ρ
      obtain ⟨h1, h2⟩ := h ρ
      exact ⟨by omega, fun x₁ y => kBound_dummyR_mono r _ k k' _ _ hk (h2 x₁ y)⟩

/-- A non-zero state over the executions gives a tree without queries that satisfies the count
bound on every path. -/
private lemma exists_dummyR [Nonempty X₁] (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (k : ℕ)
      (prev : List X₂) (qh : Fin r → ℕ), A.KBoundOn b H ψ k prev qh → ψ ≠ 0 →
      ∃ ds, (dummyR r ds : RAdv X₁ X₂ Y E r).KBound k prev qh
  | _, .unitary U next, H, ψ, k, prev, qh, h, hψ =>
      exists_dummyR b next H _ k prev qh h (mulVec_ne_zero U hψ)
  | _, .query next, H, ψ, k, prev, qh, h, hψ => by
      obtain ⟨ds, hds⟩ := exists_dummyR b next H _ (k + 1) prev qh h (queryA_ne_zero H hψ)
      exact ⟨ds, kBound_dummyR_mono _ ds k (k + 1) prev qh (Nat.le_succ k) hds⟩
  | _, .meas f cont, H, ψ, k, prev, qh, h, hψ => by
      obtain ⟨o, ho⟩ := exists_proj_ne_zero f hψ
      exact exists_dummyR b (cont o) H _ k prev qh (h o) ho
  | _, .call msg cont, H, ψ, k, prev, qh, h, hψ => by
      obtain ⟨d, hd⟩ := exists_proj_ne_zero msg hψ
      obtain ⟨hk, hc⟩ := h d hd
      obtain ⟨ds, hds⟩ := exists_dummyR b _ _ _ k _ _ (hc (Classical.arbitrary X₁) 0) hd
      refine ⟨Fin.cons d ds, ?_⟩
      rw [dummyR, RAdv.KBound]
      intro _
      simp only [Fin.cons_zero, Fin.tail_cons]
      exact ⟨hk, fun _ _ => hds⟩
  | _, .done _, _, _, _, _, _, _, _ => ⟨Fin.elim0, by rw [dummyR, RAdv.KBound]; trivial⟩

open Classical in
/-- A tree without queries with the count bound on every path, if there is one. -/
private noncomputable def fillR {r : ℕ} (k : ℕ) (prev : List X₂) (qh : Fin r → ℕ)
    (T : RAdv X₁ X₂ Y E r) : RAdv X₁ X₂ Y E r :=
  if h : ∃ ds, (dummyR r ds : RAdv X₁ X₂ Y E r).KBound k prev qh then dummyR r h.choose else T

omit [AddCommGroup Y] in
private lemma kBound_fillR {r : ℕ} {k : ℕ} {prev : List X₂} {qh : Fin r → ℕ}
    (T : RAdv X₁ X₂ Y E r) (h : ∃ ds, (dummyR r ds : RAdv X₁ X₂ Y E r).KBound k prev qh) :
    (fillR k prev qh T).KBound k prev qh := by
  rw [fillR, dite_eq_left h]
  exact h.choose_spec

open Classical in
/-- The input of a call, changed outside the support of the states of `S` to an input that some
state of `S` makes with a non-zero projected state. -/
private noncomputable def msgR (msg : Reg (X₁ × X₂) Y E → X₂) (S : Set (StV (X₁ × X₂) Y E)) :
    Reg (X₁ × X₂) Y E → X₂ := fun ρ =>
  if ∃ e ∈ S, e.2.2 ρ ≠ 0 then msg ρ
  else if h : ∃ d, ∃ e ∈ S, projMsg msg d e.2.2 ≠ 0 then h.choose else msg ρ

omit [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] in
private lemma msgR_eq {msg : Reg (X₁ × X₂) Y E → X₂} {S : Set (StV (X₁ × X₂) Y E)}
    {ρ : Reg (X₁ × X₂) Y E} (h : ∃ e ∈ S, e.2.2 ρ ≠ 0) : msgR msg S ρ = msg ρ := by
  simp only [msgR]
  rw [ite_eq_left h]

omit [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] in
private lemma projMsg_msgR (msg : Reg (X₁ × X₂) Y E → X₂) (S : Set (StV (X₁ × X₂) Y E))
    (d : X₂) {b : Bool} {H : X₁ × X₂ → Y} {ψ : Reg (X₁ × X₂) Y E → ℂ} (he : (b, H, ψ) ∈ S) :
    projMsg (msgR msg S) d ψ = projMsg msg d ψ := by
  funext ρ
  by_cases hρ : ψ ρ = 0
  · simp [projMsg, hρ]
  · simp only [projMsg, msgR_eq ⟨_, he, hρ⟩]

omit [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] in
private lemma exists_msgR (msg : Reg (X₁ × X₂) Y E → X₂) (S : Set (StV (X₁ × X₂) Y E))
    (hl : ∃ e ∈ S, e.2.2 ≠ 0) (ρ : Reg (X₁ × X₂) Y E) :
    ∃ e ∈ S, projMsg msg (msgR msg S ρ) e.2.2 ≠ 0 := by
  by_cases h1 : ∃ e ∈ S, e.2.2 ρ ≠ 0
  · obtain ⟨e, he, hρ⟩ := h1
    refine ⟨e, he, fun h0 => hρ ?_⟩
    simpa [projMsg, msgR_eq ⟨e, he, hρ⟩] using congrFun h0 ρ
  · have h2 : ∃ d, ∃ e ∈ S, projMsg msg d e.2.2 ≠ 0 := by
      obtain ⟨e, he, hne⟩ := hl
      obtain ⟨d, hd⟩ := exists_proj_ne_zero msg hne
      exact ⟨d, e, he, hd⟩
    have hm : msgR msg S ρ = h2.choose := by
      simp only [msgR]
      rw [ite_eq_right h1, dite_eq_left h2]
    rw [hm]
    exact h2.choose_spec

/-- The states after the call on `d` with randomizer `x₁` and returned value `y`. -/
private def stCallR (msg : Reg (X₁ × X₂) Y E → X₂) (d : X₂) (x₁ : X₁) (y : Y)
    (S : Set (StV (X₁ × X₂) Y E)) : Set (StV (X₁ × X₂) Y E) :=
  {e' | ∃ e ∈ S, ∃ y' : Y,
    (if e.1 then Function.update e.2.1 (x₁, d) y' else e.2.1) (x₁, d) = y ∧
    e' = (e.1, if e.1 then Function.update e.2.1 (x₁, d) y' else e.2.1, projMsg msg d e.2.2)}

open Classical in
/-- Prune the subtrees that every state of `S` reaches with the zero state. -/
private noncomputable def pruneR :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → Set (StV (X₁ × X₂) Y E) → ℕ → List X₂ → (Fin r → ℕ) →
      RAdv X₁ X₂ Y E r
  | _, .unitary U next, S, k, prev, qh => .unitary U (pruneR next (stU U S) k prev qh)
  | _, .query next, S, k, prev, qh => .query (pruneR next (stQ S) (k + 1) prev qh)
  | _, .meas f cont, S, k, prev, qh => .meas f fun o =>
      if Dead (stMeas f o S) then fillR k prev qh (cont o)
      else pruneR (cont o) (stMeas f o S) k prev qh
  | _, .call msg cont, S, k, prev, qh => .call (msgR msg S) fun d x₁ y =>
      if Dead (stCallR msg d x₁ y S) then fillR k (d :: prev) (Fin.tail qh) (cont d x₁ y)
      else pruneR (cont d x₁ y) (stCallR msg d x₁ y S) k (d :: prev) (Fin.tail qh)
  | _, .done a, _, _, _, _ => .done a

private lemma retProbFrom_pruneR (b : Bool) :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (S : Set (StV (X₁ × X₂) Y E)) (k : ℕ) (prev : List X₂)
      (qh : Fin r → ℕ) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), (b, H, ψ) ∈ S →
      retProbFrom b (pruneR A S k prev qh) H ψ = retProbFrom b A H ψ
  | _, .unitary U next, S, k, prev, qh, H, ψ, h => by
      rw [pruneR, retProbFrom, retProbFrom]
      exact retProbFrom_pruneR b next _ k prev qh H _ (Set.mem_image_of_mem _ h)
  | _, .query next, S, k, prev, qh, H, ψ, h => by
      rw [pruneR, retProbFrom, retProbFrom]
      exact retProbFrom_pruneR b next _ (k + 1) prev qh H _ (Set.mem_image_of_mem _ h)
  | _, .meas f cont, S, k, prev, qh, H, ψ, h => by
      rw [pruneR, retProbFrom, retProbFrom]
      refine sum_congr rfl fun o _ => ?_
      have hm : (b, H, fun r => if f r = o then ψ r else 0) ∈ stMeas f o S :=
        Set.mem_image_of_mem _ h
      by_cases hd : Dead (stMeas f o S)
      · have h0 : (fun r => if f r = o then ψ r else 0) = 0 := hd _ hm
        rw [ite_eq_left hd, h0, retProbFrom_zero, retProbFrom_zero]
      · rw [ite_eq_right hd]
        exact retProbFrom_pruneR b (cont o) _ k prev qh H _ hm
  | _, .call msg cont, S, k, prev, qh, H, ψ, h => by
      rw [pruneR, retProbFrom, retProbFrom]
      refine sum_congr rfl fun d _ => ?_
      rw [projMsg_msgR msg S d h]
      congr 1
      refine sum_congr rfl fun x₁ _ => ?_
      congr 1
      refine sum_congr rfl fun y' _ => ?_
      have hm : (b, (if b then Function.update H (x₁, d) y' else H), projMsg msg d ψ) ∈
          stCallR msg d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d)) S :=
        ⟨(b, H, ψ), h, y', rfl, rfl⟩
      by_cases hd : Dead (stCallR msg d x₁
          ((if b then Function.update H (x₁, d) y' else H) (x₁, d)) S)
      · have h0 : projMsg msg d ψ = 0 := hd _ hm
        rw [ite_eq_left hd, h0, retProbFrom_zero, retProbFrom_zero]
      · rw [ite_eq_right hd]
        exact retProbFrom_pruneR b (cont _ _ _) _ k _ _ _ _ hm
  | _, .done a, _, _, _, _, _, _, _ => by rw [pruneR]

/-- The pruned tree satisfies the count bound on every path. -/
private lemma kBound_pruneR [Nonempty X₁] :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (S : Set (StV (X₁ × X₂) Y E)) (k : ℕ) (prev : List X₂)
      (qh : Fin r → ℕ), (∀ e ∈ S, A.KBoundOn e.1 e.2.1 e.2.2 k prev qh) →
      (∃ e ∈ S, e.2.2 ≠ 0) → (pruneR A S k prev qh).KBound k prev qh
  | _, .unitary U next, S, k, prev, qh, hS, hl => by
      rw [pruneR, RAdv.KBound]
      refine kBound_pruneR next _ k prev qh ?_ ?_
      · rintro _ ⟨e, he, rfl⟩
        exact hS e he
      · obtain ⟨e, he, hne⟩ := hl
        exact ⟨_, Set.mem_image_of_mem _ he, mulVec_ne_zero U hne⟩
  | _, .query next, S, k, prev, qh, hS, hl => by
      rw [pruneR, RAdv.KBound]
      refine kBound_pruneR next _ (k + 1) prev qh ?_ ?_
      · rintro _ ⟨e, he, rfl⟩
        exact hS e he
      · obtain ⟨e, he, hne⟩ := hl
        exact ⟨_, Set.mem_image_of_mem _ he, queryA_ne_zero _ hne⟩
  | _, .meas f cont, S, k, prev, qh, hS, hl => by
      rw [pruneR, RAdv.KBound]
      intro o
      obtain ⟨e₀, he₀, hne₀⟩ := hl
      by_cases hd : Dead (stMeas f o S)
      · rw [ite_eq_left hd]
        exact kBound_fillR _ (exists_dummyR e₀.1 _ _ _ k prev qh (hS e₀ he₀) hne₀)
      · rw [ite_eq_right hd]
        refine kBound_pruneR (cont o) _ k prev qh ?_ ?_
        · rintro _ ⟨e, he, rfl⟩
          exact hS e he o
        · simp only [Dead, not_forall] at hd
          obtain ⟨e, he, hne⟩ := hd
          exact ⟨e, he, hne⟩
  | _, .call msg cont, S, k, prev, qh, hS, hl => by
      rw [pruneR, RAdv.KBound]
      intro ρ
      obtain ⟨e, he, hd⟩ := exists_msgR msg S hl ρ
      obtain ⟨hk, hc⟩ := hS e he _ hd
      refine ⟨hk, fun x₁ y => ?_⟩
      by_cases hdd : Dead (stCallR msg (msgR msg S ρ) x₁ y S)
      · rw [ite_eq_left hdd]
        exact kBound_fillR _ (exists_dummyR e.1 _ _ _ k _ _ (hc x₁ 0) hd)
      · rw [ite_eq_right hdd]
        refine kBound_pruneR _ _ k _ _ ?_ ?_
        · rintro _ ⟨e', he', y', hy, rfl⟩
          by_cases hz : projMsg msg (msgR msg S ρ) e'.2.2 = 0
          · rw [hz]
            exact kBoundOn_zero _ _ _ _ _ _
          · have h' := (hS e' he' _ hz).2 x₁ y'
            rw [hy] at h'
            exact h'
        · simp only [Dead, not_forall] at hdd
          obtain ⟨e', he', hne⟩ := hdd
          exact ⟨e', he', hne⟩
  | _, .done a, _, _, _, _, _, _ => by rw [pruneR, RAdv.KBound]; trivial

/-- The pruned tree of an algorithm with the counts bounded over executions. -/
private lemma exists_pruneR [Nonempty X₁] {r : ℕ} (A : RAdv X₁ X₂ Y E r) {qh : Fin r → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hk : ∀ b H, A.KBoundOn b H init 0 [] qh)
    (hinit : normSq init = 1) :
    ∃ A' : RAdv X₁ X₂ Y E r, A'.KBound 0 [] qh ∧
      ∀ b H, retProbFrom b A' H init = retProbFrom b A H init := by
  have hne : init ≠ 0 := by
    rintro rfl
    simp [normSq] at hinit
  let S : Set (StV (X₁ × X₂) Y E) := {e | e.2.2 = init}
  refine ⟨pruneR A S 0 [] qh, kBound_pruneR A S 0 [] qh ?_ ?_, fun b H => ?_⟩
  · rintro e (he : e.2.2 = init)
    rw [he]; exact hk e.1 e.2.1
  · exact ⟨(true, fun _ => 0, init), rfl, hne⟩
  · exact retProbFrom_pruneR b A S 0 [] qh H init rfl

private lemma kBoundOn_of_distinct (b : Bool) {q : ℕ} :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (k : ℕ)
      (prev : List X₂), A.QBeforeOn b H ψ k q →
      A.InputsOKOn b (fun prev d => d ∉ prev) H ψ prev → A.KBoundOn b H ψ k prev (fun _ => q)
  | _, .unitary U next, H, ψ, k, prev, h1, h2 => kBoundOn_of_distinct b next H _ k prev h1 h2
  | _, .query next, H, ψ, k, prev, h1, h2 =>
      kBoundOn_of_distinct b next H _ (k + 1) prev h1 h2
  | _, .meas f cont, H, ψ, k, prev, h1, h2 => fun o =>
      kBoundOn_of_distinct b (cont o) H _ k prev (h1 o) (h2 o)
  | _, .call msg cont, H, ψ, k, prev, h1, h2 => fun d hd => by
      obtain ⟨hk, hc1⟩ := h1 d hd
      obtain ⟨hn, hc2⟩ := h2 d hd
      refine ⟨?_, fun x₁ y' => kBoundOn_of_distinct b _ _ _ k _ (hc1 x₁ y') (hc2 x₁ y')⟩
      rw [List.count_eq_zero.2 hn]
      simpa using hk
  | _, .done _, _, _, _, _, _, _ => trivial

private lemma kBoundOn_of_attempts (b : Bool) {q t : ℕ} :
    ∀ {r : ℕ} (A : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (k : ℕ)
      (prev : List X₂), A.QBeforeOn b H ψ k q →
      A.InputsOKOn b (fun prev d => prev.count d < t) H ψ prev →
      A.KBoundOn b H ψ k prev (fun j => q + min (t - 1) (prev.length + j))
  | _, .unitary U next, H, ψ, k, prev, h1, h2 => kBoundOn_of_attempts b next H _ k prev h1 h2
  | _, .query next, H, ψ, k, prev, h1, h2 =>
      kBoundOn_of_attempts b next H _ (k + 1) prev h1 h2
  | _, .meas f cont, H, ψ, k, prev, h1, h2 => fun o =>
      kBoundOn_of_attempts b (cont o) H _ k prev (h1 o) (h2 o)
  | _, .call msg cont, H, ψ, k, prev, h1, h2 => fun d hd => by
      obtain ⟨hk, hc1⟩ := h1 d hd
      obtain ⟨hn, hc2⟩ := h2 d hd
      refine ⟨?_, fun x₁ y' => ?_⟩
      · have h4 := List.count_le_length (a := d) (l := prev)
        simp only [Fin.val_zero, add_zero]
        omega
      · have h6 := kBoundOn_of_attempts b _ _ _ k _ (hc1 x₁ y') (hc2 x₁ y')
        convert h6 using 1
        funext j
        simp only [Fin.tail, Fin.val_succ, List.length_cons]
        omega
  | _, .done _, _, _, _, _, _, _ => trivial

variable [Nonempty X₁] [Nonempty X₂] {R : ℕ}

omit [Nonempty X₂] in
/-- **Lemma `lem:repro-reads` with the counts bounded over executions** (the note's hypothesis). -/
theorem lem_repro_reads_exec (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hk : ∀ b H, A.KBoundOn b H init 0 [] qh)
    (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    retProb false A init ≤
        2 * retProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      retProb true A init ≤
        2 * retProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨A', hA', hp⟩ := exists_pruneR A hk hinit
  have hprob : ∀ b, retProb b A' init = retProb b A init := fun b => by
    simp only [retProb, hp]
  have h := lem_repro_reads A' hA' hinit
  simp only [hprob] at h
  exact h

omit [Nonempty X₂] in
/-- **Corollary `cor:reads-distinct` over executions.** -/
theorem cor_reads_distinct_exec (A : RAdv X₁ X₂ Y E R) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBeforeOn b H init 0 q)
    (hd : ∀ b H, A.InputsOKOn b (fun prev d => d ∉ prev) H init [])
    (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁)) ∧
    retProb false A init ≤ 2 * retProb true A init + 8 * (R * q / Fintype.card X₁) ∧
      retProb true A init ≤ 2 * retProb false A init + 8 * (R * q / Fintype.card X₁) := by
  have h := lem_repro_reads_exec A (fun b H => kBoundOn_of_distinct b A H init 0 [] (hq b H)
    (hd b H)) hinit
  have hs : (∑ _j : Fin R, ((q : ℕ) : ℝ)) = R * q := by simp
  rw [hs] at h
  exact h

omit [Nonempty X₂] in
/-- **Corollary `cor:reads-attempts` over executions.** -/
theorem cor_reads_attempts_exec {s t : ℕ} (hs : 1 ≤ s) (A : RAdv X₁ X₂ Y E (s * t)) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBeforeOn b H init 0 q)
    (ht : ∀ b H, A.InputsOKOn b (fun prev d => prev.count d < t) H init [])
    (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁)) ∧
    retProb false A init ≤ 2 * retProb true A init +
        8 * ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) ∧
      retProb true A init ≤ 2 * retProb false A init +
        8 * ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) := by
  have hk : ∀ b H, A.KBoundOn b H init 0 [] (fun j => q + min (t - 1) j) := fun b H => by
    have h := kBoundOn_of_attempts b A H init 0 [] (hq b H) (ht b H)
    simp only [List.length_nil, zero_add] at h
    exact h
  have h := lem_repro_reads_exec A hk hinit
  have hsum : (∑ j : Fin (s * t), ((q + min (t - 1) (j : ℕ) : ℕ) : ℝ)) =
      s * t * q + (2 * s - 1) * t * (t - 1) / 2 := by
    have hq' : (s * t * q : ℝ) = ∑ _j : Fin (s * t), (q : ℝ) := by simp
    rw [← sum_min_attempts (t := t) hs, hq', ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hj := j.2
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at hj
      · exact h0
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_sub ht1, Nat.cast_one]
  rw [hsum] at h
  exact h

end Reads

end ShrincsSecurity.ReproNote.Exec
