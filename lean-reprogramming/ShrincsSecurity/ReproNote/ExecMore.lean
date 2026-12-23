module

public import ShrincsSecurity.ReproNote.Exec
public import ShrincsSecurity.ReproNote.Complete
public import ShrincsSecurity.ReproNote.CompleteReads
public import ShrincsSecurity.ReproNote.ReadsPadding

/-!
# Reprogramming note: more query bounds over executions

`Exec.lean` states the query bounds of the note "over all executions" (`VAdv.QBoundOn`,
`RAdv.KBoundOn`) and proves the main lemmas under them. This file does the same for the remaining
results whose bounds were still required on every path of the program tree. Each theorem has the
conclusion of the named theorem, with the every-path hypothesis replaced by its execution form;
each execution form is implied by the path form (`*.toOn`), so the new theorems are stronger.

* **Sharper and constant-bound variants** (Sections 5, 6): `lem_ghhm_variable_sharp_exec`,
  `lem_repro_of_le_exec` (the note's "at most `q` queries in every execution"),
  `lem_repro_sharp_exec`, `lem_repro_reads_sharp_exec`.
* **Fewer than `R` calls, Section 5** (`Complete.LAdv`): `LAdv.QBoundOn` (at an output reached
  with a non-zero state, the queries so far bound every remaining `qh j`), `LAdv.QBound.toOn`,
  `qBoundOn_toVAdv` (the completion keeps it), `lem_repro_atMost_exec`,
  `lem_repro_of_le_atMost_exec`, `cor_repro_half_atMost_exec`.
* **Fewer than `R` calls, Section 6** (`CompleteReads.LRAdv`): `LRAdv.KBoundOn`,
  `LRAdv.KBound.toOn`, `kBoundOn_toRAdv_of_fresh`, `lem_repro_reads_completed_exec` (hypothesis on
  the completed algorithm, `RAdv.KBoundOn`), `lem_repro_reads_atMost_exec` (`1 ≤ R ≤ |X₂|`).
* **Padding, Section 5** (`Padding.reduce`, `reduceAfter`; `Complete.reduceK`, `reduceAfterK`):
  `SAdv.QLeOn rb b H ψ q` bounds the adversary's hash queries over the executions of the
  reduction's run in game `b` (a signing query is followed by the read-back `rb`, and the
  adversary continues from the states at its leaves, `Frag.Leaves`); `Frag.QLeOn` bounds the
  queries of a fragment over its executions, and the hypotheses on the read-back and the
  verification are required from every oracle and state. `SAdv.QLe.toOn`, `Frag.QLe.toOn`;
  `padding_count_exec`, `padding_count_after_exec` (conclusion `VAdv.QBoundOn`),
  `padding_bound_exec`, `padding_bound_after_exec`, and the same for `ReductionK`
  (`paddingK_*_exec`).
* **Padding over the run, Section 5**: `SAdv.FragsOn` (each read-back makes at most one query
  from the oracle and state the run reaches after its genuine call; a condition at the output),
  `VerifyOn` (the verification of at most one query from the state reached at the forgery),
  `Reduction.RunOn` (for `reduce`: `SAdv.QLeOn` and the read-backs; the verification, after the
  added calls, needs no budget), `Reduction.RunAfterOn` (for `reduceAfter`: also `VerifyOn`), and
  `ReductionK.RunOn`, `ReductionK.RunAfterOn`. Implied by the path form (`*.runOn_of_qLe`,
  `*.runAfterOn_of_qLe`) and by the hypotheses of `padding_*_exec` (`*.runOn_of_exec`,
  `*.runAfterOn_of_exec`); `padding_count_run`, `padding_count_after_run`, `padding_bound_run`,
  `padding_bound_after_run`, and `paddingK_*_run`.
* **Padding, Section 6** (`ReadsPadding.reduceRet`): `SAdv.QLeOnRet`, `SAdv.SignDistinctOn` (over
  the executions of the run in `Repro_b^ret`), `SAdv.QLe.toOnRet`, `SAdv.SignDistinct.toOn`;
  `reads_reduction_count_exec` (conclusion `RAdv.KBoundOn`), `reads_reduction_bound_exec`.
* **The order of the added calls over the run** (`padding_order`, `paddingK_order`,
  `reads_reduction_order`): `SAdv.OutOn` (`SAdv.OutOnRet` in `Repro_b^ret`, with the inputs of
  the calls made) walks the reduction's run to its outputs; `*.OrderOn` asks, at each output
  reached and for each second input `m` of the forgery with a non-zero projected state, that the
  added calls be on inputs other than `m` and that the verification of `m` read the oracle
  reached only on `X₁ × {m}` from the projected state (`*.VerifiesAtOn`); `*.StableOn` asks only
  that the verification have the same output probability at every oracle the added calls can
  produce (`*.VerifyStableOn`). `*.orderOn_of_verifiesAt` (the original hypotheses give
  `OrderOn`), `*.stableOn_of_orderOn`; `padding_order_run`, `padding_order_stable`,
  `paddingK_order_run`, `paddingK_order_stable`, `reads_reduction_order_run`,
  `reads_reduction_order_stable`.

Route. The sharper variants prune the tree as in `Exec.lean` (the pruning there is private, so it
is restated here) and apply the path-based theorem to the pruned tree. The other results reduce to
`Exec`'s theorems: the completion of an algorithm with fewer calls (`LAdv.toVAdv`,
`LRAdv.toRAdv`) and the reductions carry the execution bounds over, by induction along the
same run.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.ExecMore

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.Repro
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.ReadsCor

/-! ## Pruning (restated from `Exec.lean`, where it is private) -/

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

section Variable

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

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


/-! ### The sharper and constant-bound forms over executions, Section 5 -/

variable [Nonempty X] {r : ℕ}

/-- **`lem_ghhm_variable_sharp` with the bounds over executions.** -/
theorem lem_ghhm_variable_sharp_exec (P : MsgDist M X X') (A : VAdv X Y E M X' r)
    {qh : Fin r → ℕ} {init : Reg X Y E → ℂ} (hq : ∀ b H, A.QBoundOn b P H init 0 qh)
    (hinit : normSq init = 1) :
    |Real.sqrt (vProb false P A init) - Real.sqrt (vProb true P A init)| ≤
        Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
          Real.sqrt (vSigma true P A init qh))) ∧
      |vProb false P A init - vProb true P A init| ≤
        Real.sqrt (2 * (Real.sqrt (vSigma false P A init qh) *
          Real.sqrt (vSigma true P A init qh))) := by
  obtain ⟨A', hA', hp, he⟩ := exists_pruneV P A hq hinit
  have hprob : ∀ b, vProb b P A' init = vProb b P A init := fun b => by
    simp only [vProb, hp]
  have hmax : ∀ b j, vpMax b P A' init j = vpMax b P A init j := fun b j => by
    simp only [vpMax, he]
  have hsig : ∀ b, vSigma b P A' init qh = vSigma b P A init qh := fun b => by
    simp only [vSigma, hmax]
  have h := lem_ghhm_variable_sharp P A' hA' hinit
  simp only [hprob, hsig] at h
  exact h

end Variable

section Repro

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂]
  [DecidableEq X₂] [Nonempty X₂] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] {R : ℕ}

/-- **`lem_repro_of_le` over executions** (the note's "at most `q` queries in every execution"):
at most `q` queries before every call, over the executions. -/
theorem lem_repro_of_le_exec (A : ReproAdv X₁ X₂ Y E R) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ}
    (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 (fun _ => q))
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) := by
  have h := Exec.lem_repro_exec A hq hinit
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- **`lem_repro_sharp` over executions** (constant `√2`). -/
theorem lem_repro_sharp_exec (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 qh)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨A', hA', hp, -⟩ := exists_pruneV (reproDist X₁ X₂) A hq hinit
  have hprob : ∀ b, reproProb b A' init = reproProb b A init := fun b => by
    simp only [Repro.reproProb, vProb, hp]
  have h := lem_repro_sharp A' hA' hinit
  simp only [hprob] at h
  exact h

end Repro

section Reads

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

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


/-! ### The sharper form over executions, Section 6 -/

variable [Nonempty X₁] {R : ℕ}

/-- **`lem_repro_reads_sharp` with the counts bounded over executions** (constant `√2`). -/
theorem lem_repro_reads_sharp_exec (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hk : ∀ b H, A.KBoundOn b H init 0 [] qh)
    (hinit : normSq init = 1) :
    |Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        Real.sqrt 2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨A', hA', hp⟩ := exists_pruneR A hk hinit
  have hprob : ∀ b, retProb b A' init = retProb b A init := fun b => by
    simp only [retProb, hp]
  have h := lem_repro_reads_sharp A' hA' hinit
  simp only [hprob] at h
  exact h

end Reads

/-! ## Fewer than `R` calls -/

/-! ### Section 5 -/

section AtMost

open ShrincsSecurity.ReproNote.Complete

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- The query bound of `Complete.LAdv.QBound` over the executions of game `b` from the oracle
`H` and the state `ψ`: at a call, for every message with a non-zero projected state, at most
`qh 0` queries so far, and the same for the continuations along sampled points of positive
probability; at an output reached with a non-zero state, the `k` queries so far bound every
remaining `qh j` (the calls not made are made after the output). -/
def _root_.ShrincsSecurity.ReproNote.Complete.LAdv.QBoundOn (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ}, LAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℕ → (Fin r → ℕ) → Prop
  | _, .unitary U next, H, ψ, k, qh => next.QBoundOn b P H (U.1.mulVec ψ) k qh
  | _, .query next, H, ψ, k, qh => next.QBoundOn b P H (queryA H ψ) (k + 1) qh
  | _, .meas f cont, H, ψ, k, qh =>
      ∀ o, (cont o).QBoundOn b P H (fun r => if f r = o then ψ r else 0) k qh
  | _, .call msg cont, H, ψ, k, qh =>
      ∀ d, projMsg msg d ψ ≠ 0 → k ≤ qh 0 ∧
        ∀ xx, P.p d xx ≠ 0 → ∀ y' : Y,
          (cont d xx).QBoundOn b P (if b then Function.update H xx.1 y' else H)
            (projMsg msg d ψ) k (Fin.tail qh)
  | _, .done _, _, ψ, k, qh => ψ ≠ 0 → ∀ j, k ≤ qh j

omit [Fintype M] in
/-- A bound on every path is a bound over the executions. -/
theorem LAdv.QBound.toOn {r : ℕ} (A : LAdv X Y E M X' r) {k : ℕ} {qh : Fin r → ℕ}
    (h : A.QBound k qh) (b : Bool) (P : MsgDist M X X') (H : X → Y) (ψ : Reg X Y E → ℂ) :
    A.QBoundOn b P H ψ k qh := by
  induction A generalizing k H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ih h H _
  | meas f cont ih => exact fun o => ih o (h o) H _
  | call msg cont ih =>
      exact fun d _ => ⟨h.1, fun xx _ y' => ih d xx (h.2 d xx) _ _⟩
  | done accept => exact fun _ => h

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_const_eq {pad d : M} {ψ : Reg X Y E → ℂ}
    (h : projMsg (fun _ => pad) d ψ ≠ 0) : d = pad := by
  by_contra hne
  exact h (funext fun r => by simp [projMsg, Ne.symm hne])

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_const_self (pad : M) (ψ : Reg X Y E → ℂ) :
    projMsg (fun _ => pad) pad ψ = ψ :=
  funext fun r => by simp [projMsg]

omit [Fintype M] in
private lemma qBoundOn_padTail (b : Bool) (P : MsgDist M X X') (pad : M)
    (accept : Reg X Y E → Bool) :
    ∀ (r : ℕ) (H : X → Y) (ψ : Reg X Y E → ℂ) (k : ℕ) (qh : Fin r → ℕ),
      (ψ ≠ 0 → ∀ j, k ≤ qh j) → (padTail pad accept r : VAdv X Y E M X' r).QBoundOn b P H ψ k qh
  | 0, _, _, _, _, _ => trivial
  | r + 1, H, ψ, k, qh, h => by
      intro d hd
      obtain rfl := projMsg_const_eq hd
      rw [projMsg_const_self] at hd ⊢
      exact ⟨h hd 0, fun xx _ y' => qBoundOn_padTail b P _ accept r _ ψ k _
        fun hψ j => h hψ j.succ⟩

omit [Fintype M] in
/-- The conversion `LAdv.toVAdv` keeps the bound over the executions. -/
theorem qBoundOn_toVAdv (b : Bool) (P : MsgDist M X X') (pad : M) {r : ℕ}
    (A : LAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) (k : ℕ) (qh : Fin r → ℕ)
    (h : A.QBoundOn b P H ψ k qh) : (A.toVAdv pad).QBoundOn b P H ψ k qh := by
  induction A generalizing H ψ k with
  | unitary U next ih => exact ih H _ k qh h
  | query next ih => exact ih H _ (k + 1) qh h
  | meas f cont ih => exact fun o => ih o H _ k qh (h o)
  | call msg cont ih =>
      exact fun d hd => ⟨(h d hd).1, fun xx hxx y' => ih d xx _ _ k _ ((h d hd).2 xx hxx y')⟩
  | done accept => exact qBoundOn_padTail b P pad accept _ H ψ k qh h

end AtMost

section ReproAtMost

open ShrincsSecurity.ReproNote.Complete

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂]
  [DecidableEq X₂] [Nonempty X₂] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] {R : ℕ}

/-- **`lem_repro_atMost` with the bounds over executions.** -/
theorem lem_repro_atMost_exec (A : ReproLAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 qh)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproLProb false A init) - Real.sqrt (reproLProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproLProb false A init - reproLProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := Exec.lem_repro_exec (A.toVAdv (Classical.arbitrary X₂))
    (fun b H => qBoundOn_toVAdv b _ _ A H init 0 qh (hq b H)) hinit
  simpa only [reproProb_toVAdv] using h

/-- **`lem_repro_of_le_atMost` with the bound over executions.** -/
theorem lem_repro_of_le_atMost_exec (A : ReproLAdv X₁ X₂ Y E R) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ}
    (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 (fun _ => q))
    (hinit : normSq init = 1) :
    |Real.sqrt (reproLProb false A init) - Real.sqrt (reproLProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |reproLProb false A init - reproLProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) := by
  have h := lem_repro_atMost_exec A hq hinit
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- **`cor_repro_half_atMost` with the bounds over executions.** -/
theorem cor_repro_half_atMost_exec (A : ReproLAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hq : ∀ b H, A.QBoundOn b (reproDist X₁ X₂) H init 0 qh)
    (hinit : normSq init = 1) :
    reproLProb false A init ≤
        2 * reproLProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      reproLProb true A init ≤
        2 * reproLProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := Exec.cor_repro_half_exec (A.toVAdv (Classical.arbitrary X₂))
    (fun b H => qBoundOn_toVAdv b _ _ A H init 0 qh (hq b H)) hinit
  simpa only [reproProb_toVAdv] using h

end ReproAtMost

/-! ### Section 6 -/

section ReadsAtMost

open ShrincsSecurity.ReproNote.CompleteReads

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The count of `CompleteReads.LRAdv.KBound` over the executions of `Repro_b^ret` from `H` and
`ψ`: at a call, for every input with a non-zero projected state, `k_j ≤ qh 0`; at an output
reached with a non-zero state, the `k` queries so far bound every remaining `qh j`. -/
def _root_.ShrincsSecurity.ReproNote.CompleteReads.LRAdv.KBoundOn (b : Bool) :
    ∀ {r : ℕ}, LRAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → List X₂ →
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
  | _, .done _, _, ψ, k, _, qh => ψ ≠ 0 → ∀ j, k ≤ qh j

/-- A count bound on every path is a count bound over the executions. -/
theorem LRAdv.KBound.toOn {r : ℕ} (A : LRAdv X₁ X₂ Y E r) {k : ℕ} {prev : List X₂}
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
  | done accept => exact fun _ => h

private lemma kBoundOn_cmpTail (b : Bool) {R : ℕ} {cmp : List X₂ → ℕ → X₂}
    (hc : FreshCmp R cmp) (accept : Reg (X₁ × X₂) Y E → Bool) :
    ∀ (r : ℕ) (prev : List X₂) (i : ℕ) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (k : ℕ)
      (qh : Fin r → ℕ), prev.length + r ≤ R → (ψ ≠ 0 → ∀ j, k ≤ qh j) →
      (cmpTail cmp accept prev i r).KBoundOn b H ψ k prev qh
  | 0, _, _, _, _, _, _, _, _ => trivial
  | r + 1, prev, i, H, ψ, k, qh, hl, hq => by
      intro d hd
      obtain rfl := projMsg_const_eq hd
      rw [projMsg_const_self] at hd ⊢
      have hfresh : cmp prev i ∉ prev := hc prev i (by omega)
      refine ⟨by rw [List.count_eq_zero_of_not_mem hfresh, add_zero]; exact hq hd 0,
        fun x₁ y' => ?_⟩
      exact kBoundOn_cmpTail b hc accept r _ (i + 1) _ ψ k _
        (by simp only [List.length_cons]; omega) fun hψ j => hq hψ j.succ

private lemma kBoundOn_toRAdvFrom (b : Bool) {R : ℕ} {cmp : List X₂ → ℕ → X₂}
    (hc : FreshCmp R cmp) {r : ℕ} (A : LRAdv X₁ X₂ Y E r) :
    ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (k : ℕ) (prev : List X₂)
      (qh : Fin r → ℕ), prev.length + r ≤ R →
      A.KBoundOn b H ψ k prev qh → (A.toRAdvFrom cmp prev).KBoundOn b H ψ k prev qh := by
  induction A with
  | unitary U next ih => exact fun H ψ k prev qh hl hA => ih H _ k prev qh hl hA
  | query next ih => exact fun H ψ k prev qh hl hA => ih H _ (k + 1) prev qh hl hA
  | meas f cont ih => exact fun H ψ k prev qh hl hA o => ih o H _ k prev qh hl (hA o)
  | call msg cont ih =>
      intro H ψ k prev qh hl hA d hd
      refine ⟨(hA d hd).1, fun x₁ y' => ?_⟩
      exact ih _ x₁ _ _ _ k _ _ (by simp only [List.length_cons]; omega) ((hA d hd).2 x₁ y')
  | done accept =>
      exact fun H ψ k prev qh hl hA => kBoundOn_cmpTail b hc accept _ prev 0 H ψ k qh hl hA

/-- **The halting step over executions**: with fresh completing inputs, the completed algorithm
satisfies the count over the executions with the same `q̂`. -/
theorem kBoundOn_toRAdv_of_fresh (b : Bool) {R : ℕ} {cmp : List X₂ → ℕ → X₂}
    (hc : FreshCmp R cmp) (A : LRAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hk : A.KBoundOn b H ψ 0 [] qh) :
    (A.toRAdv cmp).KBoundOn b H ψ 0 [] qh :=
  kBoundOn_toRAdvFrom b hc A H ψ 0 [] qh (by simp) hk

variable [Nonempty X₁] {R : ℕ}

/-- **`lem_repro_reads_completed` with the counts of the completed algorithm bounded over
executions.** -/
theorem lem_repro_reads_completed_exec (A : LRAdv X₁ X₂ Y E R) (cmp : List X₂ → ℕ → X₂)
    {qh : Fin R → ℕ} {init : Reg (X₁ × X₂) Y E → ℂ}
    (hk : ∀ b H, (A.toRAdv cmp).KBoundOn b H init 0 [] qh) (hinit : normSq init = 1) :
    (|Real.sqrt (lrProb false A init) - Real.sqrt (lrProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |lrProb false A init - lrProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    lrProb false A init ≤
        2 * lrProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      lrProb true A init ≤
        2 * lrProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := Exec.lem_repro_reads_exec (A.toRAdv cmp) hk hinit
  simpa only [retProb_toRAdv] using h

/-- **`lem_repro_reads_atMost` with the counts bounded over executions** (`1 ≤ R ≤ |X₂|`). -/
theorem lem_repro_reads_atMost_exec (hR1 : 1 ≤ R) (hR : R ≤ Fintype.card X₂)
    (A : LRAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} {init : Reg (X₁ × X₂) Y E → ℂ}
    (hk : ∀ b H, A.KBoundOn b H init 0 [] qh) (hinit : normSq init = 1) :
    (|Real.sqrt (lrProb false A init) - Real.sqrt (lrProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |lrProb false A init - lrProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    lrProb false A init ≤
        2 * lrProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      lrProb true A init ≤
        2 * lrProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨cmp, hc⟩ := exists_freshCmp hR1 hR
  exact lem_repro_reads_completed_exec A cmp
    (fun b H => kBoundOn_toRAdv_of_fresh b hc A H init (hk b H)) hinit

end ReadsAtMost

/-! ## Padding: the reduction's run -/

section Padding

open ShrincsSecurity.ReproNote.Padding

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- Every leaf `l` of the fragment, run from the oracle `H` and the state `ψ`, is reached with a
state `ψ'` such that `P l ψ'`. -/
def _root_.ShrincsSecurity.ReproNote.Padding.Frag.Leaves {L : Type*} :
    Frag X₁ X₂ Y E L → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) →
      (L → (Reg (X₁ × X₂) Y E → ℂ) → Prop) → Prop
  | .unitary U next, H, ψ, P => next.Leaves H (U.1.mulVec ψ) P
  | .query next, H, ψ, P => next.Leaves H (queryA H ψ) P
  | .meas f cont, H, ψ, P => ∀ o, (cont o).Leaves H (fun r => if f r = o then ψ r else 0) P
  | .leaf l, _, ψ, P => P l ψ

/-- At most `m` queries over the executions of the fragment from the oracle `H` and the state
`ψ`: the bound is required only at queries reached with a non-zero state. -/
def _root_.ShrincsSecurity.ReproNote.Padding.Frag.QLeOn {L : Type*} :
    Frag X₁ X₂ Y E L → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → Prop
  | .unitary U next, H, ψ, m => next.QLeOn H (U.1.mulVec ψ) m
  | .query next, H, ψ, m => (ψ ≠ 0 → 1 ≤ m) ∧ next.QLeOn H (queryA H ψ) (m - 1)
  | .meas f cont, H, ψ, m => ∀ o, (cont o).QLeOn H (fun r => if f r = o then ψ r else 0) m
  | .leaf _, _, _, _ => True

/-- At most `m` hash queries over the executions of the adversary inside the reduction's run in
game `b` of `Repro_b`, from the oracle `H` and the state `ψ`: the bound is required only at
queries reached with a non-zero state; a signing query on an input `d` with a non-zero
projected state is followed by the reduction's read-back `rb (x₁, d)` (for every randomizer
`x₁` and every reprogrammed value `y'`), and the adversary continues from each of its leaves. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.QLeOn (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → Prop
  | _, .unitary U next, H, ψ, m => next.QLeOn rb b H (U.1.mulVec ψ) m
  | _, .query next, H, ψ, m => (ψ ≠ 0 → 1 ≤ m) ∧ next.QLeOn rb b H (queryA H ψ) (m - 1)
  | _, .meas f cont, H, ψ, m =>
      ∀ o, (cont o).QLeOn rb b H (fun r => if f r = o then ψ r else 0) m
  | _, .sign msg cont, H, ψ, m =>
      ∀ d, projMsg msg d ψ ≠ 0 → ∀ (x₁ : X₁) (y' : Y),
        (rb (x₁, d)).Leaves (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ)
          fun y ψ' => (cont x₁ y).QLeOn rb b (if b then Function.update H (x₁, d) y' else H) ψ' m
  | _, .out _, _, _, _ => True

private lemma leaves_mono {L : Type*} (F : Frag X₁ X₂ Y E L)
    {P Q : L → (Reg (X₁ × X₂) Y E → ℂ) → Prop} (hPQ : ∀ l ψ', P l ψ' → Q l ψ')
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (h : F.Leaves H ψ P) : F.Leaves H ψ Q := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _ h
  | query next ih => exact ih _ h
  | meas f cont ih => exact fun o => ih o _ (h o)
  | leaf l => exact hPQ l ψ h

private lemma leaves_of_forall {L : Type*} (F : Frag X₁ X₂ Y E L)
    {P : L → (Reg (X₁ × X₂) Y E → ℂ) → Prop} (hP : ∀ l ψ', P l ψ')
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : F.Leaves H ψ P := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _
  | query next ih => exact ih _
  | meas f cont ih => exact fun o => ih o _
  | leaf l => exact hP l ψ

/-- A fragment bound on every path is a bound over the executions, from every oracle and
state. -/
theorem Frag.QLe.toOn {L : Type*} (F : Frag X₁ X₂ Y E L) {m : ℕ} (h : F.QLe m)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : F.QLeOn H ψ m := by
  induction F generalizing m ψ with
  | unitary U next ih => exact ih h _
  | query next ih => exact ⟨fun _ => h.1, ih h.2 _⟩
  | meas f cont ih => exact fun o => ih o (h o) _
  | leaf l => trivial

/-- An adversary bound on every path is a bound over the executions of the reduction's run, for
every read-back, game, oracle and state. -/
theorem SAdv.QLe.toOn (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) {m : ℕ} (h : A.QLe m) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : A.QLeOn rb b H ψ m := by
  induction A generalizing m H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ⟨fun _ => h.1, ih h.2 H _⟩
  | meas f cont ih => exact fun o => ih o (h o) H _
  | sign msg cont ih =>
      exact fun d _ x₁ y' => leaves_of_forall _ (fun y ψ' => ih x₁ y (h x₁ y) _ ψ') _ _
  | out fmsg => trivial

/-- A fragment with at most `m` queries over its executions, followed by continuations that
respect the bound (over executions) from any count up to `k + m` at the states of its leaves. -/
private lemma qBoundOn_bind (b : Bool) (P : MsgDist X₂ (X₁ × X₂) Unit) {L : Type*} {r : ℕ}
    (F : Frag X₁ X₂ Y E L) (K : L → VAdv (X₁ × X₂) Y E X₂ Unit r) (qh : Fin r → ℕ)
    (H : X₁ × X₂ → Y) :
    ∀ (ψ : Reg (X₁ × X₂) Y E → ℂ) (k m : ℕ), F.QLeOn H ψ m →
      F.Leaves H ψ (fun l ψ' => ∀ k', k' ≤ k + m → (K l).QBoundOn b P H ψ' k' qh) →
      (F.bind K).QBoundOn b P H ψ k qh := by
  induction F with
  | unitary U next ih => exact fun ψ k m hF hL => ih _ k m hF hL
  | query next ih =>
      intro ψ k m hF hL
      show (next.bind K).QBoundOn b P H (queryA H ψ) (k + 1) qh
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b P _ H _ qh
      · have h1 := hF.1 hψ
        exact ih _ (k + 1) (m - 1) hF.2
          (leaves_mono _ (fun l ψ' h k' hk' => h k' (by omega)) _ _ hL)
  | meas f cont ih => exact fun ψ k m hF hL o => ih o _ k m (hF o) (hL o)
  | leaf l => exact fun ψ k m _ hL => hL k (Nat.le_add_right k m)

private lemma qBoundOn_measList (b : Bool) (P : MsgDist X₂ (X₁ × X₂) Unit) {r : ℕ}
    (f : Reg (X₁ × X₂) Y E → X₂) (K : X₂ → ReproAdv X₁ X₂ Y E r) (t : ReproAdv X₁ X₂ Y E r)
    (H : X₁ × X₂ → Y) (k : ℕ) (qh : Fin r → ℕ) (hK : ∀ m ψ, (K m).QBoundOn b P H ψ k qh)
    (ht : ∀ ψ, t.QBoundOn b P H ψ k qh) :
    ∀ ms ψ, (measList f K ms t).QBoundOn b P H ψ k qh := by
  intro ms
  induction ms with
  | nil => exact ht
  | cons m ms ih =>
      intro ψ o
      cases o
      · exact ih _
      · exact hK m _

private lemma qBoundOn_measAll [Nonempty X₂] (b : Bool) (P : MsgDist X₂ (X₁ × X₂) Unit)
    {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂) (K : X₂ → ReproAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y)
    (k : ℕ) (qh : Fin r → ℕ) (hK : ∀ m ψ, (K m).QBoundOn b P H ψ k qh)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : (measAll f K).QBoundOn b P H ψ k qh :=
  qBoundOn_measList b P f K _ H k qh hK (hK _) _ ψ

omit [AddCommGroup Y] in
private lemma qBound_zero {r : ℕ} (A : ReproAdv X₁ X₂ Y E r) (hr : r = 0) :
    ∀ (k : ℕ) (qh : Fin r → ℕ), A.QBound k qh := by
  induction A with
  | unitary U next ih => exact fun k qh => ih hr k qh
  | query next ih => exact fun k qh => ih hr (k + 1) qh
  | meas f cont ih => exact fun k qh o => ih o hr k qh
  | call msg cont ih => exact absurd hr (Nat.succ_ne_zero _)
  | done accept => exact fun _ _ => trivial

omit [AddCommGroup Y] in
private lemma qBound_padCalls (x : X₂) (t : ReproAdv X₁ X₂ Y E 0) :
    ∀ (n k : ℕ) (qh : Fin n → ℕ), (∀ j, k ≤ qh j) → (padCalls x n t).QBound k qh
  | 0, k, qh, _ => qBound_zero t rfl k qh
  | n + 1, k, qh, h =>
      ⟨h 0, fun _ _ => qBound_padCalls x t n k (Fin.tail qh) fun j => h j.succ⟩

private lemma tail_add (c : ℕ) {s : ℕ} :
    Fin.tail (fun j : Fin (s + 1) => c + (j : ℕ)) = fun j : Fin s => (c + 1) + (j : ℕ) := by
  funext j
  simp only [Fin.tail, Fin.val_succ]
  omega

private lemma tail_add_one (c : ℕ) {s : ℕ} :
    Fin.tail (fun j : Fin (s + 1) => c + (j : ℕ) + 1) =
      fun j : Fin s => (c + 1) + (j : ℕ) + 1 := by
  funext j
  simp only [Fin.tail, Fin.val_succ]
  omega

variable [Nonempty X₁] [Nonempty X₂]

omit [DecidableEq X₁] [Nonempty X₂] in
private lemma reproDist_snd {d : X₂} {xx : (X₁ × X₂) × Unit}
    (h : (reproDist X₁ X₂).p d xx ≠ 0) : xx = ((xx.1.1, d), ()) := by
  have hd : xx.1.2 = d := by
    by_contra hne
    exact h (by simp [reproDist, hne])
  obtain ⟨⟨x₁, x₂⟩, u⟩ := xx
  simp only at hd
  subst hd
  rfl

/-- The running form of `padding_count_exec`. -/
private lemma count_exec_aux (B : Reduction X₁ X₂ Y E)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      k + q ≤ c → (reduce B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hc => ih H _ hA hc
  | query next ih =>
      intro q k c H ψ hA hc
      show (reduce B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 (by omega)
  | meas f cont ih => exact fun H ψ hA hc o => ih o H _ (hA o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add]
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 (hrb _ _ _)
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy (by omega)) _ _
          (hA d hd xx.1.1 y'))
  | out fmsg =>
      intro q k c H ψ _ hc
      exact qBoundOn_measAll b _ _ _ H k _ (fun m ψ' => Exec.QBound.toOn _
        (qBound_padCalls _ _ _ k _ fun j => by omega) b _ H ψ') ψ

/-- The running form of `padding_count_after_exec`. -/
private lemma count_after_exec_aux (B : Reduction X₁ X₂ Y E)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1)
    (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      k + q ≤ c →
      (reduceAfter B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j + 1) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hc => ih H _ hA hc
  | query next ih =>
      intro q k c H ψ hA hc
      show (reduceAfter B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 (by omega)
  | meas f cont ih => exact fun H ψ hA hc o => ih o H _ (hA o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add_one]
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 (hrb _ _ _)
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy (by omega)) _ _
          (hA d hd xx.1.1 y'))
  | @out s fmsg =>
      intro q k c H ψ _ hc
      refine qBoundOn_measAll b _ fmsg _ H k _ (fun m ψ' => ?_) ψ
      refine qBoundOn_bind b _ (B.verify m) _ _ H ψ' k 1 (hver m H ψ')
        (leaves_of_forall _ (fun _ ψ'' k' hk' => ?_) _ _)
      exact Exec.QBound.toOn _ (qBound_padCalls _ _ s k' _ fun j => by omega) b _ H ψ''

/-- **`padding_count` over executions.** If the adversary makes at most `q` hash queries over the
executions of the reduction's run in game `b` from `H` and `ψ`, and each read-back at most one
query over its executions, then the reduction satisfies the bound `q + j` before its `(j+1)`-th
call over the executions of game `b` from `H` and `ψ`. -/
theorem padding_count_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    (reduce B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j) :=
  count_exec_aux B hrb b A H ψ hA (by omega)

/-- **`padding_count_after` over executions** (verification of at most one query over its
executions): the bound `q + j + 1`. -/
theorem padding_count_after_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1)
    (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    (reduceAfter B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j + 1) :=
  count_after_exec_aux B hrb hver b A H ψ hA (by omega)

/-- **`padding_bound` over executions.** -/
theorem padding_bound_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hA : ∀ b H, A.QLeOn B.readBack b H init q)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduce B A) init) -
        Real.sqrt (reproProb true (reduce B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduce B A) init - reproProb true (reduce B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduce B A)
    (fun b H => padding_count_exec B A hrb b H init (hA b H)) hinit
  have hsum := rem_padding (R := s) (qh := fun j => q + j) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **`padding_bound_after` over executions.** -/
theorem padding_bound_after_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} {init : Reg (X₁ × X₂) Y E → ℂ} (hA : ∀ b H, A.QLeOn B.readBack b H init q)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfter B A) init) -
        Real.sqrt (reproProb true (reduceAfter B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfter B A) init - reproProb true (reduceAfter B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduceAfter B A)
    (fun b H => padding_count_after_exec B A hrb hver b H init (hA b H)) hinit
  have hsum := rem_padding_after (R := s) (qh := fun j => q + j + 1) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j + 1 : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

end Padding

/-! ### One input per added call (`Complete.ReductionK`) -/

section PaddingK

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.Complete

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

omit [AddCommGroup Y] in
private lemma qBound_padCallsK (t : ReproAdv X₁ X₂ Y E 0) :
    ∀ (n : ℕ) (p : ℕ → X₂) (k : ℕ) (qh : Fin n → ℕ), (∀ j, k ≤ qh j) →
      (padCallsK p n t).QBound k qh
  | 0, _, k, qh, _ => qBound_zero t rfl k qh
  | n + 1, p, k, qh, h =>
      ⟨h 0, fun _ _ => qBound_padCallsK t n (fun k => p (k + 1)) k (Fin.tail qh)
        fun j => h j.succ⟩

variable [Nonempty X₁] [Nonempty X₂]

private lemma countK_exec_aux (B : ReductionK X₁ X₂ Y E)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      k + q ≤ c → (reduceK B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hc => ih H _ hA hc
  | query next ih =>
      intro q k c H ψ hA hc
      show (reduceK B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 (by omega)
  | meas f cont ih => exact fun H ψ hA hc o => ih o H _ (hA o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add]
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 (hrb _ _ _)
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy (by omega)) _ _
          (hA d hd xx.1.1 y'))
  | @out s fmsg =>
      intro q k c H ψ _ hc
      refine qBoundOn_measAll b _ fmsg _ H k _ (fun m ψ' => ?_) ψ
      exact Exec.QBound.toOn _ (qBound_padCallsK _ s _ k _ fun j => by omega) b _ H ψ'

private lemma countK_after_exec_aux (B : ReductionK X₁ X₂ Y E)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1)
    (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      k + q ≤ c →
      (reduceAfterK B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j + 1) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hc => ih H _ hA hc
  | query next ih =>
      intro q k c H ψ hA hc
      show (reduceAfterK B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 (by omega)
  | meas f cont ih => exact fun H ψ hA hc o => ih o H _ (hA o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add_one]
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 (hrb _ _ _)
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy (by omega)) _ _
          (hA d hd xx.1.1 y'))
  | @out s fmsg =>
      intro q k c H ψ _ hc
      refine qBoundOn_measAll b _ fmsg _ H k _ (fun m ψ' => ?_) ψ
      refine qBoundOn_bind b _ (B.verify m) _ _ H ψ' k 1 (hver m H ψ')
        (leaves_of_forall _ (fun _ ψ'' k' hk' => ?_) _ _)
      exact Exec.QBound.toOn _ (qBound_padCallsK _ s _ k' _ fun j => by omega) b _ H ψ''

/-- **`paddingK_count` over executions.** -/
theorem paddingK_count_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    (reduceK B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j) :=
  countK_exec_aux B hrb b A H ψ hA (by omega)

/-- **`paddingK_count_after` over executions.** -/
theorem paddingK_count_after_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1)
    (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    (reduceAfterK B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j + 1) :=
  countK_after_exec_aux B hrb hver b A H ψ hA (by omega)

/-- **`paddingK_bound` over executions.** -/
theorem paddingK_bound_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (hA : ∀ b H, A.QLeOn B.readBack b H init q)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceK B A) init) -
        Real.sqrt (reproProb true (reduceK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceK B A) init - reproProb true (reduceK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduceK B A)
    (fun b H => paddingK_count_exec B A hrb b H init (hA b H)) hinit
  have hsum := rem_padding (R := s) (qh := fun j => q + j) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **`paddingK_bound_after` over executions.** -/
theorem paddingK_bound_after_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} {init : Reg (X₁ × X₂) Y E → ℂ} (hA : ∀ b H, A.QLeOn B.readBack b H init q)
    (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfterK B A) init) -
        Real.sqrt (reproProb true (reduceAfterK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfterK B A) init - reproProb true (reduceAfterK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduceAfterK B A)
    (fun b H => paddingK_count_after_exec B A hrb hver b H init (hA b H)) hinit
  have hsum := rem_padding_after (R := s) (qh := fun j => q + j + 1) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j + 1 : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

end PaddingK

/-! ### The reduction in `Repro^ret` (`ReadsPadding`) -/

section ReadsPadding

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.ReadsPadding

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- At most `m` hash queries over the executions of the adversary inside the reduction's run in
`Repro_b^ret` (`ReadsPadding.reduceRet`), from the oracle `H` and the state `ψ`: the bound is
required only at queries reached with a non-zero state, and a signing query is followed only on
inputs `d` with a non-zero projected state, for every randomizer `x₁` and reprogrammed value
`y'`, with the returned digest. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.QLeOnRet (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℕ → Prop
  | _, .unitary U next, H, ψ, m => next.QLeOnRet b H (U.1.mulVec ψ) m
  | _, .query next, H, ψ, m => (ψ ≠ 0 → 1 ≤ m) ∧ next.QLeOnRet b H (queryA H ψ) (m - 1)
  | _, .meas f cont, H, ψ, m =>
      ∀ o, (cont o).QLeOnRet b H (fun r => if f r = o then ψ r else 0) m
  | _, .sign msg cont, H, ψ, m =>
      ∀ d, projMsg msg d ψ ≠ 0 → ∀ (x₁ : X₁) (y' : Y),
        (cont x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).QLeOnRet b
          (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) m
  | _, .out _, _, _, _ => True

/-- Over the executions of the reduction's run in `Repro_b^ret` from `H` and `ψ`, the signing
inputs with a non-zero projected state are pairwise distinct and differ from `prev`. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.SignDistinctOn (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → List X₂ → Prop
  | _, .unitary U next, H, ψ, prev => next.SignDistinctOn b H (U.1.mulVec ψ) prev
  | _, .query next, H, ψ, prev => next.SignDistinctOn b H (queryA H ψ) prev
  | _, .meas f cont, H, ψ, prev =>
      ∀ o, (cont o).SignDistinctOn b H (fun r => if f r = o then ψ r else 0) prev
  | _, .sign msg cont, H, ψ, prev =>
      ∀ d, projMsg msg d ψ ≠ 0 → d ∉ prev ∧ ∀ (x₁ : X₁) (y' : Y),
        (cont x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).SignDistinctOn b
          (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) (d :: prev)
  | _, .out _, _, _, _ => True

/-- A query bound on every path is a bound over the executions in `Repro_b^ret`. -/
theorem SAdv.QLe.toOnRet (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {m : ℕ} (h : A.QLe m)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : A.QLeOnRet b H ψ m := by
  induction A generalizing m H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ⟨fun _ => h.1, ih h.2 H _⟩
  | meas f cont ih => exact fun o => ih o (h o) H _
  | sign msg cont ih => exact fun d _ x₁ y' => ih x₁ _ (h x₁ _) _ _
  | out fmsg => trivial

/-- Distinct signing inputs on every path are distinct over the executions in
`Repro_b^ret`. -/
theorem SAdv.SignDistinct.toOn (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {prev : List X₂}
    (h : A.SignDistinct prev) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    A.SignDistinctOn b H ψ prev := by
  induction A generalizing prev H ψ with
  | unitary U next ih => exact ih h H _
  | query next ih => exact ih h H _
  | meas f cont ih => exact fun o => ih o (h o) H _
  | sign msg cont ih =>
      intro d hd
      obtain ⟨ρ, hρ⟩ := Function.ne_iff.mp hd
      have hmsg : msg ρ = d := by
        by_contra hne
        exact hρ (by simp [projMsg, hne])
      subst hmsg
      exact ⟨(h ρ).1, fun x₁ y' => ih x₁ _ ((h ρ).2 x₁ _) _ _⟩
  | out fmsg => trivial

omit [AddCommGroup Y] in
private lemma kBound_zero {r : ℕ} (A : RAdv X₁ X₂ Y E r) (hr : r = 0) :
    ∀ (k : ℕ) (prev : List X₂) (qh : Fin r → ℕ), A.KBound k prev qh := by
  induction A with
  | unitary U next ih => exact fun k prev qh => ih hr k prev qh
  | query next ih => exact fun k prev qh => ih hr (k + 1) prev qh
  | meas f cont ih => exact fun k prev qh o => ih o hr k prev qh
  | call msg cont ih => exact absurd hr (Nat.succ_ne_zero _)
  | done accept => exact fun _ _ _ => trivial

omit [AddCommGroup Y] in
private lemma kBound_measListR {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (K : X₂ → RAdv X₁ X₂ Y E r) (t : RAdv X₁ X₂ Y E r) (k : ℕ) (prev : List X₂)
    (qh : Fin r → ℕ) (hK : ∀ m, (K m).KBound k prev qh) (ht : t.KBound k prev qh) :
    ∀ ms, (measListR f K ms t).KBound k prev qh := by
  intro ms
  induction ms with
  | nil => exact ht
  | cons m ms ih =>
      intro o
      cases o
      · exact ih
      · exact hK m

omit [AddCommGroup Y] in
private lemma kBound_padCallsR (pad : List X₂ → ℕ → X₂) (t : RAdv X₁ X₂ Y E 0) {q k N : ℕ}
    (hk : k ≤ q) (hP : ∀ prev k', prev.length + k' + 1 = N → pad prev k' ∉ prev) :
    ∀ (n : ℕ) (prev : List X₂), prev.length + n = N →
      (padCallsR pad prev n t).KBound k prev (fun _ => q)
  | 0, prev, _ => kBound_zero t rfl k prev _
  | n + 1, prev, hl => fun _ =>
      ⟨by rw [List.count_eq_zero.2 (hP prev n (by omega))]; omega,
        fun _ _ => kBound_padCallsR pad t hk hP n _ (by simp only [List.length_cons]; omega)⟩

variable [Nonempty X₂]

private lemma countRet_exec_aux (B : RetReduction X₁ X₂ Y E) {N : ℕ}
    (hpad : ∀ m prev k, prev.length + k + 1 = N → B.pad m prev k ∉ prev) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ {q' k q : ℕ} {prev : List X₂} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      A.QLeOnRet b H ψ q' → k + q' ≤ q → prev.length + s = N → A.SignDistinctOn b H ψ prev →
      (reduceRet B prev A).KBoundOn b H ψ k prev (fun _ => q) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hc hl hd => ih H _ hA hc hl hd
  | query next ih =>
      intro q' k q prev H ψ hA hc hl hd
      show (reduceRet B prev next).KBoundOn b H (queryA H ψ) (k + 1) prev _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact kBoundOn_zero b _ H _ prev _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 (by omega) hl hd
  | meas f cont ih => exact fun H ψ hA hc hl hd o => ih o H _ (hA o) hc hl (hd o)
  | sign msg cont ih =>
      intro q' k q prev H ψ hA hc hl hd d hdd
      refine ⟨?_, fun x₁ y' => ih x₁ _ _ _ (hA d hdd x₁ y') hc
        (by simp only [List.length_cons]; omega) ((hd d hdd).2 x₁ y')⟩
      rw [List.count_eq_zero.2 (hd d hdd).1]
      beta_reduce
      omega
  | @out s fmsg =>
      intro q' k q prev H ψ _ hc hl _
      have hK : ∀ m, (padCallsR (B.pad m) prev s
          ((B.verify m).bindR (fun o => .done (fun _ => o)))).KBound k prev (fun _ => q) :=
        fun m => kBound_padCallsR _ _ (by omega) (hpad m) s prev hl
      exact Exec.KBound.toOn _ (kBound_measListR _ _ _ k prev _ hK (hK _) _) b H ψ

/-- **`reads_reduction_count` over executions.** With at most `q` hash queries and pairwise
distinct signing inputs over the executions of the reduction's run in `Repro_b^ret` from `H` and
`ψ`, and fresh added inputs, `k_j ≤ q` for every call over the executions from `H` and `ψ`. -/
theorem reads_reduction_count_exec (B : RetReduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ∉ prev) (b : Bool)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOnRet b H ψ q)
    (hd : A.SignDistinctOn b H ψ []) :
    (reduceRet B [] A).KBoundOn b H ψ 0 [] (fun _ => q) :=
  countRet_exec_aux B hpad b A H ψ hA (by omega) (by simp) hd

/-- **`reads_reduction_bound` over executions.** -/
theorem reads_reduction_bound_exec [Nonempty X₁] (B : RetReduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) {q : ℕ} {init : Reg (X₁ × X₂) Y E → ℂ}
    (hA : ∀ b H, A.QLeOnRet b H init q) (hd : ∀ b H, A.SignDistinctOn b H init [])
    (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ∉ prev)
    (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false (reduceRet B [] A) init) -
        Real.sqrt (retProb true (reduceRet B [] A) init)| ≤
        2 * Real.sqrt (s * q / Fintype.card X₁) ∧
      |retProb false (reduceRet B [] A) init - retProb true (reduceRet B [] A) init| ≤
        2 * Real.sqrt (s * q / Fintype.card X₁)) ∧
    retProb false (reduceRet B [] A) init ≤
        2 * retProb true (reduceRet B [] A) init + 8 * (s * q / Fintype.card X₁) ∧
      retProb true (reduceRet B [] A) init ≤
        2 * retProb false (reduceRet B [] A) init + 8 * (s * q / Fintype.card X₁) := by
  have h := Exec.lem_repro_reads_exec (reduceRet B [] A)
    (fun b H => reads_reduction_count_exec B A hpad b H init (hA b H) (hd b H)) hinit
  have hs : (∑ _j : Fin s, ((q : ℕ) : ℝ)) = s * q := by simp
  rw [hs] at h
  exact h

end ReadsPadding

/-! ### Padding: the read-back and the verification over the run -/

section PaddingRun

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.Complete

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The reduction's fragments over the executions of its run in game `b` of `Repro_b`, from the
oracle `H` and the state `ψ`: after a signing query on an input `d` with a non-zero projected
state, for every randomizer `x₁` and reprogrammed value `y'`, the read-back `rb (x₁, d)` makes at
most one query over its executions from the oracle and the projected state reached there, and
the adversary continues from each of its leaves; at the output `out fmsg`, the condition
`V fmsg H' ψ'` at the oracle `H'` and the state `ψ'` reached there. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.FragsOn (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    (V : (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop)
    (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop
  | _, .unitary U next, H, ψ => next.FragsOn rb V b H (U.1.mulVec ψ)
  | _, .query next, H, ψ => next.FragsOn rb V b H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∀ o, (cont o).FragsOn rb V b H (fun r => if f r = o then ψ r else 0)
  | _, .sign msg cont, H, ψ =>
      ∀ d, projMsg msg d ψ ≠ 0 → ∀ (x₁ : X₁) (y' : Y),
        (rb (x₁, d)).QLeOn (if b then Function.update H (x₁, d) y' else H)
            (projMsg msg d ψ) 1 ∧
          (rb (x₁, d)).Leaves (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ)
            fun y ψ' =>
              (cont x₁ y).FragsOn rb V b (if b then Function.update H (x₁, d) y' else H) ψ'
  | _, .out fmsg, H, ψ => V fmsg H ψ

/-- The verification at the output `out fmsg`, from the oracle `H` and the state `ψ` reached
there: for every second input `m` with a non-zero projected state, `verify m` makes at most one
query over its executions from `H` and that projected state. -/
def _root_.ShrincsSecurity.ReproNote.Padding.VerifyOn (verify : X₂ → Frag X₁ X₂ Y E Bool)
    (fmsg : Reg (X₁ × X₂) Y E → X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ m, projMsg fmsg m ψ ≠ 0 → (verify m).QLeOn H (projMsg fmsg m ψ) 1

/-- **The budgets over the run of `reduce B A`** in game `b`, from the oracle `H` and the state
`ψ`: the adversary makes at most `q` hash queries over the executions of the run
(`SAdv.QLeOn`), and each read-back at most one query from the oracle and the state the run
reaches right after its genuine call. The verification comes after the added calls, so it needs
no budget. -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.RunOn (B : Reduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (q : ℕ) :
    Prop :=
  A.QLeOn B.readBack b H ψ q ∧ A.FragsOn B.readBack (fun _ _ _ => True) b H ψ

/-- **The budgets over the run of `reduceAfter B A`**: those of `Reduction.RunOn`, and the
verification makes at most one query from the oracle and the state reached at the forgery
(`VerifyOn`). -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.RunAfterOn (B : Reduction X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (q : ℕ) : Prop :=
  A.QLeOn B.readBack b H ψ q ∧ A.FragsOn B.readBack (VerifyOn B.verify) b H ψ

/-- `Reduction.RunOn` for a `ReductionK` (the run of `reduceK B A`). -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.RunOn (B : ReductionK X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (q : ℕ) : Prop :=
  A.QLeOn B.readBack b H ψ q ∧ A.FragsOn B.readBack (fun _ _ _ => True) b H ψ

/-- `Reduction.RunAfterOn` for a `ReductionK` (the run of `reduceAfterK B A`). -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.RunAfterOn (B : ReductionK X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (q : ℕ) : Prop :=
  A.QLeOn B.readBack b H ψ q ∧ A.FragsOn B.readBack (VerifyOn B.verify) b H ψ

private lemma leaves_and {L : Type*} (F : Frag X₁ X₂ Y E L)
    {P Q : L → (Reg (X₁ × X₂) Y E → ℂ) → Prop} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hP : F.Leaves H ψ P) (hQ : F.Leaves H ψ Q) :
    F.Leaves H ψ fun l ψ' => P l ψ' ∧ Q l ψ' := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _ hP hQ
  | query next ih => exact ih _ hP hQ
  | meas f cont ih => exact fun o => ih o _ (hP o) (hQ o)
  | leaf l => exact ⟨hP, hQ⟩

/-- Read-back budgets from every oracle and state, and an output condition that always holds,
give the fragment condition over the run. -/
theorem SAdv.fragsOn_of_forall (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    {V : (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop}
    (b : Bool) (hrb : ∀ x H ψ, (rb x).QLeOn H ψ 1) (hV : ∀ fmsg H ψ, V fmsg H ψ) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    A.FragsOn rb V b H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih H _
  | query next ih => exact ih H _
  | meas f cont ih => exact fun o => ih o H _
  | sign msg cont ih =>
      exact fun d _ x₁ y' =>
        ⟨hrb _ _ _, leaves_of_forall _ (fun y ψ' => ih x₁ y _ ψ') _ _⟩
  | out fmsg => exact hV fmsg H ψ

/-! #### The implications: execution and path forms give the run form -/

/-- The hypotheses of `padding_count_exec` give `Reduction.RunOn`. -/
theorem Reduction.runOn_of_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) : B.RunOn A b H ψ q :=
  ⟨hA, SAdv.fragsOn_of_forall _ b hrb (fun _ _ _ => trivial) A H ψ⟩

/-- The hypotheses of `padding_count` give `Reduction.RunOn`. -/
theorem Reduction.runOn_of_qLe (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.RunOn A b H ψ q :=
  Reduction.runOn_of_exec B A (fun x => Frag.QLe.toOn _ (hrb x)) b H ψ
    (SAdv.QLe.toOn _ b A hA H ψ)

/-- The hypotheses of `padding_count_after_exec` give `Reduction.RunAfterOn`. -/
theorem Reduction.runAfterOn_of_exec (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1)
    (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    B.RunAfterOn A b H ψ q :=
  ⟨hA, SAdv.fragsOn_of_forall _ b hrb (fun _ H _ m _ => hver m H _) A H ψ⟩

/-- The hypotheses of `padding_count_after` give `Reduction.RunAfterOn`. -/
theorem Reduction.runAfterOn_of_qLe (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1)
    (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.RunAfterOn A b H ψ q :=
  Reduction.runAfterOn_of_exec B A (fun x => Frag.QLe.toOn _ (hrb x))
    (fun m => Frag.QLe.toOn _ (hver m)) b H ψ (SAdv.QLe.toOn _ b A hA H ψ)

/-- The hypotheses of `paddingK_count_exec` give `ReductionK.RunOn`. -/
theorem ReductionK.runOn_of_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) : B.RunOn A b H ψ q :=
  ⟨hA, SAdv.fragsOn_of_forall _ b hrb (fun _ _ _ => trivial) A H ψ⟩

/-- The hypotheses of `paddingK_count` give `ReductionK.RunOn`. -/
theorem ReductionK.runOn_of_qLe (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.RunOn A b H ψ q :=
  ReductionK.runOn_of_exec B A (fun x => Frag.QLe.toOn _ (hrb x)) b H ψ
    (SAdv.QLe.toOn _ b A hA H ψ)

/-- The hypotheses of `paddingK_count_after_exec` give `ReductionK.RunAfterOn`. -/
theorem ReductionK.runAfterOn_of_exec (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hrb : ∀ x H ψ, (B.readBack x).QLeOn H ψ 1)
    (hver : ∀ m H ψ, (B.verify m).QLeOn H ψ 1) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (hA : A.QLeOn B.readBack b H ψ q) :
    B.RunAfterOn A b H ψ q :=
  ⟨hA, SAdv.fragsOn_of_forall _ b hrb (fun _ H _ m _ => hver m H _) A H ψ⟩

/-- The hypotheses of `paddingK_count_after` give `ReductionK.RunAfterOn`. -/
theorem ReductionK.runAfterOn_of_qLe (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1)
    (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.RunAfterOn A b H ψ q :=
  ReductionK.runAfterOn_of_exec B A (fun x => Frag.QLe.toOn _ (hrb x))
    (fun m => Frag.QLe.toOn _ (hver m)) b H ψ (SAdv.QLe.toOn _ b A hA H ψ)

/-! #### The count and the bound -/

/-- Measuring `f` along a list without repetitions, from the part of `ψ` on the inputs of the
list: the continuation `K m` is reached with the projected state `projMsg f m ψ`. -/
private lemma qBoundOn_measList_proj (b : Bool) (P : MsgDist X₂ (X₁ × X₂) Unit) {r : ℕ}
    (f : Reg (X₁ × X₂) Y E → X₂) (K : X₂ → ReproAdv X₁ X₂ Y E r) (t : ReproAdv X₁ X₂ Y E r)
    (H : X₁ × X₂ → Y) (k : ℕ) (qh : Fin r → ℕ) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 → (K m).QBoundOn b P H (projMsg f m ψ) k qh) :
    ∀ ms : List X₂, ms.Nodup →
      (measList f K ms t).QBoundOn b P H (fun r => if f r ∈ ms then ψ r else 0) k qh := by
  intro ms
  induction ms with
  | nil =>
      intro _
      have h0 : (fun r => if f r ∈ ([] : List X₂) then ψ r else 0) = 0 := by
        funext r; simp
      rw [h0]
      exact qBoundOn_zero b P t H k qh
  | cons m ms ih =>
      intro hnd o
      have hm : m ∉ ms := (List.nodup_cons.mp hnd).1
      cases o
      · have hs : (fun r => if decide (f r = m) = false then
            (if f r ∈ m :: ms then ψ r else 0) else 0) =
            fun r => if f r ∈ ms then ψ r else 0 := by
          funext r
          by_cases h : f r = m
          · subst h; simp [hm]
          · simp [h]
        simp only [Bool.false_eq_true, ite_false]
        rw [hs]
        exact ih (List.nodup_cons.mp hnd).2
      · have hs : (fun r => if decide (f r = m) = true then
            (if f r ∈ m :: ms then ψ r else 0) else 0) = projMsg f m ψ := by
          funext r
          by_cases h : f r = m
          · simp [projMsg, h]
          · simp [projMsg, h]
        simp only [ite_true]
        rw [hs]
        by_cases hz : projMsg f m ψ = 0
        · rw [hz]; exact qBoundOn_zero b P _ H k qh
        · exact hK m hz

/-- Measuring `f` in the computational basis from `ψ`: the continuation `K m` is reached with the
projected state `projMsg f m ψ`. -/
private lemma qBoundOn_measAll_proj [Nonempty X₂] (b : Bool) (P : MsgDist X₂ (X₁ × X₂) Unit)
    {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂) (K : X₂ → ReproAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y)
    (k : ℕ) (qh : Fin r → ℕ) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 → (K m).QBoundOn b P H (projMsg f m ψ) k qh) :
    (measAll f K).QBoundOn b P H ψ k qh := by
  have h := qBoundOn_measList_proj b P f K (K (Classical.arbitrary X₂)) H k qh ψ hK
    univ.toList (Finset.nodup_toList _)
  have hs : (fun r => if f r ∈ (univ : Finset X₂).toList then ψ r else 0) = ψ := by
    funext r; simp
  rw [hs] at h
  exact h

variable [Nonempty X₁] [Nonempty X₂]

/-- The running form of `paddingK_count_run` (any output condition `V`). -/
private lemma countK_run_aux (B : ReductionK X₁ X₂ Y E)
    (V : (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop)
    (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      A.FragsOn B.readBack V b H ψ → k + q ≤ c →
      (reduceK B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hF hc => ih H _ hA hF hc
  | query next ih =>
      intro q k c H ψ hA hF hc
      show (reduceK B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 hF (by omega)
  | meas f cont ih => exact fun H ψ hA hF hc o => ih o H _ (hA o) (hF o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hF hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add]
      obtain ⟨hrb, hL⟩ := hF d hd xx.1.1 y'
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 hrb
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy.1 hy.2 (by omega)) _ _
          (leaves_and _ _ _ (hA d hd xx.1.1 y') hL))
  | @out s fmsg =>
      intro q k c H ψ _ _ hc
      refine qBoundOn_measAll b _ fmsg _ H k _ (fun m ψ' => ?_) ψ
      exact Exec.QBound.toOn _ (qBound_padCallsK _ s _ k _ fun j => by omega) b _ H ψ'

/-- The running form of `paddingK_count_after_run`. -/
private lemma countK_after_run_aux (B : ReductionK X₁ X₂ Y E) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), A.QLeOn B.readBack b H ψ q →
      A.FragsOn B.readBack (VerifyOn B.verify) b H ψ → k + q ≤ c →
      (reduceAfterK B A).QBoundOn b (reproDist X₁ X₂) H ψ k (fun j => c + j + 1) := by
  induction A with
  | unitary U next ih => exact fun H ψ hA hF hc => ih H _ hA hF hc
  | query next ih =>
      intro q k c H ψ hA hF hc
      show (reduceAfterK B next).QBoundOn b _ H (queryA H ψ) (k + 1) _
      by_cases hψ : ψ = 0
      · rw [hψ, queryA_zero]
        exact qBoundOn_zero b _ _ H _ _
      · have h1 := hA.1 hψ
        exact ih H _ hA.2 hF (by omega)
  | meas f cont ih => exact fun H ψ hA hF hc o => ih o H _ (hA o) (hF o) hc
  | sign msg cont ih =>
      intro q k c H ψ hA hF hc d hd
      refine ⟨by simp only [Fin.val_zero]; omega, fun xx hxx y' => ?_⟩
      rw [reproDist_snd hxx, tail_add_one]
      obtain ⟨hrb, hL⟩ := hF d hd xx.1.1 y'
      exact qBoundOn_bind b _ _ _ _ _ _ k 1 hrb
        (leaves_mono _ (fun y ψ' hy k' hk' => ih xx.1.1 y _ _ hy.1 hy.2 (by omega)) _ _
          (leaves_and _ _ _ (hA d hd xx.1.1 y') hL))
  | @out s fmsg =>
      intro q k c H ψ _ hF hc
      refine qBoundOn_measAll_proj b _ fmsg _ H k _ ψ (fun m hm => ?_)
      refine qBoundOn_bind b _ (B.verify m) _ _ H _ k 1 (hF m hm)
        (leaves_of_forall _ (fun _ ψ'' k' hk' => ?_) _ _)
      exact Exec.QBound.toOn _ (qBound_padCallsK _ s _ k' _ fun j => by omega) b _ H ψ''

/-- **`paddingK_count` over the run.** With the budgets of `ReductionK.RunOn` (the adversary's
`q` queries and one query per read-back, both only at the states the run reaches), the reduction
satisfies the bound `q + j` before its `(j+1)`-th call over the executions of game `b` from `H`
and `ψ`. -/
theorem paddingK_count_run (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (h : B.RunOn A b H ψ q) :
    (reduceK B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j) :=
  countK_run_aux B _ b A H ψ h.1 h.2 (by omega)

/-- **`paddingK_count_after` over the run** (`ReductionK.RunAfterOn`: also the verification of at
most one query from the state reached at the forgery): the bound `q + j + 1`. -/
theorem paddingK_count_after_run (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : B.RunAfterOn A b H ψ q) :
    (reduceAfterK B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j + 1) :=
  countK_after_run_aux B b A H ψ h.1 h.2 (by omega)

/-- **`paddingK_bound` over the run.** -/
theorem paddingK_bound_run (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (h : ∀ b H, B.RunOn A b H init q)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceK B A) init) -
        Real.sqrt (reproProb true (reduceK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceK B A) init - reproProb true (reduceK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduceK B A)
    (fun b H => paddingK_count_run B A b H init (h b H)) hinit
  have hsum := rem_padding (R := s) (qh := fun j => q + j) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **`paddingK_bound_after` over the run.** -/
theorem paddingK_bound_after_run (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} {init : Reg (X₁ × X₂) Y E → ℂ} (h : ∀ b H, B.RunAfterOn A b H init q)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfterK B A) init) -
        Real.sqrt (reproProb true (reduceAfterK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfterK B A) init - reproProb true (reduceAfterK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := Exec.lem_repro_exec (reduceAfterK B A)
    (fun b H => paddingK_count_after_run B A b H init (h b H)) hinit
  have hsum := rem_padding_after (R := s) (qh := fun j => q + j + 1) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j + 1 : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **`padding_count` over the run.** With the budgets of `Reduction.RunOn` (the adversary's `q`
queries and one query per read-back, both only at the states the run reaches; no budget on the
verification, which comes after the added calls), the reduction satisfies the bound `q + j`
before its `(j+1)`-th call over the executions of game `b` from `H` and `ψ`. -/
theorem padding_count_run (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (h : B.RunOn A b H ψ q) :
    (reduce B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j) := by
  rw [← reduceK_ofReduction]
  exact paddingK_count_run (ReductionK.ofReduction B) A b H ψ h

/-- **`padding_count_after` over the run** (`Reduction.RunAfterOn`: also the verification of at
most one query from the state reached at the forgery): the bound `q + j + 1`. -/
theorem padding_count_after_run (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : B.RunAfterOn A b H ψ q) :
    (reduceAfter B A).QBoundOn b (reproDist X₁ X₂) H ψ 0 (fun j => q + j + 1) := by
  rw [← reduceAfterK_ofReduction]
  exact paddingK_count_after_run (ReductionK.ofReduction B) A b H ψ h

/-- **`padding_bound` over the run.** -/
theorem padding_bound_run (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    {init : Reg (X₁ × X₂) Y E → ℂ} (h : ∀ b H, B.RunOn A b H init q)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduce B A) init) -
        Real.sqrt (reproProb true (reduce B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduce B A) init - reproProb true (reduce B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  rw [← reduceK_ofReduction]
  exact paddingK_bound_run (ReductionK.ofReduction B) A h hinit

/-- **`padding_bound_after` over the run.** -/
theorem padding_bound_after_run (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} {init : Reg (X₁ × X₂) Y E → ℂ} (h : ∀ b H, B.RunAfterOn A b H init q)
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfter B A) init) -
        Real.sqrt (reproProb true (reduceAfter B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfter B A) init - reproProb true (reduceAfter B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  rw [← reduceAfterK_ofReduction]
  exact paddingK_bound_after_run (ReductionK.ofReduction B) A h hinit

end PaddingRun

/-! ## Padding: the order of the added calls over the run -/

section PaddingOrder

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.Complete

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The reduction's run in game `b` of `Repro_b`, from the oracle `H` and the state `ψ`, up to the
output: after a signing query on an input `d` with a non-zero projected state, for every
randomizer `x₁` and reprogrammed value `y'`, the adversary continues from each leaf of the
read-back `rb (x₁, d)`; at the output `out fmsg` with `n` calls left, the condition
`V n fmsg H' ψ'` at the oracle `H'` and the state `ψ'` reached there. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.OutOn (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    (V : ℕ → (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop)
    (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop
  | _, .unitary U next, H, ψ => next.OutOn rb V b H (U.1.mulVec ψ)
  | _, .query next, H, ψ => next.OutOn rb V b H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∀ o, (cont o).OutOn rb V b H (fun r => if f r = o then ψ r else 0)
  | _, .sign msg cont, H, ψ =>
      ∀ d, projMsg msg d ψ ≠ 0 → ∀ (x₁ : X₁) (y' : Y),
        (rb (x₁, d)).Leaves (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ)
          fun y ψ' => (cont x₁ y).OutOn rb V b (if b then Function.update H (x₁, d) y' else H) ψ'
  | s, .out fmsg, H, ψ => V s fmsg H ψ

/-- A weaker output condition along the same run. -/
theorem SAdv.OutOn.mono (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    {V W : ℕ → (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop}
    (hVW : ∀ n fmsg H ψ, V n fmsg H ψ → W n fmsg H ψ) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : A.OutOn rb V b H ψ) : A.OutOn rb W b H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih H _ h
  | query next ih => exact ih H _ h
  | meas f cont ih => exact fun o => ih o H _ (h o)
  | sign msg cont ih =>
      exact fun d hd x₁ y' => leaves_mono _ (fun y ψ' hy => ih x₁ y _ ψ' hy) _ _ (h d hd x₁ y')
  | out fmsg => exact hVW _ fmsg H ψ h

/-- An output condition that always holds holds along the run. -/
theorem SAdv.outOn_of_forall (rb : X₁ × X₂ → Frag X₁ X₂ Y E Y)
    {V : ℕ → (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → Prop}
    (hV : ∀ n fmsg H ψ, V n fmsg H ψ) (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : A.OutOn rb V b H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih H _
  | query next ih => exact ih H _
  | meas f cont ih => exact fun o => ih o H _
  | sign msg cont ih =>
      exact fun d _ x₁ y' => leaves_of_forall _ (fun y ψ' => ih x₁ y _ ψ') _ _
  | out fmsg => exact hV _ fmsg H ψ

variable [Nonempty X₁]

/-- The verification of a forgery with second input `m`, from the state `ψ`, has the same output
probability at the oracle `H` and at every oracle that the `n` added calls of game `b` can
produce from `H`: those that differ from `H` only at points `(x₁, pad m k)` with `k < n`, and
only in game `1`. -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.VerifyStableOn
    (B : ReductionK X₁ X₂ Y E) (b : Bool) (m : X₂) (n : ℕ) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x, H' x ≠ H x → b = true ∧ ∃ k < n, x.2 = B.pad m k) →
    vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ =
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ

/-- `ReductionK.VerifiesAt` at one forgery input `m`, one oracle `H` and one state `ψ`: the
verification of `m` from `ψ` has the same output probability at `H` and at every oracle that
agrees with `H` on `X₁ × {m}`. -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.VerifiesAtOn
    (B : ReductionK X₁ X₂ Y E) (b : Bool) (m : X₂) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x₁, H (x₁, m) = H' (x₁, m)) →
    vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ =
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ

/-- **The order condition over the run, exact form**, for `reduceK B A` in game `b` from `H` and
`ψ`: at the output with `n` calls left, reached with the oracle `H'` and the state `ψ'`, for
every second input `m` with a non-zero projected state, `ReductionK.VerifyStableOn` at `m`,
`n`, `H'` and the projected state. -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.StableOn (B : ReductionK X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    Prop :=
  A.OutOn B.readBack (fun n fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    B.VerifyStableOn b m n H' (projMsg fmsg m ψ')) b H ψ

/-- **The order condition over the run** (the hypotheses of `paddingK_order` where the run goes),
for `reduceK B A` in game `b` from `H` and `ψ`: at the output with `n` calls left, reached with
the oracle `H'` and the state `ψ'`, for every second input `m` with a non-zero projected state,
the added calls are on inputs other than `m` (`pad m k ≠ m` for `k < n`) and the verification
of `m` reads `H'` only on `X₁ × {m}` from the projected state (`ReductionK.VerifiesAtOn`). -/
def _root_.ShrincsSecurity.ReproNote.Complete.ReductionK.OrderOn (B : ReductionK X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    Prop :=
  A.OutOn B.readBack (fun n fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    (∀ k < n, B.pad m k ≠ m) ∧ B.VerifiesAtOn b m H' (projMsg fmsg m ψ')) b H ψ

/-- `ReductionK.OrderOn` gives `ReductionK.StableOn`: the oracles the added calls produce agree
with the reached one on `X₁ × {m}`. -/
theorem ReductionK.stableOn_of_orderOn (B : ReductionK X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : B.OrderOn A b H ψ) : B.StableOn A b H ψ := by
  refine SAdv.OutOn.mono _ (fun n fmsg H' ψ' hV m hm H'' hH'' => ?_) b A H ψ h
  obtain ⟨hpad, hver⟩ := hV m hm
  refine (hver H'' fun x₁ => ?_).symm
  by_contra hne
  obtain ⟨-, k, hk, hkm⟩ := hH'' (x₁, m) (Ne.symm hne)
  exact hpad k hk hkm.symm

/-- The hypotheses of `paddingK_order` give `ReductionK.OrderOn`, for every game, oracle and
state. -/
theorem ReductionK.orderOn_of_verifiesAt (B : ReductionK X₁ X₂ Y E) (hver : B.VerifiesAt)
    (hpad : ∀ m k, B.pad m k ≠ m) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.OrderOn A b H ψ :=
  SAdv.outOn_of_forall _ (fun _ _ H' _ m _ =>
    ⟨fun k _ => hpad m k, fun H'' hH'' => hver b m H' H'' _ hH''⟩) b A H ψ

/-- `vProbFrom` of `F.bind K` from `H` and `ψ` depends on `K` only at the leaves of `F` and the
states reached there. -/
private lemma vProbFrom_bind_leaves (b : Bool) {L : Type*} {r r' : ℕ} (F : Frag X₁ X₂ Y E L)
    {K : L → ReproAdv X₁ X₂ Y E r} {K' : L → ReproAdv X₁ X₂ Y E r'} (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : F.Leaves H ψ fun l ψ' => vProbFrom b (reproDist X₁ X₂) (K l) H ψ' =
      vProbFrom b (reproDist X₁ X₂) (K' l) H ψ') :
    vProbFrom b (reproDist X₁ X₂) (F.bind K) H ψ =
      vProbFrom b (reproDist X₁ X₂) (F.bind K') H ψ := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _ h
  | query next ih => exact ih _ h
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _ (h o)
  | leaf l => exact h

/-- Measuring `f` along a list without repetitions, from the part of `ψ` on the inputs of the
list: only the continuations `K m` reached with a non-zero projected state matter. -/
private lemma vProbFrom_measList_on (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → ReproAdv X₁ X₂ Y E r} (t t' : ReproAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 → vProbFrom b (reproDist X₁ X₂) (K m) H (projMsg f m ψ) =
      vProbFrom b (reproDist X₁ X₂) (K' m) H (projMsg f m ψ)) :
    ∀ ms : List X₂, ms.Nodup →
      vProbFrom b (reproDist X₁ X₂) (measList f K ms t) H (fun r => if f r ∈ ms then ψ r else 0) =
        vProbFrom b (reproDist X₁ X₂) (measList f K' ms t') H
          (fun r => if f r ∈ ms then ψ r else 0) := by
  intro ms
  induction ms with
  | nil =>
      intro _
      have h0 : (fun r => if f r ∈ ([] : List X₂) then ψ r else 0) = 0 := by
        funext r; simp
      simp only [measList]
      rw [h0, vProbFrom_zero, vProbFrom_zero]
  | cons m ms ih =>
      intro hnd
      have hm : m ∉ ms := (List.nodup_cons.mp hnd).1
      refine Finset.sum_congr rfl fun o _ => ?_
      cases o
      · have hs : (fun r => if decide (f r = m) = false then
            (if f r ∈ m :: ms then ψ r else 0) else 0) =
            fun r => if f r ∈ ms then ψ r else 0 := by
          funext r
          by_cases h : f r = m
          · subst h; simp [hm]
          · simp [h]
        simp only [Bool.false_eq_true, ite_false]
        rw [hs]
        exact ih (List.nodup_cons.mp hnd).2
      · have hs : (fun r => if decide (f r = m) = true then
            (if f r ∈ m :: ms then ψ r else 0) else 0) = projMsg f m ψ := by
          funext r
          by_cases h : f r = m
          · simp [projMsg, h]
          · simp [projMsg, h]
        simp only [ite_true]
        rw [hs]
        by_cases hz : projMsg f m ψ = 0
        · rw [hz, vProbFrom_zero, vProbFrom_zero]
        · exact hK m hz

/-- Measuring `f` in the computational basis from `ψ`: only the continuations `K m` reached with a
non-zero projected state matter. -/
private lemma vProbFrom_measAll_on [Nonempty X₂] (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → ReproAdv X₁ X₂ Y E r} (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 → vProbFrom b (reproDist X₁ X₂) (K m) H (projMsg f m ψ) =
      vProbFrom b (reproDist X₁ X₂) (K' m) H (projMsg f m ψ)) :
    vProbFrom b (reproDist X₁ X₂) (measAll f K) H ψ =
      vProbFrom b (reproDist X₁ X₂) (measAll f K') H ψ := by
  have h := vProbFrom_measList_on b f (K (Classical.arbitrary X₂)) (K' (Classical.arbitrary X₂))
    H ψ hK univ.toList (Finset.nodup_toList _)
  have hs : (fun r => if f r ∈ (univ : Finset X₂).toList then ψ r else 0) = ψ := by
    funext r; simp
  rw [hs] at h
  exact h

/-- Added calls on the inputs `p 0, …, p (n-1)`, from an oracle that differs from `H₀` only at
points that game `b` reprograms on inputs in `S`, change nothing if what follows has the same
output probability from `ψ` at every such oracle. -/
private lemma vProbFrom_padCallsK_on (b : Bool) (T : ReproAdv X₁ X₂ Y E 0) (H₀ : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (S : X₂ → Prop)
    (hT : ∀ H' : X₁ × X₂ → Y, (∀ x, H' x ≠ H₀ x → b = true ∧ S x.2) →
      vProbFrom b (reproDist X₁ X₂) T H' ψ = vProbFrom b (reproDist X₁ X₂) T H₀ ψ) :
    ∀ (n : ℕ) (p : ℕ → X₂) (H' : X₁ × X₂ → Y), (∀ k < n, S (p k)) →
      (∀ x, H' x ≠ H₀ x → b = true ∧ S x.2) →
      vProbFrom b (reproDist X₁ X₂) (padCallsK p n T) H' ψ =
        vProbFrom b (reproDist X₁ X₂) T H₀ ψ
  | 0, _, H', _, hH' => hT H' hH'
  | n + 1, p, H', hp, hH' => by
      simp only [padCallsK, vProbFrom]
      rw [Finset.sum_eq_single (p 0)]
      · rw [projMsg_const_self]
        have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hxx : ∀ xx : (X₁ × X₂) × Unit, (reproDist X₁ X₂).p (p 0) xx *
            ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, vProbFrom b (reproDist X₁ X₂)
              (padCallsK (fun k => p (k + 1)) n T)
              (if b then Function.update H' xx.1 y' else H') ψ) =
            (reproDist X₁ X₂).p (p 0) xx * vProbFrom b (reproDist X₁ X₂) T H₀ ψ := by
          rintro ⟨⟨x₁, x₂⟩, u⟩
          by_cases h : x₂ = p 0
          · subst h
            have hc : ∀ y' : Y, vProbFrom b (reproDist X₁ X₂)
                (padCallsK (fun k => p (k + 1)) n T)
                (if b then Function.update H' (x₁, p 0) y' else H') ψ =
                vProbFrom b (reproDist X₁ X₂) T H₀ ψ := by
              intro y'
              refine vProbFrom_padCallsK_on b T H₀ ψ S hT n _ _
                (fun k hk => hp (k + 1) (by omega)) fun x hx => ?_
              cases b
              · exact hH' x hx
              · by_cases hxe : x = (x₁, p 0)
                · subst hxe
                  exact ⟨rfl, hp 0 (by omega)⟩
                · simp only [↓reduceIte, Function.update_of_ne hxe] at hx
                  exact hH' x hx
            simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [inv_mul_cancel_left₀ hY]
          · simp [reproDist, h]
        rw [Finset.sum_congr rfl fun xx _ => hxx xx, ← Finset.sum_mul, (reproDist X₁ X₂).sum_p,
          one_mul]
      · intro d _ hd
        have hz : projMsg (fun _ => p 0) d ψ = 0 :=
          funext fun r => by simp [projMsg, Ne.symm hd]
        simp [hz, vProbFrom_zero]
      · simp

variable [Nonempty X₂]

/-- The running form of `paddingK_order_stable`. -/
private lemma orderK_stable_aux (B : ReductionK X₁ X₂ Y E) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), B.StableOn A b H ψ →
      vProbFrom b (reproDist X₁ X₂) (reduceK B A) H ψ =
        vProbFrom b (reproDist X₁ X₂) (reduceAfterK B A) H ψ := by
  induction A with
  | unitary U next ih => exact fun H ψ h => ih H _ h
  | query next ih => exact fun H ψ h => ih H _ h
  | meas f cont ih => exact fun H ψ h => Finset.sum_congr rfl fun o _ => ih o H _ (h o)
  | sign msg cont ih =>
      intro H ψ h
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : projMsg msg d ψ = 0
      · simp only [hd, vProbFrom_zero]
      refine Finset.sum_congr rfl fun xx _ => ?_
      by_cases hxx : (reproDist X₁ X₂).p d xx = 0
      · rw [hxx, zero_mul, zero_mul]
      rw [reproDist_snd hxx]
      congr 2
      refine Finset.sum_congr rfl fun y' _ => ?_
      exact vProbFrom_bind_leaves b _ _ _
        (leaves_mono _ (fun y ψ' hy => ih xx.1.1 y _ ψ' hy) _ _ (h d hd xx.1.1 y'))
  | @out s fmsg =>
      intro H ψ h
      refine vProbFrom_measAll_on b fmsg H ψ fun m hm => ?_
      have hS := h m hm
      rw [vProbFrom_padCallsK_on b _ H _ (fun x => ∃ k < s, x = B.pad m k)
        (fun H' hH' => hS H' fun x hx => ⟨(hH' x hx).1, (hH' x hx).2⟩) s (B.pad m) H
        (fun k hk => ⟨k, hk, rfl⟩) (fun x hx => absurd rfl hx)]
      refine (vProbFrom_bind_leaves b (B.verify m) H _ (leaves_of_forall _ (fun o ψ' => ?_) _ _))
      exact (vProbFrom_padCallsK_on b _ H ψ' (fun _ => True) (fun _ _ => rfl) s (B.pad m) H
        (fun _ _ => trivial) (fun x hx => absurd rfl hx)).symm

/-- **`paddingK_order` over the run, exact form.** If, in game `b` from every oracle `H` and the
state `init`, the verification at each output reached has the same output probability at every
oracle the added calls can produce (`ReductionK.StableOn`), then making the added calls right
before the verification gives the same output probability as making them after it. -/
theorem paddingK_order_stable (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) (h : ∀ H, B.StableOn A b H init) :
    reproProb b (reduceK B A) init = reproProb b (reduceAfterK B A) init := by
  unfold Repro.reproProb vProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => orderK_stable_aux B b A H init (h H)

/-- **`paddingK_order` over the run.** If, in game `b` from every oracle `H` and the state
`init`, at each output reached and for each second input `m` of the forgery with a non-zero
projected state, the added calls are on inputs other than `m` and the verification of `m` reads
the oracle reached only on `X₁ × {m}` from the projected state (`ReductionK.OrderOn`), then both
orders give the same output probability. -/
theorem paddingK_order_run (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) (h : ∀ H, B.OrderOn A b H init) :
    reproProb b (reduceK B A) init = reproProb b (reduceAfterK B A) init :=
  paddingK_order_stable B A b init fun H => ReductionK.stableOn_of_orderOn B A b H init (h H)

end PaddingOrder

/-! ### One input for all added calls (`Padding.Reduction`) -/

section PaddingOrder1

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.Complete

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] [Nonempty X₁]

/-- `ReductionK.VerifyStableOn` for a `Reduction`: the verification of `m` from `ψ` has the same
output probability at `H` and at every oracle that differs from `H` only at points `(x₁, pad m)`,
only in game `1`, and only if there are added calls (`0 < n`). -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.VerifyStableOn
    (B : Reduction X₁ X₂ Y E) (b : Bool) (m : X₂) (n : ℕ) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x, H' x ≠ H x → b = true ∧ 0 < n ∧ x.2 = B.pad m) →
    vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ =
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ

/-- `Reduction.VerifiesAt` at one forgery input `m`, one oracle `H` and one state `ψ`. -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.VerifiesAtOn
    (B : Reduction X₁ X₂ Y E) (b : Bool) (m : X₂) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x₁, H (x₁, m) = H' (x₁, m)) →
    vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ =
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ

/-- **The order condition over the run of `reduce B A`, exact form** (`Reduction.VerifyStableOn`
at each output reached, for each second input with a non-zero projected state). -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.StableOn (B : Reduction X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    Prop :=
  A.OutOn B.readBack (fun n fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    B.VerifyStableOn b m n H' (projMsg fmsg m ψ')) b H ψ

/-- **The order condition over the run of `reduce B A`** (the hypotheses of `padding_order` where
the run goes): at the output with `n` calls left, reached with the oracle `H'` and the state
`ψ'`, for every second input `m` with a non-zero projected state, `pad m ≠ m` if there are added
calls (`0 < n`), and `Reduction.VerifiesAtOn` at `m`, `H'` and the projected state. -/
def _root_.ShrincsSecurity.ReproNote.Padding.Reduction.OrderOn (B : Reduction X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    Prop :=
  A.OutOn B.readBack (fun n fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    (0 < n → B.pad m ≠ m) ∧ B.VerifiesAtOn b m H' (projMsg fmsg m ψ')) b H ψ

/-- `Reduction.OrderOn` gives `Reduction.StableOn`. -/
theorem Reduction.stableOn_of_orderOn (B : Reduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : B.OrderOn A b H ψ) : B.StableOn A b H ψ := by
  refine SAdv.OutOn.mono _ (fun n fmsg H' ψ' hV m hm H'' hH'' => ?_) b A H ψ h
  obtain ⟨hpad, hver⟩ := hV m hm
  refine (hver H'' fun x₁ => ?_).symm
  by_contra hne
  obtain ⟨-, hn, hm'⟩ := hH'' (x₁, m) (Ne.symm hne)
  exact hpad hn hm'.symm

/-- The hypotheses of `padding_order` give `Reduction.OrderOn`, for every game, oracle and
state. -/
theorem Reduction.orderOn_of_verifiesAt (B : Reduction X₁ X₂ Y E) (hver : B.VerifiesAt)
    (hpad : ∀ m, B.pad m ≠ m) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : B.OrderOn A b H ψ :=
  SAdv.outOn_of_forall _ (fun _ _ H' _ m _ =>
    ⟨fun _ => hpad m, fun H'' hH'' => hver b m H' H'' _ hH''⟩) b A H ψ

/-- The exact condition for `reduce B A` is that for `reduceK (ofReduction B) A`. -/
private lemma Reduction.stableOn_ofReduction (B : Reduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : B.StableOn A b H ψ) : (ReductionK.ofReduction B).StableOn A b H ψ :=
  SAdv.OutOn.mono _ (fun n _ _ _ hV m hm H'' hH'' => hV m hm H'' fun x hx => by
    obtain ⟨hb, k, hk, he⟩ := hH'' x hx
    exact ⟨hb, by omega, he⟩) b A H ψ h

variable [Nonempty X₂]

/-- **`padding_order` over the run, exact form** (`Reduction.StableOn` from every oracle). -/
theorem padding_order_stable (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) (h : ∀ H, B.StableOn A b H init) :
    reproProb b (reduce B A) init = reproProb b (reduceAfter B A) init := by
  rw [← reduceK_ofReduction, ← reduceAfterK_ofReduction]
  exact paddingK_order_stable _ A b init fun H =>
    Reduction.stableOn_ofReduction B A b H init (h H)

/-- **`padding_order` over the run** (`Reduction.OrderOn` from every oracle: `pad m ≠ m` and the
verification condition only at the outputs reached, for the second inputs with a non-zero
projected state, at the oracle and the state reached there). -/
theorem padding_order_run (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) (h : ∀ H, B.OrderOn A b H init) :
    reproProb b (reduce B A) init = reproProb b (reduceAfter B A) init :=
  padding_order_stable B A b init fun H => Reduction.stableOn_of_orderOn B A b H init (h H)

end PaddingOrder1

/-! ### The order in `Repro^ret` (`ReadsPadding.reduceRet`) -/

section ReadsPaddingOrder

open ShrincsSecurity.ReproNote.Padding ShrincsSecurity.ReproNote.ReadsPadding

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]

/-- The run of the reduction in `Repro_b^ret` (`reduceRet`), from the oracle `H`, the state `ψ`
and the inputs `prev` of the calls so far, up to the output: a signing query is followed on
inputs `d` with a non-zero projected state, for every randomizer `x₁` and reprogrammed value
`y'`, with the returned digest; at the output `out fmsg` with `n` calls left, the condition
`V n prev' fmsg H' ψ'` at the inputs `prev'` of the calls made, the oracle `H'` and the state
`ψ'` reached there. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.OutOnRet
    (V : ℕ → List X₂ → (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) →
      Prop) (b : Bool) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → List X₂ → Prop
  | _, .unitary U next, H, ψ, prev => next.OutOnRet V b H (U.1.mulVec ψ) prev
  | _, .query next, H, ψ, prev => next.OutOnRet V b H (queryA H ψ) prev
  | _, .meas f cont, H, ψ, prev =>
      ∀ o, (cont o).OutOnRet V b H (fun r => if f r = o then ψ r else 0) prev
  | _, .sign msg cont, H, ψ, prev =>
      ∀ d, projMsg msg d ψ ≠ 0 → ∀ (x₁ : X₁) (y' : Y),
        (cont x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d))).OutOnRet V b
          (if b then Function.update H (x₁, d) y' else H) (projMsg msg d ψ) (d :: prev)
  | s, .out fmsg, H, ψ, prev => V s prev fmsg H ψ

/-- A weaker output condition along the same run in `Repro_b^ret`. -/
theorem SAdv.OutOnRet.mono
    {V W : ℕ → List X₂ → (Reg (X₁ × X₂) Y E → X₂) → (X₁ × X₂ → Y) →
      (Reg (X₁ × X₂) Y E → ℂ) → Prop}
    (hVW : ∀ n prev fmsg H ψ, V n prev fmsg H ψ → W n prev fmsg H ψ) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (prev : List X₂)
    (h : A.OutOnRet V b H ψ prev) : A.OutOnRet W b H ψ prev := by
  induction A generalizing H ψ prev with
  | unitary U next ih => exact ih H _ prev h
  | query next ih => exact ih H _ prev h
  | meas f cont ih => exact fun o => ih o H _ prev (h o)
  | sign msg cont ih => exact fun d hd x₁ y' => ih x₁ _ _ _ _ (h d hd x₁ y')
  | out fmsg => exact hVW _ prev fmsg H ψ h

/-- The inputs of the `n` added calls after the inputs `prev`: the first on `pad prev (n-1)`,
the next ones after it. -/
def _root_.ShrincsSecurity.ReproNote.ReadsPadding.padInputsR (pad : List X₂ → ℕ → X₂) :
    List X₂ → ℕ → List X₂
  | _, 0 => []
  | prev, n + 1 => pad prev n :: padInputsR pad (pad prev n :: prev) n

/-- The verification of a forgery with second input `m`, from the state `ψ`, has the same output
probability at the oracle `H` and at every oracle that the `n` added calls after the inputs
`prev` can produce from `H` in game `b`: those that differ from `H` only at points `(x₁, x)` with
`x` an added input (`padInputsR (pad m) prev n`), and only in game `1`. -/
def _root_.ShrincsSecurity.ReproNote.ReadsPadding.RetReduction.VerifyStableOn
    (B : RetReduction X₁ X₂ Y E) (b : Bool) (m : X₂) (prev : List X₂) (n : ℕ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x, H' x ≠ H x → b = true ∧ x.2 ∈ padInputsR (B.pad m) prev n) →
    retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H' ψ =
      retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H ψ

/-- `RetReduction.VerifiesAt` at one forgery input `m`, one oracle `H` and one state `ψ`. -/
def _root_.ShrincsSecurity.ReproNote.ReadsPadding.RetReduction.VerifiesAtOn
    (B : RetReduction X₁ X₂ Y E) (b : Bool) (m : X₂) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) : Prop :=
  ∀ H' : X₁ × X₂ → Y, (∀ x₁, H (x₁, m) = H' (x₁, m)) →
    retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H ψ =
      retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H' ψ

/-- **The order condition over the run of `reduceRet B prev A`, exact form**
(`RetReduction.VerifyStableOn` at each output reached, for each second input with a non-zero
projected state, with the inputs of the calls made). -/
def _root_.ShrincsSecurity.ReproNote.ReadsPadding.RetReduction.StableOn
    (B : RetReduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (prev : List X₂) : Prop :=
  A.OutOnRet (fun n prev' fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    B.VerifyStableOn b m prev' n H' (projMsg fmsg m ψ')) b H ψ prev

/-- **The order condition over the run of `reduceRet B prev A`** (the hypotheses of
`reads_reduction_order` where the run goes): at the output with `n` calls left, reached with the
inputs `prev'` of the calls made, the oracle `H'` and the state `ψ'`, for every second input `m`
with a non-zero projected state, the added inputs differ from `m`
(`m ∉ padInputsR (pad m) prev' n`: `pad m prev'' k ≠ m` only for the lists `prev''` that occur)
and `RetReduction.VerifiesAtOn` at `m`, `H'` and the projected state. -/
def _root_.ShrincsSecurity.ReproNote.ReadsPadding.RetReduction.OrderOn
    (B : RetReduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ) (prev : List X₂) : Prop :=
  A.OutOnRet (fun n prev' fmsg H' ψ' => ∀ m, projMsg fmsg m ψ' ≠ 0 →
    m ∉ padInputsR (B.pad m) prev' n ∧ B.VerifiesAtOn b m H' (projMsg fmsg m ψ')) b H ψ prev

/-- `RetReduction.OrderOn` gives `RetReduction.StableOn`. -/
theorem RetReduction.stableOn_of_orderOn (B : RetReduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (prev : List X₂) (h : B.OrderOn A b H ψ prev) : B.StableOn A b H ψ prev := by
  refine SAdv.OutOnRet.mono (fun n prev' fmsg H' ψ' hV m hm H'' hH'' => ?_) b A H ψ prev h
  obtain ⟨hpad, hver⟩ := hV m hm
  refine (hver H'' fun x₁ => ?_).symm
  by_contra hne
  exact hpad (hH'' (x₁, m) (Ne.symm hne)).2

omit [Fintype X₂] [DecidableEq X₂] in
/-- Inputs that differ from `m` for every list of the right length differ from `m` along the
chain of added inputs. -/
private lemma not_mem_padInputsR (pad : List X₂ → ℕ → X₂) (m : X₂) {N : ℕ}
    (hP : ∀ prev k, prev.length + k + 1 = N → pad prev k ≠ m) :
    ∀ (n : ℕ) (prev : List X₂), prev.length + n = N → m ∉ padInputsR pad prev n
  | 0, _, _ => List.not_mem_nil
  | n + 1, prev, hl => by
      rw [padInputsR, List.mem_cons, not_or]
      exact ⟨fun h => hP prev n (by omega) h.symm,
        not_mem_padInputsR pad m hP n _ (by simp only [List.length_cons]; omega)⟩

private lemma orderOn_of_verifiesAt_aux (B : RetReduction X₁ X₂ Y E) (hver : B.VerifiesAt)
    {N : ℕ} (hpad : ∀ m prev k, prev.length + k + 1 = N → B.pad m prev k ≠ m) (b : Bool)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (prev : List X₂), prev.length + s = N →
      B.OrderOn A b H ψ prev := by
  induction A with
  | unitary U next ih => exact fun H ψ prev hl => ih H _ prev hl
  | query next ih => exact fun H ψ prev hl => ih H _ prev hl
  | meas f cont ih => exact fun H ψ prev hl o => ih o H _ prev hl
  | sign msg cont ih =>
      exact fun H ψ prev hl d _ x₁ y' => ih x₁ _ _ _ _ (by simp only [List.length_cons]; omega)
  | @out s fmsg =>
      exact fun H ψ prev hl m _ => ⟨not_mem_padInputsR _ m (hpad m) s prev hl,
        fun H' hH' => hver b m H H' _ hH'⟩

/-- The hypotheses of `reads_reduction_order` give `RetReduction.OrderOn`, for every game, oracle
and state, from the empty list of inputs. -/
theorem RetReduction.orderOn_of_verifiesAt (B : RetReduction X₁ X₂ Y E) (hver : B.VerifiesAt)
    {s : ℕ} (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ≠ m)
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    B.OrderOn A b H ψ [] :=
  orderOn_of_verifiesAt_aux B hver hpad b A H ψ [] (by simp)

/-- `retProbFrom` of `F.bindR K` from `H` and `ψ` depends on `K` only at the leaves of `F` and the
states reached there. -/
private lemma retProbFrom_bindR_leaves (b : Bool) {L : Type*} {r r' : ℕ} (F : Frag X₁ X₂ Y E L)
    {K : L → RAdv X₁ X₂ Y E r} {K' : L → RAdv X₁ X₂ Y E r'} (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (h : F.Leaves H ψ fun l ψ' => retProbFrom b (K l) H ψ' = retProbFrom b (K' l) H ψ') :
    retProbFrom b (F.bindR K) H ψ = retProbFrom b (F.bindR K') H ψ := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _ h
  | query next ih => exact ih _ h
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _ (h o)
  | leaf l => exact h

/-- `vProbFrom_measList_on` in `Repro^ret`. -/
private lemma retProbFrom_measListR_on (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → RAdv X₁ X₂ Y E r} (t t' : RAdv X₁ X₂ Y E r) (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 →
      retProbFrom b (K m) H (projMsg f m ψ) = retProbFrom b (K' m) H (projMsg f m ψ)) :
    ∀ ms : List X₂, ms.Nodup →
      retProbFrom b (measListR f K ms t) H (fun r => if f r ∈ ms then ψ r else 0) =
        retProbFrom b (measListR f K' ms t') H (fun r => if f r ∈ ms then ψ r else 0) := by
  intro ms
  induction ms with
  | nil =>
      intro _
      have h0 : (fun r => if f r ∈ ([] : List X₂) then ψ r else 0) = 0 := by
        funext r; simp
      simp only [measListR]
      rw [h0, retProbFrom_zero, retProbFrom_zero]
  | cons m ms ih =>
      intro hnd
      have hm : m ∉ ms := (List.nodup_cons.mp hnd).1
      refine Finset.sum_congr rfl fun o _ => ?_
      cases o
      · have hs : (fun r => if decide (f r = m) = false then
            (if f r ∈ m :: ms then ψ r else 0) else 0) =
            fun r => if f r ∈ ms then ψ r else 0 := by
          funext r
          by_cases h : f r = m
          · subst h; simp [hm]
          · simp [h]
        simp only [Bool.false_eq_true, ite_false]
        rw [hs]
        exact ih (List.nodup_cons.mp hnd).2
      · have hs : (fun r => if decide (f r = m) = true then
            (if f r ∈ m :: ms then ψ r else 0) else 0) = projMsg f m ψ := by
          funext r
          by_cases h : f r = m
          · simp [projMsg, h]
          · simp [projMsg, h]
        simp only [ite_true]
        rw [hs]
        by_cases hz : projMsg f m ψ = 0
        · rw [hz, retProbFrom_zero, retProbFrom_zero]
        · exact hK m hz

/-- `vProbFrom_measAll_on` in `Repro^ret`. -/
private lemma retProbFrom_measAllR_on [Nonempty X₂] (b : Bool) {r : ℕ}
    (f : Reg (X₁ × X₂) Y E → X₂) {K K' : X₂ → RAdv X₁ X₂ Y E r} (H : X₁ × X₂ → Y)
    (ψ : Reg (X₁ × X₂) Y E → ℂ)
    (hK : ∀ m, projMsg f m ψ ≠ 0 →
      retProbFrom b (K m) H (projMsg f m ψ) = retProbFrom b (K' m) H (projMsg f m ψ)) :
    retProbFrom b (measAllR f K) H ψ = retProbFrom b (measAllR f K') H ψ := by
  have h := retProbFrom_measListR_on b f (K (Classical.arbitrary X₂))
    (K' (Classical.arbitrary X₂)) H ψ hK univ.toList (Finset.nodup_toList _)
  have hs : (fun r => if f r ∈ (univ : Finset X₂).toList then ψ r else 0) = ψ := by
    funext r; simp
  rw [hs] at h
  exact h

/-- `vProbFrom_padCallsK_on` in `Repro^ret`: added calls on the inputs `padInputsR pad prev n`,
from an oracle that differs from `H₀` only at points that game `b` reprograms on inputs in `S`. -/
private lemma retProbFrom_padCallsR_on [Nonempty X₁] (b : Bool) (T : RAdv X₁ X₂ Y E 0)
    (H₀ : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (S : X₂ → Prop)
    (hT : ∀ H' : X₁ × X₂ → Y, (∀ x, H' x ≠ H₀ x → b = true ∧ S x.2) →
      retProbFrom b T H' ψ = retProbFrom b T H₀ ψ) (pad : List X₂ → ℕ → X₂) :
    ∀ (n : ℕ) (prev : List X₂) (H' : X₁ × X₂ → Y), (∀ x ∈ padInputsR pad prev n, S x) →
      (∀ x, H' x ≠ H₀ x → b = true ∧ S x.2) →
      retProbFrom b (padCallsR pad prev n T) H' ψ = retProbFrom b T H₀ ψ
  | 0, _, H', _, hH' => hT H' hH'
  | n + 1, prev, H', hp, hH' => by
      have hp0 : S (pad prev n) := hp _ (by rw [padInputsR]; exact List.mem_cons_self)
      have hp1 : ∀ x ∈ padInputsR pad (pad prev n :: prev) n, S x := fun x hx =>
        hp x (by rw [padInputsR]; exact List.mem_cons_of_mem _ hx)
      simp only [padCallsR, retProbFrom]
      rw [Finset.sum_eq_single (pad prev n)]
      · rw [projMsg_const_self]
        have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hX : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hc : ∀ (x₁ : X₁) (y' : Y), retProbFrom b (padCallsR pad (pad prev n :: prev) n T)
            (if b then Function.update H' (x₁, pad prev n) y' else H') ψ =
            retProbFrom b T H₀ ψ := by
          intro x₁ y'
          refine retProbFrom_padCallsR_on b T H₀ ψ S hT pad n _ _ hp1 fun x hx => ?_
          cases b
          · exact hH' x hx
          · by_cases hxe : x = (x₁, pad prev n)
            · subst hxe
              exact ⟨rfl, hp0⟩
            · simp only [↓reduceIte, Function.update_of_ne hxe] at hx
              exact hH' x hx
        simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [inv_mul_cancel_left₀ hY, inv_mul_cancel_left₀ hX]
      · intro d _ hd
        have hz : projMsg (fun _ => pad prev n) d ψ = 0 :=
          funext fun r => by simp [projMsg, Ne.symm hd]
        simp [hz, retProbFrom_zero]
      · simp

variable [Nonempty X₁] [Nonempty X₂]

/-- The running form of `reads_reduction_order_stable`. -/
private lemma orderRet_stable_aux (B : RetReduction X₁ X₂ Y E) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ (prev : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      B.StableOn A b H ψ prev →
      retProbFrom b (reduceRet B prev A) H ψ = retProbFrom b (reduceRetAfter B prev A) H ψ := by
  induction A with
  | unitary U next ih => exact fun prev H ψ h => ih prev H _ h
  | query next ih => exact fun prev H ψ h => ih prev H _ h
  | meas f cont ih =>
      exact fun prev H ψ h => Finset.sum_congr rfl fun o _ => ih o prev H _ (h o)
  | sign msg cont ih =>
      intro prev H ψ h
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : projMsg msg d ψ = 0
      · simp only [hd, retProbFrom_zero]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun y' _ => ?_
      exact ih x₁ _ (d :: prev) _ _ (h d hd x₁ y')
  | @out s fmsg =>
      intro prev H ψ h
      refine retProbFrom_measAllR_on b fmsg H ψ fun m hm => ?_
      have hS := h m hm
      rw [retProbFrom_padCallsR_on b _ H _ (fun x => x ∈ padInputsR (B.pad m) prev s) hS
        (B.pad m) s prev H (fun _ hx => hx) (fun x hx => absurd rfl hx)]
      refine retProbFrom_bindR_leaves b (B.verify m) H _ (leaves_of_forall _ (fun o ψ' => ?_) _ _)
      exact (retProbFrom_padCallsR_on b _ H ψ' (fun _ => True) (fun _ _ => rfl) (B.pad m) s prev
        H (fun _ _ => trivial) (fun x hx => absurd rfl hx)).symm

/-- **`reads_reduction_order` over the run, exact form.** If, in `Repro_b^ret` from every oracle
`H` and the state `init`, the verification at each output reached has the same output
probability at every oracle the added calls can produce (`RetReduction.StableOn`), then both
orders give the same output probability. -/
theorem reads_reduction_order_stable (B : RetReduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ)
    (h : ∀ H, B.StableOn A b H init []) :
    retProb b (reduceRet B [] A) init = retProb b (reduceRetAfter B [] A) init := by
  unfold retProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => orderRet_stable_aux B b A [] H init (h H)

/-- **`reads_reduction_order` over the run.** If, in `Repro_b^ret` from every oracle `H` and the
state `init`, at each output reached and for each second input `m` of the forgery with a
non-zero projected state, the added inputs (for the inputs of the calls made on that path)
differ from `m` and the verification of `m` reads the oracle reached only on `X₁ × {m}` from the
projected state (`RetReduction.OrderOn`), then both orders give the same output probability. -/
theorem reads_reduction_order_run (B : RetReduction X₁ X₂ Y E) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ)
    (h : ∀ H, B.OrderOn A b H init []) :
    retProb b (reduceRet B [] A) init = retProb b (reduceRetAfter B [] A) init :=
  reads_reduction_order_stable B A b init fun H =>
    RetReduction.stableOn_of_orderOn B A b H init [] (h H)

end ReadsPaddingOrder

end ShrincsSecurity.ReproNote.ExecMore
