module

public import ShrincsSecurity.ReproNote.Reads

/-!
# Reprogramming note, Section 6: algorithms with fewer than `R` calls

Source: `Reprogramming-note/paper/sections/reads.tex`, version of 2026-12-08 20:42: the convention
of `:34` ("an algorithm that has issued fewer than `R` calls when it produces its output continues
with the remaining calls without changing its output; we let it choose the inputs of these
calls"), the count `k_j` (`:35–38`), Lemma `lem:repro-reads` (`:42–56`) and the fresh-input part
of the halting step of its proof (`:127–136`). Nothing in `Reads.lean` is changed.

* **The model** (`LRAdv`, `lrProbFrom`, `lrProb`): `Reads.RAdv` with the output bit allowed while
  calls are left; its output probability by the clauses of `Reads.retProbFrom`.
* **The completion with inputs of the algorithm's choice** (`cmpTail`, `LRAdv.toRAdvFrom`,
  `LRAdv.toRAdv`, `retProb_toRAdv`): a rule `cmp prev k` gives the input of the `(k+1)`-th
  completing call from the inputs `prev` of all earlier calls of the path (latest first). At an
  early output the completed algorithm makes the remaining calls on these inputs, ignores what
  they return, then measures the output bit. Narrower than the note, whose completing inputs may
  depend on the whole record (outcomes, randomizers, returned values); such a completion is an
  `RAdv` itself and is covered by `Reads.lem_repro_reads`. The output probability is unchanged in
  both experiments.
* **The lemma with the note's hypothesis** (`lem_repro_reads_completed`): if `q̂` bounds the
  counts `k_j` of the completed algorithm (`(A.toRAdv cmp).KBound 0 [] qh`, which includes the
  same-input part of the completing calls), both bounds of `lem:repro-reads` hold for `lrProb`.
* **The fresh-input part of the halting step** (`LRAdv.KBound`, `FreshCmp`,
  `kBound_toRAdv_of_fresh`, `exists_freshCmp`, `lem_repro_reads_atMost`): `LRAdv.KBound` counts, for
  a call that is not made, only the queries of the path (same-input part `0`). For a rule choosing
  inputs not among the earlier inputs of the path (so pairwise distinct and different from the
  inputs of the calls made), the counts of the completed algorithm are at most `q̂`. Such a rule
  exists when `1 ≤ R ≤ |X₂|`. The truncation of an unbounded run and the continuation argument for
  the query part (`:132–135`) are not formalised (bounded trees); the query part for calls not made
  is a hypothesis (`LRAdv.KBound`), implied by the note's hypothesis on the completed algorithm.
  The hypothesis `R ≤ |X₂|` is needed for this step, not shown to be needed for the lemma
  (`exists_not_kBound_toRAdv`): if `|X₂| < R`, the algorithm that outputs at once satisfies
  `LRAdv.KBound` with `q̂ = 0`, but every completion repeats an input and has a count `≥ 1`.
* **Sanity** (`LRAdv.ofRAdv`, `lrProb_ofRAdv`, `toRAdv_ofRAdv`, `kBound_ofRAdv`,
  `lem_repro_reads_ofRAdv`): an `RAdv` is an `LRAdv` with no early output, with the same output
  probabilities and counts; its completion is itself, and the new lemma gives
  `Reads.lem_repro_reads` for it.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.CompleteReads

open Finset
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Reads

variable (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-! ## The model -/

/-- An algorithm of the experiment `Repro_b^ret` that makes **at most** `r` more calls: a program
tree as `Reads.RAdv`, except that the output bit may be measured (`done`) with calls left. -/
inductive LRAdv : ℕ → Type _ where
  /-- Apply a unitary to the register. -/
  | unitary {r : ℕ} (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) (next : LRAdv r) : LRAdv r
  /-- Make one query `|x, y⟩ ↦ |x, y + O_b(x)⟩`. -/
  | query {r : ℕ} (next : LRAdv r) : LRAdv r
  /-- Measure the predicate `f` in the computational basis and continue on the outcome. -/
  | meas {r : ℕ} (f : Reg (X₁ × X₂) Y E → Bool) (cont : Bool → LRAdv r) : LRAdv r
  /-- Call `Reprogram` on the input `msg` (measured); continue on the input `x₂`, the randomizer
  `x₁` and the returned value. -/
  | call {r : ℕ} (msg : Reg (X₁ × X₂) Y E → X₂) (cont : X₂ → X₁ → Y → LRAdv r) : LRAdv (r + 1)
  /-- Measure the output bit, with `r ≥ 0` calls not made. -/
  | done {r : ℕ} (accept : Reg (X₁ × X₂) Y E → Bool) : LRAdv r

variable {X₁ X₂ Y E}

/-- Probability that `Repro_b^ret` outputs `1` for an `LRAdv`, from the current oracle `H` and
the state `ψ` (the clauses of `Reads.retProbFrom`; the output bit may come with calls left). -/
noncomputable def lrProbFrom [AddCommGroup Y] (b : Bool) :
    ∀ {r : ℕ}, LRAdv X₁ X₂ Y E r → (X₁ × X₂ → Y) → (Reg (X₁ × X₂) Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => lrProbFrom b next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => lrProbFrom b next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, lrProbFrom b (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : X₂, (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ : X₁, (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        lrProbFrom b
          (cont d x₁ ((if b then Function.update H (x₁, d) y' else H) (x₁, d)))
          (if b then Function.update H (x₁, d) y' else H)
          (projMsg msg d ψ)
  | _, .done accept, _, ψ => ∑ r : Reg (X₁ × X₂) Y E, if accept r then ‖ψ r‖ ^ 2 else 0

/-- **`Pr[1 ← Repro_b^ret(A)]`** for an algorithm with at most `r` calls, initial state `init`. -/
noncomputable def lrProb [AddCommGroup Y] (b : Bool) {r : ℕ} (A : LRAdv X₁ X₂ Y E r)
    (init : Reg (X₁ × X₂) Y E → ℂ) : ℝ :=
  (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, lrProbFrom b A H init

/-! ## The completion with inputs of the algorithm's choice -/

/-- The remaining `r` calls of an algorithm that has output early: the `(k+1)`-th completing call
is on the input `cmp prev k`, where `prev` lists the inputs of all earlier calls of the path
(latest first); the returned values are ignored; then the output bit `accept` is measured. -/
def cmpTail (cmp : List X₂ → ℕ → X₂) (accept : Reg (X₁ × X₂) Y E → Bool) :
    List X₂ → ℕ → (r : ℕ) → RAdv X₁ X₂ Y E r
  | _, _, 0 => .done accept
  | prev, k, r + 1 =>
      .call (fun _ => cmp prev k) (fun d _ _ => cmpTail cmp accept (d :: prev) (k + 1) r)

/-- **The completion** from the inputs `prev` of the earlier calls: at an early output, make the
remaining calls on the inputs given by the rule `cmp` (`cmpTail`), then output the same bit. -/
def LRAdv.toRAdvFrom (cmp : List X₂ → ℕ → X₂) :
    ∀ {r : ℕ}, LRAdv X₁ X₂ Y E r → List X₂ → RAdv X₁ X₂ Y E r
  | _, .unitary U next, prev => .unitary U (next.toRAdvFrom cmp prev)
  | _, .query next, prev => .query (next.toRAdvFrom cmp prev)
  | _, .meas f cont, prev => .meas f (fun o => (cont o).toRAdvFrom cmp prev)
  | _, .call msg cont, prev => .call msg (fun d x₁ y => (cont d x₁ y).toRAdvFrom cmp (d :: prev))
  | r, .done accept, prev => cmpTail cmp accept prev 0 r

/-- **The completion** of an algorithm with at most `r` calls to one with exactly `r` calls, the
completing calls on inputs chosen by the rule `cmp` from the earlier inputs of the path. -/
def LRAdv.toRAdv (cmp : List X₂ → ℕ → X₂) {r : ℕ} (A : LRAdv X₁ X₂ Y E r) : RAdv X₁ X₂ Y E r :=
  A.toRAdvFrom cmp []

section Prob

variable [Nonempty X₁] [AddCommGroup Y]

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [Fintype Y] [DecidableEq Y] [Fintype E]
  [DecidableEq E] [Nonempty X₁] [AddCommGroup Y] in
private lemma projMsg_const_self' (c : X₂) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    projMsg (fun _ => c) c ψ = ψ :=
  funext fun r => by simp [projMsg]

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [Fintype Y] [DecidableEq Y] [Fintype E]
  [DecidableEq E] [Nonempty X₁] [AddCommGroup Y] in
private lemma projMsg_const_ne' {c d : X₂} (h : d ≠ c) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    projMsg (fun _ => c) d ψ = 0 :=
  funext fun r => by simp [projMsg, Ne.symm h]

/-- The completing calls do not change the output distribution, in either experiment: the
output bit is measured on the unchanged state. -/
theorem retProbFrom_cmpTail (b : Bool) (cmp : List X₂ → ℕ → X₂)
    (accept : Reg (X₁ × X₂) Y E → Bool) :
    ∀ (r : ℕ) (prev : List X₂) (k : ℕ) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      retProbFrom b (cmpTail cmp accept prev k r) H ψ =
        ∑ s : Reg (X₁ × X₂) Y E, if accept s then ‖ψ s‖ ^ 2 else 0
  | 0, _, _, _, _ => rfl
  | r + 1, prev, k, H, ψ => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hX : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      simp only [cmpTail, retProbFrom, retProbFrom_cmpTail b cmp accept r]
      rw [Finset.sum_eq_single (cmp prev k)]
      · simp only [projMsg_const_self', sum_const, card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hY, inv_mul_cancel_left₀ hX]
      · intro d _ hd
        simp [projMsg_const_ne' hd]
      · simp

/-- **The completion keeps the output probability**, from every oracle and state, in both
experiments. -/
theorem retProbFrom_toRAdvFrom (b : Bool) (cmp : List X₂ → ℕ → X₂) {r : ℕ}
    (A : LRAdv X₁ X₂ Y E r) (prev : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    retProbFrom b (A.toRAdvFrom cmp prev) H ψ = lrProbFrom b A H ψ := by
  induction A generalizing prev H ψ with
  | unitary U next ih => exact ih prev H _
  | query next ih => exact ih prev H _
  | meas f cont ih => exact sum_congr rfl fun o _ => ih o prev H _
  | call msg cont ih =>
      exact sum_congr rfl fun d _ => by
        congr 1
        refine sum_congr rfl fun x₁ _ => ?_
        congr 1
        exact sum_congr rfl fun y' _ => ih d x₁ _ _ _ _
  | done accept => exact retProbFrom_cmpTail b cmp accept _ prev 0 H ψ

/-- **`Pr[1 ← Repro_b^ret(A)]` is unchanged by the completion**, for `b ∈ {0, 1}` and every rule
`cmp` (`reads.tex:34`: the algorithm "continues with the remaining calls without changing its
output"). -/
theorem retProb_toRAdv (b : Bool) (cmp : List X₂ → ℕ → X₂) {r : ℕ} (A : LRAdv X₁ X₂ Y E r)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    retProb b (A.toRAdv cmp) init = lrProb b A init := by
  unfold retProb lrProb LRAdv.toRAdv
  simp only [retProbFrom_toRAdvFrom]

end Prob

/-! ## The lemma with the note's hypothesis on the completed algorithm -/

section Completed

variable [Nonempty X₁] [AddCommGroup Y] {R : ℕ}

/-- **Lemma `lem:repro-reads` for algorithms with at most `R` calls, with the note's hypothesis**
(`reads.tex:42–56`): the algorithm completes its calls on inputs chosen by the rule `cmp`, and
`q̂ⱼ` bounds the count `k_j` of the completed algorithm on every path (queries before the
`(j+1)`-th call plus earlier calls on the same input, completing calls included). Then for
`e ∈ {1/2, 1}` `|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`, and
`Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 ∑ⱼ q̂ⱼ / |X₁|`, also with the experiments exchanged. -/
theorem lem_repro_reads_completed (A : LRAdv X₁ X₂ Y E R) (cmp : List X₂ → ℕ → X₂)
    {qh : Fin R → ℕ} (hk : (A.toRAdv cmp).KBound 0 [] qh) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    (|Real.sqrt (lrProb false A init) - Real.sqrt (lrProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |lrProb false A init - lrProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    lrProb false A init ≤
        2 * lrProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      lrProb true A init ≤
        2 * lrProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := lem_repro_reads (A.toRAdv cmp) hk hinit
  simpa only [retProb_toRAdv] using h

end Completed

/-! ## The halting step: fresh completing inputs -/

/-- **The count with the note's convention for the calls not made**: on every path, with `k`
queries so far and the inputs `prev` of the earlier calls, the `(j+1)`-th of the remaining calls
has `k_j = k + #(earlier calls on its input) ≤ qh j`; at an early output, every call not made is
charged the `k` queries of the path and nothing else (its same-input part is `0`, since its
input will be fresh). -/
def LRAdv.KBound : ∀ {r : ℕ}, LRAdv X₁ X₂ Y E r → ℕ → List X₂ → (Fin r → ℕ) → Prop
  | _, .unitary _ next, k, prev, qh => next.KBound k prev qh
  | _, .query next, k, prev, qh => next.KBound (k + 1) prev qh
  | _, .meas _ cont, k, prev, qh => ∀ o, (cont o).KBound k prev qh
  | _, .call msg cont, k, prev, qh =>
      ∀ ρ, k + prev.count (msg ρ) ≤ qh 0 ∧
        ∀ x₁ y, (cont (msg ρ) x₁ y).KBound k (msg ρ :: prev) (Fin.tail qh)
  | _, .done _, k, _, qh => ∀ j, k ≤ qh j

/-- **A rule with fresh inputs** for algorithms with at most `R` calls: whenever fewer than `R`
calls have been made, the input it chooses is not among the inputs of the earlier calls. Since
`prev` contains the inputs of the earlier completing calls too, the completing inputs are
pairwise distinct and differ from the inputs of the calls the algorithm made
(`reads.tex:129`). -/
def FreshCmp (R : ℕ) (cmp : List X₂ → ℕ → X₂) : Prop :=
  ∀ prev k, prev.length < R → cmp prev k ∉ prev

private lemma kBound_cmpTail {R : ℕ} {cmp : List X₂ → ℕ → X₂} (hc : FreshCmp R cmp)
    (accept : Reg (X₁ × X₂) Y E → Bool) :
    ∀ (r : ℕ) (prev : List X₂) (i k : ℕ) (qh : Fin r → ℕ), prev.length + r ≤ R →
      (∀ j, k ≤ qh j) → (cmpTail cmp accept prev i r).KBound k prev qh
  | 0, _, _, _, _, _, _ => trivial
  | r + 1, prev, i, k, qh, hl, hq => fun _ => by
      have hfresh : cmp prev i ∉ prev := hc prev i (by omega)
      refine ⟨by rw [List.count_eq_zero_of_not_mem hfresh, add_zero]; exact hq 0,
        fun _ _ => ?_⟩
      exact kBound_cmpTail hc accept r _ (i + 1) k _ (by simp only [List.length_cons]; omega)
        fun j => hq j.succ

private lemma kBound_toRAdvFrom {R : ℕ} {cmp : List X₂ → ℕ → X₂} (hc : FreshCmp R cmp) {r : ℕ}
    (A : LRAdv X₁ X₂ Y E r) :
    ∀ (k : ℕ) (prev : List X₂) (qh : Fin r → ℕ), prev.length + r ≤ R →
      A.KBound k prev qh → (A.toRAdvFrom cmp prev).KBound k prev qh := by
  induction A with
  | unitary U next ih => exact fun k prev qh hl hA => ih k prev qh hl hA
  | query next ih => exact fun k prev qh hl hA => ih (k + 1) prev qh hl hA
  | meas f cont ih => exact fun k prev qh hl hA o => ih o k prev qh hl (hA o)
  | call msg cont ih =>
      intro k prev qh hl hA ρ
      refine ⟨(hA ρ).1, fun x₁ y => ?_⟩
      exact ih _ x₁ y k _ _ (by simp only [List.length_cons]; omega) ((hA ρ).2 x₁ y)
  | done accept => exact fun k prev qh hl hA => kBound_cmpTail hc accept _ prev 0 k qh hl hA

/-- **The fresh-input part of the halting step** (`reads.tex:129–136`): with fresh completing
inputs, the counts of the completing calls are only their query part, so the completed algorithm
satisfies the hypothesis of `lem:repro-reads` with the same `q̂`. -/
theorem kBound_toRAdv_of_fresh {R : ℕ} {cmp : List X₂ → ℕ → X₂} (hc : FreshCmp R cmp)
    (A : LRAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh) :
    (A.toRAdv cmp).KBound 0 [] qh :=
  kBound_toRAdvFrom hc A 0 [] qh (by simp) hk

omit [Fintype X₁] [DecidableEq X₁] [DecidableEq X₂] in
/-- **Fresh inputs exist when `1 ≤ R ≤ |X₂|`** (`reads.tex:129`: "such inputs exist since
`|X₂| ≥ R`"): some rule chooses, whenever fewer than `R` calls have been made, an input not
among the earlier inputs. -/
theorem exists_freshCmp {R : ℕ} (hR1 : 1 ≤ R) (hR : R ≤ Fintype.card X₂) :
    ∃ cmp : List X₂ → ℕ → X₂, FreshCmp R cmp := by
  classical
  have hne : Nonempty X₂ := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun prev _ => if h : ∃ x, x ∉ prev then h.choose else Classical.arbitrary X₂,
    fun prev k hl => ?_⟩
  have hex : ∃ x, x ∉ prev := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset X₂) ⊆ prev.toFinset := fun x _ => List.mem_toFinset.2 (hall x)
    have h1 := card_le_card hsub
    have h2 := List.toFinset_card_le prev
    rw [card_univ] at h1
    omega
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-! ### `lem:repro-reads` for algorithms with at most `R` calls -/

section AtMost

variable [Nonempty X₁] [AddCommGroup Y] {R : ℕ}

/-- **Lemma `lem:repro-reads` for algorithms with at most `R` calls** (`reads.tex:42–56`, with
the fresh-input part of the halting step, `:127–136`). Suppose `1 ≤ R ≤ |X₂|`, and that on every
path `q̂ⱼ` bounds the count `k_j` of every call made, and the number of queries of the path at an
early output for every call not made (`LRAdv.KBound`). Then for `e ∈ {1/2, 1}`
`|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`, and
`Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 ∑ⱼ q̂ⱼ / |X₁|`, also with the experiments exchanged. -/
theorem lem_repro_reads_atMost (hR1 : 1 ≤ R) (hR : R ≤ Fintype.card X₂)
    (A : LRAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (lrProb false A init) - Real.sqrt (lrProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |lrProb false A init - lrProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    lrProb false A init ≤
        2 * lrProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      lrProb true A init ≤
        2 * lrProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  obtain ⟨cmp, hc⟩ := exists_freshCmp hR1 hR
  exact lem_repro_reads_completed A cmp (kBound_toRAdv_of_fresh hc A hk) hinit

end AtMost

/-! ### Where `R ≤ |X₂|` is needed -/

/-- If a completion satisfies the count `0` from the inputs `prev` (pairwise distinct), all its
inputs are fresh, so `|prev| + r ≤ |X₂|`. -/
private lemma length_add_le_of_kBound_cmpTail [Nonempty X₁] [Nonempty E] [AddCommGroup Y]
    (cmp : List X₂ → ℕ → X₂) (accept : Reg (X₁ × X₂) Y E → Bool) :
    ∀ (r : ℕ) (prev : List X₂) (i : ℕ), prev.Nodup →
      (cmpTail cmp accept prev i r).KBound 0 prev (fun _ => 0) →
        prev.length + r ≤ Fintype.card X₂
  | 0, prev, _, hnd, _ => by simpa using hnd.length_le_card
  | r + 1, prev, i, hnd, h => by
      let ρ : Reg (X₁ × X₂) Y E :=
        (((Classical.arbitrary X₁, cmp prev i), 0), Classical.arbitrary E)
      obtain ⟨h0, h1⟩ := h ρ
      have hc : cmp prev i ∉ prev := by
        intro hm
        have := List.count_pos_iff.2 hm
        simp only [zero_add] at h0
        omega
      have := length_add_le_of_kBound_cmpTail cmp accept r (cmp prev i :: prev) (i + 1)
        (List.nodup_cons.2 ⟨hc, hnd⟩) (h1 (Classical.arbitrary X₁) 0)
      simp only [List.length_cons] at this
      omega

/-- **The fresh-input step needs `R ≤ |X₂|`** (about this route, not about the lemma: for the
witness below both probabilities are equal, so the lemma's conclusion holds). If `|X₂| < R`, the
algorithm that outputs at once (no call, no query) satisfies `LRAdv.KBound` with `q̂ = 0`, but no
completion satisfies the count of `lem:repro-reads` with `q̂ = 0`: two of its `R` completing calls
are on the same input, and the later one has `k_j ≥ 1`, more than its query part `0`. -/
theorem exists_not_kBound_toRAdv [Nonempty X₁] [Nonempty E] [AddCommGroup Y] {R : ℕ}
    (hR : Fintype.card X₂ < R) :
    ∃ A : LRAdv X₁ X₂ Y E R, A.KBound 0 [] (fun _ => 0) ∧
      ∀ cmp : List X₂ → ℕ → X₂, ¬ (A.toRAdv cmp).KBound 0 [] (fun _ => 0) := by
  refine ⟨.done (fun _ => true), fun _ => le_rfl, fun cmp h => ?_⟩
  have := length_add_le_of_kBound_cmpTail cmp (fun _ => true) R [] 0 List.nodup_nil h
  simp only [List.length_nil, zero_add] at this
  omega

/-! ## Sanity: an `RAdv` is an `LRAdv` with no early output -/

/-- An algorithm with exactly `r` calls as one with at most `r` calls (no early output). -/
def LRAdv.ofRAdv : ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → LRAdv X₁ X₂ Y E r
  | _, .unitary U next => .unitary U (LRAdv.ofRAdv next)
  | _, .query next => .query (LRAdv.ofRAdv next)
  | _, .meas f cont => .meas f (fun o => LRAdv.ofRAdv (cont o))
  | _, .call msg cont => .call msg (fun d x₁ y => LRAdv.ofRAdv (cont d x₁ y))
  | _, .done accept => .done accept

/-- **The completion of an `RAdv` is itself**, for every rule `cmp`. -/
theorem toRAdv_ofRAdv (cmp : List X₂ → ℕ → X₂) {r : ℕ} (A : RAdv X₁ X₂ Y E r) :
    (LRAdv.ofRAdv A).toRAdv cmp = A := by
  suffices h : ∀ prev, (LRAdv.ofRAdv A).toRAdvFrom cmp prev = A from h []
  induction A with
  | unitary U next ih => exact fun prev => by simp only [LRAdv.ofRAdv, LRAdv.toRAdvFrom, ih]
  | query next ih => exact fun prev => by simp only [LRAdv.ofRAdv, LRAdv.toRAdvFrom, ih]
  | meas f cont ih => exact fun prev => by simp only [LRAdv.ofRAdv, LRAdv.toRAdvFrom, ih]
  | call msg cont ih => exact fun prev => by simp only [LRAdv.ofRAdv, LRAdv.toRAdvFrom, ih]
  | done accept => exact fun _ => rfl

/-- **The output probabilities agree** on an `RAdv` and its embedding, in both experiments. -/
theorem lrProb_ofRAdv [AddCommGroup Y] (b : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    lrProb b (LRAdv.ofRAdv A) init = retProb b A init := by
  suffices h : ∀ H ψ, lrProbFrom b (LRAdv.ofRAdv A) H ψ = retProbFrom b A H ψ by
    unfold lrProb retProb
    simp only [h]
  induction A with
  | unitary U next ih => exact fun H ψ => ih H _
  | query next ih => exact fun H ψ => ih H _
  | meas f cont ih => exact fun H ψ => sum_congr rfl fun o _ => ih o H _
  | call msg cont ih =>
      exact fun H ψ => sum_congr rfl fun d _ => by
        congr 1
        refine sum_congr rfl fun x₁ _ => ?_
        congr 1
        exact sum_congr rfl fun y' _ => ih d x₁ _ _ _
  | done accept => exact fun _ _ => rfl

/-- **The counts agree** on an `RAdv` and its embedding (there is no early output). -/
theorem kBound_ofRAdv {r : ℕ} (A : RAdv X₁ X₂ Y E r) (k : ℕ) (prev : List X₂)
    (qh : Fin r → ℕ) : (LRAdv.ofRAdv A).KBound k prev qh ↔ A.KBound k prev qh := by
  induction A generalizing k prev with
  | unitary U next ih => exact ih k prev qh
  | query next ih => exact ih (k + 1) prev qh
  | meas f cont ih => exact forall_congr' fun o => ih o k prev qh
  | call msg cont ih =>
      exact forall_congr' fun ρ => and_congr Iff.rfl (forall_congr' fun x₁ =>
        forall_congr' fun y => ih _ x₁ y k _ _)
  | done accept => exact ⟨fun _ => trivial, fun _ j => j.elim0⟩

/-- **The new lemma specialises to `Reads.lem_repro_reads`**: for an `RAdv` (embedded with
`LRAdv.ofRAdv`, completed with any rule `cmp`), `lem_repro_reads_completed` gives the conclusion
of `Reads.lem_repro_reads` from its hypothesis. -/
theorem lem_repro_reads_ofRAdv [Nonempty X₁] [AddCommGroup Y] {R : ℕ}
    (cmp : List X₂ → ℕ → X₂) (A : RAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hk : A.KBound 0 [] qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁)) ∧
    retProb false A init ≤
        2 * retProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      retProb true A init ≤
        2 * retProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := lem_repro_reads_completed (LRAdv.ofRAdv A) cmp
    (by rw [toRAdv_ofRAdv]; exact hk) hinit
  simpa only [lrProb_ofRAdv] using h

end ShrincsSecurity.ReproNote.CompleteReads
