module

public import ShrincsSecurity.ReproNote.Repro

/-!
# Reprogramming note, Remark `rem:padding`: the typical count, in full

Source: `Reprogramming-note/paper/sections/application.tex`, Remark `rem:padding`, version of
2026-12-08. The two summations are `Repro.rem_padding` and `Repro.rem_padding_after`; this file
formalises the rest of the remark.

* **The reduction** (`SAdv`, `Reduction`, `reduce`, `reduceAfter`). A signature adversary `SAdv`
  makes hash queries (forwarded by the reduction), at most `s` signing queries, each answered with
  the randomizer and the digest, and finally outputs a forgery, of which the reduction measures
  the second input `m` (`out fmsg`). From it and from the reduction's gadgets (`Reduction`: a
  read-back `readBack` after each genuine call, the verification `verify m`, and the input
  `pad m` of the added calls) `reduce` builds an algorithm of the experiment `Repro_b` with exactly
  `s` calls: genuine calls at the signing queries, each followed by the read-back, and, after the
  adversary's output, the added calls right before the verification. `reduceAfter` makes the
  added calls after the verification (the note: "after the verification query").
* **The count** (`padding_count`, `padding_count_after`, `padding_bound`): if the adversary makes
  at most `q` hash queries and each read-back at most one query, then before its `(j+1)`-th call
  (`j` from `0`) the reduction has issued at most `q + j` queries, the note's `q̂ⱼ ≤ q + j - 1`;
  with the added calls after the verification (at most one query), `q + j + 1`, the note's
  `q̂ⱼ ≤ q + j`. With `lem:repro` and the summation:
  `|Pr[Repro₀]^e - Pr[Repro₁]^e| ≤ 2 √((s q + s(s-1)/2)/|X₁|)`.
* **The order of the added calls** (`padding_order`): if the added calls are on second inputs
  different from that of the verification (`pad m ≠ m`) and the verification reads the oracle
  only on `X₁ × {m}` (`Reduction.VerifiesAt`), then both orders give the same output
  probability, in both experiments.
* **Without the restriction** (`padding_order_fails`): with `X₂ = Unit`, `Y = ZMod 2`, an adversary
  that queries the point `v = (x₀, ())` and outputs, and a verification that queries `v` again and
  accepts if the two answers agree, the added call on the same second input changes the output
  probability of `Repro₁` from `1` to `1 - 1/(2|X₁|)`: the call reprograms `v` with probability
  `1/|X₁|`. In `Repro₀` the probability stays `1` (`padding_order_fails_game0`).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Padding

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.Repro

variable (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- A program fragment without calls to `Reprogram`, ending in a leaf labelled by `L`. -/
inductive Frag (L : Type*) : Type _ where
  | unitary (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) (next : Frag L) : Frag L
  | query (next : Frag L) : Frag L
  | meas (f : Reg (X₁ × X₂) Y E → Bool) (cont : Bool → Frag L) : Frag L
  | leaf (l : L) : Frag L

/-- The signature adversary run by the reduction, with at most `s` signing queries left. A
signing query on the second input `msg` is answered with the randomizer `x₁` and the digest `y`
(the reduction's signature, a classical function of these and its key, is absorbed into the
continuation); `out fmsg` outputs a forgery with second input `fmsg`. -/
inductive SAdv : ℕ → Type _ where
  | unitary {s : ℕ} (U : Matrix.unitaryGroup (Reg (X₁ × X₂) Y E) ℂ) (next : SAdv s) : SAdv s
  /-- A hash query (forwarded by the reduction). -/
  | query {s : ℕ} (next : SAdv s) : SAdv s
  | meas {s : ℕ} (f : Reg (X₁ × X₂) Y E → Bool) (cont : Bool → SAdv s) : SAdv s
  /-- A signing query. -/
  | sign {s : ℕ} (msg : Reg (X₁ × X₂) Y E → X₂) (cont : X₁ → Y → SAdv s) : SAdv (s + 1)
  /-- The output: a forgery whose second input is `fmsg`. -/
  | out {s : ℕ} (fmsg : Reg (X₁ × X₂) Y E → X₂) : SAdv s

/-- The reduction's own parts: the read-back after a genuine call at the point `(x₁, x₂)`
(returns the read value), the verification of a forgery with second input `m` (returns the
output bit), and the input `pad m` of the added calls. -/
structure Reduction where
  readBack : X₁ × X₂ → Frag X₁ X₂ Y E Y
  verify : X₂ → Frag X₁ X₂ Y E Bool
  pad : X₂ → X₂

variable {X₁ X₂ Y E} [Nonempty X₁] [Nonempty X₂] [AddCommGroup Y]

/-- Run a fragment, then continue with `k` at its leaf. -/
def Frag.bind {L : Type*} {r : ℕ} :
    Frag X₁ X₂ Y E L → (L → ReproAdv X₁ X₂ Y E r) → ReproAdv X₁ X₂ Y E r
  | .unitary U next, k => .unitary U (next.bind k)
  | .query next, k => .query (next.bind k)
  | .meas f cont, k => .meas f (fun o => (cont o).bind k)
  | .leaf l, k => k l

/-- At most `m` queries on every path of the fragment. -/
def Frag.QLe {L : Type*} : Frag X₁ X₂ Y E L → ℕ → Prop
  | .unitary _ next, m => next.QLe m
  | .query next, m => 1 ≤ m ∧ next.QLe (m - 1)
  | .meas _ cont, m => ∀ o, (cont o).QLe m
  | .leaf _, _ => True

/-- At most `m` hash queries on every path of the adversary. -/
def SAdv.QLe : ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → ℕ → Prop
  | _, .unitary _ next, m => next.QLe m
  | _, .query next, m => 1 ≤ m ∧ next.QLe (m - 1)
  | _, .meas _ cont, m => ∀ o, (cont o).QLe m
  | _, .sign _ cont, m => ∀ x₁ y, (cont x₁ y).QLe m
  | _, .out _, _ => True

/-- `n` added calls on the input `x₂`, then `t`. -/
def padCalls (x₂ : X₂) : (n : ℕ) → ReproAdv X₁ X₂ Y E 0 → ReproAdv X₁ X₂ Y E n
  | 0, t => t
  | n + 1, t => .call (fun _ => x₂) (fun _ _ => padCalls x₂ n t)

/-- Measure `f : Reg → X₂` by binary measurements of `f = m`, for `m` along a list. -/
def measList {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂) (k : X₂ → ReproAdv X₁ X₂ Y E r) :
    List X₂ → ReproAdv X₁ X₂ Y E r → ReproAdv X₁ X₂ Y E r
  | [], t => t
  | m :: ms, t =>
      .meas (fun x => decide (f x = m)) (fun o => if o then k m else measList f k ms t)

/-- Measure `f : Reg → X₂` in the computational basis and continue with `k` on the outcome. -/
noncomputable def measAll {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (k : X₂ → ReproAdv X₁ X₂ Y E r) : ReproAdv X₁ X₂ Y E r :=
  measList f k univ.toList (k (Classical.arbitrary X₂))

/-- **The reduction, added calls before the verification.** -/
noncomputable def reduce (B : Reduction X₁ X₂ Y E) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → ReproAdv X₁ X₂ Y E s
  | _, .unitary U next => .unitary U (reduce B next)
  | _, .query next => .query (reduce B next)
  | _, .meas f cont => .meas f (fun o => reduce B (cont o))
  | _, .sign msg cont =>
      .call msg (fun _ xx => (B.readBack xx.1).bind (fun y => reduce B (cont xx.1.1 y)))
  | s, .out fmsg =>
      measAll fmsg (fun m => padCalls (B.pad m) s ((B.verify m).bind (fun o => .done (fun _ => o))))

/-- **The reduction, added calls after the verification.** -/
noncomputable def reduceAfter (B : Reduction X₁ X₂ Y E) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → ReproAdv X₁ X₂ Y E s
  | _, .unitary U next => .unitary U (reduceAfter B next)
  | _, .query next => .query (reduceAfter B next)
  | _, .meas f cont => .meas f (fun o => reduceAfter B (cont o))
  | _, .sign msg cont =>
      .call msg (fun _ xx => (B.readBack xx.1).bind (fun y => reduceAfter B (cont xx.1.1 y)))
  | s, .out fmsg =>
      measAll fmsg (fun m => (B.verify m).bind (fun o => padCalls (B.pad m) s (.done (fun _ => o))))

/-! ## The count -/

omit [Nonempty X₁] [Nonempty X₂] [AddCommGroup Y] in
/-- Without calls, the query bound holds trivially. -/
private lemma qBound_zero {r : ℕ} (A : ReproAdv X₁ X₂ Y E r) (hr : r = 0) :
    ∀ (k : ℕ) (qh : Fin r → ℕ), A.QBound k qh := by
  induction A with
  | unitary U next ih => exact fun k qh => ih hr k qh
  | query next ih => exact fun k qh => ih hr (k + 1) qh
  | meas f cont ih => exact fun k qh o => ih o hr k qh
  | call msg cont ih => exact absurd hr (Nat.succ_ne_zero _)
  | done accept => exact fun _ _ => trivial

omit [Nonempty X₁] [Nonempty X₂] [AddCommGroup Y] in
/-- A fragment with at most `m` queries, followed by continuations that respect the bound from
any count up to `k + m`. -/
private lemma qBound_bind {L : Type*} {r : ℕ} (F : Frag X₁ X₂ Y E L)
    (K : L → ReproAdv X₁ X₂ Y E r) (qh : Fin r → ℕ) :
    ∀ {k m : ℕ}, F.QLe m → (∀ l k', k' ≤ k + m → (K l).QBound k' qh) →
      (F.bind K).QBound k qh := by
  induction F with
  | unitary U next ih => exact fun hF hK => ih hF hK
  | query next ih =>
      intro k m hF hK
      exact ih hF.2 fun l k' hk' => hK l k' (by have := hF.1; omega)
  | meas f cont ih => exact fun hF hK o => ih o (hF o) hK
  | leaf l => exact fun _ hK => hK l _ (Nat.le_add_right _ _)

omit [Nonempty X₁] [Nonempty X₂] [AddCommGroup Y] in
private lemma qBound_measList {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (K : X₂ → ReproAdv X₁ X₂ Y E r) (t : ReproAdv X₁ X₂ Y E r) (k : ℕ) (qh : Fin r → ℕ)
    (hK : ∀ m, (K m).QBound k qh) (ht : t.QBound k qh) :
    ∀ ms, (measList f K ms t).QBound k qh := by
  intro ms
  induction ms with
  | nil => exact ht
  | cons m ms ih =>
      intro o
      cases o
      · exact ih
      · exact hK m

omit [Nonempty X₁] [AddCommGroup Y] in
private lemma qBound_measAll {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (K : X₂ → ReproAdv X₁ X₂ Y E r) (k : ℕ) (qh : Fin r → ℕ)
    (hK : ∀ m, (K m).QBound k qh) : (measAll f K).QBound k qh :=
  qBound_measList f K _ k qh hK (hK _) _

omit [Nonempty X₁] [Nonempty X₂] [AddCommGroup Y] in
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

omit [Nonempty X₁] [AddCommGroup Y] in
/-- The running form of `padding_count`. -/
private lemma count_aux (B : Reduction X₁ X₂ Y E) (hrb : ∀ x, (B.readBack x).QLe 1) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ}, A.QLe q → k + q ≤ c → (reduce B A).QBound k (fun j => c + j) := by
  induction A with
  | unitary U next ih => exact fun hA hc => ih hA hc
  | query next ih =>
      intro q k c hA hc
      exact ih hA.2 (by have := hA.1; omega)
  | meas f cont ih => exact fun hA hc o => ih o (hA o) hc
  | sign msg cont ih =>
      intro q k c hA hc
      refine ⟨by simp only [Fin.val_zero]; omega, fun d xx => ?_⟩
      rw [tail_add]
      exact qBound_bind _ _ _ (hrb xx.1) fun y k' hk' =>
        ih xx.1.1 y (hA xx.1.1 y) (by omega)
  | out fmsg =>
      intro q k c _ hc
      exact qBound_measAll _ _ _ _ fun m =>
        qBound_padCalls _ _ _ _ _ fun j => by omega

omit [Nonempty X₁] [AddCommGroup Y] in
/-- The running form of `padding_count_after`. -/
private lemma count_after_aux (B : Reduction X₁ X₂ Y E) (hrb : ∀ x, (B.readBack x).QLe 1)
    (hver : ∀ m, (B.verify m).QLe 1) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ}, A.QLe q → k + q ≤ c → (reduceAfter B A).QBound k (fun j => c + j + 1) := by
  induction A with
  | unitary U next ih => exact fun hA hc => ih hA hc
  | query next ih =>
      intro q k c hA hc
      exact ih hA.2 (by have := hA.1; omega)
  | meas f cont ih => exact fun hA hc o => ih o (hA o) hc
  | sign msg cont ih =>
      intro q k c hA hc
      refine ⟨by simp only [Fin.val_zero]; omega, fun d xx => ?_⟩
      rw [tail_add_one]
      exact qBound_bind _ _ _ (hrb xx.1) fun y k' hk' =>
        ih xx.1.1 y (hA xx.1.1 y) (by omega)
  | out fmsg =>
      intro q k c _ hc
      exact qBound_measAll _ _ _ _ fun m =>
        qBound_bind _ _ _ (hver m) fun _ k' hk' =>
          qBound_padCalls _ _ _ _ _ fun j => by omega

omit [Nonempty X₁] [AddCommGroup Y] in
/-- **Remark `rem:padding`, the count.** If the adversary makes at most `q` hash queries and each
read-back at most one query, then before its `(j+1)`-th call the reduction has issued at most
`q + j` queries (the note's `q̂ⱼ ≤ q + j - 1` for `j ∈ [R]`), on every path. -/
theorem padding_count (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) :
    (reduce B A).QBound 0 (fun j => q + j) :=
  count_aux B hrb A hA (by omega)

omit [Nonempty X₁] [AddCommGroup Y] in
/-- **Remark `rem:padding`, added calls after the verification.** With a verification of at most
one query, before its `(j+1)`-th call the reduction has issued at most `q + j + 1` queries (the
note's `q̂ⱼ ≤ q + j`). -/
theorem padding_count_after (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1) :
    (reduceAfter B A).QBound 0 (fun j => q + j + 1) :=
  count_after_aux B hrb hver A hA (by omega)

/-- **Remark `rem:padding`, the resulting bound.** For `e ∈ {1/2, 1}`,
`|Pr[Repro₀(B)]^e - Pr[Repro₁(B)]^e| ≤ 2 √((s q + s(s-1)/2)/|X₁|)`. -/
theorem padding_bound (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduce B A) init) -
        Real.sqrt (reproProb true (reduce B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduce B A) init - reproProb true (reduce B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := lem_repro (reduce B A) (padding_count B A hA hrb) hinit
  have hsum := rem_padding (R := s) (qh := fun j => q + j) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **Remark `rem:padding`, added calls after the verification: the bound.** For `e ∈ {1/2, 1}`,
`|Pr[Repro₀(B)]^e - Pr[Repro₁(B)]^e| ≤ 2 √((s q + s(s+1)/2)/|X₁|)`. -/
theorem padding_bound_after (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfter B A) init) -
        Real.sqrt (reproProb true (reduceAfter B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfter B A) init - reproProb true (reduceAfter B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := lem_repro (reduceAfter B A) (padding_count_after B A hA hrb hver) hinit
  have hsum := rem_padding_after (R := s) (qh := fun j => q + j + 1) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j + 1 : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-! ## The order of the added calls -/

/-- The verification of a forgery with second input `m` reads the oracle only on `X₁ × {m}`. -/
def Reduction.VerifiesAt (B : Reduction X₁ X₂ Y E) : Prop :=
  ∀ (b : Bool) (m : X₂) (H H' : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
    (∀ x₁, H (x₁, m) = H' (x₁, m)) →
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ =
        vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ

omit [Nonempty X₂] in
/-- From the zero state the output probability is `0`. -/
private lemma vProbFrom_zero (b : Bool) {r : ℕ} (A : ReproAdv X₁ X₂ Y E r)
    (H : X₁ × X₂ → Y) : vProbFrom b (reproDist X₁ X₂) A H 0 = 0 := by
  induction A generalizing H with
  | unitary U next ih => simp only [vProbFrom, Matrix.mulVec_zero, ih]
  | query next ih =>
      have h0 : queryA H (0 : Reg (X₁ × X₂) Y E → ℂ) = 0 := rfl
      simp only [vProbFrom, h0, ih]
  | meas f cont ih =>
      have h0 : ∀ o, (fun r => if f r = o then (0 : Reg (X₁ × X₂) Y E → ℂ) r else 0) = 0 :=
        fun o => funext fun r => by simp
      simp only [vProbFrom, h0, ih, Finset.sum_const_zero]
  | call msg cont ih =>
      have h0 : ∀ d, projMsg msg d (0 : Reg (X₁ × X₂) Y E → ℂ) = 0 :=
        fun d => funext fun r => by simp [projMsg]
      simp only [vProbFrom, h0, ih, Finset.sum_const_zero, mul_zero]
  | done accept => simp [vProbFrom]

omit [Nonempty X₂] in
/-- `vProbFrom` of `F.bind K` depends on `K` only through the `vProbFrom` of its values. -/
private lemma vProbFrom_bind_congr (b : Bool) {L : Type*} {r r' : ℕ} (F : Frag X₁ X₂ Y E L)
    {K : L → ReproAdv X₁ X₂ Y E r} {K' : L → ReproAdv X₁ X₂ Y E r'}
    (h : ∀ l H ψ, vProbFrom b (reproDist X₁ X₂) (K l) H ψ =
      vProbFrom b (reproDist X₁ X₂) (K' l) H ψ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (F.bind K) H ψ =
      vProbFrom b (reproDist X₁ X₂) (F.bind K') H ψ := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _
  | query next ih => exact ih _
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _
  | leaf l => exact h l H ψ

omit [Nonempty X₂] in
private lemma vProbFrom_measList_congr (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → ReproAdv X₁ X₂ Y E r} {t t' : ReproAdv X₁ X₂ Y E r}
    (hK : ∀ m H ψ, vProbFrom b (reproDist X₁ X₂) (K m) H ψ =
      vProbFrom b (reproDist X₁ X₂) (K' m) H ψ)
    (ht : ∀ H ψ, vProbFrom b (reproDist X₁ X₂) t H ψ = vProbFrom b (reproDist X₁ X₂) t' H ψ)
    (ms : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (measList f K ms t) H ψ =
      vProbFrom b (reproDist X₁ X₂) (measList f K' ms t') H ψ := by
  induction ms generalizing ψ with
  | nil => exact ht H ψ
  | cons m ms ih =>
      refine Finset.sum_congr rfl fun o _ => ?_
      cases o
      · exact ih _
      · exact hK m H _

private lemma vProbFrom_measAll_congr (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → ReproAdv X₁ X₂ Y E r}
    (hK : ∀ m H ψ, vProbFrom b (reproDist X₁ X₂) (K m) H ψ =
      vProbFrom b (reproDist X₁ X₂) (K' m) H ψ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (measAll f K) H ψ =
      vProbFrom b (reproDist X₁ X₂) (measAll f K') H ψ :=
  vProbFrom_measList_congr b f hK (hK _) _ H ψ

omit [Nonempty X₂] in
/-- Added calls on the input `x` change nothing if what follows does not see the reprogramming
of points with second input `x`. -/
private lemma vProbFrom_padCalls (b : Bool) (x : X₂) (T : ReproAdv X₁ X₂ Y E 0)
    (hT : ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (x₁ : X₁) (y' : Y),
      vProbFrom b (reproDist X₁ X₂) T (if b then Function.update H (x₁, x) y' else H) ψ =
        vProbFrom b (reproDist X₁ X₂) T H ψ) :
    ∀ (n : ℕ) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      vProbFrom b (reproDist X₁ X₂) (padCalls x n T) H ψ = vProbFrom b (reproDist X₁ X₂) T H ψ
  | 0, _, _ => rfl
  | n + 1, H, ψ => by
      simp only [padCalls, vProbFrom, vProbFrom_padCalls b x T hT n]
      rw [Finset.sum_eq_single x]
      · have hp : projMsg (fun _ => x) x ψ = ψ := funext fun r => by simp [projMsg]
        rw [hp]
        have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hxx : ∀ xx : (X₁ × X₂) × Unit, (reproDist X₁ X₂).p x xx *
            ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, vProbFrom b (reproDist X₁ X₂) T
              (if b then Function.update H xx.1 y' else H) ψ) =
            (reproDist X₁ X₂).p x xx * vProbFrom b (reproDist X₁ X₂) T H ψ := by
          rintro ⟨⟨x₁, x₂⟩, u⟩
          by_cases h : x₂ = x
          · subst h
            simp only [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [inv_mul_cancel_left₀ hY]
          · simp [reproDist, h]
        rw [Finset.sum_congr rfl fun xx _ => hxx xx, ← Finset.sum_mul, (reproDist X₁ X₂).sum_p,
          one_mul]
      · intro d _ hd
        have hp : projMsg (fun _ => x) d ψ = 0 := funext fun r => by simp [projMsg, Ne.symm hd]
        simp [hp, vProbFrom_zero]
      · simp

/-- The running form of `padding_order`. -/
private lemma order_aux (B : Reduction X₁ X₂ Y E) (hver : B.VerifiesAt) (hpad : ∀ m, B.pad m ≠ m)
    (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (reduce B A) H ψ =
      vProbFrom b (reproDist X₁ X₂) (reduceAfter B A) H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih _ _
  | query next ih => exact ih _ _
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _ _
  | sign msg cont ih =>
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun xx _ => ?_
      congr 2
      exact Finset.sum_congr rfl fun y' _ =>
        vProbFrom_bind_congr b _ (fun y H ψ => ih xx.1.1 y H ψ) _ _
  | @out s fmsg =>
      refine vProbFrom_measAll_congr b fmsg (fun m H ψ => ?_) H ψ
      rw [vProbFrom_padCalls b (B.pad m) _ ?_]
      · refine vProbFrom_bind_congr b (B.verify m) ?_ H ψ
        intro o H ψ
        exact (vProbFrom_padCalls b (B.pad m) _ (fun _ _ _ _ => rfl) s H ψ).symm
      · intro H ψ x₁ y'
        cases b
        · rfl
        · refine hver true m _ H ψ fun x₁' => ?_
          simp only [↓reduceIte]
          rw [Function.update_of_ne]
          intro h
          exact hpad m (congrArg Prod.snd h).symm

/-- **Remark `rem:padding`, the order of the added calls.** If the added calls are on second
inputs different from that of the verification and the verification reads the oracle only there,
making the added calls right before the verification gives the same output probability as making
them after it, in both experiments. -/
theorem padding_order (B : Reduction X₁ X₂ Y E) (hver : B.VerifiesAt) (hpad : ∀ m, B.pad m ≠ m)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) :
    reproProb b (reduce B A) init = reproProb b (reduceAfter B A) init := by
  unfold Repro.reproProb vProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => order_aux B hver hpad b A H init

/-! ## Without the restriction -/

section Fails

variable (X₁ : Type*) [Fintype X₁] [DecidableEq X₁] [Nonempty X₁]

/-- An adversary that makes one hash query (at the point its initial state holds) and outputs. -/
def failAdv : SAdv X₁ Unit (ZMod 2) Unit 1 :=
  .query (.out (fun _ => ()))

/-- A reduction whose added call is on the second input of the verification (`pad m = m`); the
verification queries again and accepts if the answer register is `0`, i.e. if the two answers
agree. -/
def failRed : Reduction X₁ Unit (ZMod 2) Unit where
  readBack _ := .leaf 0
  verify _ := .query (.meas (fun r => decide (r.1.2 = 0)) (fun o => .leaf o))
  pad m := m

/-- The initial state `|x₀, (), 0⟩`. -/
def failInit (x₀ : X₁) : Reg (X₁ × Unit) (ZMod 2) Unit → ℂ :=
  fun r => if r = (((x₀, ()), 0), ()) then 1 else 0

/-- The verification of `failRed` satisfies the hypothesis of `padding_order`. -/
theorem failRed_verifiesAt : (failRed X₁).VerifiesAt := by
  intro b m H H' ψ h
  have hH : H = H' := by
    cases m
    funext ⟨x₁, u⟩
    cases u
    exact h x₁
  rw [hH]

omit [Fintype X₁] [Nonempty X₁] in
/-- A query on a basis state. -/
private lemma queryA_basis (H : X₁ × Unit → ZMod 2) (a : X₁ × Unit) (y : ZMod 2) :
    queryA H (fun r : Reg (X₁ × Unit) (ZMod 2) Unit => if r = ((a, y), ()) then (1 : ℂ) else 0) =
      fun r => if r = ((a, y + H a), ()) then 1 else 0 := by
  funext r
  obtain ⟨⟨x, z⟩, u⟩ := r
  by_cases hx : x = a
  · subst hx
    simp [queryA, sub_eq_iff_eq_add]
  · simp [queryA, hx]

/-- The measurement over `Unit` has one branch. -/
private lemma vProbFrom_measAll_unit (b : Bool) {r : ℕ}
    (f : Reg (X₁ × Unit) (ZMod 2) Unit → Unit) (K : Unit → ReproAdv X₁ Unit (ZMod 2) Unit r)
    (H : X₁ × Unit → ZMod 2) (ψ : Reg (X₁ × Unit) (ZMod 2) Unit → ℂ) :
    vProbFrom b (reproDist X₁ Unit) (measAll f K) H ψ =
      vProbFrom b (reproDist X₁ Unit) (K ()) H ψ := by
  unfold measAll
  rw [Finset.univ_unique, Finset.toList_singleton]
  simp [measList, vProbFrom]
  exact vProbFrom_zero b (K ()) H

/-- The verification of `failRed` on a basis state accepts iff the two answers agree. -/
private lemma vProbFrom_failT (b : Bool) (H : X₁ × Unit → ZMod 2) (a : X₁ × Unit)
    (y : ZMod 2) :
    vProbFrom b (reproDist X₁ Unit)
        (((failRed X₁).verify ()).bind (fun o => VAdv.done (fun _ => o))) H
        (fun r => if r = ((a, y), ()) then 1 else 0) = if y + H a = 0 then 1 else 0 := by
  simp only [failRed, Frag.bind, vProbFrom, queryA_basis]
  simp
  rw [Finset.sum_eq_single ((a, y + H a), ())]
  · split_ifs <;> simp_all
  · intro r _ hr
    simp [hr]
  · simp

omit [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] in
/-- The measurement of a message in `Unit` keeps the state. -/
private lemma projMsg_unit (msg : Reg (X₁ × Unit) (ZMod 2) Unit → Unit) (d : Unit)
    (ψ : Reg (X₁ × Unit) (ZMod 2) Unit → ℂ) : projMsg msg d ψ = ψ :=
  funext fun r => by simp [projMsg]

/-- The run with the added call before the verification. -/
private lemma vProbFrom_before (b : Bool) (x₀ : X₁) (H : X₁ × Unit → ZMod 2) :
    vProbFrom b (reproDist X₁ Unit) (reduce (failRed X₁) (failAdv X₁)) H (failInit X₁ x₀) =
      ∑ x₁ : X₁, (Fintype.card X₁ : ℝ)⁻¹ * (2⁻¹ * ∑ y' : ZMod 2,
        if H (x₀, ()) + (if b then Function.update H (x₁, ()) y' else H) (x₀, ()) = 0 then 1
          else 0) := by
  have hinit : failInit X₁ x₀ = fun r => if r = (((x₀, ()), 0), ()) then 1 else 0 := rfl
  simp only [failAdv, reduce, vProbFrom, hinit, queryA_basis, zero_add]
  rw [vProbFrom_measAll_unit]
  simp only [padCalls, vProbFrom, projMsg_unit, vProbFrom_failT]
  simp [Fintype.sum_prod_type, reproDist]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- The run with the added call after the verification. -/
private lemma vProbFrom_after (b : Bool) (x₀ : X₁) (H : X₁ × Unit → ZMod 2) :
    vProbFrom b (reproDist X₁ Unit) (reduceAfter (failRed X₁) (failAdv X₁)) H
      (failInit X₁ x₀) = 1 := by
  have hinit : failInit X₁ x₀ = fun r => if r = (((x₀, ()), 0), ()) then 1 else 0 := rfl
  simp only [failAdv, reduceAfter, vProbFrom, hinit, queryA_basis, zero_add]
  rw [vProbFrom_measAll_unit]
  rw [vProbFrom_bind_congr b _ (K' := fun o => VAdv.done fun _ => o)
    (fun o H ψ => vProbFrom_padCalls b _ _ (fun _ _ _ _ => rfl) 1 H ψ)]
  rw [vProbFrom_failT, zmod2_add_self]
  simp

omit [Fintype X₁] [Nonempty X₁] in
/-- The inner sum of the run before the verification. -/
private lemma inner_sum (H : X₁ × Unit → ZMod 2) (x₀ x₁ : X₁) :
    (∑ y' : ZMod 2, if H (x₀, ()) + Function.update H (x₁, ()) y' (x₀, ()) = 0 then (1 : ℝ)
      else 0) = 2 - if x₁ = x₀ then 1 else 0 := by
  by_cases h : x₁ = x₀
  · subst h
    simp only [Function.update_self, add_eq_zero_iff_neg_eq, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    norm_num
  · have hne : (x₀, ()) ≠ (x₁, ()) := by simp [Ne.symm h]
    simp [Function.update_of_ne hne, zmod2_add_self, h]

/-- **Remark `rem:padding`, without the restriction.** With the added call on the second input of
the verification, `Pr[Repro₁] = 1 - 1/(2|X₁|)` when the call comes before the verification and
`1` when it comes after. -/
theorem padding_order_fails (x₀ : X₁) :
    reproProb true (reduce (failRed X₁) (failAdv X₁)) (failInit X₁ x₀) =
        1 - 1 / (2 * Fintype.card X₁) ∧
      reproProb true (reduceAfter (failRed X₁) (failAdv X₁)) (failInit X₁ x₀) = 1 := by
  have hc : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hF : (Fintype.card (X₁ × Unit → ZMod 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold Repro.reproProb vProb
  constructor
  · have h : ∀ H, vProbFrom true (reproDist X₁ Unit) (reduce (failRed X₁) (failAdv X₁)) H
        (failInit X₁ x₀) = 1 - 1 / (2 * Fintype.card X₁) := by
      intro H
      rw [vProbFrom_before]
      simp only [↓reduceIte, inner_sum]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul]
      field_simp
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · simp only [vProbFrom_after, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hF

/-- In `Repro₀` the added call changes nothing: the probability is `1`. -/
theorem padding_order_fails_game0 (x₀ : X₁) :
    reproProb false (reduce (failRed X₁) (failAdv X₁)) (failInit X₁ x₀) = 1 := by
  have hc : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hF : (Fintype.card (X₁ × Unit → ZMod 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : ∀ H, vProbFrom false (reproDist X₁ Unit) (reduce (failRed X₁) (failAdv X₁)) H
      (failInit X₁ x₀) = 1 := by
    intro H
    rw [vProbFrom_before]
    simp [zmod2_add_self, hc]
  unfold Repro.reproProb vProb
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hF

end Fails

end ShrincsSecurity.ReproNote.Padding
