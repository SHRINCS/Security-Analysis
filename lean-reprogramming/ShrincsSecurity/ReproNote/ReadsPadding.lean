module

public import ShrincsSecurity.ReproNote.ReadsCor
public import ShrincsSecurity.ReproNote.Padding

/-!
# Reprogramming note, Section 6: the reduction behind `cor:reads-distinct`

Source: `Reprogramming-note/paper/sections/reads.tex` (Corollary `cor:reads-distinct` and its
proof, the paragraph "`lem:repro-reads` does not imply `lem:repro`"), version of 2026-12-08.

* **The reduction** (`RetReduction`, `reduceRet`, `reduceRetAfter`): the signature adversary
  `Padding.SAdv` (hash queries, at most `s` signing queries answered with the randomizer and the
  digest, a forgery with second input `fmsg`) run in `Repro_b^ret`: a signing query on input `x₂`
  is one call, whose returned value is the digest (no read-back query); after the adversary's
  output the reduction measures the forgery's second input `m`, makes the added calls on the
  inputs `pad m prev k` (given the inputs `prev` of the earlier calls), and verifies (`verify m`,
  no own query before). `reduceRetAfter` makes the added calls after the verification.
* **The count** (`reads_reduction_count`, `reads_reduction_bound`): if the adversary makes at most
  `q` hash queries, its signing inputs are pairwise distinct, and the added inputs are fresh
  (`pad m prev k ∉ prev`, for the lists `prev` of earlier inputs that occur:
  `prev.length + k + 1 = s`), then `k_j ≤ q` and the bounds of `lem:repro-reads` hold with `s q`.
  Fresh inputs exist when `|X₂| ≥ R + 1` (`exists_fresh_input`); with `|X₂| ≥ s + 1` some `pad`
  meets the hypotheses of the count and of the order (`exists_pad`).
* **The order** (`reads_reduction_order`): if moreover `pad m prev k ≠ m` (for the lists of
  earlier inputs that occur) and the verification reads the oracle only on `X₁ × {m}`, the two
  orders give the same output probability, in both experiments (the argument of `rem:padding`).
* **`lem:repro-reads` does not imply `lem:repro`** (`toRet`, `toRet_prob`, `toRet_kBound`,
  `toRet_not_kBound`): an algorithm of `Repro_b` run in `Repro_b^ret` and ignoring the returned
  values has the same output probabilities, but its count still charges every returned value to
  the later calls on the same input: `k_j ≤ q̂ⱼ + j - 1`, and the count can exceed the query
  count (`toRet_not_kBound`: two calls on the same input, no query).
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.ReadsPadding

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.Repro
open ShrincsSecurity.ReproNote.Padding
open ShrincsSecurity.ReproNote.Reads
open ShrincsSecurity.ReproNote.ReadsCor

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- The reduction's own parts in `Repro^ret`: the verification of a forgery with second input
`m`, and the input `pad m prev k` of the added call that has `k` added calls after it, given the
inputs `prev` of the earlier calls. -/
structure RetReduction (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] where
  verify : X₂ → Frag X₁ X₂ Y E Bool
  pad : X₂ → List X₂ → ℕ → X₂

/-- Run a fragment, then continue with `k` at its leaf (in `Repro^ret`). -/
def _root_.ShrincsSecurity.ReproNote.Padding.Frag.bindR {L : Type*} {r : ℕ} :
    Frag X₁ X₂ Y E L → (L → RAdv X₁ X₂ Y E r) → RAdv X₁ X₂ Y E r
  | .unitary U next, k => .unitary U (next.bindR k)
  | .query next, k => .query (next.bindR k)
  | .meas f cont, k => .meas f (fun o => (cont o).bindR k)
  | .leaf l, k => k l

/-- `n` added calls, the one with `k` calls after it on `pad prev k`, then `t`. -/
def padCallsR (pad : List X₂ → ℕ → X₂) : List X₂ → (n : ℕ) → RAdv X₁ X₂ Y E 0 →
    RAdv X₁ X₂ Y E n
  | _, 0, t => t
  | prev, n + 1, t => .call (fun _ => pad prev n) (fun d _ _ => padCallsR pad (d :: prev) n t)

/-- Measure `f : Reg → X₂` by binary measurements of `f = m`, for `m` along a list. -/
def measListR {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂) (k : X₂ → RAdv X₁ X₂ Y E r) :
    List X₂ → RAdv X₁ X₂ Y E r → RAdv X₁ X₂ Y E r
  | [], t => t
  | m :: ms, t =>
      .meas (fun x => decide (f x = m)) (fun o => if o then k m else measListR f k ms t)

/-- Measure `f : Reg → X₂` in the computational basis and continue with `k` on the outcome. -/
noncomputable def measAllR [Nonempty X₂] {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (k : X₂ → RAdv X₁ X₂ Y E r) : RAdv X₁ X₂ Y E r :=
  measListR f k univ.toList (k (Classical.arbitrary X₂))

variable [Nonempty X₂]

/-- **The reduction in `Repro^ret`, added calls before the verification**; `prev` are the inputs
of the calls made so far. -/
noncomputable def reduceRet (B : RetReduction X₁ X₂ Y E) :
    ∀ {s : ℕ}, List X₂ → SAdv X₁ X₂ Y E s → RAdv X₁ X₂ Y E s
  | _, prev, .unitary U next => .unitary U (reduceRet B prev next)
  | _, prev, .query next => .query (reduceRet B prev next)
  | _, prev, .meas f cont => .meas f (fun o => reduceRet B prev (cont o))
  | _, prev, .sign msg cont => .call msg (fun d x₁ y => reduceRet B (d :: prev) (cont x₁ y))
  | s, prev, .out fmsg =>
      measAllR fmsg (fun m =>
        padCallsR (B.pad m) prev s ((B.verify m).bindR (fun o => .done (fun _ => o))))

/-- **The reduction in `Repro^ret`, added calls after the verification.** -/
noncomputable def reduceRetAfter (B : RetReduction X₁ X₂ Y E) :
    ∀ {s : ℕ}, List X₂ → SAdv X₁ X₂ Y E s → RAdv X₁ X₂ Y E s
  | _, prev, .unitary U next => .unitary U (reduceRetAfter B prev next)
  | _, prev, .query next => .query (reduceRetAfter B prev next)
  | _, prev, .meas f cont => .meas f (fun o => reduceRetAfter B prev (cont o))
  | _, prev, .sign msg cont =>
      .call msg (fun d x₁ y => reduceRetAfter B (d :: prev) (cont x₁ y))
  | s, prev, .out fmsg =>
      measAllR fmsg (fun m =>
        (B.verify m).bindR (fun o => padCallsR (B.pad m) prev s (.done (fun _ => o))))

/-- On every path, the signing inputs are pairwise distinct and differ from `prev`. -/
def _root_.ShrincsSecurity.ReproNote.Padding.SAdv.SignDistinct :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → List X₂ → Prop
  | _, .unitary _ next, prev => next.SignDistinct prev
  | _, .query next, prev => next.SignDistinct prev
  | _, .meas _ cont, prev => ∀ o, (cont o).SignDistinct prev
  | _, .sign msg cont, prev =>
      ∀ ρ, msg ρ ∉ prev ∧ ∀ x₁ y, (cont x₁ y).SignDistinct (msg ρ :: prev)
  | _, .out _, _ => True

/-! ## The count -/

omit [Nonempty X₂] in
/-- Without calls, the count holds trivially. -/
private lemma kBound_zero {r : ℕ} (A : RAdv X₁ X₂ Y E r) (hr : r = 0) :
    ∀ (k : ℕ) (prev : List X₂) (qh : Fin r → ℕ), A.KBound k prev qh := by
  induction A with
  | unitary U next ih => exact fun k prev qh => ih hr k prev qh
  | query next ih => exact fun k prev qh => ih hr (k + 1) prev qh
  | meas f cont ih => exact fun k prev qh o => ih o hr k prev qh
  | call msg cont ih => exact absurd hr (Nat.succ_ne_zero _)
  | done accept => exact fun _ _ _ => trivial

omit [Nonempty X₂] in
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

omit [Nonempty X₂] in
/-- The added calls: each input is fresh for the list of the inputs before it. -/
private lemma kBound_padCallsR (pad : List X₂ → ℕ → X₂) (t : RAdv X₁ X₂ Y E 0) {q k N : ℕ}
    (hk : k ≤ q) (hP : ∀ prev k', prev.length + k' + 1 = N → pad prev k' ∉ prev) :
    ∀ (n : ℕ) (prev : List X₂), prev.length + n = N →
      (padCallsR pad prev n t).KBound k prev (fun _ => q)
  | 0, prev, _ => kBound_zero t rfl k prev _
  | n + 1, prev, hl => fun _ =>
      ⟨by rw [List.count_eq_zero.2 (hP prev n (by omega))]; omega,
        fun _ _ => kBound_padCallsR pad t hk hP n _ (by simp only [List.length_cons]; omega)⟩

/-- The running form of `reads_reduction_count`. -/
private lemma count_aux (B : RetReduction X₁ X₂ Y E) {N : ℕ}
    (hpad : ∀ m prev k, prev.length + k + 1 = N → B.pad m prev k ∉ prev) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ {q' k q : ℕ} {prev : List X₂}, A.QLe q' → k + q' ≤ q → prev.length + s = N →
      A.SignDistinct prev → (reduceRet B prev A).KBound k prev (fun _ => q) := by
  induction A with
  | unitary U next ih => exact fun hA hc hl hd => ih hA hc hl hd
  | query next ih =>
      intro q' k q prev hA hc hl hd
      exact ih hA.2 (by have := hA.1; omega) hl hd
  | meas f cont ih => exact fun hA hc hl hd o => ih o (hA o) hc hl (hd o)
  | sign msg cont ih =>
      intro q' k q prev hA hc hl hd ρ
      refine ⟨?_, fun x₁ y => ih x₁ y (hA x₁ y) hc
        (by simp only [List.length_cons]; omega) ((hd ρ).2 x₁ y)⟩
      rw [List.count_eq_zero.2 (hd ρ).1]
      beta_reduce
      omega
  | @out s fmsg =>
      intro q' k q prev _ hc hl _
      have hK : ∀ m, (padCallsR (B.pad m) prev s
          ((B.verify m).bindR (fun o => .done (fun _ => o)))).KBound k prev (fun _ => q) :=
        fun m => kBound_padCallsR _ _ (by omega) (hpad m) s prev hl
      exact kBound_measListR _ _ _ k prev _ hK (hK _) _

/-- **`cor:reads-distinct`, the count.** With at most `q` hash queries, pairwise distinct signing
inputs and fresh added inputs, `k_j ≤ q` for every call, on every path. -/
theorem reads_reduction_count (B : RetReduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    {q : ℕ} (hA : A.QLe q) (hd : A.SignDistinct [])
    (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ∉ prev) :
    (reduceRet B [] A).KBound 0 [] (fun _ => q) :=
  count_aux B hpad A hA (by omega) (by simp) hd

/-- **Corollary `cor:reads-distinct` for the reduction.** For `e ∈ {1/2, 1}`
`|Pr[Repro₀^ret(B)]^e - Pr[Repro₁^ret(B)]^e| ≤ 2 √(s q / |X₁|)`, and
`Pr[Repro₀^ret(B)] ≤ 2 Pr[Repro₁^ret(B)] + 8 s q / |X₁|`, also exchanged. -/
theorem reads_reduction_bound [AddCommGroup Y] [Nonempty X₁] (B : RetReduction X₁ X₂ Y E)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ} (hA : A.QLe q) (hd : A.SignDistinct [])
    (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ∉ prev)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false (reduceRet B [] A) init) -
        Real.sqrt (retProb true (reduceRet B [] A) init)| ≤
        2 * Real.sqrt (s * q / Fintype.card X₁) ∧
      |retProb false (reduceRet B [] A) init - retProb true (reduceRet B [] A) init| ≤
        2 * Real.sqrt (s * q / Fintype.card X₁)) ∧
    retProb false (reduceRet B [] A) init ≤
        2 * retProb true (reduceRet B [] A) init + 8 * (s * q / Fintype.card X₁) ∧
      retProb true (reduceRet B [] A) init ≤
        2 * retProb false (reduceRet B [] A) init + 8 * (s * q / Fintype.card X₁) := by
  have h := lem_repro_reads (reduceRet B [] A) (reads_reduction_count B A hA hd hpad) hinit
  have hs : (∑ _j : Fin s, ((q : ℕ) : ℝ)) = s * q := by simp
  rw [hs] at h
  exact h

omit [Nonempty X₂] in
/-- **Fresh inputs exist when `|X₂| ≥ R + 1`.** For fewer than `R` earlier inputs and any `m`
there is an input in neither. -/
theorem exists_fresh_input {R : ℕ} (hX : R + 1 ≤ Fintype.card X₂) (m : X₂) (prev : List X₂)
    (hlen : prev.length < R) : ∃ x, x ∉ prev ∧ x ≠ m := by
  by_contra hne
  push Not at hne
  have hsub : (univ : Finset X₂) ⊆ insert m prev.toFinset := fun x _ => by
    by_cases hx : x ∈ prev
    · exact mem_insert_of_mem (List.mem_toFinset.2 hx)
    · rw [hne x hx]; exact mem_insert_self _ _
  have h1 := card_le_card hsub
  have h2 := card_insert_le m prev.toFinset
  have h3 := List.toFinset_card_le prev
  rw [card_univ] at h1
  omega

omit [Nonempty X₂] in
/-- **Fresh inputs exist when `|X₂| ≥ s + 1`**: some `pad` meets the hypotheses of
`reads_reduction_count` and `reads_reduction_order` for every `verify`. -/
theorem exists_pad {s : ℕ} (hX : s + 1 ≤ Fintype.card X₂) (verify : X₂ → Frag X₁ X₂ Y E Bool) :
    ∃ B : RetReduction X₁ X₂ Y E, B.verify = verify ∧
      (∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ∉ prev) ∧
      (∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ≠ m) := by
  classical
  let pad : X₂ → List X₂ → ℕ → X₂ := fun m prev _ =>
    if h : prev.length < s then Classical.choose (exists_fresh_input hX m prev h) else m
  have hpad : ∀ m prev k, prev.length + k + 1 = s → pad m prev k ∉ prev ∧ pad m prev k ≠ m := by
    intro m prev k hl
    have h : prev.length < s := by omega
    simp only [pad, h, ↓reduceDIte]
    exact Classical.choose_spec (exists_fresh_input hX m prev h)
  exact ⟨⟨verify, pad⟩, rfl, fun m prev k hl => (hpad m prev k hl).1,
    fun m prev k hl => (hpad m prev k hl).2⟩

/-! ## The order of the added calls -/

/-- The verification of a forgery with second input `m` reads the oracle only on `X₁ × {m}`. -/
def RetReduction.VerifiesAt [AddCommGroup Y] (B : RetReduction X₁ X₂ Y E) : Prop :=
  ∀ (b : Bool) (m : X₂) (H H' : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
    (∀ x₁, H (x₁, m) = H' (x₁, m)) →
      retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H ψ =
        retProbFrom b ((B.verify m).bindR (fun o => RAdv.done (fun _ => o))) H' ψ

omit [Nonempty X₂] in
/-- From the zero state the output probability is `0`. -/
private lemma retProbFrom_zero [AddCommGroup Y] (b : Bool) {r : ℕ} (A : RAdv X₁ X₂ Y E r)
    (H : X₁ × X₂ → Y) : retProbFrom b A H 0 = 0 := by
  induction A generalizing H with
  | unitary U next ih => simp only [retProbFrom, Matrix.mulVec_zero, ih]
  | query next ih =>
      have h0 : queryA H (0 : Reg (X₁ × X₂) Y E → ℂ) = 0 := rfl
      simp only [retProbFrom, h0, ih]
  | meas f cont ih =>
      have h0 : ∀ o, (fun r => if f r = o then (0 : Reg (X₁ × X₂) Y E → ℂ) r else 0) = 0 :=
        fun o => funext fun r => by simp
      simp only [retProbFrom, h0, ih, Finset.sum_const_zero]
  | call msg cont ih =>
      have h0 : ∀ d, projMsg msg d (0 : Reg (X₁ × X₂) Y E → ℂ) = 0 :=
        fun d => funext fun r => by simp [projMsg]
      simp only [retProbFrom, h0, ih, Finset.sum_const_zero, mul_zero]
  | done accept => simp [retProbFrom]

omit [Nonempty X₂] in
/-- `retProbFrom` of `F.bindR K` depends on `K` only through the `retProbFrom` of its values. -/
private lemma retProbFrom_bindR_congr [AddCommGroup Y] (b : Bool) {L : Type*} {r r' : ℕ}
    (F : Frag X₁ X₂ Y E L) {K : L → RAdv X₁ X₂ Y E r} {K' : L → RAdv X₁ X₂ Y E r'}
    (h : ∀ l H ψ, retProbFrom b (K l) H ψ = retProbFrom b (K' l) H ψ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    retProbFrom b (F.bindR K) H ψ = retProbFrom b (F.bindR K') H ψ := by
  induction F generalizing ψ with
  | unitary U next ih => exact ih _
  | query next ih => exact ih _
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _
  | leaf l => exact h l H ψ

omit [Nonempty X₂] in
private lemma retProbFrom_measListR_congr [AddCommGroup Y] (b : Bool) {r : ℕ}
    (f : Reg (X₁ × X₂) Y E → X₂) {K K' : X₂ → RAdv X₁ X₂ Y E r} {t t' : RAdv X₁ X₂ Y E r}
    (hK : ∀ m H ψ, retProbFrom b (K m) H ψ = retProbFrom b (K' m) H ψ)
    (ht : ∀ H ψ, retProbFrom b t H ψ = retProbFrom b t' H ψ)
    (ms : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    retProbFrom b (measListR f K ms t) H ψ = retProbFrom b (measListR f K' ms t') H ψ := by
  induction ms generalizing ψ with
  | nil => exact ht H ψ
  | cons m ms ih =>
      refine Finset.sum_congr rfl fun o _ => ?_
      cases o
      · exact ih _
      · exact hK m H _

private lemma retProbFrom_measAllR_congr [AddCommGroup Y] (b : Bool) {r : ℕ}
    (f : Reg (X₁ × X₂) Y E → X₂) {K K' : X₂ → RAdv X₁ X₂ Y E r}
    (hK : ∀ m H ψ, retProbFrom b (K m) H ψ = retProbFrom b (K' m) H ψ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    retProbFrom b (measAllR f K) H ψ = retProbFrom b (measAllR f K') H ψ :=
  retProbFrom_measListR_congr b f hK (hK _) _ H ψ

omit [Nonempty X₂] in
/-- Added calls on inputs other than `m` change nothing if what follows does not see the
reprogramming of points with second input other than `m`. -/
private lemma retProbFrom_padCallsR [AddCommGroup Y] [Nonempty X₁] (b : Bool) (m : X₂)
    (pad : List X₂ → ℕ → X₂) (T : RAdv X₁ X₂ Y E 0) {N : ℕ}
    (hP : ∀ prev k, prev.length + k + 1 = N → pad prev k ≠ m)
    (hT : ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (x₁ : X₁) (x : X₂) (y' : Y), x ≠ m →
      retProbFrom b T (if b then Function.update H (x₁, x) y' else H) ψ = retProbFrom b T H ψ) :
    ∀ (n : ℕ) (prev : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      prev.length + n = N → retProbFrom b (padCallsR pad prev n T) H ψ = retProbFrom b T H ψ
  | 0, _, _, _, _ => rfl
  | n + 1, prev, H, ψ, hl => by
      have hx : pad prev n ≠ m := hP prev n (by omega)
      simp only [padCallsR, retProbFrom]
      rw [Finset.sum_eq_single (pad prev n)]
      · have hp : projMsg (fun _ => pad prev n) (pad prev n) ψ = ψ :=
          funext fun r => by simp [projMsg]
        rw [hp]
        have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hX : (Fintype.card X₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hx₁ : ∀ x₁ : X₁, (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
            retProbFrom b (padCallsR pad (pad prev n :: prev) n T)
              (if b then Function.update H (x₁, pad prev n) y' else H) ψ =
            retProbFrom b T H ψ := by
          intro x₁
          simp only [retProbFrom_padCallsR b m pad T hP hT n (pad prev n :: prev) _ ψ
            (by simp only [List.length_cons]; omega), hT H ψ x₁ _ _ hx, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hY]
        simp only [hx₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [inv_mul_cancel_left₀ hX]
      · intro d _ hd
        have hp : projMsg (fun _ => pad prev n) d ψ = 0 :=
          funext fun r => by simp [projMsg, Ne.symm hd]
        simp [hp, retProbFrom_zero]
      · simp

/-- The running form of `reads_reduction_order`. -/
private lemma order_aux [AddCommGroup Y] [Nonempty X₁] (B : RetReduction X₁ X₂ Y E)
    (hver : B.VerifiesAt) {N : ℕ}
    (hpad : ∀ m prev k, prev.length + k + 1 = N → B.pad m prev k ≠ m) (b : Bool) {s : ℕ}
    (A : SAdv X₁ X₂ Y E s) :
    ∀ (prev : List X₂) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ), prev.length + s = N →
      retProbFrom b (reduceRet B prev A) H ψ = retProbFrom b (reduceRetAfter B prev A) H ψ := by
  induction A with
  | unitary U next ih => exact fun prev H ψ hl => ih prev H _ hl
  | query next ih => exact fun prev H ψ hl => ih prev H _ hl
  | meas f cont ih => exact fun prev H ψ hl => Finset.sum_congr rfl fun o _ => ih o prev H _ hl
  | sign msg cont ih =>
      intro prev H ψ hl
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun y' _ => ?_
      exact ih x₁ _ (d :: prev) _ _ (by simp only [List.length_cons]; omega)
  | @out s fmsg =>
      intro prev H ψ hl
      refine retProbFrom_measAllR_congr b fmsg (fun m H ψ => ?_) H ψ
      rw [retProbFrom_padCallsR b m (B.pad m) _ (hpad m) ?_ s prev H ψ hl]
      · refine retProbFrom_bindR_congr b (B.verify m) ?_ H ψ
        intro o H ψ
        exact (retProbFrom_padCallsR b m (B.pad m) _ (hpad m) (fun _ _ _ _ _ _ => rfl) s prev
          H ψ hl).symm
      · intro H ψ x₁ x y' hx
        cases b
        · rfl
        · refine hver true m _ H ψ fun x₁' => ?_
          simp only [↓reduceIte]
          rw [Function.update_of_ne]
          intro h
          exact hx (congrArg Prod.snd h).symm

/-- **The order of the added calls in `Repro^ret`.** If the added calls are on inputs different
from the forgery's second input and the verification reads the oracle only there, both orders
give the same output probability, in both experiments. -/
theorem reads_reduction_order [AddCommGroup Y] [Nonempty X₁] (B : RetReduction X₁ X₂ Y E)
    (hver : B.VerifiesAt) {s : ℕ}
    (hpad : ∀ m prev k, prev.length + k + 1 = s → B.pad m prev k ≠ m)
    (A : SAdv X₁ X₂ Y E s) (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) :
    retProb b (reduceRet B [] A) init = retProb b (reduceRetAfter B [] A) init := by
  unfold retProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => order_aux B hver hpad b A [] H init (by simp)

/-! ## `lem:repro-reads` does not imply `lem:repro` -/

/-- An algorithm of `Repro_b`, run in `Repro_b^ret`, ignoring the returned values. -/
def toRet : ∀ {r : ℕ}, ReproAdv X₁ X₂ Y E r → RAdv X₁ X₂ Y E r
  | _, .unitary U next => .unitary U (toRet next)
  | _, .query next => .query (toRet next)
  | _, .meas f cont => .meas f (fun o => toRet (cont o))
  | _, .call msg cont => .call msg (fun d x₁ _ => toRet (cont d ((x₁, d), ())))
  | _, .done accept => .done accept

omit [Nonempty X₂] in
/-- The running form of `toRet_prob`. -/
private lemma toRet_probFrom [AddCommGroup Y] [Nonempty X₁] (b : Bool) {R : ℕ}
    (A : ReproAdv X₁ X₂ Y E R) :
    ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
      retProbFrom b (toRet A) H ψ = vProbFrom b (reproDist X₁ X₂) A H ψ := by
  induction A with
  | unitary U next ih => exact fun H ψ => ih H _
  | query next ih => exact fun H ψ => ih H _
  | meas f cont ih => exact fun H ψ => Finset.sum_congr rfl fun o _ => ih o H _
  | call msg cont ih =>
      intro H ψ
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [ih]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Fintype.univ_unit, sum_singleton, reproDist, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | done accept => exact fun _ _ => rfl

omit [Nonempty X₂] in
/-- Ignoring the returned values does not change the output probabilities. -/
theorem toRet_prob [AddCommGroup Y] [Nonempty X₁] {R : ℕ} (A : ReproAdv X₁ X₂ Y E R)
    (b : Bool) (init : Reg (X₁ × X₂) Y E → ℂ) :
    retProb b (toRet A) init = reproProb b A init := by
  unfold retProb Repro.reproProb vProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => toRet_probFrom b A H init

omit [Nonempty X₂] in
/-- The running form of `toRet_kBound`: `prev.length ≤ c` earlier calls. -/
private lemma toRet_kBound_aux {R : ℕ} (A : ReproAdv X₁ X₂ Y E R) :
    ∀ (k : ℕ) (prev : List X₂) (qh : Fin R → ℕ) (c : ℕ), A.QBound k qh → prev.length ≤ c →
      (toRet A).KBound k prev (fun j => qh j + (c + j)) := by
  induction A with
  | unitary U next ih => exact fun k prev qh c hq hc => ih k prev qh c hq hc
  | query next ih => exact fun k prev qh c hq hc => ih (k + 1) prev qh c hq hc
  | meas f cont ih => exact fun k prev qh c hq hc o => ih o k prev qh c (hq o) hc
  | call msg cont ih =>
      intro k prev qh c hq hc ρ
      have htail : Fin.tail (fun j => qh j + (c + (j : ℕ))) =
          fun j => Fin.tail qh j + ((c + 1) + (j : ℕ)) := by
        funext j
        simp only [Fin.tail, Fin.val_succ]
        omega
      refine ⟨?_, fun x₁ _ => ?_⟩
      · have h1 := List.count_le_length (a := msg ρ) (l := prev)
        have h2 := hq.1
        simp only [Fin.val_zero]
        omega
      · rw [htail]
        exact ih _ _ k _ _ (c + 1) (hq.2 _ _) (by simp only [List.length_cons]; omega)
  | done accept => exact fun _ _ _ _ _ _ => trivial

omit [Nonempty X₂] in
/-- The count of `lem:repro-reads` for the simulated algorithm still charges the returned
values: from `q̂ⱼ` queries before the `(j+1)`-th call, `k_j ≤ q̂ⱼ + j` (the note's
`q̂ⱼ + j - 1`). -/
theorem toRet_kBound {R : ℕ} (A : ReproAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hq : A.QBound 0 qh) : (toRet A).KBound 0 [] (fun j => qh j + j) := by
  have h := toRet_kBound_aux A 0 [] qh 0 hq (by simp)
  simpa only [zero_add] using h

omit [Nonempty X₂] in
/-- **`lem:repro-reads` does not give `lem:repro`'s count.** Two calls on the same input and no
query: every call is preceded by `0` queries, but the second call has `k = 1`. -/
theorem toRet_not_kBound [Nonempty X₁] [Inhabited X₂] [Nonempty E] [AddCommGroup Y] :
    ∃ A : ReproAdv X₁ X₂ Y E 2, A.QBound 0 (fun _ => 0) ∧
      ¬ (toRet A).KBound 0 [] (fun _ => 0) := by
  refine ⟨.call (fun _ => default) (fun _ _ => .call (fun _ => default)
    (fun _ _ => .done (fun _ => true))), ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩, ?_⟩
  intro h
  let ρ : Reg (X₁ × X₂) Y E := (((Classical.arbitrary X₁, default), 0), Classical.arbitrary E)
  have h2 := ((h ρ).2 (Classical.arbitrary X₁) 0 ρ).1
  simp [Fin.tail] at h2

end ShrincsSecurity.ReproNote.ReadsPadding
