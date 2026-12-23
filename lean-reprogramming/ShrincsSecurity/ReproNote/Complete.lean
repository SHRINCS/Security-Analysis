module

public import ShrincsSecurity.ReproNote.Padding

/-!
# Reprogramming note: three closing arguments

Source: `Reprogramming-note/paper/sections/ghhm.tex` and `application.tex`, version of
2026-12-08. New statements next to the existing ones (DEVIATIONS.md §8.3, §8.4); nothing in
`Ghhm.lean`, `Variable.lean`, `Repro.lean` or `Padding.lean` is changed.

* **`cor:ghhm-pointwise` with the note's hypothesis** (`cor_ghhm_pointwise_occurring`). The note
  (`ghhm.tex:81`) assumes `max_u p^i(u) ≤ pmax` only "for every message `d_i` that occurs with
  positive probability in either game"; `Ghhm.cor_ghhm_pointwise` assumes it for every `d ∈ M`.
  `msgProb b P A init j d` is the probability that the `(j+1)`-th message of `G_b^{ghhm}(A)` is
  `d` (`sum_msgProb`: these sum to `1`), and `Occurs` is `msgProb` positive in game `0` or in
  game `1`. Route: `p^{j+1}_{max,b} = ∑_d max_u p_d(u) · msgProb b j d` (linearity of the
  expectation in the function of the message), so the messages of probability `0` do not
  contribute; this replaces the argument recorded in DEVIATIONS (replace `P d` by the uniform
  distribution on the messages that never occur), and needs no condition on `pmax` such as
  `1/|X| ≤ pmax`.
* **Fewer than `R` calls** (`LAdv`, `LAdv.toVAdv`, `vProb_toVAdv`, `qBound_toVAdv`,
  `lem_repro_atMost`). The note's convention (`application.tex:116`, `:125`): "An algorithm that
  has issued fewer than `R` calls when it produces its output continues with the remaining
  calls, on an arbitrary input, without changing its output", "with the same output distribution
  and the same `q̂_j` for the calls it makes". `LAdv` is `Variable.VAdv` with the output allowed
  while calls are left; `LAdv.toVAdv pad` makes the remaining calls on the fixed input `pad`
  right before the output measurement (they make no query and leave the state unchanged, so
  this is the same as after it) and ignores their results. The output probability is unchanged
  in both games (`vProbFrom_toVAdv`, `vProb_toVAdv`), for any `MsgDist`; the query bound
  `LAdv.QBound` counts, for a call that is not made, all queries of the path (it is made after
  them), and holds for `A` iff `VAdv.QBound` holds for the conversion (`qBound_toVAdv`).
  The same conversion, for general messages, is the completion step of `application.tex:42`.
* **`rem:padding` with one input per added call** (`ReductionK`, `reduceK`, `reduceAfterK`,
  `paddingK_count`, `paddingK_count_after`, `paddingK_bound`, `paddingK_bound_after`,
  `paddingK_order`). The note (`application.tex:179–180`) lets the reduction add calls "on inputs
  whose second component differs from that of the verification query"; `Padding.Reduction` has
  one input `pad m` for all added calls. `ReductionK` has the input `pad m k` for the `(k+1)`-th
  added call; the one-input reduction is the case `pad m k = pad m` (`reduceK_ofReduction`,
  `reduceAfterK_ofReduction`, `padding_order_of_paddingK`).

Several private helper lemmas of `Ghhm.lean`, `Variable.lean` and `Padding.lean` are restated
here (primed names), since private declarations are not visible across modules.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Complete

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm

/-! ## 1. `cor:ghhm-pointwise` with the hypothesis on occurring messages only -/

section Pointwise

variable {X Y E M X' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- **`Pr[d_{j+1} = d]` in game `b`**: the probability, in `G_b^{ghhm}(A)` (`H ←$ (X → Y)`,
initial state `init`), that the `(j+1)`-th message is `d`. It is `pMax` with `max_u p^{j+1}(u)`
replaced by the indicator of `d`. -/
noncomputable def msgProb (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) (d : M) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ *
    ∑ H : X → Y, msgExpFrom b P (fun d' => if d' = d then 1 else 0) A H init j

/-- **The message `d` occurs with positive probability at stage `j + 1` in either game.** -/
def Occurs (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q)
    (init : Reg X Y E → ℂ) (j : Fin r) (d : M) : Prop :=
  0 < msgProb false P A init j d ∨ 0 < msgProb true P A init j d

private lemma msgExp_nonneg' (b : Bool) (P : MsgDist M X X') {f : M → ℝ}
    (hf : ∀ d, 0 ≤ f d) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), 0 ≤ msgExpFrom b P f A H ψ j
  | _, _, .done _ _ _, _, _, _ => by simp only [msgExpFrom, le_refl]
  | _, _, .call _ _ _ _, _, _, 0 => by
      simp only [msgExpFrom]
      exact sum_nonneg fun d _ => mul_nonneg (normSq_nonneg _) (hf d)
  | _, _, .call _ _ _ cont, _, _, j + 1 => by
      simp only [msgExpFrom]
      exact sum_nonneg fun d _ => sum_nonneg fun xx _ => mul_nonneg (P.p_nonneg d xx)
        (mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => msgExp_nonneg' b P hf (cont d xx) _ _ j))

/-- The expectation of `f` is linear in `f`: it is the sum over messages `d` of `f d` times the
(unnormalised) probability of `d`. -/
private lemma msgExp_eq_sum (b : Bool) (P : MsgDist M X X') (f : M → ℝ) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), msgExpFrom b P f A H ψ j =
        ∑ d : M, f d * msgExpFrom b P (fun d' => if d' = d then 1 else 0) A H ψ j
  | _, _, .done _ _ _, _, _, _ => by simp only [msgExpFrom, mul_zero, sum_const_zero]
  | _, _, .call _ _ _ _, _, _, 0 => by
      simp only [msgExpFrom, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      exact sum_congr rfl fun d _ => mul_comm _ _
  | _, _, .call m stage msg cont, H, ψ, j + 1 => by
      simp only [msgExpFrom]
      simp_rw [msgExp_eq_sum b P f (cont _ _) _ _ j, mul_sum]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun xx _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun e _ => by ring

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] in
private lemma normSq_queryA' (H : X → Y) (u : Reg X Y E → ℂ) :
    normSq (queryA H u) = normSq u :=
  normSq_comp_equiv
    { toFun := fun r => ((r.1.1, r.1.2 - H r.1.1), r.2)
      invFun := fun r => ((r.1.1, r.1.2 + H r.1.1), r.2)
      left_inv := fun r => by simp
      right_inv := fun r => by simp } u

omit [Fintype M] [DecidableEq M] [Fintype X'] in
private lemma normSq_stageA' (H : X → Y) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix.unitaryGroup (Reg X Y E) ℂ) (u : Reg X Y E → ℂ),
      normSq (stageA H m U u) = normSq u
  | 0, U, u => normSq_unitary_mulVec (U 0) u
  | m + 1, U, u => by
      simp only [stageA]
      rw [normSq_unitary_mulVec, normSq_queryA', normSq_stageA' H m]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq E] [Fintype X'] in
private lemma sum_normSq_projMsg' (msg : Reg X Y E → M) (ψ : Reg X Y E → ℂ) :
    ∑ d : M, normSq (projMsg msg d ψ) = normSq ψ := by
  unfold normSq projMsg
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_ite_eq, mem_univ, ite_true]

/-- If `f ≤ pm` then the expectation of `f` is at most `pm` times the weight of the state. -/
private lemma msgExp_le' (b : Bool) (P : MsgDist M X X') {f : M → ℝ} {pm : ℝ}
    (hf : ∀ d, f d ≤ pm) (hpm : 0 ≤ pm) :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), msgExpFrom b P f A H ψ j ≤ pm * normSq ψ
  | _, _, .done _ _ _, _, ψ, _ => by
      simp only [msgExpFrom]
      exact mul_nonneg hpm (normSq_nonneg ψ)
  | _, _, .call m stage msg _, H, ψ, 0 => by
      simp only [msgExpFrom]
      rw [← normSq_stageA' H m stage ψ, ← sum_normSq_projMsg' msg, mul_sum]
      exact sum_le_sum fun d _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hf d) (normSq_nonneg _)
  | _, _, .call m stage msg cont, H, ψ, j + 1 => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [msgExpFrom]
      rw [← normSq_stageA' H m stage ψ, ← sum_normSq_projMsg' msg, mul_sum]
      refine sum_le_sum fun d _ => ?_
      calc ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
              msgExpFrom b P f (cont d xx) (if b then Function.update H xx.1 y' else H)
                (projMsg msg d (stageA H m stage ψ)) j)
          ≤ ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ _y' : Y,
              pm * normSq (projMsg msg d (stageA H m stage ψ))) := by
            refine sum_le_sum fun xx _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg d xx)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum fun y' _ => msgExp_le' b P hf hpm (cont d xx) _ _ j
        _ = pm * normSq (projMsg msg d (stageA H m stage ψ)) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul,
              P.sum_p, one_mul]

/-- The expectation of the constant `1` is the weight of the state, at every stage that exists. -/
private lemma msgExp_one (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ} {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (H : X → Y)
      (ψ : Reg X Y E → ℂ) (j : ℕ), j < r → msgExpFrom b P (fun _ => 1) A H ψ j = normSq ψ
  | _, _, .done _ _ _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, .call m stage msg _, H, ψ, 0, _ => by
      simp only [msgExpFrom, mul_one]
      rw [sum_normSq_projMsg', normSq_stageA']
  | _, _, .call m stage msg cont, H, ψ, j + 1, h => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hj : j < _ := Nat.lt_of_succ_lt_succ h
      simp only [msgExpFrom, msgExp_one b P (cont _ _) _ _ j hj, sum_const, card_univ,
        nsmul_eq_mul, inv_mul_cancel_left₀ hY, ← sum_mul, P.sum_p, one_mul]
      rw [sum_normSq_projMsg', normSq_stageA']

/-- `msgProb b P A init j` is a probability distribution on the messages: its values sum to
`1` (for a normalised initial state). -/
theorem sum_msgProb (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) {init : Reg X Y E → ℂ} (hinit : normSq init = 1) (j : Fin r) :
    ∑ d : M, msgProb b P A init j d = 1 := by
  have hN : (Fintype.card (X → Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ H : X → Y, ∑ d : M,
      msgExpFrom b P (fun d' => if d' = d then 1 else 0) A H init j = 1 := fun H => by
    have h := msgExp_eq_sum b P (fun _ => 1) A H init j
    simp only [one_mul] at h
    rw [← h, msgExp_one b P A H init j j.2, hinit]
  unfold msgProb
  rw [← mul_sum, sum_comm]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN

private lemma msgProb_nonneg (b : Bool) (P : MsgDist M X X') {r : ℕ} {q : Fin (r + 1) → ℕ}
    (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) (d : M) :
    0 ≤ msgProb b P A init j d :=
  mul_nonneg (by positivity) (sum_nonneg fun H _ =>
    msgExp_nonneg' b P (fun d' => by split_ifs <;> norm_num) A H init j)

/-- `p^{j+1}_{max,b} = ∑_d max_u p_d(u) · Pr_{G_b}[d_{j+1} = d]`. -/
private lemma pMax_eq_sum [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    pMax b P A init j = ∑ d : M, P.maxMarg d * msgProb b P A init j d := by
  unfold pMax msgProb
  simp_rw [msgExp_eq_sum b P P.maxMarg A _ init j, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun H _ => by ring

private lemma pMax_nonneg' [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) (init : Reg X Y E → ℂ) (j : Fin r) :
    0 ≤ pMax b P A init j := by
  rw [pMax_eq_sum]
  refine sum_nonneg fun d _ => mul_nonneg ?_ (msgProb_nonneg b P A init j d)
  exact le_trans (sum_nonneg fun x' _ => P.p_nonneg d _)
    (Finset.le_sup' (P.marg d) (mem_univ (Classical.arbitrary X)))

/-- If `max_u p_d(u) ≤ c` for every message `d` of positive probability at stage `j + 1` of game
`b`, and `0 ≤ c`, then `p^{j+1}_{max,b} ≤ c`. -/
private lemma pMax_le_of_pos [Nonempty X] (b : Bool) (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) {init : Reg X Y E → ℂ}
    (hinit : normSq init = 1) (j : Fin r) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ d, 0 < msgProb b P A init j d → P.maxMarg d ≤ c) :
    pMax b P A init j ≤ c := by
  classical
  set g : M → ℝ := fun d => if 0 < msgProb b P A init j d then P.maxMarg d else 0 with hg
  have hpg : pMax b P A init j = ∑ d : M, g d * msgProb b P A init j d := by
    rw [pMax_eq_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [hg]
    split_ifs with h
    · rfl
    · have h0 : msgProb b P A init j d = 0 :=
        le_antisymm (not_lt.mp h) (msgProb_nonneg b P A init j d)
      rw [h0, mul_zero, mul_zero]
  have hgc : ∀ d, g d ≤ c := fun d => by
    simp only [hg]
    split_ifs with h
    · exact hp d h
    · exact hc
  have hsum : ∑ d : M, g d * msgProb b P A init j d =
      (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, msgExpFrom b P g A H init j := by
    simp_rw [msgExp_eq_sum b P g A _ init j, mul_sum, msgProb, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun H _ => by ring
  have hN : (Fintype.card (X → Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hpg, hsum]
  calc (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, msgExpFrom b P g A H init j
      ≤ (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ _H : X → Y, c := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun H _ => ?_) (by positivity)
        have h := msgExp_le' b P hgc hc A H init j
        rwa [hinit, mul_one] at h
    _ = c := by rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]

/-- **Corollary `cor:ghhm-pointwise`, with the note's hypothesis.** If `q̂ⱼ ≤ q₀` for every `j`
and `max_u p_d(u) ≤ pm` for every stage `j` and every message `d` that occurs at stage `j` with
positive probability in either game, the bound of `thm:ghhm` is at most `2 √(r q₀ pm)`. No
condition on `pm` is needed (in particular not `1/|X| ≤ pm`). -/
theorem cor_ghhm_pointwise_occurring [Nonempty X] (P : MsgDist M X X') {r : ℕ}
    {q : Fin (r + 1) → ℕ} (A : Adv X Y E M X' r q) {init : Reg X Y E → ℂ}
    (hinit : normSq init = 1) {q₀ : ℕ} {pm : ℝ} (hq : ∀ j, qhat q j ≤ q₀)
    (hp : ∀ j d, Occurs P A init j d → P.maxMarg d ≤ pm) :
    2 * Real.sqrt (∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)) ≤
      2 * Real.sqrt (r * q₀ * pm) := by
  have hocc : ∀ b j d, 0 < msgProb b P A init j d → P.maxMarg d ≤ pm := by
    intro b j d h
    cases b
    · exact hp j d (Or.inl h)
    · exact hp j d (Or.inr h)
  by_cases hpm : 0 ≤ pm
  · have hpMax : ∀ b j, pMax b P A init j ≤ pm := fun b j =>
      pMax_le_of_pos b P A hinit j hpm (hocc b j)
    have hsum : ∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j) ≤ r * q₀ * pm := by
      calc ∑ j : Fin r, (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j)
          ≤ ∑ _j : Fin r, (q₀ : ℝ) * pm :=
            sum_le_sum fun j _ => mul_le_mul (by exact_mod_cast hq j)
              (max_le (hpMax false j) (hpMax true j))
              (le_max_of_le_left (pMax_nonneg' false P A init j)) (Nat.cast_nonneg _)
        _ = r * q₀ * pm := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have h := Real.sqrt_le_sqrt hsum
    linarith
  · have hpMax : ∀ b j, pMax b P A init j ≤ 0 := fun b j =>
      pMax_le_of_pos b P A hinit j le_rfl fun d h => by
        have := hocc b j d h
        linarith
    have hsum : ∑ j : Fin r,
        (qhat q j : ℝ) * max (pMax false P A init j) (pMax true P A init j) ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (max_le (hpMax false j) (hpMax true j))
    rw [Real.sqrt_eq_zero'.mpr hsum, mul_zero]
    positivity

end Pointwise

/-! ## 2. Algorithms that make fewer than `R` calls -/

section AtMost

open ShrincsSecurity.ReproNote.Variable

variable (X Y E M X' : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X']

/-- An algorithm in the standard query model that makes **at most** `r` more calls: a program
tree as `Variable.VAdv`, except that the output bit may be measured (`done`) with calls left. -/
inductive LAdv : ℕ → Type _ where
  /-- Apply a unitary to the register. -/
  | unitary {r : ℕ} (U : Matrix.unitaryGroup (Reg X Y E) ℂ) (next : LAdv r) : LAdv r
  /-- Make one query `|x, y⟩ ↦ |x, y + H x⟩`. -/
  | query {r : ℕ} (next : LAdv r) : LAdv r
  /-- Measure the predicate `f` in the computational basis and continue on the outcome. -/
  | meas {r : ℕ} (f : Reg X Y E → Bool) (cont : Bool → LAdv r) : LAdv r
  /-- Send the message `msg` (measured); continue on the message and the sampled `(x, x')`. -/
  | call {r : ℕ} (msg : Reg X Y E → M) (cont : M → X × X' → LAdv r) : LAdv (r + 1)
  /-- Measure the output bit, with `r ≥ 0` calls not made. -/
  | done {r : ℕ} (accept : Reg X Y E → Bool) : LAdv r

variable {X Y E M X'}

/-- Probability that game `b` of Definition `def:ghhm` outputs `1` for an `LAdv` (the same
clauses as `Variable.vProbFrom`; the output bit may come with calls left). -/
noncomputable def lProbFrom (b : Bool) (P : MsgDist M X X') :
    ∀ {r : ℕ}, LAdv X Y E M X' r → (X → Y) → (Reg X Y E → ℂ) → ℝ
  | _, .unitary U next, H, ψ => lProbFrom b P next H (U.1.mulVec ψ)
  | _, .query next, H, ψ => lProbFrom b P next H (queryA H ψ)
  | _, .meas f cont, H, ψ =>
      ∑ o : Bool, lProbFrom b P (cont o) H (fun r => if f r = o then ψ r else 0)
  | _, .call msg cont, H, ψ =>
      ∑ d : M, ∑ xx : X × X', P.p d xx * ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
        lProbFrom b P (cont d xx) (if b then Function.update H xx.1 y' else H)
          (projMsg msg d ψ))
  | _, .done accept, _, ψ => ∑ r : Reg X Y E, if accept r then ‖ψ r‖ ^ 2 else 0

/-- **`Pr[1 ← G_b^{ghhm}(A)]`** for an `LAdv`: `H ←$ (X → Y)`, initial state `init`. -/
noncomputable def lProb (b : Bool) (P : MsgDist M X X') {r : ℕ} (A : LAdv X Y E M X' r)
    (init : Reg X Y E → ℂ) : ℝ :=
  (Fintype.card (X → Y) : ℝ)⁻¹ * ∑ H : X → Y, lProbFrom b P A H init

/-- The query bound with the note's convention: on every path, with `k` queries issued so far,
at most `qh j` queries are issued before the `(j+1)`-th of the remaining calls; a call that is
not made (the output comes first) is made after the output, so it is preceded by all `k`
queries of the path. -/
def LAdv.QBound : ∀ {r : ℕ}, LAdv X Y E M X' r → ℕ → (Fin r → ℕ) → Prop
  | _, .unitary _ next, k, qh => next.QBound k qh
  | _, .query next, k, qh => next.QBound (k + 1) qh
  | _, .meas _ cont, k, qh => ∀ o, (cont o).QBound k qh
  | _, .call _ cont, k, qh => k ≤ qh 0 ∧ ∀ d xx, (cont d xx).QBound k (Fin.tail qh)
  | _, .done _, k, qh => ∀ j, k ≤ qh j

/-- The remaining `r` calls, all on the input `pad`, with the results ignored, then the
measurement of the output bit `accept`. -/
def padTail (pad : M) (accept : Reg X Y E → Bool) : (r : ℕ) → VAdv X Y E M X' r
  | 0 => .done accept
  | r + 1 => .call (fun _ => pad) (fun _ _ => padTail pad accept r)

/-- **The conversion of the note's convention**: an algorithm with at most `r` calls becomes one
with exactly `r` calls, which, if it has made fewer calls when it produces its output, makes the
remaining calls on the fixed input `pad` and then outputs the same bit. -/
def LAdv.toVAdv (pad : M) : ∀ {r : ℕ}, LAdv X Y E M X' r → VAdv X Y E M X' r
  | _, .unitary U next => .unitary U (next.toVAdv pad)
  | _, .query next => .query (next.toVAdv pad)
  | _, .meas f cont => .meas f (fun o => (cont o).toVAdv pad)
  | _, .call msg cont => .call msg (fun d xx => (cont d xx).toVAdv pad)
  | r, .done accept => padTail pad accept r

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_const_self (pad : M) (ψ : Reg X Y E → ℂ) :
    projMsg (fun _ => pad) pad ψ = ψ :=
  funext fun r => by simp [projMsg]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] [Fintype M] in
private lemma projMsg_const_ne {pad d : M} (h : d ≠ pad) (ψ : Reg X Y E → ℂ) :
    projMsg (fun _ => pad) d ψ = 0 :=
  funext fun r => by simp [projMsg, Ne.symm h]

/-- The padding calls do not change the output distribution, in either game: the output bit is
measured on the unchanged state, and the reprogrammings are never queried. -/
theorem vProbFrom_padTail (b : Bool) (P : MsgDist M X X') (pad : M)
    (accept : Reg X Y E → Bool) :
    ∀ (r : ℕ) (H : X → Y) (ψ : Reg X Y E → ℂ),
      vProbFrom b P (padTail pad accept r : VAdv X Y E M X' r) H ψ =
        ∑ s : Reg X Y E, if accept s then ‖ψ s‖ ^ 2 else 0
  | 0, _, _ => rfl
  | r + 1, H, ψ => by
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      simp only [padTail, vProbFrom, vProbFrom_padTail b P pad accept r]
      rw [Finset.sum_eq_single pad]
      · simp only [projMsg_const_self, sum_const, card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hY, ← sum_mul, P.sum_p, one_mul]
      · intro d _ hd
        simp [projMsg_const_ne hd]
      · simp

/-- **The conversion keeps the output probability**, from every oracle and state, in both
games. -/
theorem vProbFrom_toVAdv (b : Bool) (P : MsgDist M X X') (pad : M) {r : ℕ}
    (A : LAdv X Y E M X' r) (H : X → Y) (ψ : Reg X Y E → ℂ) :
    vProbFrom b P (A.toVAdv pad) H ψ = lProbFrom b P A H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih H _
  | query next ih => exact ih H _
  | meas f cont ih => exact sum_congr rfl fun o _ => ih o H _
  | call msg cont ih =>
      exact sum_congr rfl fun d _ => sum_congr rfl fun xx _ => by
        congr 2
        exact sum_congr rfl fun y' _ => ih d xx _ _
  | done accept => exact vProbFrom_padTail b P pad accept _ H ψ

/-- **`Pr[1 ← G_b(A)]` is unchanged by the conversion**, for `b ∈ {0, 1}`. -/
theorem vProb_toVAdv (b : Bool) (P : MsgDist M X X') (pad : M) {r : ℕ}
    (A : LAdv X Y E M X' r) (init : Reg X Y E → ℂ) :
    vProb b P (A.toVAdv pad) init = lProb b P A init := by
  unfold vProb lProb
  simp only [vProbFrom_toVAdv]

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
private lemma qBound_padTail [Nonempty X] [Nonempty X'] (pad : M) (accept : Reg X Y E → Bool) :
    ∀ (r k : ℕ) (qh : Fin r → ℕ),
      (padTail pad accept r : VAdv X Y E M X' r).QBound k qh ↔ ∀ j, k ≤ qh j
  | 0, _, _ => ⟨fun _ j => j.elim0, fun _ => trivial⟩
  | r + 1, k, qh => by
      simp only [padTail, VAdv.QBound, qBound_padTail pad accept r, Fin.forall_fin_succ,
        Fin.tail]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨h0, h pad (Classical.arbitrary _)⟩
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun _ _ => h⟩

omit [AddCommGroup Y] [Fintype M] [DecidableEq M] [Fintype X'] in
/-- **The conversion keeps the query bounds**: the converted algorithm satisfies the bound
`qh` (at most `qh j` queries before its `(j+1)`-th call, on every path) exactly when the
original one does, with the note's convention for the calls it does not make. -/
theorem qBound_toVAdv [Nonempty X] [Nonempty X'] (pad : M) {r : ℕ} (A : LAdv X Y E M X' r)
    (k : ℕ) (qh : Fin r → ℕ) : (A.toVAdv pad).QBound k qh ↔ A.QBound k qh := by
  induction A generalizing k with
  | unitary U next ih => exact ih k qh
  | query next ih => exact ih (k + 1) qh
  | meas f cont ih => exact forall_congr' fun o => ih o k qh
  | call msg cont ih =>
      exact and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun xx =>
        ih d xx k (Fin.tail qh))
  | done accept => exact qBound_padTail pad accept _ k qh

end AtMost

/-! ### `lem:repro` for algorithms with at most `R` calls -/

section ReproAtMost

open ShrincsSecurity.ReproNote.Variable ShrincsSecurity.ReproNote.Repro

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂]
  [DecidableEq X₂] [Nonempty X₂] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E]
  [DecidableEq E] {R : ℕ}

variable (X₁ X₂ Y E) in
/-- An algorithm of the experiment `Repro_b` making **at most** `R` calls to `Reprogram`. -/
abbrev ReproLAdv (R : ℕ) := LAdv (X₁ × X₂) Y E X₂ Unit R

/-- **`Pr[1 ← Repro_b(A)]`** for an algorithm with at most `R` calls. -/
noncomputable def reproLProb (b : Bool) (A : ReproLAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) : ℝ :=
  lProb b (reproDist X₁ X₂) A init

omit [Nonempty X₂] in
/-- The conversion with any padding input `pad` gives the same `Pr[1 ← Repro_b]`. -/
theorem reproProb_toVAdv (b : Bool) (pad : X₂) (A : ReproLAdv X₁ X₂ Y E R)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    reproProb b (A.toVAdv pad) init = reproLProb b A init :=
  vProb_toVAdv b _ pad A init

/-- **Lemma `lem:repro` for algorithms with at most `R` calls** (the note's convention: an
algorithm that has made fewer calls when it outputs makes the remaining ones afterwards, so the
`(j+1)`-th call not made counts all queries of the path). For `e ∈ {1/2, 1}`,
`|Pr[Repro₀]^e - Pr[Repro₁]^e| ≤ 2 √(∑ⱼ q̂ⱼ / |X₁|)`. -/
theorem lem_repro_atMost (A : ReproLAdv X₁ X₂ Y E R) {qh : Fin R → ℕ} (hq : A.QBound 0 qh)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproLProb false A init) - Real.sqrt (reproLProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproLProb false A init - reproLProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := lem_repro (LAdv.toVAdv (Classical.arbitrary X₂) A)
    ((qBound_toVAdv (Classical.arbitrary X₂) A 0 qh).2 hq) hinit
  simpa only [reproProb_toVAdv] using h

/-- **Lemma `lem:repro`, "in particular", for at most `R` calls.** If at most `q` queries are
issued in every path (so also before every call not made), the bound is `2 √(R q / |X₁|)`. -/
theorem lem_repro_of_le_atMost (A : ReproLAdv X₁ X₂ Y E R) {q : ℕ}
    (hq : A.QBound 0 (fun _ => q)) {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproLProb false A init) - Real.sqrt (reproLProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |reproLProb false A init - reproLProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) := by
  have h := lem_repro_atMost A hq hinit
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- **Corollary `cor:repro-half` for algorithms with at most `R` calls.** -/
theorem cor_repro_half_atMost (A : ReproLAdv X₁ X₂ Y E R) {qh : Fin R → ℕ}
    (hq : A.QBound 0 qh) {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    reproLProb false A init ≤
        2 * reproLProb true A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      reproLProb true A init ≤
        2 * reproLProb false A init + 8 * ((∑ j, (qh j : ℝ)) / Fintype.card X₁) := by
  have h := cor_repro_half (LAdv.toVAdv (Classical.arbitrary X₂) A)
    ((qBound_toVAdv (Classical.arbitrary X₂) A 0 qh).2 hq) hinit
  simpa only [reproProb_toVAdv] using h

end ReproAtMost

/-! ## 3. `rem:padding` with one input per added call -/

section PaddingK

open ShrincsSecurity.ReproNote.Variable ShrincsSecurity.ReproNote.Repro
open ShrincsSecurity.ReproNote.Padding

variable (X₁ X₂ Y E : Type*) [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- The reduction's own parts, as `Padding.Reduction`, except that the `(k+1)`-th added call
(`k` from `0`) after a forgery with second input `m` is on its own input `pad m k`. -/
structure ReductionK where
  readBack : X₁ × X₂ → Frag X₁ X₂ Y E Y
  verify : X₂ → Frag X₁ X₂ Y E Bool
  pad : X₂ → ℕ → X₂

variable {X₁ X₂ Y E}

/-- The one-input reduction of `Padding.lean` as a special case: `pad m k = pad m`. -/
def ReductionK.ofReduction (B : Reduction X₁ X₂ Y E) : ReductionK X₁ X₂ Y E where
  readBack := B.readBack
  verify := B.verify
  pad m _ := B.pad m

/-- `n` added calls, the `(k+1)`-th on the input `p k`, then `t`. -/
def padCallsK (p : ℕ → X₂) : (n : ℕ) → ReproAdv X₁ X₂ Y E 0 → ReproAdv X₁ X₂ Y E n
  | 0, t => t
  | n + 1, t => .call (fun _ => p 0) (fun _ _ => padCallsK (fun k => p (k + 1)) n t)

variable [Nonempty X₂]

/-- **The reduction with one input per added call, added calls before the verification.** -/
noncomputable def reduceK (B : ReductionK X₁ X₂ Y E) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → ReproAdv X₁ X₂ Y E s
  | _, .unitary U next => .unitary U (reduceK B next)
  | _, .query next => .query (reduceK B next)
  | _, .meas f cont => .meas f (fun o => reduceK B (cont o))
  | _, .sign msg cont =>
      .call msg (fun _ xx => (B.readBack xx.1).bind (fun y => reduceK B (cont xx.1.1 y)))
  | s, .out fmsg =>
      measAll fmsg (fun m =>
        padCallsK (B.pad m) s ((B.verify m).bind (fun o => .done (fun _ => o))))

/-- **The reduction with one input per added call, added calls after the verification.** -/
noncomputable def reduceAfterK (B : ReductionK X₁ X₂ Y E) :
    ∀ {s : ℕ}, SAdv X₁ X₂ Y E s → ReproAdv X₁ X₂ Y E s
  | _, .unitary U next => .unitary U (reduceAfterK B next)
  | _, .query next => .query (reduceAfterK B next)
  | _, .meas f cont => .meas f (fun o => reduceAfterK B (cont o))
  | _, .sign msg cont =>
      .call msg (fun _ xx => (B.readBack xx.1).bind (fun y => reduceAfterK B (cont xx.1.1 y)))
  | s, .out fmsg =>
      measAll fmsg (fun m =>
        (B.verify m).bind (fun o => padCallsK (B.pad m) s (.done (fun _ => o))))

omit [Nonempty X₂] in
private lemma padCallsK_const (x : X₂) :
    ∀ (n : ℕ) (t : ReproAdv X₁ X₂ Y E 0), padCallsK (fun _ => x) n t = padCalls x n t
  | 0, _ => rfl
  | n + 1, t => by
      simp only [padCallsK, padCalls, padCallsK_const x n t]

/-- **The one-input reduction is the special case `pad m k = pad m`** (added calls before the
verification). -/
theorem reduceK_ofReduction (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    reduceK (ReductionK.ofReduction B) A = reduce B A := by
  induction A with
  | unitary U next ih => simp only [reduceK, reduce, ih]
  | query next ih => simp only [reduceK, reduce, ih]
  | meas f cont ih => simp only [reduceK, reduce, ih]
  | sign msg cont ih =>
      simp only [reduceK, reduce, ih]
      rfl
  | out fmsg => simp only [reduceK, reduce, ReductionK.ofReduction, padCallsK_const]

/-- **The one-input reduction is the special case `pad m k = pad m`** (added calls after the
verification). -/
theorem reduceAfterK_ofReduction (B : Reduction X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    reduceAfterK (ReductionK.ofReduction B) A = reduceAfter B A := by
  induction A with
  | unitary U next ih => simp only [reduceAfterK, reduceAfter, ih]
  | query next ih => simp only [reduceAfterK, reduceAfter, ih]
  | meas f cont ih => simp only [reduceAfterK, reduceAfter, ih]
  | sign msg cont ih =>
      simp only [reduceAfterK, reduceAfter, ih]
      rfl
  | out fmsg => simp only [reduceAfterK, reduceAfter, ReductionK.ofReduction, padCallsK_const]

/-! ### The count -/

omit [Nonempty X₂] in
private lemma qBound_zero' {r : ℕ} (A : ReproAdv X₁ X₂ Y E r) (hr : r = 0) :
    ∀ (k : ℕ) (qh : Fin r → ℕ), A.QBound k qh := by
  induction A with
  | unitary U next ih => exact fun k qh => ih hr k qh
  | query next ih => exact fun k qh => ih hr (k + 1) qh
  | meas f cont ih => exact fun k qh o => ih o hr k qh
  | call msg cont ih => exact absurd hr (Nat.succ_ne_zero _)
  | done accept => exact fun _ _ => trivial

omit [Nonempty X₂] in
private lemma qBound_bind' {L : Type*} {r : ℕ} (F : Frag X₁ X₂ Y E L)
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

omit [Nonempty X₂] in
private lemma qBound_measList' {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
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

private lemma qBound_measAll' {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    (K : X₂ → ReproAdv X₁ X₂ Y E r) (k : ℕ) (qh : Fin r → ℕ)
    (hK : ∀ m, (K m).QBound k qh) : (measAll f K).QBound k qh :=
  qBound_measList' f K _ k qh hK (hK _) _

omit [Nonempty X₂] in
private lemma qBound_padCallsK (t : ReproAdv X₁ X₂ Y E 0) :
    ∀ (n : ℕ) (p : ℕ → X₂) (k : ℕ) (qh : Fin n → ℕ), (∀ j, k ≤ qh j) →
      (padCallsK p n t).QBound k qh
  | 0, _, k, qh, _ => qBound_zero' t rfl k qh
  | n + 1, p, k, qh, h =>
      ⟨h 0, fun _ _ => qBound_padCallsK t n (fun k => p (k + 1)) k (Fin.tail qh)
        fun j => h j.succ⟩

private lemma tail_add' (c : ℕ) {s : ℕ} :
    Fin.tail (fun j : Fin (s + 1) => c + (j : ℕ)) = fun j : Fin s => (c + 1) + (j : ℕ) := by
  funext j
  simp only [Fin.tail, Fin.val_succ]
  omega

private lemma tail_add_one' (c : ℕ) {s : ℕ} :
    Fin.tail (fun j : Fin (s + 1) => c + (j : ℕ) + 1) =
      fun j : Fin s => (c + 1) + (j : ℕ) + 1 := by
  funext j
  simp only [Fin.tail, Fin.val_succ]
  omega

private lemma countK_aux (B : ReductionK X₁ X₂ Y E) (hrb : ∀ x, (B.readBack x).QLe 1)
    {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ}, A.QLe q → k + q ≤ c → (reduceK B A).QBound k (fun j => c + j) := by
  induction A with
  | unitary U next ih => exact fun hA hc => ih hA hc
  | query next ih =>
      intro q k c hA hc
      exact ih hA.2 (by have := hA.1; omega)
  | meas f cont ih => exact fun hA hc o => ih o (hA o) hc
  | sign msg cont ih =>
      intro q k c hA hc
      refine ⟨by simp only [Fin.val_zero]; omega, fun d xx => ?_⟩
      rw [tail_add']
      exact qBound_bind' _ _ _ (hrb xx.1) fun y k' hk' =>
        ih xx.1.1 y (hA xx.1.1 y) (by omega)
  | out fmsg =>
      intro q k c _ hc
      exact qBound_measAll' _ _ _ _ fun m =>
        qBound_padCallsK _ _ _ _ _ fun j => by omega

private lemma countK_after_aux (B : ReductionK X₁ X₂ Y E) (hrb : ∀ x, (B.readBack x).QLe 1)
    (hver : ∀ m, (B.verify m).QLe 1) {s : ℕ} (A : SAdv X₁ X₂ Y E s) :
    ∀ {q k c : ℕ}, A.QLe q → k + q ≤ c →
      (reduceAfterK B A).QBound k (fun j => c + j + 1) := by
  induction A with
  | unitary U next ih => exact fun hA hc => ih hA hc
  | query next ih =>
      intro q k c hA hc
      exact ih hA.2 (by have := hA.1; omega)
  | meas f cont ih => exact fun hA hc o => ih o (hA o) hc
  | sign msg cont ih =>
      intro q k c hA hc
      refine ⟨by simp only [Fin.val_zero]; omega, fun d xx => ?_⟩
      rw [tail_add_one']
      exact qBound_bind' _ _ _ (hrb xx.1) fun y k' hk' =>
        ih xx.1.1 y (hA xx.1.1 y) (by omega)
  | out fmsg =>
      intro q k c _ hc
      exact qBound_measAll' _ _ _ _ fun m =>
        qBound_bind' _ _ _ (hver m) fun _ k' hk' =>
          qBound_padCallsK _ _ _ _ _ fun j => by omega

/-- **Remark `rem:padding`, the count, one input per added call.** If the adversary makes at
most `q` hash queries and each read-back at most one query, then before its `(j+1)`-th call the
reduction has issued at most `q + j` queries (the note's `q̂ⱼ ≤ q + j - 1`), on every path. -/
theorem paddingK_count (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) :
    (reduceK B A).QBound 0 (fun j => q + j) :=
  countK_aux B hrb A hA (by omega)

/-- **Remark `rem:padding`, the count, one input per added call, added calls after the
verification** (at most one query): `q + j + 1` (the note's `q̂ⱼ ≤ q + j`). -/
theorem paddingK_count_after (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1) :
    (reduceAfterK B A).QBound 0 (fun j => q + j + 1) :=
  countK_after_aux B hrb hver A hA (by omega)

variable [Nonempty X₁] [AddCommGroup Y]

/-- **Remark `rem:padding`, the bound, one input per added call.** For `e ∈ {1/2, 1}`,
`|Pr[Repro₀(B)]^e - Pr[Repro₁(B)]^e| ≤ 2 √((s q + s(s-1)/2)/|X₁|)`. -/
theorem paddingK_bound (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceK B A) init) -
        Real.sqrt (reproProb true (reduceK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceK B A) init - reproProb true (reduceK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := lem_repro (reduceK B A) (paddingK_count B A hA hrb) hinit
  have hsum := rem_padding (R := s) (qh := fun j => q + j) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s - 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-- **Remark `rem:padding`, the bound, one input per added call, added calls after the
verification.** For `e ∈ {1/2, 1}`,
`|Pr[Repro₀(B)]^e - Pr[Repro₁(B)]^e| ≤ 2 √((s q + s(s+1)/2)/|X₁|)`. -/
theorem paddingK_bound_after (B : ReductionK X₁ X₂ Y E) {s : ℕ} (A : SAdv X₁ X₂ Y E s) {q : ℕ}
    (hA : A.QLe q) (hrb : ∀ x, (B.readBack x).QLe 1) (hver : ∀ m, (B.verify m).QLe 1)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false (reduceAfterK B A) init) -
        Real.sqrt (reproProb true (reduceAfterK B A) init)| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) ∧
      |reproProb false (reduceAfterK B A) init - reproProb true (reduceAfterK B A) init| ≤
        2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) := by
  obtain ⟨h1, h2⟩ := lem_repro (reduceAfterK B A) (paddingK_count_after B A hA hrb hver) hinit
  have hsum := rem_padding_after (R := s) (qh := fun j => q + j + 1) (q := q) fun _ => le_rfl
  have hle : 2 * Real.sqrt ((∑ j : Fin s, ((q + j + 1 : ℕ) : ℝ)) / Fintype.card X₁) ≤
      2 * Real.sqrt ((s * q + s * (s + 1) / 2) / Fintype.card X₁) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (Nat.cast_nonneg _))) zero_le_two
  exact ⟨h1.trans hle, h2.trans hle⟩

/-! ### The order of the added calls -/

/-- The verification of a forgery with second input `m` reads the oracle only on `X₁ × {m}`
(the condition `Padding.Reduction.VerifiesAt`, for a `ReductionK`). -/
def ReductionK.VerifiesAt (B : ReductionK X₁ X₂ Y E) : Prop :=
  ∀ (b : Bool) (m : X₂) (H H' : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
    (∀ x₁, H (x₁, m) = H' (x₁, m)) →
      vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H ψ =
        vProbFrom b (reproDist X₁ X₂) ((B.verify m).bind (fun o => VAdv.done (fun _ => o))) H' ψ

omit [Nonempty X₂] in
/-- The condition is the same as for the one-input reduction. -/
theorem ReductionK.verifiesAt_ofReduction (B : Reduction X₁ X₂ Y E) :
    (ReductionK.ofReduction B).VerifiesAt ↔ B.VerifiesAt :=
  Iff.rfl

omit [Nonempty X₂] in
private lemma vProbFrom_zero' (b : Bool) {r : ℕ} (A : ReproAdv X₁ X₂ Y E r)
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
private lemma vProbFrom_bind_congr' (b : Bool) {L : Type*} {r r' : ℕ} (F : Frag X₁ X₂ Y E L)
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
private lemma vProbFrom_measList_congr' (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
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

private lemma vProbFrom_measAll_congr' (b : Bool) {r : ℕ} (f : Reg (X₁ × X₂) Y E → X₂)
    {K K' : X₂ → ReproAdv X₁ X₂ Y E r}
    (hK : ∀ m H ψ, vProbFrom b (reproDist X₁ X₂) (K m) H ψ =
      vProbFrom b (reproDist X₁ X₂) (K' m) H ψ)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (measAll f K) H ψ =
      vProbFrom b (reproDist X₁ X₂) (measAll f K') H ψ :=
  vProbFrom_measList_congr' b f hK (hK _) _ H ψ

omit [Nonempty X₂] in
/-- Added calls on the inputs `p 0, p 1, …` change nothing if what follows does not see the
reprogramming of points with second input `p k`, for any `k`. -/
private lemma vProbFrom_padCallsK (b : Bool) (T : ReproAdv X₁ X₂ Y E 0) :
    ∀ (n : ℕ) (p : ℕ → X₂),
      (∀ (k : ℕ) (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) (x₁ : X₁) (y' : Y),
        vProbFrom b (reproDist X₁ X₂) T (if b then Function.update H (x₁, p k) y' else H) ψ =
          vProbFrom b (reproDist X₁ X₂) T H ψ) →
      ∀ (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ),
        vProbFrom b (reproDist X₁ X₂) (padCallsK p n T) H ψ =
          vProbFrom b (reproDist X₁ X₂) T H ψ
  | 0, _, _, _, _ => rfl
  | n + 1, p, hT, H, ψ => by
      have ih := vProbFrom_padCallsK b T n (fun k => p (k + 1)) fun k => hT (k + 1)
      simp only [padCallsK, vProbFrom, ih]
      rw [Finset.sum_eq_single (p 0)]
      · have hp : projMsg (fun _ => p 0) (p 0) ψ = ψ := funext fun r => by simp [projMsg]
        rw [hp]
        have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hxx : ∀ xx : (X₁ × X₂) × Unit, (reproDist X₁ X₂).p (p 0) xx *
            ((Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y, vProbFrom b (reproDist X₁ X₂) T
              (if b then Function.update H xx.1 y' else H) ψ) =
            (reproDist X₁ X₂).p (p 0) xx * vProbFrom b (reproDist X₁ X₂) T H ψ := by
          rintro ⟨⟨x₁, x₂⟩, u⟩
          by_cases h : x₂ = p 0
          · subst h
            simp only [hT 0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [inv_mul_cancel_left₀ hY]
          · simp [reproDist, h]
        rw [Finset.sum_congr rfl fun xx _ => hxx xx, ← Finset.sum_mul, (reproDist X₁ X₂).sum_p,
          one_mul]
      · intro d _ hd
        have hp : projMsg (fun _ => p 0) d ψ = 0 :=
          funext fun r => by simp [projMsg, Ne.symm hd]
        simp [hp, vProbFrom_zero']
      · simp

private lemma orderK_aux (B : ReductionK X₁ X₂ Y E) (hver : B.VerifiesAt)
    (hpad : ∀ m k, B.pad m k ≠ m) (b : Bool) {s : ℕ} (A : SAdv X₁ X₂ Y E s)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    vProbFrom b (reproDist X₁ X₂) (reduceK B A) H ψ =
      vProbFrom b (reproDist X₁ X₂) (reduceAfterK B A) H ψ := by
  induction A generalizing H ψ with
  | unitary U next ih => exact ih _ _
  | query next ih => exact ih _ _
  | meas f cont ih => exact Finset.sum_congr rfl fun o _ => ih o _ _
  | sign msg cont ih =>
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun xx _ => ?_
      congr 2
      exact Finset.sum_congr rfl fun y' _ =>
        vProbFrom_bind_congr' b _ (fun y H ψ => ih xx.1.1 y H ψ) _ _
  | @out s fmsg =>
      refine vProbFrom_measAll_congr' b fmsg (fun m H ψ => ?_) H ψ
      rw [vProbFrom_padCallsK b _ s (B.pad m) ?_]
      · refine vProbFrom_bind_congr' b (B.verify m) ?_ H ψ
        intro o H ψ
        exact (vProbFrom_padCallsK b _ s (B.pad m) (fun _ _ _ _ _ => rfl) H ψ).symm
      · intro k H ψ x₁ y'
        cases b
        · rfl
        · refine hver true m _ H ψ fun x₁' => ?_
          simp only [↓reduceIte]
          rw [Function.update_of_ne]
          intro h
          exact hpad m k (congrArg Prod.snd h).symm

/-- **Remark `rem:padding`, the order of the added calls, one input per added call.** If every
added call is on a second input different from that of the verification (`pad m k ≠ m` for all
`k`) and the verification reads the oracle only there, making the added calls right before the
verification gives the same output probability as making them after it, in both experiments. -/
theorem paddingK_order (B : ReductionK X₁ X₂ Y E) (hver : B.VerifiesAt)
    (hpad : ∀ m k, B.pad m k ≠ m) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    reproProb b (reduceK B A) init = reproProb b (reduceAfterK B A) init := by
  unfold Repro.reproProb vProb
  congr 1
  exact Finset.sum_congr rfl fun H _ => orderK_aux B hver hpad b A H init

/-- The special case: `Padding.padding_order` for the one-input reduction, recovered from
`paddingK_order` through `reduceK_ofReduction` and `reduceAfterK_ofReduction`. -/
theorem padding_order_of_paddingK (B : Reduction X₁ X₂ Y E) (hver : B.VerifiesAt)
    (hpad : ∀ m, B.pad m ≠ m) {s : ℕ} (A : SAdv X₁ X₂ Y E s) (b : Bool)
    (init : Reg (X₁ × X₂) Y E → ℂ) :
    reproProb b (reduce B A) init = reproProb b (reduceAfter B A) init := by
  rw [← reduceK_ofReduction, ← reduceAfterK_ofReduction]
  exact paddingK_order _ ((ReductionK.verifiesAt_ofReduction B).2 hver) (fun m _ => hpad m) A b
    init

end PaddingK

end ShrincsSecurity.ReproNote.Complete
