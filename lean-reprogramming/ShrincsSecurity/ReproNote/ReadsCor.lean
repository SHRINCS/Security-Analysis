module

public import ShrincsSecurity.ReproNote.Reads

/-!
# Reprogramming note, Section 6: consequences for reductions, and the remarks

Source: `Reprogramming-note/paper/sections/reads.tex`, version of 2026-12-08 14:52 (RED;
statements re-audited against the text of 17:44).

* **Corollary `cor:reads-distinct`** (`kBound_of_distinct`, `cor_reads_distinct`): if on every
  path at most `q` queries precede every call and the inputs of the calls are pairwise distinct,
  then `k_j ≤ q` and the bounds of `lem:repro-reads` hold with `∑ⱼ q̂ⱼ = R q`.
* **Corollary `cor:reads-attempts`** (`kBound_of_attempts`, `cor_reads_attempts`,
  `sum_min_attempts`): if at most `q` queries precede every call and every input is used by at
  most `t` calls, then `k_j ≤ q + min(t - 1, j - 1)`, and for `R = s t` (`s ≥ 1`)
  `∑ⱼ (q + min(t - 1, j - 1)) = s t q + (2s - 1) t (t - 1)/2`.
* **Remark `rem:reads-tight`** (`collide`, `tight_prob_one`, `tight_prob_zero`,
  `tight_prob_distinct`, `tight_S_ge`, `tight_S_le`, `tight_numbers`): the algorithm that makes `R`
  calls on one input and no query and outputs `1` iff two returned values are equal has
  `Pr[Repro₁^ret] = 1 - P(|Y|, R)` and `Pr[Repro₀^ret] = 1 - P(|X₁|, R) P(|Y|, R)`, with
  `P(N, R) = ∏_{i<R} (1 - i/N)`; every `S` for which the additive bound of `lem:repro-reads` holds
  is at least `R(R-1)/16 (1 - R(R-1)/(4|X₁|) - 2|X₁|/|Y|)`, and the smallest is at most
  `R(R-1)/16`; for `|X₁| = 2¹²⁸`, `|Y| = 2²⁵⁶`, `R ∈ {2, 2⁴, 2⁸}` it is within a factor
  `1 - 2⁻¹⁰⁰` of `R(R-1)/16`; with pairwise distinct inputs both probabilities are
  `1 - P(|Y|, R)`.
* **Remark `rem:reads-example`** (`example_*`): the numbers for `|X₁| = 2¹²⁸` and `L = 2^d`
  calls.

The reduction-level parts of `cor:reads-distinct` are in `ReproNote/ReadsPadding.lean`; the `e = 1`
sentence of `rem:reads-tight`, the arithmetic after `cor:reads-attempts` and `rem:reads-limits`
are in `ReproNote/Remarks.lean`.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.ReadsCor

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Reads

variable {X₁ X₂ Y E : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- On every path, with `k` queries issued so far, at most `q` queries precede every call. -/
def _root_.ShrincsSecurity.ReproNote.Reads.RAdv.QBefore : ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → ℕ → ℕ → Prop
  | _, .unitary _ next, k, q => next.QBefore k q
  | _, .query next, k, q => next.QBefore (k + 1) q
  | _, .meas _ cont, k, q => ∀ o, (cont o).QBefore k q
  | _, .call msg cont, k, q => k ≤ q ∧ ∀ ρ x₁ y, (cont (msg ρ) x₁ y).QBefore k q
  | _, .done _, _, _ => True

/-- On every path, the input of every call satisfies `ok` given the inputs `prev` of the earlier
calls. -/
def _root_.ShrincsSecurity.ReproNote.Reads.RAdv.InputsOK (ok : List X₂ → X₂ → Prop) :
    ∀ {r : ℕ}, RAdv X₁ X₂ Y E r → List X₂ → Prop
  | _, .unitary _ next, prev => next.InputsOK ok prev
  | _, .query next, prev => next.InputsOK ok prev
  | _, .meas _ cont, prev => ∀ o, (cont o).InputsOK ok prev
  | _, .call msg cont, prev =>
      ∀ ρ, ok prev (msg ρ) ∧ ∀ x₁ y, (cont (msg ρ) x₁ y).InputsOK ok (msg ρ :: prev)
  | _, .done _, _ => True

variable [AddCommGroup Y] {R : ℕ}

/-! ## Corollary `cor:reads-distinct` -/

omit [AddCommGroup Y] in
/-- With pairwise distinct inputs, `k_j ≤ q`. -/
theorem kBound_of_distinct (A : RAdv X₁ X₂ Y E R) {q : ℕ} (hq : A.QBefore 0 q)
    (hd : A.InputsOK (fun prev d => d ∉ prev) []) :
    A.KBound 0 [] (fun _ => q) := by
  suffices h : ∀ {r : ℕ} (B : RAdv X₁ X₂ Y E r) (k : ℕ) (prev : List X₂), B.QBefore k q →
      B.InputsOK (fun prev d => d ∉ prev) prev → B.KBound k prev (fun _ => q) from h A 0 [] hq hd
  intro r B
  induction B with
  | unitary U next ih => exact fun k prev h1 h2 => ih k prev h1 h2
  | query next ih => exact fun k prev h1 h2 => ih (k + 1) prev h1 h2
  | meas f cont ih => exact fun k prev h1 h2 o => ih o k prev (h1 o) (h2 o)
  | call msg cont ih =>
    intro k prev h1 h2 ρ
    refine ⟨?_, fun x₁ y => ih _ _ _ k _ (h1.2 ρ x₁ y) ((h2 ρ).2 x₁ y)⟩
    rw [List.count_eq_zero.2 (h2 ρ).1]
    simpa using h1.1
  | done accept => exact fun _ _ _ _ => trivial

/-- **Corollary `cor:reads-distinct`.** If at most `q` queries precede every call and the inputs of
the calls are pairwise distinct (on every path), then for `e ∈ {1/2, 1}`
`|Pr[Repro₀^ret]^e - Pr[Repro₁^ret]^e| ≤ 2 √(R q / |X₁|)`, and
`Pr[Repro₀^ret] ≤ 2 Pr[Repro₁^ret] + 8 R q / |X₁|`, also with the experiments exchanged. -/
theorem cor_reads_distinct [Nonempty X₁] [Nonempty X₂] (A : RAdv X₁ X₂ Y E R) {q : ℕ}
    (hq : A.QBefore 0 q) (hd : A.InputsOK (fun prev d => d ∉ prev) [])
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt (R * q / Fintype.card X₁)) ∧
    retProb false A init ≤ 2 * retProb true A init + 8 * (R * q / Fintype.card X₁) ∧
      retProb true A init ≤ 2 * retProb false A init + 8 * (R * q / Fintype.card X₁) := by
  have h := lem_repro_reads A (kBound_of_distinct A hq hd) hinit
  have hs : (∑ _j : Fin R, ((q : ℕ) : ℝ)) = R * q := by simp
  rw [hs] at h
  exact h

/-! ## Corollary `cor:reads-attempts` -/

omit [AddCommGroup Y] in
/-- If every input is used by at most `t` calls, then `k_j ≤ q + min(t - 1, j - 1)` (here `j` is
`0`-indexed: `q + min (t - 1) j`). -/
theorem kBound_of_attempts (A : RAdv X₁ X₂ Y E R) {q t : ℕ} (hq : A.QBefore 0 q)
    (ht : A.InputsOK (fun prev d => prev.count d < t) []) :
    A.KBound 0 [] (fun j => q + min (t - 1) j) := by
  suffices h : ∀ {r : ℕ} (B : RAdv X₁ X₂ Y E r) (k : ℕ) (prev : List X₂), B.QBefore k q →
      B.InputsOK (fun prev d => prev.count d < t) prev →
      B.KBound k prev (fun j => q + min (t - 1) (prev.length + j)) by
    simpa using h A 0 [] hq ht
  intro r B
  induction B with
  | unitary U next ih => exact fun k prev h1 h2 => ih k prev h1 h2
  | query next ih => exact fun k prev h1 h2 => ih (k + 1) prev h1 h2
  | meas f cont ih => exact fun k prev h1 h2 o => ih o k prev (h1 o) (h2 o)
  | call msg cont ih =>
    intro k prev h1 h2 ρ
    refine ⟨?_, fun x₁ y => ?_⟩
    · have h3 := (h2 ρ).1
      have h4 := List.count_le_length (a := msg ρ) (l := prev)
      have h5 := h1.1
      simp only [Fin.val_zero, add_zero]
      omega
    · have h6 := ih _ _ _ k _ (h1.2 ρ x₁ y) ((h2 ρ).2 x₁ y)
      convert h6 using 1
      funext j
      simp only [Fin.tail, Fin.val_succ, List.length_cons]
      omega
  | done accept => exact fun _ _ _ _ => trivial

/-- `∑_{j ∈ [st]} min(t - 1, j - 1) = (2s - 1) t (t - 1) / 2` for `s ≥ 1`. -/
theorem sum_min_attempts {s t : ℕ} (hs : 1 ≤ s) :
    (∑ j : Fin (s * t), (min (t - 1) (j : ℕ) : ℝ)) = (2 * s - 1) * t * (t - 1) / 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hc : ∀ j : ℕ, min ((t : ℝ) - 1) (j : ℝ) = ((min (t - 1) j : ℕ) : ℝ) := by
    intro j
    rw [Nat.cast_min, Nat.cast_sub ht, Nat.cast_one]
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((min (t - 1) j : ℕ) : ℝ))]
  clear hc
  induction s, hs using Nat.le_induction with
  | base =>
    rw [one_mul]
    have h1 : ∀ n, n ≤ t → (∑ j ∈ range n, ((min (t - 1) j : ℕ) : ℝ)) = n * (n - 1) / 2 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih (by omega), min_eq_right (by omega)]
        push_cast
        ring
    rw [h1 t le_rfl]
    ring
  | succ s hs ih =>
    rw [add_mul, one_mul, sum_range_add, ih]
    have h2 : ∀ j ∈ range t, ((min (t - 1) (s * t + j) : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      intro j _
      rw [min_eq_left]
      have : t ≤ s * t := Nat.le_mul_of_pos_left t hs
      omega
    rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub ht]
    push_cast
    ring

/-- **Corollary `cor:reads-attempts`.** With `R = s t`, at most `q` queries before every call and
every input used by at most `t` calls, the bounds of `lem:repro-reads` hold with
`∑ⱼ q̂ⱼ = s t q + (2s - 1) t (t - 1)/2`. -/
theorem cor_reads_attempts [Nonempty X₁] [Nonempty X₂] {s t : ℕ} (hs : 1 ≤ s)
    (A : RAdv X₁ X₂ Y E (s * t)) {q : ℕ} (hq : A.QBefore 0 q)
    (ht : A.InputsOK (fun prev d => prev.count d < t) [])
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    (|Real.sqrt (retProb false A init) - Real.sqrt (retProb true A init)| ≤
        2 * Real.sqrt ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) ∧
      |retProb false A init - retProb true A init| ≤
        2 * Real.sqrt ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁)) ∧
    retProb false A init ≤ 2 * retProb true A init +
        8 * ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) ∧
      retProb true A init ≤ 2 * retProb false A init +
        8 * ((s * t * q + (2 * s - 1) * t * (t - 1) / 2) / Fintype.card X₁) := by
  have h := lem_repro_reads A (kBound_of_attempts A hq ht) hinit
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

/-! ## Remark `rem:reads-tight` -/

/-- `P(N, R) = ∏_{i < R} (1 - i/N)`. -/
noncomputable def noColl (N R : ℕ) : ℝ := ∏ i ∈ range R, (1 - (i : ℝ) / N)

/-- `n` calls on the inputs `xs n-1, …, xs 0` (the call with `k` calls still after it on `xs k`),
no query; output `1` iff two returned values (collected in `ys`) are equal. -/
def collide (xs : ℕ → X₂) : (n : ℕ) → List Y → RAdv X₁ X₂ Y E n
  | 0, ys => .done (fun _ => !decide ys.Nodup)
  | n + 1, ys => .call (fun _ => xs n) (fun _ _ y => collide xs n (y :: ys))

omit [AddCommGroup Y] in
/-- With all calls on one input, `k_j = j - 1`: the count `R(R-1)/2`. -/
theorem collide_kBound (x₂ : X₂) :
    (collide (X₁ := X₁) (E := E) (fun _ => x₂) R ([] : List Y)).KBound 0 [] (fun j => j) := by
  suffices h : ∀ (n m : ℕ) (ys : List Y), (collide (X₁ := X₁) (E := E) (fun _ => x₂) n ys).KBound
      0 (List.replicate m x₂) (fun j => m + j) by
    simpa using h R 0 []
  intro n
  induction n with
  | zero => intro m ys; trivial
  | succ n ih =>
    intro m ys ρ
    refine ⟨by simp, fun x₁ y => ?_⟩
    have h := ih (m + 1) (y :: ys)
    rw [List.replicate_succ] at h
    convert h using 1
    funext j
    simp only [Fin.tail, Fin.val_succ]
    omega

/-! ### The probabilities of `collide` -/

/-- Probability that no two returned values of `collide xs n` (and `ys`) are equal, from the
current oracle `H`: the recursion of `retProbFrom` with the state factored out. -/
private noncomputable def pc (b : Bool) (xs : ℕ → X₂) : ℕ → List Y → (X₁ × X₂ → Y) → ℝ
  | 0, ys, _ => if ys.Nodup then 1 else 0
  | n + 1, ys, H => (Fintype.card X₁ : ℝ)⁻¹ * ∑ x₁ : X₁, (Fintype.card Y : ℝ)⁻¹ * ∑ y' : Y,
      pc b xs n ((if b then Function.update H (x₁, xs n) y' else H) (x₁, xs n) :: ys)
        (if b then Function.update H (x₁, xs n) y' else H)

/-- `∏_{i<n} (1 - (m + i)/N)`. -/
private noncomputable def fall (N m n : ℕ) : ℝ := ∏ i ∈ range n, (1 - ((m : ℝ) + i) / N)

private lemma fall_succ (N m n : ℕ) :
    fall N m (n + 1) = (1 - (m : ℝ) / N) * fall N (m + 1) n := by
  unfold fall
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun i _ => ?_
    push_cast
    ring_nf

private lemma fall_zero_left (N n : ℕ) : fall N 0 n = noColl N n := by
  simp [fall, noColl]

omit [DecidableEq X₁] [DecidableEq Y] [DecidableEq E] [AddCommGroup Y] in
private lemma normSq_projMsg_const (x d : X₂) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    normSq (projMsg (fun _ => x) d ψ) = if x = d then normSq ψ else 0 := by
  unfold projMsg normSq
  split_ifs <;> simp

private lemma avg_mul_one_sub {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a, c * (1 - f a) =
      c * (1 - (Fintype.card α : ℝ)⁻¹ * ∑ a, f a) := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

private lemma retProbFrom_collide [Nonempty X₁] (b : Bool) (xs : ℕ → X₂) (n : ℕ) (ys : List Y)
    (H : X₁ × X₂ → Y) (ψ : Reg (X₁ × X₂) Y E → ℂ) :
    retProbFrom b (collide (X₁ := X₁) (E := E) xs n ys) H ψ =
      normSq ψ * (1 - pc b xs n ys H) := by
  induction n generalizing ys H ψ with
  | zero =>
    simp only [collide, retProbFrom, pc, normSq]
    by_cases h : ys.Nodup <;> simp [h]
  | succ n ih =>
    simp only [collide, retProbFrom, ih, normSq_projMsg_const]
    rw [sum_eq_single (xs n) (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
    simp only [ite_true, avg_mul_one_sub]
    rw [pc]

omit [Fintype X₂] [AddCommGroup Y] in
private lemma pc_not_nodup (b : Bool) (xs : ℕ → X₂) (n : ℕ) {ys : List Y} (hys : ¬ ys.Nodup)
    (H : X₁ × X₂ → Y) : pc b xs n ys H = 0 := by
  induction n generalizing ys H with
  | zero => simp [pc, hys]
  | succ n ih =>
    rw [pc]
    simp [ih (fun h => hys (List.nodup_cons.1 h).2)]

private lemma sum_cons_nodup {α : Type*} [Fintype α] [DecidableEq α] (l : List α) (c : ℝ) :
    ∑ y : α, (if (y :: l).Nodup then c else 0) =
      if l.Nodup then ((Fintype.card α : ℝ) - l.length) * c else 0 := by
  by_cases hl : l.Nodup
  · simp only [List.nodup_cons, hl, and_true, ite_true]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    congr 1
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun y => y ∈ l)
    have h2 : (univ.filter (fun y => y ∈ l)) = l.toFinset := by ext; simp
    rw [h2, List.toFinset_card_of_nodup hl, card_univ] at h1
    have h3 : (l.length : ℝ) + (univ.filter (fun y => y ∉ l)).card = Fintype.card α := by
      exact_mod_cast h1
    linarith
  · simp [List.nodup_cons, hl]

omit [Fintype X₂] in
/-- Game `1`: the returned values are fresh uniform values. -/
private lemma pc_true [Nonempty X₁] (xs : ℕ → X₂) (n : ℕ) (ys : List Y) (H : X₁ × X₂ → Y) :
    pc true xs n ys H = if ys.Nodup then fall (Fintype.card Y) ys.length n else 0 := by
  induction n generalizing ys H with
  | zero => simp [pc, fall]
  | succ n ih =>
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : (Fintype.card X₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [pc]
    simp only [ite_true, Function.update_self, ih, List.length_cons, sum_cons_nodup]
    simp only [sum_const, card_univ, nsmul_eq_mul, fall_succ]
    split_ifs
    · field_simp
    · simp

omit [DecidableEq Y] in
/-- Shifting the oracle at one point: if `F y` does not depend on the value at `p`, then the value
at `p` can be replaced by an independent uniform value. -/
private lemma sum_shift {X : Type*} [Fintype X] [DecidableEq X] (p : X) (F : Y → (X → Y) → ℝ)
    (hF : ∀ y z H, F y (H + Pi.single p z) = F y H) :
    (Fintype.card Y : ℝ) * ∑ H : X → Y, F (H p) H = ∑ H : X → Y, ∑ y, F y H := by
  have h1 : ∀ z, ∑ H : X → Y, F (H p) H = ∑ H : X → Y, F (H p + z) H := fun z => by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single p z))]
    simp [hF]
  calc (Fintype.card Y : ℝ) * ∑ H : X → Y, F (H p) H = ∑ _z : Y, ∑ H : X → Y, F (H p) H := by
        simp
    _ = ∑ z : Y, ∑ H : X → Y, F (H p + z) H := sum_congr rfl fun z _ => h1 z
    _ = ∑ H : X → Y, ∑ z, F (H p + z) H := sum_comm
    _ = ∑ H : X → Y, ∑ y, F y H :=
        sum_congr rfl fun H _ => Equiv.sum_comp (Equiv.addLeft (H p)) (fun y => F y H)

private lemma retProb_collide [Nonempty X₁] (b : Bool) (xs : ℕ → X₂) (n : ℕ)
    {init : Reg (X₁ × X₂) Y E → ℂ} (hinit : normSq init = 1) :
    retProb b (collide xs n []) init =
      1 - (Fintype.card (X₁ × X₂ → Y) : ℝ)⁻¹ * ∑ H : X₁ × X₂ → Y, pc b xs n [] H := by
  unfold retProb
  simp only [retProbFrom_collide, hinit]
  rw [avg_mul_one_sub, one_mul]

omit [Fintype X₂] [AddCommGroup Y] in
/-- In game `0` the oracle is never changed, so only its values on the inputs of the calls
matter. -/
private lemma pc_false_congr (xs : ℕ → X₂) (n : ℕ) (ys : List Y) (H H' : X₁ × X₂ → Y)
    (h : ∀ i < n, ∀ x₁, H (x₁, xs i) = H' (x₁, xs i)) :
    pc false xs n ys H = pc false xs n ys H' := by
  induction n generalizing ys with
  | zero => simp [pc]
  | succ n ih =>
    simp only [pc, Bool.false_eq_true, ite_false]
    refine congrArg _ (sum_congr rfl fun x₁ _ => congrArg _ (sum_congr rfl fun y' _ => ?_))
    rw [h n (by omega) x₁, ih _ fun i hi => h i (by omega)]

/-- Game `0` with pairwise distinct inputs: the returned values are fresh uniform values. -/
private lemma sum_pc_false_inj [Nonempty X₁] (xs : ℕ → X₂) (n : ℕ)
    (hxs : Set.InjOn xs (Set.Iio n)) (ys : List Y) :
    ∑ H : X₁ × X₂ → Y, pc false xs n ys H = (Fintype.card (X₁ × X₂ → Y) : ℝ) *
      (if ys.Nodup then fall (Fintype.card Y) ys.length n else 0) := by
  induction n generalizing ys with
  | zero => split_ifs with h <;> simp [pc, fall, h]
  | succ n ih =>
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : (Fintype.card X₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hinj : Set.InjOn xs (Set.Iio n) := hxs.mono (Set.Iio_subset_Iio (Nat.le_succ n))
    have hne : ∀ i < n, xs i ≠ xs n := fun i hi h => by
      have := hxs (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
      omega
    have key : ∀ x₁ : X₁, (Fintype.card Y : ℝ) *
        ∑ H : X₁ × X₂ → Y, pc false xs n (H (x₁, xs n) :: ys) H =
        (Fintype.card (X₁ × X₂ → Y) : ℝ) * (if ys.Nodup then
          ((Fintype.card Y : ℝ) - ys.length) * fall (Fintype.card Y) (ys.length + 1) n else 0) := by
      intro x₁
      rw [sum_shift (x₁, xs n) (fun y H => pc false xs n (y :: ys) H) ?_, sum_comm]
      · simp only [ih hinj, ← mul_sum, List.length_cons, sum_cons_nodup]
      · intro y z H
        refine pc_false_congr xs n _ _ _ fun i hi x => ?_
        simp [hne i hi]
    have key' : ∀ x₁ : X₁, ∑ H : X₁ × X₂ → Y, pc false xs n (H (x₁, xs n) :: ys) H =
        (Fintype.card Y : ℝ)⁻¹ * ((Fintype.card (X₁ × X₂ → Y) : ℝ) * (if ys.Nodup then
          ((Fintype.card Y : ℝ) - ys.length) * fall (Fintype.card Y) (ys.length + 1) n else 0)) :=
      fun x₁ => by rw [← key x₁, inv_mul_cancel_left₀ hY]
    simp only [pc, Bool.false_eq_true, ite_false, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hY]
    rw [← mul_sum, sum_comm]
    simp only [key', sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hX, fall_succ]
    split_ifs
    · field_simp
    · simp

/-- The values of a uniform oracle at distinct points are distinct with probability
`P(|Y|, m)`. -/
private lemma sum_nodup_map (x₂ : X₂) (xl : List X₁) (hxl : xl.Nodup) :
    ∑ H : X₁ × X₂ → Y, (if (xl.map (fun a => H (a, x₂))).Nodup then (1 : ℝ) else 0) =
      (Fintype.card (X₁ × X₂ → Y) : ℝ) * noColl (Fintype.card Y) xl.length := by
  induction xl with
  | nil => simp [noColl]
  | cons a xl ih =>
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have ha := (List.nodup_cons.1 hxl).1
    have h := sum_shift (a, x₂)
      (fun (y : Y) (H : X₁ × X₂ → Y) =>
        if (y :: xl.map (fun b => H (b, x₂))).Nodup then (1 : ℝ) else 0) ?_
    · simp only [sum_cons_nodup, List.length_map] at h
      have e : ∀ H : X₁ × X₂ → Y, (if (xl.map (fun b => H (b, x₂))).Nodup then
          ((Fintype.card Y : ℝ) - xl.length) * 1 else 0) = ((Fintype.card Y : ℝ) - xl.length) *
          (if (xl.map (fun b => H (b, x₂))).Nodup then 1 else 0) := fun H => by
        split_ifs <;> simp
      simp only [e, ← mul_sum, ih (List.nodup_cons.1 hxl).2] at h
      simp only [List.map_cons, List.length_cons]
      have hs : noColl (Fintype.card Y) (xl.length + 1) = noColl (Fintype.card Y) xl.length *
          (1 - (xl.length : ℝ) / Fintype.card Y) := prod_range_succ _ _
      rw [← inv_mul_cancel_left₀ hY (∑ H : X₁ × X₂ → Y, _), h, hs]
      field_simp
    · intro y z H
      have : xl.map (fun b => (H + Pi.single (a, x₂) z : X₁ × X₂ → Y) (b, x₂)) =
          xl.map (fun b => H (b, x₂)) :=
        List.map_congr_left fun b hb => by
          have hab : b ≠ a := fun h => ha (h ▸ hb)
          simp [hab]
      simp only [this]

/-- Game `0` with all calls on one input `x₂`: the returned values are those of the oracle at
uniform points `x₁`. -/
private lemma sum_pc_false_const [Nonempty X₁] (x₂ : X₂) (n : ℕ) (xl : List X₁) (hxl : xl.Nodup) :
    ∑ H : X₁ × X₂ → Y, pc false (fun _ => x₂) n (xl.map (fun a => H (a, x₂))) H =
      (Fintype.card (X₁ × X₂ → Y) : ℝ) *
        (noColl (Fintype.card Y) (xl.length + n) * fall (Fintype.card X₁) xl.length n) := by
  induction n generalizing xl with
  | zero =>
    simp only [pc, fall, prod_range_zero, mul_one, add_zero]
    exact sum_nodup_map x₂ xl hxl
  | succ n ih =>
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : (Fintype.card X₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [pc, Bool.false_eq_true, ite_false, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hY]
    rw [← mul_sum, sum_comm]
    have key : ∀ x : X₁, ∑ H : X₁ × X₂ → Y,
        pc false (fun _ => x₂) n (H (x, x₂) :: xl.map (fun a => H (a, x₂))) H =
        if (x :: xl).Nodup then (Fintype.card (X₁ × X₂ → Y) : ℝ) *
          (noColl (Fintype.card Y) (xl.length + 1 + n) *
            fall (Fintype.card X₁) (xl.length + 1) n) else 0 := by
      intro x
      split_ifs with hx
      · simpa using ih (x :: xl) hx
      · refine sum_eq_zero fun H _ => pc_not_nodup _ _ _ (fun h => hx ?_) _
        exact List.Nodup.of_map (fun a => H (a, x₂)) h
    simp only [key, sum_cons_nodup, hxl, ite_true, fall_succ]
    rw [show xl.length + (n + 1) = xl.length + 1 + n by omega]
    field_simp

/-- **`rem:reads-tight`, `Repro₁^ret`.** The returned values are independent and uniform:
`Pr = 1 - P(|Y|, R)`. -/
theorem tight_prob_one [Nonempty X₁] [Nonempty X₂] (x₂ : X₂) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    retProb true (collide (fun _ => x₂) R []) init = 1 - noColl (Fintype.card Y) R := by
  rw [retProb_collide true _ R hinit]
  simp only [pc_true, List.nodup_nil, ite_true, List.length_nil, fall_zero_left, sum_const,
    card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- **`rem:reads-tight`, `Repro₀^ret`.** The returned values are those of `O₀` at uniform points:
`Pr = 1 - P(|X₁|, R) P(|Y|, R)`. -/
theorem tight_prob_zero [Nonempty X₁] [Nonempty X₂] (x₂ : X₂) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    retProb false (collide (fun _ => x₂) R []) init =
      1 - noColl (Fintype.card X₁) R * noColl (Fintype.card Y) R := by
  rw [retProb_collide false _ R hinit]
  have h := sum_pc_false_const (X₁ := X₁) (Y := Y) x₂ R [] List.nodup_nil
  simp only [List.map_nil, List.length_nil, zero_add, fall_zero_left] at h
  rw [h, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero), mul_comm]

/-- **`rem:reads-tight`, distinct inputs.** With pairwise distinct inputs both probabilities are
`1 - P(|Y|, R)`. -/
theorem tight_prob_distinct [Nonempty X₁] [Nonempty X₂] {xs : ℕ → X₂}
    (hxs : Set.InjOn xs (Set.Iio R)) (b : Bool) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) :
    retProb b (collide xs R []) init = 1 - noColl (Fintype.card Y) R := by
  rw [retProb_collide b _ R hinit]
  cases b
  · rw [sum_pc_false_inj xs R hxs, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
    simp only [List.nodup_nil, ite_true, List.length_nil, fall_zero_left]
  · simp only [pc_true, List.nodup_nil, ite_true, List.length_nil, fall_zero_left, sum_const,
      card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

private lemma noColl_succ (N R : ℕ) : noColl N (R + 1) = noColl N R * (1 - (R : ℝ) / N) :=
  prod_range_succ _ _

private lemma noColl_eq_zero {N R : ℕ} (hN : 0 < N) (h : N < R) : noColl N R = 0 := by
  refine prod_eq_zero (i := N) (mem_range.2 h) ?_
  rw [div_self (by exact_mod_cast hN.ne'), sub_self]

private lemma noColl_mem {N : ℕ} (hN : 0 < N) (R : ℕ) : 0 ≤ noColl N R ∧ noColl N R ≤ 1 := by
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      rw [noColl_succ]
      constructor <;> nlinarith [ih.1, ih.2]
    · rw [noColl_eq_zero hN (by omega)]
      norm_num

/-- `1 - P(N, R) ≤ R(R-1)/(2N)` (union bound). -/
private lemma noColl_ge {N : ℕ} (hN : 0 < N) (R : ℕ) :
    1 - (R : ℝ) * (R - 1) / (2 * N) ≤ noColl N R := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      have hσ : 0 ≤ (R : ℝ) * (R - 1) / (2 * N) := by
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ R := by exact_mod_cast h0
          apply div_nonneg <;> nlinarith
      have he : ((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) =
          (R : ℝ) * (R - 1) / (2 * N) + R / N := by
        field_simp
        push_cast
        ring
      rw [noColl_succ, he]
      nlinarith [(noColl_mem hN R).2]
    · rw [noColl_eq_zero hN (by omega), sub_nonpos, le_div_iff₀ (by positivity)]
      have : (N : ℝ) ≤ R := by exact_mod_cast h
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      nlinarith

/-- `P(N, R) ≤ 1 - σ + σ²/2` with `σ = R(R-1)/(2N)` (second Bonferroni inequality). -/
private lemma noColl_le {N : ℕ} (hN : 0 < N) (R : ℕ) :
    noColl N R ≤ 1 - (R : ℝ) * (R - 1) / (2 * N) + ((R : ℝ) * (R - 1) / (2 * N)) ^ 2 / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction R with
  | zero => simp [noColl]
  | succ R ih =>
    rcases lt_or_ge R N with h | h
    · have h1 : (R : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h.le)
      have h2 : 0 ≤ (R : ℝ) / N := by positivity
      have hσ : 0 ≤ (R : ℝ) * (R - 1) / (2 * N) := by
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ R := by exact_mod_cast h0
          apply div_nonneg <;> nlinarith
      have he : ((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) =
          (R : ℝ) * (R - 1) / (2 * N) + R / N := by
        field_simp
        push_cast
        ring
      rw [noColl_succ, he]
      set S := (R : ℝ) * (R - 1) / (2 * N)
      set x := (R : ℝ) / N
      have h3 : noColl N R * (1 - x) ≤ (1 - S + S ^ 2 / 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hσ hσ) h2]
    · rw [noColl_eq_zero hN (by omega)]
      nlinarith [sq_nonneg (((R + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) - 1) / (2 * N) - 1)]

/-- **`rem:reads-tight`, the lower bound on `S`.** For `N₁ = |X₁|`, `N_Y = |Y|`:
`N₁ (p₀ - 2 p₁) / 8 ≥ R(R-1)/16 (1 - R(R-1)/(4 N₁) - 2 N₁/N_Y)` for the probabilities of
`tight_prob_one`, `tight_prob_zero`. -/
theorem tight_S_ge {N₁ NY : ℕ} (h₁ : 0 < N₁) (hY : 0 < NY) (R : ℕ) :
    (R * (R - 1) / 16 : ℝ) * (1 - R * (R - 1) / (4 * N₁) - 2 * N₁ / NY) ≤
      N₁ * ((1 - noColl N₁ R * noColl NY R) - 2 * (1 - noColl NY R)) / 8 := by
  have hN₁ : (0 : ℝ) < N₁ := by exact_mod_cast h₁
  have hNY : (0 : ℝ) < NY := by exact_mod_cast hY
  have h1 := noColl_le h₁ R
  have h2 := noColl_ge hY R
  have h3 := noColl_mem h₁ R
  have h4 := noColl_mem hY R
  set s := (R : ℝ) * (R - 1)
  have key : s / (2 * N₁) - (s / (2 * N₁)) ^ 2 / 2 - 2 * (s / (2 * NY)) ≤
      (1 - noColl N₁ R * noColl NY R) - 2 * (1 - noColl NY R) := by
    nlinarith [mul_nonneg h3.1 (sub_nonneg.2 h4.2)]
  have eq : s / 16 * (1 - s / (4 * N₁) - 2 * N₁ / NY) =
      N₁ / 8 * (s / (2 * N₁) - (s / (2 * N₁)) ^ 2 / 2 - 2 * (s / (2 * NY))) := by
    field_simp
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  ring

/-- **`rem:reads-tight`, the upper bound.** `N₁ (p₀ - 2 p₁) / 8 ≤ R(R-1)/16`. -/
theorem tight_S_le {N₁ NY : ℕ} (h₁ : 0 < N₁) (hY : 0 < NY) (R : ℕ) :
    N₁ * ((1 - noColl N₁ R * noColl NY R) - 2 * (1 - noColl NY R)) / 8 ≤
      (R * (R - 1) / 16 : ℝ) := by
  have hN₁ : (0 : ℝ) < N₁ := by exact_mod_cast h₁
  have h2 := noColl_ge h₁ R
  have h3 := noColl_mem h₁ R
  have h4 := noColl_mem hY R
  set s := (R : ℝ) * (R - 1)
  have key : (1 - noColl N₁ R * noColl NY R) - 2 * (1 - noColl NY R) ≤ s / (2 * N₁) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h3.2) (sub_nonneg.2 h4.2)]
  have eq : s / 16 = N₁ * (s / (2 * N₁)) / 8 := by
    field_simp
    ring
  rw [eq]
  gcongr

/-- **`rem:reads-tight`, the numbers.** For `|X₁| = 2¹²⁸`, `|Y| = 2²⁵⁶` and `R ∈ {2, 2⁴, 2⁸}` the
smallest `S`, `N₁ (p₀ - 2 p₁)/8`, is within a factor `1 - 2⁻¹⁰⁰` of `R(R-1)/16`. -/
theorem tight_numbers (R : ℕ) (hR : R = 2 ∨ R = 2 ^ 4 ∨ R = 2 ^ 8) :
    (1 - (2 : ℝ)⁻¹ ^ 100) * (R * (R - 1) / 16) ≤
        (2 : ℝ) ^ 128 * ((1 - noColl (2 ^ 128) R * noColl (2 ^ 256) R) -
          2 * (1 - noColl (2 ^ 256) R)) / 8 ∧
      (2 : ℝ) ^ 128 * ((1 - noColl (2 ^ 128) R * noColl (2 ^ 256) R) -
          2 * (1 - noColl (2 ^ 256) R)) / 8 ≤ R * (R - 1) / 16 := by
  have hge := tight_S_ge (N₁ := 2 ^ 128) (NY := 2 ^ 256) (by positivity) (by positivity) R
  have hle := tight_S_le (N₁ := 2 ^ 128) (NY := 2 ^ 256) (by positivity) (by positivity) R
  rw [Nat.cast_pow, Nat.cast_ofNat] at hge hle
  rw [Nat.cast_pow, Nat.cast_ofNat] at hge
  refine ⟨le_trans ?_ hge, hle⟩
  rcases hR with rfl | rfl | rfl <;> norm_num

/-- **`rem:reads-tight`, every `S`.** If the additive bound of `lem:repro-reads` holds for
`collide` with some `S` in place of `∑ⱼ q̂ⱼ`, then
`S ≥ R(R-1)/16 (1 - R(R-1)/(4|X₁|) - 2|X₁|/|Y|)`. -/
theorem tight_any_S [Nonempty X₁] [Nonempty X₂] (x₂ : X₂) {init : Reg (X₁ × X₂) Y E → ℂ}
    (hinit : normSq init = 1) {S : ℝ}
    (hS : retProb false (collide (fun _ => x₂) R []) init ≤
      2 * retProb true (collide (fun _ => x₂) R []) init + 8 * (S / Fintype.card X₁)) :
    (R * (R - 1) / 16 : ℝ) * (1 - R * (R - 1) / (4 * Fintype.card X₁) -
      2 * Fintype.card X₁ / Fintype.card Y) ≤ S := by
  rw [tight_prob_zero x₂ hinit, tight_prob_one x₂ hinit] at hS
  have hN : (0 : ℝ) < Fintype.card X₁ := by exact_mod_cast Fintype.card_pos
  refine (tight_S_ge Fintype.card_pos Fintype.card_pos R).trans ?_
  have h8 : (1 - noColl (Fintype.card X₁) R * noColl (Fintype.card Y) R) -
      2 * (1 - noColl (Fintype.card Y) R) ≤ 8 * (S / Fintype.card X₁) := by linarith
  calc (Fintype.card X₁ : ℝ) * ((1 - noColl (Fintype.card X₁) R * noColl (Fintype.card Y) R) -
        2 * (1 - noColl (Fintype.card Y) R)) / 8
      ≤ (Fintype.card X₁ : ℝ) * (8 * (S / Fintype.card X₁)) / 8 := by gcongr
    _ = S := by field_simp

/-! ## Remark `rem:reads-example` -/

/-- With the count of `rem:padding` and no hash queries, `8 (L(L-1)/2) / 2¹²⁸` for `L = 2^d`
is at most `2^(2d - 126)`. -/
theorem example_padding_le (d : ℕ) :
    8 * ((2 : ℝ) ^ d * (2 ^ d - 1) / 2) / 2 ^ 128 ≤ 2 ^ (2 * d) / 2 ^ 126 := by
  have h1 : (2 : ℝ) ^ 128 = 4 * 2 ^ 126 := by norm_num
  have h2 : (2 : ℝ) ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
  have h3 : (0 : ℝ) < 2 ^ d := by positivity
  rw [h1, h2]
  have h4 : 8 * ((2 : ℝ) ^ d * (2 ^ d - 1) / 2) / (4 * 2 ^ 126) =
      2 ^ d * (2 ^ d - 1) / 2 ^ 126 := by
    field_simp
    ring
  rw [h4]
  gcongr
  linarith

/-- The numbers of `rem:reads-example` with the count of `rem:padding` (`q = 0`): the additive
term is at most `2⁻⁴⁶` for `d = 40`, below `2⁻²` (and above `2⁻³`) for `d = 62`, and above `1` for
`d = 64`; the term `2 √(L(L-1)/2 / 2¹²⁸)` is above `1` for `d = 64`. -/
theorem example_padding_numbers :
    8 * ((2 : ℝ) ^ 40 * (2 ^ 40 - 1) / 2) / 2 ^ 128 ≤ 2⁻¹ ^ 46 ∧
      (2 : ℝ)⁻¹ ^ 3 < 8 * ((2 : ℝ) ^ 62 * (2 ^ 62 - 1) / 2) / 2 ^ 128 ∧
      8 * ((2 : ℝ) ^ 62 * (2 ^ 62 - 1) / 2) / 2 ^ 128 < 2⁻¹ ^ 2 ∧
      1 < 8 * ((2 : ℝ) ^ 64 * (2 ^ 64 - 1) / 2) / 2 ^ 128 ∧
      1 < 2 * Real.sqrt ((2 : ℝ) ^ 64 * (2 ^ 64 - 1) / 2 / 2 ^ 128) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h : (1 / 2 : ℝ) < Real.sqrt ((2 : ℝ) ^ 64 * (2 ^ 64 - 1) / 2 / 2 ^ 128) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

/-- With `cor:reads-distinct` (`∑ⱼ q̂ⱼ = L q`, `L = 2^d`), the terms are `q / 2^(125-d)` and
`2 √(q / 2^(128-d))`, below `1` exactly for `q < 2^(125-d)` and `q < 2^(126-d)`; for `d = 64`,
fewer than `2⁶¹` and `2⁶²` queries. -/
theorem example_distinct (d q : ℕ) (hd : d ≤ 125) :
    (8 * ((2 : ℝ) ^ d * q) / 2 ^ 128 < 1 ↔ (q : ℝ) < 2 ^ (125 - d)) ∧
      (2 * Real.sqrt ((2 : ℝ) ^ d * q / 2 ^ 128) < 1 ↔ (q : ℝ) < 2 ^ (126 - d)) := by
  have hd1 : (2 : ℝ) ^ 128 = 2 ^ (125 - d) * 2 ^ d * 8 := by
    rw [← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  have hd2 : (2 : ℝ) ^ 128 = 2 ^ (126 - d) * 2 ^ d * 4 := by
    rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hA : (0 : ℝ) < 2 ^ (125 - d) := by positivity
  have hB : (0 : ℝ) < 2 ^ (126 - d) := by positivity
  have hC : (0 : ℝ) < 2 ^ d := by positivity
  constructor
  · rw [hd1]
    have : 8 * ((2 : ℝ) ^ d * q) / (2 ^ (125 - d) * 2 ^ d * 8) = q / 2 ^ (125 - d) := by
      field_simp
    rw [this, div_lt_one hA]
  · have hq : (0 : ℝ) ≤ 2 ^ d * q / 2 ^ 128 := by positivity
    rw [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 2), Real.sqrt_lt' (by norm_num), hd2]
    have : (2 : ℝ) ^ d * q / (2 ^ (126 - d) * 2 ^ d * 4) = q / 2 ^ (126 - d) / 4 := by
      field_simp
    rw [this, div_pow, one_pow, show ((2 : ℝ) ^ 2) = 4 by norm_num,
      div_lt_div_iff_of_pos_right (by norm_num), div_lt_one hB]

end ShrincsSecurity.ReproNote.ReadsCor
