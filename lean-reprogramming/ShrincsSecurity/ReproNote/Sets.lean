module

public import ShrincsSecurity.ReproNote.Repro

/-!
# Reprogramming note, Section 7: domains and ranges beyond bit strings

Source: `Reprogramming-note/paper/sections/sets.tex`, version of 2026-12-08.

The theorems of Sections 2–6 are stated for any finite domain and any finite additive commutative
group `Y` with the oracle `|x, y⟩ ↦ |x, y + H x⟩` and reprogramming to a uniform value in `Y`; this
is Remark `rem:abelian`, with `Y` itself in place of a bijection with `{0,1}ⁿ`. This file adds:

* **Bit strings** (`zmod2_add`, `hadamardChar`, `hadamardChar_add`, `hadamardChar_bijective`,
  `hadamardChar_inv`, `fourierMatrix_hadamard`): for `Y = {0,1}ⁿ = Fin n → ZMod 2`, the addition is
  the XOR, the characters are `χ_a(v) = (-1)^{a·v}` (an isomorphism `a ↦ χ_a`), every character is
  its own inverse, and `Quantum.fourierMatrix` is the Hadamard transform `2^{-n/2} (-1)^{a·v}`:
  so the Fourier picture of `lem:fourier` (`Fourier.fpoQuery`, table registers labelled by
  characters) is the note's `Hd ∘ FPO ∘ Hd` with `y_x ↦ y_x ⊕ y`, after the relabelling `a ↦ χ_a`.
* **Equation `eq:abelian-reversal`** (`abelian_reversal`): with `Φ|χ⟩ = M^{-1/2} ∑_v conj(χ v)|v⟩`,
  the query `|a⟩_Y |t⟩_{𝖧_x} ↦ |a + t⟩ |t⟩` maps `Φ|χ⟩ ⊗ Φ|ξ⟩` to `Φ|χ⟩ ⊗ Φ|ξ χ⁻¹⟩` (the note's
  `Φ|a⟩ ⊗ Φ|b - a⟩` in the labels of a fixed isomorphism).
* **Two oracles for `ℤ_N`** (`add_by_xor`, `xor_by_add`): for `H : X → ZMod N` and an injective bit
  encoding `enc` with left inverse `dec`, each of the addition oracle and the XOR oracle of
  `enc ∘ H` is simulated by two queries to the other, with a fresh register in state `0`
  (compute, apply, uncompute; for the addition oracle the uncomputation is the inverse query).
* **Remark `rem:abelian` for `ℤ_N`** (`lem_repro_zmod`) and **non-uniform first components**
  (`thm_ghhm_min_entropy`): `thm:ghhm` with `max_u p(u) ≤ 2^{-k}` gives `2 √(r q 2^{-k})`.
-/

@[expose] public section

namespace ShrincsSecurity.ReproNote.Sets

open Finset Matrix
open ShrincsSecurity.Undetectability.ReproQrom
open ShrincsSecurity.ReproNote.Fourier
open ShrincsSecurity.ReproNote.Ghhm
open ShrincsSecurity.ReproNote.Variable
open ShrincsSecurity.ReproNote.Repro

/-! ## Bit strings -/

/-- Addition in `ZMod 2` is the XOR. -/
theorem zmod2_add (a b : ZMod 2) : a + b = if a = b then 0 else 1 := by
  revert a b
  decide

/-- `a · v = ∑ᵢ aᵢ vᵢ` in `ZMod 2`. -/
def dot {n : ℕ} (a v : Fin n → ZMod 2) : ZMod 2 := ∑ i, a i * v i

/-- `(-1)^{(x + y).val} = (-1)^{x.val} (-1)^{y.val}` in `ZMod 2`. -/
theorem neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- `a · 0 = 0`. -/
theorem dot_zero {n : ℕ} (a : Fin n → ZMod 2) : dot a 0 = 0 := by
  simp [dot]

/-- `a · (v + w) = a · v + a · w`. -/
theorem dot_add {n : ℕ} (a v w : Fin n → ZMod 2) : dot a (v + w) = dot a v + dot a w := by
  simp [dot, mul_add, sum_add_distrib]

/-- `(a + b) · v = a · v + b · v`. -/
theorem add_dot {n : ℕ} (a b v : Fin n → ZMod 2) : dot (a + b) v = dot a v + dot b v := by
  simp [dot, add_mul, sum_add_distrib]

/-- The character `χ_a(v) = (-1)^{a·v}` of `{0,1}ⁿ`. -/
noncomputable def hadamardChar {n : ℕ} (a : Fin n → ZMod 2) : AddChar (Fin n → ZMod 2) ℂ where
  toFun v := (-1 : ℂ) ^ (dot a v).val
  map_zero_eq_one' := by rw [dot_zero, ZMod.val_zero, pow_zero]
  map_add_eq_mul' v w := by rw [dot_add, neg_one_pow_val_add]

theorem hadamardChar_apply {n : ℕ} (a v : Fin n → ZMod 2) :
    hadamardChar a v = (-1 : ℂ) ^ (dot a v).val := rfl

/-- `a · eᵢ = aᵢ`. -/
private lemma dot_single {n : ℕ} (a : Fin n → ZMod 2) (i : Fin n) :
    dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply]

private lemma neg_one_pow_val_inj {x y : ZMod 2} (h : (-1 : ℂ) ^ x.val = (-1 : ℂ) ^ y.val) :
    x = y := by
  have hx : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl
  all_goals first | rfl | (simp only [ZMod.val_zero, h1, pow_zero, pow_one] at h; norm_num at h)

/-- `a ↦ χ_a` is a homomorphism. -/
theorem hadamardChar_add {n : ℕ} (a b : Fin n → ZMod 2) :
    hadamardChar (a + b) = hadamardChar a * hadamardChar b := by
  ext v
  rw [mul_apply, hadamardChar_apply, hadamardChar_apply, hadamardChar_apply, add_dot,
    neg_one_pow_val_add]

/-- `a ↦ χ_a` is a bijection onto the characters of `{0,1}ⁿ`. -/
theorem hadamardChar_bijective (n : ℕ) :
    Function.Bijective (hadamardChar (n := n)) := by
  have hinj : Function.Injective (hadamardChar (n := n)) := by
    intro a b hab
    funext i
    have h := congrArg (fun χ : AddChar (Fin n → ZMod 2) ℂ => χ (Pi.single i 1)) hab
    simp only [hadamardChar_apply, dot_single] at h
    exact neg_one_pow_val_inj h
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [AddChar.card_eq]

/-- Every character of `{0,1}ⁿ` is its own inverse, so `FPO` (`D x ↦ D x · χ⁻¹`) is
`y_x ↦ y_x ⊕ y`. -/
theorem hadamardChar_inv {n : ℕ} (a : Fin n → ZMod 2) :
    (hadamardChar a)⁻¹ = hadamardChar a := by
  ext v
  have hv : -v = v := funext fun i => ZMod.neg_eq_self_mod_two (v i)
  rw [AddChar.inv_apply, hv]

/-- `Quantum.fourierMatrix` is the Hadamard transform: `2^{-n/2} (-1)^{a·v}`. -/
theorem fourierMatrix_hadamard {n : ℕ} (a v : Fin n → ZMod 2) :
    Quantum.fourierMatrix (Fin n → ZMod 2) (hadamardChar a) v =
      ((Real.sqrt (2 ^ n))⁻¹ : ℝ) * (-1 : ℂ) ^ (dot a v).val := by
  rw [Quantum.fourierMatrix_apply, hadamardChar_apply, Quantum.cellAmp]
  simp [ZMod.card]

/-! ## Equation `eq:abelian-reversal` -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- `Φ|χ⟩ = M^{-1/2} ∑_v conj(χ v) |v⟩`. -/
noncomputable def phiVec (χ : AddChar Y ℂ) : Y → ℂ :=
  fun v => Quantum.cellAmp Y * star (χ v)

omit [DecidableEq Y] in
/-- **Equation `eq:abelian-reversal`.** The query `|a⟩|t⟩ ↦ |a + t⟩|t⟩` on the answer register
and the table register `𝖧_x` maps `Φ|χ⟩ ⊗ Φ|ξ⟩` to `Φ|χ⟩ ⊗ Φ|ξ χ⁻¹⟩`. -/
theorem abelian_reversal (χ ξ : AddChar Y ℂ) (a t : Y) :
    phiVec χ (a - t) * phiVec ξ t = phiVec χ a * phiVec (ξ * χ⁻¹) t := by
  unfold phiVec
  rw [mul_apply, AddChar.inv_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, star_mul',
    star_mul']
  ring

/-! ## Two oracles for `ℤ_N` -/

variable {X : Type*} {N n : ℕ}

/-- The addition oracle of `H`: `(x, y) ↦ (x, y + H x)`. -/
def addOracle (H : X → ZMod N) (p : X × ZMod N) : X × ZMod N := (p.1, p.2 + H p.1)

/-- The XOR oracle of `enc ∘ H` on a bit encoding: `(x, z) ↦ (x, z ⊕ enc (H x))`. -/
def xorOracle (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) (p : X × (Fin n → ZMod 2)) :
    X × (Fin n → ZMod 2) := (p.1, p.2 + enc (H p.1))

/-- **The addition oracle by two XOR queries.** On `(x, y)` with a fresh register `z = 0`: query
the XOR oracle into `z`, add `dec z` to `y`, query again: `(x, y + H x)` and `z = 0`. -/
theorem add_by_xor (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2)
    (dec : (Fin n → ZMod 2) → ZMod N) (hdec : ∀ v, dec (enc v) = v) (x : X) (y : ZMod N) :
    let s₁ := xorOracle H enc (x, 0)
    let y' := y + dec s₁.2
    let s₂ := xorOracle H enc (x, s₁.2)
    ((x, y') : X × ZMod N) = addOracle H (x, y) ∧ s₂.2 = 0 := by
  refine ⟨by simp [xorOracle, addOracle, hdec], ?_⟩
  funext i
  simp only [xorOracle, zero_add, Pi.add_apply, Pi.zero_apply]
  generalize enc (H x) i = c
  revert c
  decide

/-- **The XOR oracle by two addition queries.** On `(x, z)` with a fresh register `w = 0`: query
the addition oracle into `w`, XOR `enc w` into `z`, and uncompute with the inverse query
(`w ↦ w - H x`, the addition query conjugated by the negation): `(x, z ⊕ enc (H x))` and `w = 0`. -/
theorem xor_by_add (H : X → ZMod N) (enc : ZMod N → Fin n → ZMod 2) (x : X)
    (z : Fin n → ZMod 2) :
    let w₁ := (addOracle H (x, 0)).2
    let z' := z + enc w₁
    let w₂ := -(addOracle H (x, -w₁)).2
    ((x, z') : X × (Fin n → ZMod 2)) = xorOracle H enc (x, z) ∧ w₂ = 0 := by
  simp [xorOracle, addOracle]

/-! ## Remark `rem:abelian` for `ℤ_N`, and non-uniform first components -/

/-- **Remark `rem:abelian`, `Y = ℤ_N`**: `lem:repro` for the addition oracle of `ℤ_N`, `N ≥ 1`. -/
theorem lem_repro_zmod {X₁ X₂ E : Type*} [Fintype X₁] [DecidableEq X₁] [Nonempty X₁]
    [Fintype X₂] [DecidableEq X₂] [Nonempty X₂] [Fintype E] [DecidableEq E] [NeZero N] {R : ℕ}
    (A : ReproAdv X₁ X₂ (ZMod N) E R) {qh : Fin R → ℕ} (hq : A.QBound 0 qh)
    {init : Reg (X₁ × X₂) (ZMod N) E → ℂ} (hinit : normSq init = 1) :
    |Real.sqrt (reproProb false A init) - Real.sqrt (reproProb true A init)| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) ∧
      |reproProb false A init - reproProb true A init| ≤
        2 * Real.sqrt ((∑ j, (qh j : ℝ)) / Fintype.card X₁) :=
  lem_repro A hq hinit

/-- **Non-uniform first components.** If every distribution has `max_u p(u) ≤ 2^{-k}` (min-entropy
at least `k`) and `q̂ⱼ ≤ q₀`, the bound of `thm:ghhm` is at most `2 √(r q₀ 2^{-k})`. -/
theorem thm_ghhm_min_entropy {X E M X' : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X'] {r : ℕ}
    {q : Fin (r + 1) → ℕ} (P : MsgDist M X X') (A : Adv X Y E M X' r q)
    {init : Reg X Y E → ℂ} (hinit : normSq init = 1) {q₀ k : ℕ} (hq : ∀ j, qhat q j ≤ q₀)
    (hp : ∀ d, P.maxMarg d ≤ (2 : ℝ)⁻¹ ^ k) :
    |gameProb false P A init - gameProb true P A init| ≤
      2 * Real.sqrt (r * q₀ * (2 : ℝ)⁻¹ ^ k) := by
  have h := thm_ghhm P A hinit
  have h' := cor_ghhm_pointwise P A hinit hq hp
  exact h.1.2.trans (h.2.trans h')

end ShrincsSecurity.ReproNote.Sets
