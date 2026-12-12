import Std

/-!
# SM-DSPR in a finite model

Companion to SM-DSPR.md. The following command uses Lean 4.36.0 and its standard library.

    lean SM_DSPR.lean

For each disclosure history the finite sum models all alternatives. Its
weights may depend on the entire visible table. The classical
transcript bound and the quantum norm estimates are explicit hypotheses.
This file does not formalize oracle access, measurement or purification.
-/

set_option autoImplicit false
namespace SMDSPR

/- Classical payoff -/

-- Both scores use the same selected target. The bit b predicts a second preimage.
theorem sameIndex (b unique : Bool) :
    (if b = !unique then (1 : Int) else 0) - (if unique then 0 else 1) =
      (if b then 0 else 2 * (if unique then 1 else 0) - 1) := by
  cases b <;> cases unique <;> decide

-- For x = k*v the one-step slack inside the product is v*(x+v)^2 + v^2.
private theorem quadraticProduct (v : Rat) (hv : 0 ≤ v) (h1 : v ≤ 1) (k : Nat) :
    (1-v)^k * (2 + 2*((k : Rat)*v) + ((k : Rat)*v)^2) ≤ 2 := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    have hn : 0 ≤ (1-v)^k := Rat.pow_nonneg (by grind)
    have hx := Rat.mul_nonneg (Rat.natCast_nonneg (a := k+1)) hv
    have := Rat.mul_nonneg hn (Rat.mul_nonneg hv (Rat.mul_nonneg hx hx))
    have := Rat.mul_nonneg hn (Rat.mul_nonneg hv hv)
    grind

-- With probability p of uniqueness, D has conditional mean 2p-1
-- for b=0. The unread-entry probability estimate is a hypothesis.
theorem conditionalPayoff (N q d : Nat) (hN : 64 ≤ N) (hd : d ≤ N) (hq : d ≤ q+1)
    (b : Bool) (p : Rat) (hp : p ≤ (1 - 1/(N : Rat))^(N-d)) :
    (if b then 0 else 2*p-1) ≤ ((q : Rat)+1)/N ∧
    (4*q ≤ N → (if b then 0 else 2*p-1) ≤ 0) := by
  have hpos : 0 < (N : Rat) := Rat.natCast_pos.mpr (by omega)
  have hv := Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  have hone := Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  have h1 := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show 1 ≤ N by omega)) hv
  let x := ((N-d : Nat):Rat) * (N : Rat)⁻¹
  have hx : 0 ≤ x := Rat.mul_nonneg (Rat.natCast_nonneg (a := N-d)) hv
  have hx1 : x ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.sub_le N d)) hv
    unfold x; grind
  rw [Rat.div_def, Rat.one_mul] at hp
  rw [Rat.div_def]
  have h := quadraticProduct _ hv (by grind) (N-d)
  have hn : 0 ≤ (1 - (N : Rat)⁻¹)^(N-d) := Rat.pow_nonneg (by grind)
  constructor
  · have prod : p*(1+x) ≤ 1 := by
      have := Rat.mul_nonneg hn (Rat.mul_nonneg hx hx)
      have := Rat.mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+x by grind)
      unfold x at *
      grind
    have linear : 2*p-1 ≤ 1-x := by
      apply Rat.le_of_mul_le_mul_right (c := 1+x) _ (by grind)
      have := Rat.mul_nonneg hx (show 0 ≤ 1-x by grind)
      grind
    have hk : ((N-d : Nat):Rat) + d = N := by rw [← Rat.natCast_add, Nat.sub_add_cancel hd]
    have := congrArg (· * (N : Rat)⁻¹) hk
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hq) hv
    unfold x at *
    grind
  · intro small
    have h47 : 47 ≤ 64*x := by
      have := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (show 47*N ≤ 64*(N-d) by omega)) hv
      unfold x; grind
    have := Rat.mul_le_mul_of_nonneg_right h47 hx
    have := Rat.mul_le_mul_of_nonneg_left (show 4 ≤ 2 + 2*x + x^2 by grind) hn
    unfold x at *
    grind

/- Adaptive target selection -/

open Std Lean.Grind
attribute [local instance] Semiring.natCast

section Masks
variable {A I F : Type} [CommRing F]

-- Finite sums of branch weights, without a normalization factor.
def total (xs : List A) (w : A → F) : F :=
  xs.foldr (fun x acc => w x + acc) 0

private theorem consTotal (a : A) (xs : List A) (w : A → F) :
    total (a :: xs) w = w a + total xs w := rfl

private theorem constTotal (xs : List A) (w : F) :
    total xs (fun _ => w) = (xs.length : F) * w := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons a xs ih =>
    simp only [total, List.foldr_cons, List.length_cons, Semiring.natCast_succ] at *
    grind

private theorem scaleTotal (xs : List A) (c d : F) (u v : A → F)
    (point : ∀ a ∈ xs, c * u a = d * v a) :
    c * total xs u = d * total xs v := by
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons a xs ih =>
    have h := point a (by simp)
    have g := ih (fun b hb => point b (by simp [hb]))
    simp only [total, List.foldr_cons] at *
    grind

-- For each target separately, relabel a match as none and biject the
-- other outputs with the same list vs of N-1 labels. The weight function
-- can undo each relabeling, including when target outputs coincide.
-- Draw both a raw value and a replacement. Only a match uses the latter.
def cell (vs : List A) (exclude : Bool) (w : A → F) : F :=
  total (none :: vs.map some) fun x =>
    total vs fun r => if exclude && x.isNone then 0 else w (x.getD r)

private theorem cellLaw (vs : List A) (exclude : Bool) (w : A → F) :
    cell vs exclude w =
      ((vs.length : F) + (if exclude then 0 else 1)) * total vs w := by
  have raw (xs : List A) :
      total (xs.map some) (fun x =>
        total vs (fun r => if exclude && x.isNone then 0 else w (x.getD r))) =
        (vs.length : F) * total xs w := by
    induction xs with
    | nil => simp [total, Semiring.mul_zero]
    | cons a xs ih =>
      simp only [List.map_cons, consTotal, Option.isNone_some, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      rw [constTotal, ih]
      grind
  unfold cell
  simp only [consTotal, Option.isNone_none, Bool.and_true, Option.getD_none]
  rw [raw]
  cases exclude <;> simp only [Bool.false_eq_true, ↓reduceIte, constTotal] <;> grind

variable [DecidableEq I]

-- Each entry in cells tags an independent alternative with its target.
-- The function w sees the entire modified table, in the same order.
def mass (vs : List A) (j : I) (unique : Bool) : List I → (List A → F) → F
  | [], w => w []
  | i :: rest, w => cell vs (unique && i == j) fun z =>
      mass vs j unique rest (fun zs => w (z :: zs))

private theorem fixedTarget (vs : List A) (j : I) (cells : List I) (w : List A → F) :
    ((vs.length : F) + 1) ^ cells.count j * mass vs j true cells w =
    (vs.length : F) ^ cells.count j * mass vs j false cells w := by
  induction cells generalizing w with
  | nil => simp [mass, Semiring.pow_zero]
  | cons i cells ih =>
    have h := scaleTotal vs (((vs.length : F)+1)^cells.count j) ((vs.length : F)^cells.count j)
      (fun z => mass vs j true cells (fun zs => w (z :: zs)))
      (fun z => mass vs j false cells (fun zs => w (z :: zs)))
      (fun z _ => ih (fun zs => w (z :: zs)))
    by_cases e : i = j
    · subst i
      simp only [List.count_cons_self, mass, cellLaw, beq_self_eq_true,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, Semiring.pow_succ]
      have := congrArg (fun a => (vs.length : F)*((vs.length : F)+1)*a) h
      grind
    · simp only [List.count_cons_of_ne e, mass, cellLaw, beq_eq_false_iff_ne.mpr e,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have := congrArg (fun a => ((vs.length : F)+1)*a) h
      grind

/-- For any weights depending on the modified table, filtering for no original
match at the selected target gives the same fraction (n/(n+1))^k. Use all n
nonmatching values as vs and k alternatives per target. The equality is
cross-multiplied, so branches of weight zero need no special convention. -/
theorem adaptiveSelection (vs : List A) (targets cells : List I) (k : Nat)
    (counts : ∀ j ∈ targets, cells.count j = k) (w : I → List A → F) :
    ((vs.length : F) + 1) ^ k * total targets (fun j => mass vs j true cells (w j)) =
    (vs.length : F) ^ k * total targets (fun j => mass vs j false cells (w j)) := by
  apply scaleTotal
  intro j hj
  rw [← counts j hj]
  exact fixedTarget vs j cells (w j)

-- Tag each address separately. For query weights that depend only on
-- the visible table, a fraction 1/N of the alternative weight is flagged.
theorem flaggedWeight (vs : List A) (addresses : List I)
    (once : ∀ i ∈ addresses, addresses.count i = 1) (w : I → List A → F) :
    let all := total addresses (fun i => mass vs i false addresses (w i))
    let clean := total addresses (fun i => mass vs i true addresses (w i))
    ((vs.length : F) + 1) * (all - clean) = all := by
  have h := adaptiveSelection vs addresses addresses 1 once w
  simp only [Semiring.pow_one] at h
  grind

-- One possible disclosure history. The weight includes its probability,
-- the uniform table normalization, and the chance of selecting j with b = 0
-- given the entire visible table. Different histories may have different
-- numbers of targets. Each target always has n = N-1 alternatives.
structure History (I A F : Type) [DecidableEq I] (n : Nat) where
  targets : List I
  cells : List I
  counts : ∀ j ∈ targets, cells.count j = n
  weight : I → List A → F

def referenceMass (vs : List A) (histories : List (History I A F vs.length))
    (unique : Bool) : F :=
  total histories fun h =>
    total h.targets fun j => mass vs j unique h.cells (h.weight j)

theorem selectionLaw (vs : List A) (histories : List (History I A F vs.length)) :
    ((vs.length : F)+1)^vs.length * referenceMass vs histories true =
    (vs.length : F)^vs.length * referenceMass vs histories false := by
  apply scaleTotal
  intro h _
  exact adaptiveSelection vs h.targets h.cells _ h.counts h.weight
end Masks

/- Reference bias and quantum payoff -/

-- Bernoulli's inequality with denominators cleared.
private theorem powerGap (a k : Nat) : (a+1)^(k+1) ≤ a^(k+1) + (k+1)*(a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right a ih
    rw [Nat.pow_succ _ (k+1), Nat.pow_succ a (k+1), Nat.pow_succ _ k]
    rw [Nat.pow_succ _ k] at h
    grind

private theorem ratioStep (n : Nat) (hn : 0 < n) :
    (n+1)^n * (n+1)^(n+1) ≤ n^n * (n+2)^(n+1) := by
  have h := powerGap (n*(n+2)) n
  rw [show n*(n+2)+1 = (n+1)*(n+1) by grind,
      Nat.pow_succ, Nat.pow_succ, Nat.mul_pow, Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_left (c := n) _ hn
  rw [Nat.pow_succ, Nat.pow_succ]
  grind

theorem referenceTail (n : Nat) (hn : 63 ≤ n) : 8 * n^n ≤ 3 * (n+1)^n := by
  induction hn with
  | refl => decide +kernel
  | @step n hn ih =>
    have hp : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 63) hn
    have h1 := Nat.mul_le_mul_right ((n+1)^(n+1)) ih
    have h2 := Nat.mul_le_mul_left 3 (ratioStep n hp)
    apply Nat.le_of_mul_le_mul_left (c := n^n) _ (Nat.pow_pos hp)
    grind

open Lean.Grind.OrderedRing

variable {F : Type} [CommRing F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

-- Transfer the counting identity to an upper bound on the reference weight.
private theorem referenceBias (n : Nat) (hn : 63 ≤ n) (a m : F) (hm : 0 ≤ m)
    (law : ((n : F)+1)^n * a = (n : F)^n * m) : 8*a ≤ 3*m := by
  have h := natCast_le_natCast_of_le (R := F) _ _ (referenceTail n hn)
  rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_pow,
    Semiring.natCast_pow, Semiring.natCast_succ n] at h
  have hp := natCast_lt_natCast_of_lt (R := F) 0 _ (Nat.pow_pos (n := n) (Nat.zero_lt_succ n))
  rw [Semiring.natCast_zero, Semiring.natCast_pow, Semiring.natCast_succ] at hp
  have e := mul_le_mul_of_nonneg_right h hm
  by_cases good : 8*a ≤ 3*m
  · exact good
  have := mul_lt_mul_of_pos_left (show 3*m < 8*a by grind) hp
  grind

variable [Max F] [LawfulOrderSup F]

/-- Scalar part of the quantum bound. The squared norms on the two outcomes
are `x,y` (real) and `a,b` (reference), with real inner products `s,t`.
The sequence `d` bounds the state distance after each query slot.
The hypotheses `unique` and `all` identify the reference probabilities with
the finite sums. The inequalities `hp` and `hn` are nonnegativity of
the squared norms of the two linear combinations in the note. -/
theorem quantumBound {A I : Type} [DecidableEq I]
    (vs : List A) (histories : List (History I A F vs.length)) (size : 63 ≤ vs.length)
    (q : Nat) (c : F) (d : Nat → F) (x y a b s t : F)
    (hc : 0 ≤ c) (slot : ((vs.length + 1 : Nat) : F) * c^2 ≤ 4)
    (h0 : d 0 = 0) (step : ∀ i, i < q → d (i+1) ≤ d i + c)
    (hd : 0 ≤ d q) (distance : x+y+a+b-2*(s+t) ≤ (d q)^2)
    (hp : 0 ≤ 9*x-24*s+16*a) (hn : 0 ≤ 25*y-40*t+16*b)
    (hm : 0 ≤ a+b) (unique : a = referenceMass vs histories true)
    (all : a+b = referenceMass vs histories false) :
    ((vs.length + 1 : Nat) : F) * max 0 (x-y) ≤ 16 * (q : F)^2 := by
  have bias : 8*a ≤ 3*(a+b) := by
    apply referenceBias _ size _ _ hm
    rw [all, unique]
    exact selectionLaw vs histories
  have accum (i : Nat) (hi : i ≤ q) : d i ≤ (i : F) * c := by
    induction i with
    | zero => simp [h0, Semiring.natCast_zero, Semiring.zero_mul, le_refl]
    | succ i ih =>
      have := ih (Nat.le_of_succ_le hi)
      have := step i hi
      rw [Semiring.natCast_succ]
      grind
  have hq := accum q (Nat.le_refl _)
  have hsq : (d q)^2 ≤ (q : F)^2 * c^2 := by
    have := mul_le_mul_of_nonneg_left hq hd
    have := mul_le_mul_of_nonneg_right hq (mul_nonneg (natCast_nonneg (a := q)) hc)
    grind
  have payoff : max 0 (x-y) ≤ 4 * (d q)^2 := by
    have := sq_nonneg (a := d q)
    rw [max_le_iff]
    grind
  have hN : 0 ≤ ((vs.length + 1 : Nat) : F) := natCast_nonneg
  have := mul_le_mul_of_nonneg_left payoff hN
  have := mul_le_mul_of_nonneg_left hsq hN
  have := mul_le_mul_of_nonneg_left slot (sq_nonneg (a := (q : F)))
  grind

#print axioms sameIndex
#print axioms conditionalPayoff
#print axioms adaptiveSelection
#print axioms flaggedWeight
#print axioms selectionLaw
#print axioms quantumBound
end SMDSPR
