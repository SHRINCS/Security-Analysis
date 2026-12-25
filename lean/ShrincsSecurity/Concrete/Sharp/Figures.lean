module

public import ShrincsSecurity.Concrete.Figures
public import ShrincsSecurity.Concrete.Sharp.Paths

/-!
# Table 5 (classical column) with the sharp rows

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`): **Table 5**, classical column (p. 76),
with its reading (Section 6.1): `log₂ ξ*`, `ξ* = xiStar B` the least hash-query count at which the
bound reaches `1`, and in parentheses `log₂ B(0)`. The bounds are those of `Sharp.Paths`: the
sums of `Concrete.Paths` with the sharp SM-TCR and S-TCR(Prop) rows and `w − 2 = 14` SM-UD terms.

## What is certified

Exactly as in `Concrete.Figures`: each `log₂ ξ*` is located in a bracket `[Y, Y + 0.01]` from an
explicit pair `ξ₀ < ξ* ≤ ξ₁` (`xiStar_bracket`, with the monotonicity lemmas
`slBoundSharp_mono`, `sfBoundSharp_mono`, `fullBoundSharp_mono`), `B(ξ₀) < 1` checked on a
rational upper bound and `1 ≤ B(ξ₁)` on a rational lower bound by the kernel; each value at
`ξ = 0` in a bracket of width `0.01` of `log₂`. The rational bounds use
`ITSR.Concrete.ShrincsSl.gammaHi` for `Γ` from above and `gammaLoQ 12` from below. The stateless
and full-scheme figures rest on the **conjectured** SM-DSPR row of Table 6 (`dsprRow`), as the
paper's do; the stateful figures use no conjecture beyond those of Theorem 4.2.

The stateful and full-scheme bounds do not depend on `L` (`sfBoundSharp_eq`, `fullBoundSharp_eq`),
so the figures hold for both shapes BXMSS-20 and UXMSS-256, indeed for every `L`.

## Results (paper → sharp)

Paper's classical entry → sharp `log₂ ξ*`, sharp `log₂ B(0)`, gain in `log₂ ξ*`:

* Theorem 4.3 (stateless): `122.23 (−111.4)` → `[122.82, 122.83]`, `[−111.88, −111.87]`,
  gain `[0.58, 0.59]`.
* Theorem 4.2 (stateful), BXMSS-20 and UXMSS-256 (every `L`): `122.75 (−114.2)` →
  `[123.19, 123.20]`, `[−114.65, −114.64]`, gain `[0.44, 0.45]`.
* Theorem 4.1 (full), BXMSS-20 and UXMSS-256 (every `L`): `121.47 (−111.2)` →
  `[121.99, 122.00]`, `[−111.69, −111.68]`, gain `[0.52, 0.53]`.

The gains are `log₂ ξ*(sharp) − log₂ ξ*(paper)`, certified directly (`sharp_gain_*`) against the
bounds of `Concrete.Paths`. The affine forms (`sharp_affine_*`) read
`ξ/2^122.83 + 2^-111.87 + ν^sl_c`, `ξ/2^123.19 + 2^-114.64 + ν^sf_c` and
`ξ/2^122 + 2^-111.68 + ν^full_c`.
-/

@[expose] public section

namespace ShrincsSecurity.Concrete.Sharp

open ShrincsSecurity.Concrete ShrincsSecurity.ITSR ShrincsSecurity.ITSR.Concrete
  ShrincsSecurity.Scheme

/-! ## Rational enclosures -/

/-- Stateless: upper enclosure of `slBoundSharp`. -/
def slHiQSharp (ξ : ℕ) : ℚ := (36 * ξ + 71277) / 2 ^ 128 + itsrSlQ (ξ + 1)

/-- Stateless: lower enclosure of `slBoundSharp`. -/
def slLoQSharp (ξ : ℕ) : ℚ := (36 * ξ + 71277) / 2 ^ 128 + (ξ + 2) * gamLoQ

theorem slBoundSharp_le_Q (ξ : ℕ) : slBoundSharp ξ ≤ slHiQSharp ξ := by
  rw [slBoundSharp_eq, slHiQSharp]; push_cast; linarith [itsrSl_le_Q (ξ + 1)]

theorem Q_le_slBoundSharp (ξ : ℕ) : (slLoQSharp ξ : ℝ) ≤ slBoundSharp ξ := by
  rw [slBoundSharp_eq, slLoQSharp]; push_cast
  linarith [add_two_mul_Gam_le_itsrSl ξ, add_two_mul_lo_le ξ]

/-- Full scheme: upper enclosure of `fullBoundSharp L`. -/
def fullHiQSharp (ξ : ℕ) : ℚ :=
  (64 * ξ + 81723) / 2 ^ 128 + itsrSlQ (ξ + 1) + (ξ + 12) / 2 ^ 256

/-- Full scheme: lower enclosure of `fullBoundSharp L`. -/
def fullLoQSharp (ξ : ℕ) : ℚ :=
  (64 * ξ + 81723) / 2 ^ 128 + (ξ + 2) * gamLoQ + (ξ + 12) / 2 ^ 256

theorem fullBoundSharp_le_Q (L ξ : ℕ) : fullBoundSharp L ξ ≤ fullHiQSharp ξ := by
  rw [fullBoundSharp_eq, fullHiQSharp]; push_cast; linarith [itsrSl_le_Q (ξ + 1)]

theorem Q_le_fullBoundSharp (L ξ : ℕ) : (fullLoQSharp ξ : ℝ) ≤ fullBoundSharp L ξ := by
  rw [fullBoundSharp_eq, fullLoQSharp]; push_cast
  linarith [add_two_mul_Gam_le_itsrSl ξ, add_two_mul_lo_le ξ]

/-- Stateful: `sfBoundSharp L` is rational. -/
def sfQSharp (ξ : ℕ) : ℚ := (28 * ξ + 10445) / 2 ^ 128 + (ξ + 2) / 2 ^ 256

theorem sfBoundSharp_eq_Q (L ξ : ℕ) : sfBoundSharp L ξ = sfQSharp ξ := by
  rw [sfBoundSharp_eq, sfQSharp]; push_cast; ring

/-! ## Locating `ξ*` -/

/-- `slBoundSharp` is below `1` at this count. -/
def slXi₀Sharp : ℕ := 9393251866506203543328729826589585549
/-- `slBoundSharp` is at least `1` at this count. -/
def slXi₁Sharp : ℕ := 9396972251956248864476200582790752932

theorem sl_xiStar_mem_sharp :
    slXi₀Sharp < xiStar slBoundSharp ∧ xiStar slBoundSharp ≤ slXi₁Sharp :=
  xiStar_bracket slBoundSharp_mono (lt_one_of_Q (slBoundSharp_le_Q _) (by decide +kernel))
    (one_le_of_Q (Q_le_slBoundSharp _) (by decide +kernel))

/-- `sfBoundSharp L` is below `1` at this count and at least `1` at the next. -/
def sfXi₀Sharp : ℕ := 12152941675747802266549093122563150036

/-- For the sharp stateful bound the two counts are adjacent: `ξ* = sfXi₀Sharp + 1` exactly. -/
theorem sf_xiStar_mem_sharp (L : ℕ) :
    sfXi₀Sharp < xiStar (sfBoundSharp L) ∧ xiStar (sfBoundSharp L) ≤ sfXi₀Sharp + 1 :=
  xiStar_bracket (sfBoundSharp_mono L) (lt_one_of_Q (sfBoundSharp_eq_Q L _).le (by decide +kernel))
    (one_le_of_Q (sfBoundSharp_eq_Q L _).ge (by decide +kernel))

/-- `fullBoundSharp L` is below `1` at this count. -/
def fullXi₀Sharp : ℕ := 5298699500806622016063511266504482245
/-- `fullBoundSharp L` is at least `1` at this count. -/
def fullXi₁Sharp : ℕ := 5299364818336044505557756306576085816

theorem full_xiStar_mem_sharp (L : ℕ) :
    fullXi₀Sharp < xiStar (fullBoundSharp L) ∧ xiStar (fullBoundSharp L) ≤ fullXi₁Sharp :=
  xiStar_bracket (fullBoundSharp_mono L)
    (lt_one_of_Q (fullBoundSharp_le_Q L _) (by decide +kernel))
    (one_le_of_Q (Q_le_fullBoundSharp L _) (by decide +kernel))

/-! ## Table 5, classical column, with the sharp rows -/

/-- **Table 5** with the sharp rows, Theorem 4.3 (stateless): `122.82 (−111.88)` against the
paper's `122.23 (−111.4)`. Rests on the conjectured SM-DSPR row. -/
theorem table5_sl_sharp :
    (122.82 ≤ Real.logb 2 (xiStar slBoundSharp) ∧
      Real.logb 2 (xiStar slBoundSharp) ≤ 122.83) ∧
    (-111.88 ≤ Real.logb 2 (slBoundSharp 0) ∧ Real.logb 2 (slBoundSharp 0) ≤ -111.87) :=
  ⟨logb_xiStar_bracket sl_xiStar_mem_sharp (N := 100) (by norm_num) 12282 12283 (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel),
    logb_bracket_of_Q (N := 100) (by norm_num) (-11188) (-11187) (by norm_num) (by norm_num)
      (by decide +kernel) (Q_le_slBoundSharp 0) (slBoundSharp_le_Q 0) (by decide +kernel)
      (by decide +kernel)⟩

/-- **Table 5** with the sharp rows, Theorem 4.2 (stateful), BXMSS-20 and UXMSS-256 (indeed every
`L`): `123.19 (−114.65)` against the paper's `122.75 (−114.2)`. -/
theorem table5_sf_sharp (L : ℕ) :
    (123.19 ≤ Real.logb 2 (xiStar (sfBoundSharp L)) ∧
      Real.logb 2 (xiStar (sfBoundSharp L)) ≤ 123.20) ∧
    (-114.65 ≤ Real.logb 2 (sfBoundSharp L 0) ∧ Real.logb 2 (sfBoundSharp L 0) ≤ -114.64) :=
  ⟨logb_xiStar_bracket (sf_xiStar_mem_sharp L) (N := 100) (by norm_num) 12319 12320
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
    logb_bracket_of_Q (N := 100) (by norm_num) (-11465) (-11464) (by norm_num) (by norm_num)
      (by decide +kernel) (sfBoundSharp_eq_Q L 0).ge (sfBoundSharp_eq_Q L 0).le
      (by decide +kernel) (by decide +kernel)⟩

/-- **Table 5** with the sharp rows, Theorem 4.1 (full scheme), BXMSS-20 and UXMSS-256 (indeed
every `L`): `121.99 (−111.69)` against the paper's `121.47 (−111.2)`. Rests on the conjectured
SM-DSPR row. -/
theorem table5_full_sharp (L : ℕ) :
    (121.99 ≤ Real.logb 2 (xiStar (fullBoundSharp L)) ∧
      Real.logb 2 (xiStar (fullBoundSharp L)) ≤ 122.00) ∧
    (-111.69 ≤ Real.logb 2 (fullBoundSharp L 0) ∧ Real.logb 2 (fullBoundSharp L 0) ≤ -111.68) :=
  ⟨logb_xiStar_bracket (full_xiStar_mem_sharp L) (N := 100) (by norm_num) 12199 12200
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
    logb_bracket_of_Q (N := 100) (by norm_num) (-11169) (-11168) (by norm_num) (by norm_num)
      (by decide +kernel) (Q_le_fullBoundSharp L 0) (fullBoundSharp_le_Q L 0) (by decide +kernel)
      (by decide +kernel)⟩

/-! ## Gains over the paper's figures -/

/-- Stateless: the sharp rows gain between `0.58` and `0.59` bits of `ξ*` over `slBound`. Both
bounds rest on the conjectured SM-DSPR row. -/
theorem sharp_gain_sl :
    0.58 ≤ Real.logb 2 (xiStar slBoundSharp) - Real.logb 2 (xiStar slBound) ∧
      Real.logb 2 (xiStar slBoundSharp) - Real.logb 2 (xiStar slBound) ≤ 0.59 :=
  logb_xiStar_sub_bracket sl_xiStar_mem_sharp sl_xiStar_mem (N := 100) (by norm_num) 58 59
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-- Stateful: the sharp rows gain between `0.44` and `0.45` bits of `ξ*` over `sfBound L`, for
every `L`. -/
theorem sharp_gain_sf (L : ℕ) :
    0.44 ≤ Real.logb 2 (xiStar (sfBoundSharp L)) - Real.logb 2 (xiStar (sfBound L)) ∧
      Real.logb 2 (xiStar (sfBoundSharp L)) - Real.logb 2 (xiStar (sfBound L)) ≤ 0.45 :=
  logb_xiStar_sub_bracket (sf_xiStar_mem_sharp L) (sf_xiStar_mem L) (N := 100) (by norm_num) 44
    45 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-- Full scheme: the sharp rows gain between `0.52` and `0.53` bits of `ξ*` over `fullBound L`,
for every `L`. Both bounds rest on the conjectured SM-DSPR row. -/
theorem sharp_gain_full (L : ℕ) :
    0.52 ≤ Real.logb 2 (xiStar (fullBoundSharp L)) - Real.logb 2 (xiStar (fullBound L)) ∧
      Real.logb 2 (xiStar (fullBoundSharp L)) - Real.logb 2 (xiStar (fullBound L)) ≤ 0.53 :=
  logb_xiStar_sub_bracket (full_xiStar_mem_sharp L) (full_xiStar_mem L) (N := 100)
    (by norm_num) 52 53 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-! ## Affine forms -/

/-- Stateless, sharp rows: `(36 ξ + 71277)/2^128 + ν ≤ ξ/2^122.83 + 2^-111.87 + ν`, with
`ν = itsrSl (ξ + 1)` as in Claim 6.1. -/
theorem sharp_affine_sl (ξ : ℕ) :
    slBoundSharp ξ ≤ ξ * (2 : ℝ) ^ (-122.83 : ℝ) + (2 : ℝ) ^ (-111.87 : ℝ) + itsrSl (ξ + 1) := by
  have h1 : (36 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-122.83 : ℝ) :=
    le_two_rpow_of_check (x := 36 / 2 ^ 128) (N := 100) (by norm_num) (-12283) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h2 : (71277 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-111.87 : ℝ) :=
    le_two_rpow_of_check (x := 71277 / 2 ^ 128) (N := 100) (by norm_num) (-11187) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h3 : (ξ : ℝ) * (36 / 2 ^ 128) ≤ ξ * (2 : ℝ) ^ (-122.83 : ℝ) := by gcongr
  rw [slBoundSharp_eq]
  linarith

/-- Stateful, sharp rows: `(28 ξ + 10445)/2^128 + ν ≤ ξ/2^123.19 + 2^-114.64 + ν`,
`ν = (ξ + 2)/2^256` as in Claim 6.2, for every `L`. -/
theorem sharp_affine_sf (L ξ : ℕ) :
    sfBoundSharp L ξ ≤
      ξ * (2 : ℝ) ^ (-123.19 : ℝ) + (2 : ℝ) ^ (-114.64 : ℝ) + (ξ + 2) / 2 ^ 256 := by
  have h1 : (28 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-123.19 : ℝ) :=
    le_two_rpow_of_check (x := 28 / 2 ^ 128) (N := 100) (by norm_num) (-12319) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h2 : (10445 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-114.64 : ℝ) :=
    le_two_rpow_of_check (x := 10445 / 2 ^ 128) (N := 100) (by norm_num) (-11464) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h3 : (ξ : ℝ) * (28 / 2 ^ 128) ≤ ξ * (2 : ℝ) ^ (-123.19 : ℝ) := by gcongr
  rw [sfBoundSharp_eq]
  linarith

/-- Full scheme, sharp rows: `(64 ξ + 81723)/2^128 + ν ≤ ξ/2^122 + 2^-111.68 + ν`,
`ν = itsrSl (ξ + 1) + (ξ + 12)/2^256` as in Claim 6.4, for every `L`. -/
theorem sharp_affine_full (L ξ : ℕ) :
    fullBoundSharp L ξ ≤ ξ * (2 : ℝ) ^ (-122 : ℝ) + (2 : ℝ) ^ (-111.68 : ℝ) + itsrSl (ξ + 1) +
      (ξ + 12) / 2 ^ 256 := by
  have h1 : (64 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-122 : ℝ) :=
    le_two_rpow_of_check (x := 64 / 2 ^ 128) (N := 100) (by norm_num) (-12200) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h2 : (81723 / 2 ^ 128 : ℝ) ≤ (2 : ℝ) ^ (-111.68 : ℝ) :=
    le_two_rpow_of_check (x := 81723 / 2 ^ 128) (N := 100) (by norm_num) (-11168) (by norm_num)
      (by push_cast; rfl) (by decide +kernel)
  have h3 : (ξ : ℝ) * (64 / 2 ^ 128) ≤ ξ * (2 : ℝ) ^ (-122 : ℝ) := by gcongr
  rw [fullBoundSharp_eq]
  linarith

end ShrincsSecurity.Concrete.Sharp

end
