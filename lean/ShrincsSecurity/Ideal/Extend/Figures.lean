module

public import ShrincsSecurity.Ideal.Extend.Bound
public import ShrincsSecurity.Concrete.Sharp.Figures

/-!
# The certified figure of the extended ideal-model bound

`SHRINCS-Security-Analysis.pdf`, Table 5 (classical column) read as in Section 6.1 for
`Extend.boundG` (`Ideal/Extend/Bound.lean`): `log₂ ξ*`, `ξ* = xiStar boundG` the least hash-query
count at which the bound reaches `1`, and `log₂ boundG(0)`.

## What is certified

Exactly as in `Concrete.Figures` and `Concrete.Sharp.Figures`: `log₂ ξ*` in a bracket
`[Y, Y + 0.01]` from an explicit pair `ξ₀ < ξ* ≤ ξ₁` (`Concrete.xiStar_bracket` with
`boundG_mono`), `boundG ξ₀ < 1` checked on a rational upper bound and `1 ≤ boundG ξ₁` on a rational
lower bound by the kernel; `log₂ boundG(0)` in a bracket of width `0.01`. The rational bounds use
`ITSR.Concrete.ShrincsSl.gammaHi` for `Γ` from above (`itsrSlQ`) and `gammaLoQ 12` from below. The
figure rests on the **conjectured** SM-DSPR row of Table 6 (`dsprRow`), as the paper's does.

## Results

* `log₂ ξ* ∈ [122.23, 122.24]`, `log₂ boundG(0) ∈ [−111.69, −111.68]` (`figure_boundG`), against
  the paper's full-scheme figure `121.47 (−111.2)` (Theorem 4.1, certified `[121.47, 121.48]` in
  `Concrete.table5_full`) and the sharp sum's `[121.99, 122.00]`, `[−111.69, −111.68]`
  (`Concrete.Sharp.table5_full_sharp`).
* Gain in `log₂ ξ*` over the paper's `fullBound L`: `[0.76, 0.77]` (`gain_boundG_paper`); over the
  sharp sum `fullBoundSharp L`: `[0.24, 0.25]` (`gain_boundG_sharp`), for every `L`.

The gains come from the slope: `54` for `boundG` against `92` in the paper and `64` in the sharp
sum, the constants and `ν` terms being at most theirs (`boundG_le_fullBound`,
`boundG_le_fullBoundSharp`).
-/

@[expose] public section

namespace ShrincsSecurity.Ideal.Extend

open ShrincsSecurity.Concrete

/-! ## Rational enclosures -/

/-- Upper enclosure of `boundG`. -/
def boundGHiQ (ξ : ℕ) : ℚ := (54 * ξ + 81722) / 2 ^ 128 + itsrSlQ (ξ + 1) + (ξ + 12) / 2 ^ 256

/-- Lower enclosure of `boundG`. -/
def boundGLoQ (ξ : ℕ) : ℚ := (54 * ξ + 81722) / 2 ^ 128 + (ξ + 2) * gamLoQ + (ξ + 12) / 2 ^ 256

theorem boundG_le_Q (ξ : ℕ) : boundG ξ ≤ boundGHiQ ξ := by
  rw [boundG, boundGHiQ]; push_cast; linarith [itsrSl_le_Q (ξ + 1)]

theorem Q_le_boundG (ξ : ℕ) : (boundGLoQ ξ : ℝ) ≤ boundG ξ := by
  rw [boundG, boundGLoQ]; push_cast
  linarith [add_two_mul_Gam_le_itsrSl ξ, add_two_mul_lo_le ξ]

/-! ## Locating `ξ*` -/

/-- `boundG` is below `1` at this count. -/
def boundGXi₀ : ℕ := 6275786868185655950290523831710271683
/-- `boundG` is at least `1` at this count. -/
def boundGXi₁ : ℕ := 6276892498546498333867963697029742715

theorem boundG_xiStar_mem : boundGXi₀ < xiStar boundG ∧ xiStar boundG ≤ boundGXi₁ :=
  xiStar_bracket boundG_mono (lt_one_of_Q (boundG_le_Q _) (by decide +kernel))
    (one_le_of_Q (Q_le_boundG _) (by decide +kernel))

/-! ## The figure -/

/-- **The figure of the extended bound**: `122.23 (−111.69)`, against the paper's full-scheme
`121.47 (−111.2)` (Table 5, Theorem 4.1) and the sharp sum's `121.99 (−111.69)`. Rests on the
conjectured SM-DSPR row. -/
theorem figure_boundG :
    (122.23 ≤ Real.logb 2 (xiStar boundG) ∧ Real.logb 2 (xiStar boundG) ≤ 122.24) ∧
    (-111.69 ≤ Real.logb 2 (boundG 0) ∧ Real.logb 2 (boundG 0) ≤ -111.68) :=
  ⟨logb_xiStar_bracket boundG_xiStar_mem (N := 100) (by norm_num) 12223 12224 (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel),
    logb_bracket_of_Q (N := 100) (by norm_num) (-11169) (-11168) (by norm_num) (by norm_num)
      (by decide +kernel) (Q_le_boundG 0) (boundG_le_Q 0) (by decide +kernel)
      (by decide +kernel)⟩

/-! ## Gains over the paper's and the sharp figures -/

/-- The extended bound gains between `0.76` and `0.77` bits of `ξ*` over the paper's
`fullBound L` (Claim 6.4), for every `L`. Both bounds rest on the conjectured SM-DSPR row. -/
theorem gain_boundG_paper (L : ℕ) :
    0.76 ≤ Real.logb 2 (xiStar boundG) - Real.logb 2 (xiStar (fullBound L)) ∧
      Real.logb 2 (xiStar boundG) - Real.logb 2 (xiStar (fullBound L)) ≤ 0.77 :=
  logb_xiStar_sub_bracket boundG_xiStar_mem (full_xiStar_mem L) (N := 100) (by norm_num) 76 77
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The extended bound gains between `0.24` and `0.25` bits of `ξ*` over the sharp sum
`Sharp.fullBoundSharp L`, for every `L`. Both bounds rest on the conjectured SM-DSPR row. -/
theorem gain_boundG_sharp (L : ℕ) :
    0.24 ≤ Real.logb 2 (xiStar boundG) - Real.logb 2 (xiStar (Sharp.fullBoundSharp L)) ∧
      Real.logb 2 (xiStar boundG) - Real.logb 2 (xiStar (Sharp.fullBoundSharp L)) ≤ 0.25 :=
  logb_xiStar_sub_bracket boundG_xiStar_mem (Sharp.full_xiStar_mem_sharp L) (N := 100)
    (by norm_num) 24 25 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end ShrincsSecurity.Ideal.Extend

end
