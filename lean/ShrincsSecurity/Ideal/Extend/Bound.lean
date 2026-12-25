module

public import ShrincsSecurity.Ideal.Bound

/-!
# The closed form of the extended ideal-model bound

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 in the classical ideal model (`Ideal/Theorem.lean`),
extended by a stage-1 term `q₁/|K|`: the structure phase may query the three seed-carrying
functions `Th_λ` (incl. `H_grind`), `H_msg^sl` and `H_msg^sf`, and these stage-1 queries count
towards their budgets `ξ`, `ξ` and `q_h ≤ ξ`, so `q₁ ≤ 3 ξ`.

At the SHRINCS spaces (`|Y| = |K| = 2^128`, `|Digest| = 2^256`, `w = 16`, `V_sf = 497`,
`V_sl = 2741`), with the ITSR term at most `itsrSl (ξ + 1)` (Theorem F.2), the SM-DSPR term at most
the conjectured row of Table 6 at `ξ + V_sl` and `ε_gc ≤ 2^-994` (Lemma 3.2), the extended bound is
at most

`boundG ξ = (54 ξ + 81722)/2^128 + itsrSl (ξ + 1) + (ξ + 12)/2^256`,

term by term (`Ideal.idealBound_le_ofReal_of`):

* `47 ξ + 76239` over `2^128`: the `|Y|` summands of `Ideal.idealBound` with `q_h ≤ ξ`
  (`Ideal.idealBound_shrincs_le`);
* `2 ξ + 5483 = 2 (ξ + 2741) + 1` over `2^128`: the SM-DSPR row `dsprRow (ξ + V_sl)`;
* `2 ξ` over `2^128`: the two keyed-function terms `ξ/|K|` (`PRF`, `PRF_msg`,
  `Ideal/PrfAccess.lean`); with the above, slope `51` and constant `81722`;
* `3 ξ` over `2^128`: the stage-1 term `q₁/|K|` with `q₁ ≤ 3 ξ`; slope `54`;
* `itsrSl (ξ + 1)`: the ITSR term (Theorem F.2);
* `(ξ + 2)/2^256`: the SM-rTCR term of `B₀` over `|Digest|`, and `10/2^256` absorbing
  `ε_gc ≤ 2^-994`.

`boundG` is below the paper's figure `Concrete.fullBound L` (slope `92`, Claim 6.4) and the
sharpened sum `Concrete.Sharp.fullBoundSharp L` (slope `64`) for every `L`. Its certified figures
are in `Ideal/Extend/Figures.lean`.
-/

@[expose] public section

open ENNReal

namespace ShrincsSecurity.Ideal.Extend

/-- **The closed form of the extended bound** at the SHRINCS spaces (see the module docstring):
`(54 ξ + 81722)/2^128 + itsrSl (ξ + 1) + (ξ + 12)/2^256`, the slope `54` being `51` from
`idealBound` plus the two keyed terms `ξ/|K|`, plus `3` from the stage-1 term `q₁/|K|`,
`q₁ ≤ 3 ξ`. -/
noncomputable def boundG (ξ : ℕ) : ℝ :=
  (54 * ξ + 81722) / 2 ^ 128 + Concrete.itsrSl (ξ + 1) + (ξ + 12) / 2 ^ 256

/-- **The extended ideal-model bound at the SHRINCS spaces**: the closed form of Theorem 4.1, the
two keyed-function terms `ξ/|K|` and the stage-1 term `q₁/|K|` (`|K| = 2^128`, `q₁ ≤ 3 ξ`), under
`q_h ≤ ξ`, the paper's ITSR row, the conjectured SM-DSPR row and `ε_gc ≤ 2^-994`, are at most
`boundG ξ`. -/
theorem idealBound_add_le_boundG {qh ξ q₁ : ℕ} (hqh : qh ≤ ξ) (hq₁ : q₁ ≤ 3 * ξ)
    {itsr dspr εgc : ℝ≥0∞}
    (hitsr : itsr ≤ ENNReal.ofReal (Concrete.itsrSl (ξ + 1)))
    (hdspr : dspr ≤ ENNReal.ofReal (Concrete.dsprRow (ξ + 2741)))
    (hgc : εgc ≤ ENNReal.ofReal (1 / 2 ^ 994)) :
    idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc +
        (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128 + (q₁ : ℝ≥0∞) / 2 ^ 128 ≤
      ENNReal.ofReal (boundG ξ) := by
  have hF : (51 * ξ + 81722) / 2 ^ 128 + Concrete.itsrSl (ξ + 1) + (ξ + 12) / 2 ^ 256 =
      boundG ξ - 3 * ξ / 2 ^ 128 := by
    unfold boundG; ring
  have hi : 0 ≤ Concrete.itsrSl (ξ + 1) :=
    (mul_nonneg (by positivity) Concrete.Gam_nonneg).trans (Concrete.mul_Gam_le_itsrSl _)
  have h0 : 0 ≤ boundG ξ - 3 * ξ / 2 ^ 128 := by rw [← hF]; positivity
  have h3 : (q₁ : ℝ≥0∞) / 2 ^ 128 ≤ ENNReal.ofReal (3 * ξ / 2 ^ 128) := by
    rw [div_eq_mul_inv, natCast_mul_inv_two_pow]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by exact_mod_cast hq₁) (by positivity))
  calc _ ≤ ENNReal.ofReal (boundG ξ - 3 * ξ / 2 ^ 128) + ENNReal.ofReal (3 * ξ / 2 ^ 128) :=
        add_le_add (idealBound_le_ofReal_of hqh hitsr hdspr hgc hF.le) h3
    _ = ENNReal.ofReal (boundG ξ) := by
        rw [← ENNReal.ofReal_add h0 (by positivity), sub_add_cancel]

/-- **Comparison with the paper's figure** (Claim 6.4, `Concrete.fullBound`, slope `92`): the
extended bound is below it for every `L`. -/
theorem boundG_le_fullBound (L ξ : ℕ) : boundG ξ ≤ Concrete.fullBound L ξ := by
  rw [Concrete.fullBound_eq, boundG]
  have hξ : (0 : ℝ) ≤ ξ := Nat.cast_nonneg ξ
  have : (54 * (ξ : ℝ) + 81722) / 2 ^ 128 ≤ (92 * ξ + 112115) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Comparison with the sharpened figure** (`Concrete.Sharp.fullBoundSharp`, slope `64`): the
extended bound is below it for every `L`. -/
theorem boundG_le_fullBoundSharp (L ξ : ℕ) : boundG ξ ≤ Concrete.Sharp.fullBoundSharp L ξ := by
  rw [Concrete.Sharp.fullBoundSharp_eq, boundG]
  have hξ : (0 : ℝ) ≤ ξ := Nat.cast_nonneg ξ
  have : (54 * (ξ : ℝ) + 81722) / 2 ^ 128 ≤ (64 * ξ + 81723) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- `boundG` is nondecreasing in `ξ` (for `Concrete.xiStar_bracket`). -/
theorem boundG_mono : Monotone boundG := by
  intro a b h
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [boundG, boundG]
  gcongr ?_ + ?_ + ?_
  · gcongr
  · exact Concrete.itsrSl_mono (by omega)
  · gcongr

end ShrincsSecurity.Ideal.Extend

end
