module

public import ShrincsSecurity.Concrete.Paths
public import ShrincsSecurity.Concrete.Sharp.Paths

/-!
# The closed form of the ideal-model bound

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 with every term replaced by its classical ideal-model
bound at the query counts the Lean reductions make (Section 6.3 for the counts; Table 6 for the
rows), and its comparison with the paper's figure `Concrete.fullBound` (Claim 6.4).

`idealBound N D w Vsf Vsl qh ξ itsr dspr εgc` lists the terms in the order of
`Ideal.succ_lift_le`:

* the two PRF terms: `0` (the keys are the tables of the random functions, `Ideal/Prf*.lean`);
* SM-rTCR of `B₀`: `(q_h + 2)/|Digest| + (q_h + 1)/|Y|`; DI-Repro of `B₁⁺`: `q_h/|Y|`;
* the seven stateful collection terms at `q₂ = ξ + V_sf`: S-TCR(Prop) `(q₂+1)/|Y| + ε_gc`,
  `(w − 2)` SM-UD `q₂/|Y|`, SM-TCR `(q₂+1)/|Y|`, SM-PRE `2(q₂+1)/|Y|`, SM-TCR twice and SM-TCR-EXCL
  once `(q₂+1)/|Y|`;
* the stateless terms at `q₂ = ξ + V_sl`: ITSR (`itsr`), `(w − 2)` SM-UD `q₂/|Y|`, SM-PRE
  `2(q₂+1)/|Y|`, eight SM-TCR terms `(q₂+1)/|Y|` (five reductions, one counted three times),
  SM-DSPR (`dspr`, the conjectured row).

Collection queries are free: the reductions' first stages never see the public seed.
-/

@[expose] public section

open ENNReal

namespace ShrincsSecurity.Ideal

/-- **The closed form** of the ideal-model Theorem 4.1 (see the module docstring). -/
noncomputable def idealBound (N D : ℝ≥0∞) (w Vsf Vsl qh ξ : ℕ) (itsr dspr εgc : ℝ≥0∞) :
    ℝ≥0∞ :=
  ((((qh + 1 : ℕ) : ℝ≥0∞) + 1) / D + ((qh + 1 : ℕ) : ℝ≥0∞) / N) + (qh : ℝ≥0∞) / N +
  ((((ξ + Vsf + 1 : ℕ) : ℝ≥0∞) / N + εgc) +
    ((w - 2 : ℕ) : ℝ≥0∞) * (((ξ + Vsf : ℕ) : ℝ≥0∞) / N) +
    ((ξ + Vsf + 1 : ℕ) : ℝ≥0∞) / N +
    (((ξ + Vsf + 1 : ℕ) : ℝ≥0∞) / N + ((ξ + Vsf + 1 : ℕ) : ℝ≥0∞) / N) +
    3 * (((ξ + Vsf + 1 : ℕ) : ℝ≥0∞) / N)) +
  (itsr + ((w - 2 : ℕ) : ℝ≥0∞) * (((ξ + Vsl : ℕ) : ℝ≥0∞) / N) +
    (((ξ + Vsl + 1 : ℕ) : ℝ≥0∞) / N + ((ξ + Vsl + 1 : ℕ) : ℝ≥0∞) / N) +
    8 * (((ξ + Vsl + 1 : ℕ) : ℝ≥0∞) / N) + dspr)

theorem natCast_mul_inv_two_pow (n k : ℕ) :
    (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal ((n : ℝ) / 2 ^ k) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow
    (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- **The closed form at the SHRINCS spaces** (`|Y| = 2^128`, `|Digest| = 2^256`, `w = 16`,
`V_sf = 497`, `V_sl = 2741`) with `q_h ≤ ξ`: at most
`(47 ξ + 76239)/2^128 + (ξ + 2)/2^256 + itsr + dspr + ε_gc`. -/
theorem idealBound_shrincs_le {qh ξ : ℕ} (hqh : qh ≤ ξ) (itsr dspr εgc : ℝ≥0∞) :
    idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc ≤
      ENNReal.ofReal ((47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256) + itsr + dspr + εgc := by
  have hM : (qh + 1) + qh + ((ξ + 498) + 14 * (ξ + 497) + (ξ + 498) + ((ξ + 498) + (ξ + 498)) +
      3 * (ξ + 498)) + (14 * (ξ + 2741) + ((ξ + 2742) + (ξ + 2742)) + 8 * (ξ + 2742)) ≤
      47 * ξ + 76239 := by omega
  have hD : qh + 2 ≤ ξ + 2 := by omega
  calc idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc
      = (((qh + 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
          (((qh + 1) + qh + ((ξ + 498) + 14 * (ξ + 497) + (ξ + 498) +
            ((ξ + 498) + (ξ + 498)) + 3 * (ξ + 498)) + (14 * (ξ + 2741) +
            ((ξ + 2742) + (ξ + 2742)) + 8 * (ξ + 2742)) : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ 128)⁻¹) + itsr + dspr + εgc := by
        unfold idealBound
        simp only [div_eq_mul_inv]
        push_cast
        ring
    _ ≤ (((ξ + 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
          ((47 * ξ + 76239 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) + itsr + dspr + εgc := by
        gcongr
    _ = ENNReal.ofReal ((47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256) + itsr + dspr + εgc := by
        rw [natCast_mul_inv_two_pow, natCast_mul_inv_two_pow, ← ENNReal.ofReal_add
          (by positivity) (by positivity), add_comm (ENNReal.ofReal _)]
        push_cast
        ring_nf

/-- The closed form plus the two keyed-function terms at the SHRINCS spaces, under the paper's
ITSR and SM-DSPR rows and `ε_gc ≤ 2^-994`, is at most
`(51 ξ + 81722)/2^128 + itsrSl (ξ + 1) + (ξ + 12)/2^256`, hence at most any `F` above it. -/
theorem idealBound_le_ofReal_of {F : ℝ} {qh ξ : ℕ} (hqh : qh ≤ ξ) {itsr dspr εgc : ℝ≥0∞}
    (hitsr : itsr ≤ ENNReal.ofReal (Concrete.itsrSl (ξ + 1)))
    (hdspr : dspr ≤ ENNReal.ofReal (Concrete.dsprRow (ξ + 2741)))
    (hgc : εgc ≤ ENNReal.ofReal (1 / 2 ^ 994))
    (hF : (51 * ξ + 81722) / 2 ^ 128 + Concrete.itsrSl (ξ + 1) + (ξ + 12) / 2 ^ 256 ≤ F) :
    idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc +
        (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128 ≤
      ENNReal.ofReal F := by
  have hprf : (ξ : ℝ≥0∞) / 2 ^ 128 = ENNReal.ofReal ((ξ : ℝ) / 2 ^ 128) := by
    rw [div_eq_mul_inv, natCast_mul_inv_two_pow]
  refine (add_le_add (add_le_add (idealBound_shrincs_le hqh itsr dspr εgc) le_rfl) le_rfl).trans ?_
  have hi : 0 ≤ Concrete.itsrSl (ξ + 1) :=
    (mul_nonneg (by positivity) Concrete.Gam_nonneg).trans (Concrete.mul_Gam_le_itsrSl _)
  have hd : 0 ≤ Concrete.dsprRow (ξ + 2741) := by
    unfold Concrete.dsprRow Concrete.smDsprBound; positivity
  have h0 : (0 : ℝ) ≤ (47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256 := by positivity
  calc ENNReal.ofReal ((47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256) + itsr + dspr + εgc +
          (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128
      ≤ ENNReal.ofReal ((47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256) +
          ENNReal.ofReal (Concrete.itsrSl (ξ + 1)) + ENNReal.ofReal (Concrete.dsprRow (ξ + 2741)) +
          ENNReal.ofReal (1 / 2 ^ 994) + ENNReal.ofReal ((ξ : ℝ) / 2 ^ 128) +
          ENNReal.ofReal ((ξ : ℝ) / 2 ^ 128) := by
        rw [hprf]; gcongr
    _ = ENNReal.ofReal ((47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256 +
          Concrete.itsrSl (ξ + 1) + Concrete.dsprRow (ξ + 2741) + 1 / 2 ^ 994 +
          (ξ : ℝ) / 2 ^ 128 + (ξ : ℝ) / 2 ^ 128) := by
        symm
        have h4 : (0 : ℝ) ≤ (47 * ξ + 76239) / 2 ^ 128 + (ξ + 2) / 2 ^ 256 +
            Concrete.itsrSl (ξ + 1) + Concrete.dsprRow (ξ + 2741) + 1 / 2 ^ 994 + (ξ : ℝ) / 2 ^ 128 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 hi) hd) (by positivity)) (by positivity)
        rw [ENNReal.ofReal_add h4 (by positivity),
          ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h0 hi) hd) (by positivity))
            (by positivity),
          ENNReal.ofReal_add (add_nonneg (add_nonneg h0 hi) hd) (by positivity),
          ENNReal.ofReal_add (add_nonneg h0 hi) hd, ENNReal.ofReal_add h0 hi]
    _ ≤ ENNReal.ofReal F := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold Concrete.dsprRow Concrete.smDsprBound
        have hξ : (0 : ℝ) ≤ ξ := Nat.cast_nonneg ξ
        have h994 : (1 : ℝ) / 2 ^ 994 ≤ 10 / 2 ^ 256 :=
          (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
            (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        generalize (1 : ℝ) / 2 ^ 994 = e at h994 ⊢
        have hlin : (47 * (ξ : ℝ) + 76239) / 2 ^ 128 + (2 * (ξ + 2741) + 1) / 2 ^ 128 +
            (ξ : ℝ) / 2 ^ 128 + (ξ : ℝ) / 2 ^ 128 ≤ (51 * ξ + 81722) / 2 ^ 128 := by
          rw [← add_div, ← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hD : ((ξ : ℝ) + 2) / 2 ^ 256 + 10 / 2 ^ 256 = (ξ + 12) / 2 ^ 256 := by ring
        linarith

/-- **Comparison with the paper's figure** (Claim 6.4, `Concrete.fullBound`): the closed form
plus the two keyed-function terms `ξ/|K|` (`Ideal/PrfAccess.lean`, `|K| = 2^128`), with the ITSR
term at most the paper's `itsrSl (ξ + 1)`, the SM-DSPR term at most the conjectured row at
`ξ + V_sl` and `ε_gc ≤ 2^-994` (Lemma 3.2, `Scheme.Grinding.epsGc_shrincs_lt`), is at most the
paper's bound `(92 ξ + 112115)/2^128 + ν(ξ) + (ξ + 12)/2^256`, for every `L`. -/
theorem idealBound_le_fullBound (L : ℕ) {qh ξ : ℕ} (hqh : qh ≤ ξ) {itsr dspr εgc : ℝ≥0∞}
    (hitsr : itsr ≤ ENNReal.ofReal (Concrete.itsrSl (ξ + 1)))
    (hdspr : dspr ≤ ENNReal.ofReal (Concrete.dsprRow (ξ + 2741)))
    (hgc : εgc ≤ ENNReal.ofReal (1 / 2 ^ 994)) :
    idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc +
        (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128 ≤
      ENNReal.ofReal (Concrete.fullBound L ξ) := by
  refine idealBound_le_ofReal_of hqh hitsr hdspr hgc ?_
  rw [Concrete.fullBound_eq]
  have hξ : (0 : ℝ) ≤ ξ := Nat.cast_nonneg ξ
  have : (51 * (ξ : ℝ) + 81722) / 2 ^ 128 ≤ (92 * ξ + 112115) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Comparison with the sharpened figure** (`Concrete.Sharp.fullBoundSharp`,
`(64 ξ + 81723)/2^128 + ν(ξ) + (ξ + 12)/2^256`), under the same hypotheses. -/
theorem idealBound_le_fullBoundSharp (L : ℕ) {qh ξ : ℕ} (hqh : qh ≤ ξ) {itsr dspr εgc : ℝ≥0∞}
    (hitsr : itsr ≤ ENNReal.ofReal (Concrete.itsrSl (ξ + 1)))
    (hdspr : dspr ≤ ENNReal.ofReal (Concrete.dsprRow (ξ + 2741)))
    (hgc : εgc ≤ ENNReal.ofReal (1 / 2 ^ 994)) :
    idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr dspr εgc +
        (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128 ≤
      ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) := by
  refine idealBound_le_ofReal_of hqh hitsr hdspr hgc ?_
  rw [Concrete.Sharp.fullBoundSharp_eq]
  have hξ : (0 : ℝ) ≤ ξ := Nat.cast_nonneg ξ
  have : (51 * (ξ : ℝ) + 81722) / 2 ^ 128 ≤ (64 * ξ + 81723) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

end ShrincsSecurity.Ideal

end
