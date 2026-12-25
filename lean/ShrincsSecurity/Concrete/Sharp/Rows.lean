module

public import ShrincsSecurity.Concrete.Conventions

/-!
# Sharp classical rows for SM-TCR and S-TCR(Prop), and the `w − 2` SM-UD terms

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Section 6.2, Table 6** (classical
column, p. 77), the statements of **Theorem 4.1** (p. 47), **Theorem 4.2** (p. 47–48) and
**Theorem 4.3** (p. 49), which carry the SM-UD term as `w · InSec^{sm-ud}`.

## The sharp rows

Table 6 bounds both two-stage properties SM-TCR and S-TCR(Prop) classically by
`(2q+1)/|N| + 2q₁/|P|` (`smTcrBound`, `sTcrPropBound`), `q` counting the queries of both stages in
the `|N|` summand and `q₁` those of the first stage in the `|P|` summand. The sharp classical rows
drop both factors `2`:

* `smTcrSharp N P q q₁ = (q + 1)/|N| + q₁/|P|`;
* `sTcrPropSharp N P q q₁ = (q + 1)/|N| + q₁/|P|`.

`smTcrSharp` is the expression of the SM-TCR-EXCL row of Table 6 (Theorem E.1,
`smTcrExclBound`), `smTcrSharp_eq_smTcrExclBound`. Both sharp rows are below the rows of Table 6
for nonnegative counts and space sizes (`smTcrSharp_le`, `sTcrPropSharp_le`); the difference is
exactly `q/|N| + q₁/|P|` (`smTcrBound_eq_sharp_add`, `sTcrPropBound_eq_sharp_add`).

## The SM-UD terms

The paper states Theorems 4.1, 4.2 and 4.3 with the SM-UD term `w · InSec^{sm-ud}` (`w = 16`), and
`Concrete.Paths` evaluates `16 · smUdBound`. The formal theorems carry the sum over the `w − 2`
hybrid transitions on **every** path:

* stateful, Theorem 4.2: `Fxmss.Rom.theorem_4_2`, `Σ_{γ < P.w − 2} Adv^{sm-ud}(B₃,γ)`;
* stateless, Theorem 4.3: `Slhdsa.theorem_4_3`, `Σ_{γ < vp.params.w − 2} Adv^{sm-ud}(B_ud γ)`;
* full scheme, Theorem 4.1: `Shrincs.theorem_4_1_full`, both sums over `γ < vp.params.w − 2`
  (stateful `B3S γ` and stateless `Slhdsa.B_ud γ`);

the `w · ε` forms (`theorem_4_2_of_ud_le`, `theorem_4_3_of_ud_le`, `theorem_4_1_full_of_ud_le`)
are relaxations of these. At the parameters of Table 1, `w − 2 = 14` (`shrincs_w_sub_two`), and
`14 · smUdBound ≤ 16 · smUdBound` (`smUd_sub_two_le`, `smUd_fourteen_le_sixteen`).
-/

@[expose] public section

namespace ShrincsSecurity.Concrete.Sharp

open ShrincsSecurity.Concrete ShrincsSecurity.Scheme

/-- **Sharp SM-TCR row** (classical): `(q + 1)/|N| + q₁/|P|`, with `q` the queries of both stages
(`|N|` summand) and `q₁` those of the first stage (`|P|` summand); replaces `smTcrBound`. -/
noncomputable def smTcrSharp (N P q q₁ : ℝ) : ℝ := (q + 1) / N + q₁ / P

/-- **Sharp S-TCR(Prop) row** (classical): `(q + 1)/|N| + q₁/|P|`, the same counts as
`smTcrSharp`; replaces `sTcrPropBound`. -/
noncomputable def sTcrPropSharp (N P q q₁ : ℝ) : ℝ := (q + 1) / N + q₁ / P

/-- The sharp SM-TCR row is the SM-TCR-EXCL row of Table 6 (Theorem E.1). -/
theorem smTcrSharp_eq_smTcrExclBound (N P q q₁ : ℝ) :
    smTcrSharp N P q q₁ = smTcrExclBound N P q q₁ := rfl

theorem sTcrPropSharp_eq_smTcrSharp (N P q q₁ : ℝ) :
    sTcrPropSharp N P q q₁ = smTcrSharp N P q q₁ := rfl

/-- The Table 6 SM-TCR row exceeds the sharp row by exactly `q/|N| + q₁/|P|`. -/
theorem smTcrBound_eq_sharp_add (N P q q₁ : ℝ) :
    smTcrBound N P q q₁ = smTcrSharp N P q q₁ + q / N + q₁ / P := by
  unfold smTcrBound smTcrSharp
  ring

/-- The Table 6 S-TCR(Prop) row exceeds the sharp row by exactly `q/|N| + q₁/|P|`. -/
theorem sTcrPropBound_eq_sharp_add (N P q q₁ : ℝ) :
    sTcrPropBound N P q q₁ = sTcrPropSharp N P q q₁ + q / N + q₁ / P := by
  unfold sTcrPropBound sTcrPropSharp
  ring

/-- The sharp SM-TCR row is below the row of Table 6. -/
theorem smTcrSharp_le {N P q q₁ : ℝ} (hq : 0 ≤ q) (hq₁ : 0 ≤ q₁) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    smTcrSharp N P q q₁ ≤ smTcrBound N P q q₁ := by
  rw [smTcrBound_eq_sharp_add]
  have : 0 ≤ q / N := div_nonneg hq hN
  have : 0 ≤ q₁ / P := div_nonneg hq₁ hP
  linarith

/-- The sharp S-TCR(Prop) row is below the row of Table 6. -/
theorem sTcrPropSharp_le {N P q q₁ : ℝ} (hq : 0 ≤ q) (hq₁ : 0 ≤ q₁) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    sTcrPropSharp N P q q₁ ≤ sTcrPropBound N P q q₁ := by
  rw [sTcrPropBound_eq_sharp_add]
  have : 0 ≤ q / N := div_nonneg hq hN
  have : 0 ≤ q₁ / P := div_nonneg hq₁ hP
  linarith

/-- At the parameters of Table 1, the formal SM-UD sums run over `w − 2 = 14` transitions. -/
theorem shrincs_w_sub_two : shrincs.w - 2 = 14 := by
  rw [shrincs_verification.1]

/-- `w − 2` copies of the SM-UD row are at most the paper's `w` copies. -/
theorem smUd_sub_two_le (w : ℕ) {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) :
    ((w - 2 : ℕ) : ℝ) * smUdBound M q ≤ w * smUdBound M q := by
  have h0 : 0 ≤ smUdBound M q := div_nonneg hq hM
  have hw : ((w - 2 : ℕ) : ℝ) ≤ w := by exact_mod_cast Nat.sub_le w 2
  exact mul_le_mul_of_nonneg_right hw h0

/-- At `w = 16`: the `14` SM-UD terms of the formal theorems against the paper's `16`. -/
theorem smUd_fourteen_le_sixteen {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) :
    14 * smUdBound M q ≤ 16 * smUdBound M q := by
  have h := smUd_sub_two_le shrincs.w hM hq
  rw [shrincs_w_sub_two, shrincs_verification.1] at h
  exact_mod_cast h

end ShrincsSecurity.Concrete.Sharp

end
