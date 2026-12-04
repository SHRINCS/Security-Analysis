module

public import ShrincsSecurity.Concrete.Sharp.Rows
public import ShrincsSecurity.Concrete.Sharp.Paths
public import ShrincsSecurity.Concrete.Sharp.Figures
public import ShrincsSecurity.Concrete.Sharp.Links

/-!
# Section 6 with the sharp classical rows

Umbrella module for `ShrincsSecurity.Concrete.Sharp`: the classical figures of the main paper
(Table 5, p. 76; Claims 6.1, 6.2, 6.4) re-evaluated with the sharp SM-TCR and S-TCR(Prop) rows
`(q + 1)/|N| + q₁/|P|` in place of Table 6's `(2q + 1)/|N| + 2q₁/|P|` (p. 77) and with the
`w − 2 = 14` SM-UD terms of the formal Theorems 4.1–4.3 in place of the paper's `w = 16`.

* Table 6, SM-TCR and S-TCR(Prop) rows (`Sharp.Rows`): `smTcrSharp`, `sTcrPropSharp`,
  `smTcrSharp_le`, `sTcrPropSharp_le`, `smTcrSharp_eq_smTcrExclBound`.
* `w · InSec^{sm-ud}` of Theorems 4.1–4.3 (`Sharp.Rows`): `shrincs_w_sub_two`,
  `smUd_sub_two_le`, `smUd_fourteen_le_sixteen`.
* Claims 6.1, 6.2, 6.4, closed forms (`Sharp.Paths`): `slBoundSharp_eq`, `sfBoundSharp_eq`,
  `fullBoundSharp_eq`, and `slBoundSharp_le`, `sfBoundSharp_le`, `fullBoundSharp_le`.
* Section 6.8, Convention M (`Sharp.Paths`): `sfSumSharp_budget`, `slSumSharp_budget`.
* Table 5, classical column (`Sharp.Figures`): `table5_sl_sharp`, `table5_sf_sharp`,
  `table5_full_sharp`, `sharp_gain_sl`, `sharp_gain_sf`, `sharp_gain_full`, `sharp_affine_*`.
* Links to the random-oracle games (`Sharp.Links`): `smTcrSharp_succ`, `sTcrPropSharp_succ`
  (the sharp rows are `Notions.Generic.Rows.SmTcr.succ_le`, `STcrProp.succ_le`), and
  `prfBound_advantage`, `smUdBound_advantage`, `smPreBound_succ` (the unchanged rows are
  `Rows.Prf.advantage_le`, `Rows.SmUd.advantage_le`, `Rows.SmPre.succ_le`).
-/
