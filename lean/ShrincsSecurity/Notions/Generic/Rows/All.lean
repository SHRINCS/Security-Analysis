module

public import ShrincsSecurity.Notions.Generic.Rows.TargetSlice
public import ShrincsSecurity.Notions.Generic.Rows.SmTcr
public import ShrincsSecurity.Notions.Generic.Rows.SmTcrE1
public import ShrincsSecurity.Notions.Generic.Rows.STcrProp
public import ShrincsSecurity.Notions.Generic.Rows.Collection
public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue
public import ShrincsSecurity.Notions.Generic.Rows.Prf
public import ShrincsSecurity.Notions.Generic.Rows.SmUd
public import ShrincsSecurity.Notions.Generic.Rows.SmPre

/-!
# Classical random-oracle rows of Table 6

Umbrella module for `ShrincsSecurity.Notions.Generic.Rows`: stand-alone classical ROM games and
bounds for the generic rows of **Table 6** (main paper, p. 77).

* SM-TCR (Definition 4.4), sharp: `SmTcr.succ_le`, `(q₂ + 1)/|N| + q₁/|P|`; derived from
  Theorem E.1 at the trivial partition in `SmTcr.succ_le_viaE1` (`SmTcrE1`).
* `S-TCR(Prop)` (Definition 4.8, bounded search), sharp: `STcrProp.succ_le`,
  `(q₂ + 1)/|N| + q₁/|P|`, for every `Prop`.
* With the collection oracle (Lemma 4.1): `SmTcr.collSucc_le`, `STcrProp.collSucc_le`,
  `(q₂ + 1)/|N| + 3q₁/|P|`.
* PRF (Definition 4.3): `Prf.advantage_le`, `q/|K|`.
* SM-UD (Definition 4.6): `SmUd.advantage_le`, `(q₁ + q₂)/|M|`.
* SM-PRE (Definition 4.5): `SmPre.succ_le`, `(q₁ + q₂ + 1)/|N| + (q₁ + q₂ + 1)/|M|`.
-/
