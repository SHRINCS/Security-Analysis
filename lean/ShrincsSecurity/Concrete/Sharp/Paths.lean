module

public import ShrincsSecurity.Concrete.Paths
public import ShrincsSecurity.Concrete.Sharp.Rows

/-!
# Theorems 4.1–4.3 at the proposed parameters with the sharp classical rows

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`): the sums of `Concrete.Paths` for
**Theorem 4.2** (p. 47–48), **Theorem 4.3** (p. 49) and **Claim 6.3** Eq. (6) (Theorem 4.1),
with the conventions of **Section 6.3** (p. 77–78), re-evaluated with the sharp rows of
`Sharp.Rows`.

## What changes

Relative to `sfSum`, `slSum`, `fullSum` (`Concrete.Paths`) exactly two things change:

* every SM-TCR row `smTcrBound` and the S-TCR(Prop) row `sTcrPropBound` of Table 6 is replaced by
  its sharp row `smTcrSharp`, `sTcrPropSharp` (`(q + 1)/|N| + q₁/|P|`): on the stateful path the
  S-TCR(Prop) term of `H_grind` and the SM-TCR terms of `F`, `Th_lsf`, `H`; on the stateless path
  the SM-TCR terms of `F` (`q₃`), `F` (`q₇`), `H`, `Th_k`, `Th_lsl` and `3 ·` `F` (`q₈`);
* the SM-UD factor `w = 16` is replaced by `w − 2 = 14`, the number of SM-UD terms of the formal
  theorems (`Fxmss.Rom.theorem_4_2`, `Slhdsa.theorem_4_3`, `Shrincs.theorem_4_1_full`, all of
  which carry `Σ_{γ < w − 2}` on every path; see `Sharp.Rows`).

Every other row is kept: PRF, SM-PRE, SM-TCR-EXCL (already of the sharp form), SM-rTCR
(Corollary G.1), itsr (Theorem F.1), the reprogramming hop (Corollary C.3), `ε_ds`, and the
**conjectured** SM-DSPR row, which enters as the argument `dspr` exactly as in `slSum`/`fullSum`;
`slBoundSharp` and `fullBoundSharp` use the conjectured row `dsprRow`, and
`slSumSharp_le_slBoundSharp` / `fullSumSharp_le_fullBoundSharp` make the dependence explicit. The
charges are those of Section 6.3: Convention I with the verification charged uniformly
(`SfCharge.uniform`, `SlCharge.uniform`, `Vsf = 497`, `Vsl = 2741`), `q := ξ + V^f + B` in the
`|N|`, `|M|` summands and `q₁ := ξ + B` in the `|P|` summands.

## Main statements

* `sfBoundSharp_eq`: `(28 ξ + 10445)/2^128 + (ξ + 2)/2^256`, for every `L`
  (Eq. (3): `38 ξ + 13427`).
* `slBoundSharp_eq`: `(36 ξ + 71277)/2^128 + itsrSl (ξ + 1)` (Eq. (1): `54 ξ + 98687`).
* `fullBoundSharp_eq`: `(64 ξ + 81723)/2^128 + itsrSl (ξ + 1) + (ξ + 12)/2^256`, for every `L`
  (Eq. (9): `92 ξ + 112115`).
* `sfBoundSharp_le`, `slBoundSharp_le`, `fullBoundSharp_le`: the sharp bounds are below the
  paper's bounds for every `ξ` and `L`; more generally `sfSumSharp_le`, `slSumSharp_le`,
  `fullSumSharp_le` for every charge, every collection budget `B ≥ 0` and every `dspr`, with the
  exact differences `sfSum_sub_sfSumSharp`, `slSum_sub_slSumSharp`.
* `sfSumSharp_budget`, `slSumSharp_budget`: Convention M adds `26 B/2^128` and `34 B/2^128`
  (Section 6.8: `36 B`, `52 B`).
-/

@[expose] public section

namespace ShrincsSecurity.Concrete.Sharp

open ShrincsSecurity.Concrete ShrincsSecurity.ITSR ShrincsSecurity.ITSR.Concrete
  ShrincsSecurity.Scheme

/-! ## Theorem 4.2 (stateful path) -/

/-- The seven collection terms of **Theorem 4.2** with the sharp rows, in the order of the
theorem: sharp S-TCR(Prop) for `H_grind`, `(w − 2) · `SM-UD for `F` (`w − 2 = 14`), sharp SM-TCR
for `F`, SM-PRE for `F`, sharp SM-TCR for `Th_lsf`, sharp SM-TCR for `H`, SM-TCR-EXCL for
`Th_{2∪lsf}`. -/
noncomputable def sfCollSharp (c : SfCharge) (B : ℝ) (ξ : ℕ) : ℝ :=
  sTcrPropSharp (2 ^ 128) (2 ^ 128) (ξ + c.grind + B) (ξ + B) +
  14 * smUdBound (2 ^ 128) (ξ + c.F + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.F + B) (ξ + B) +
  smPreBound (2 ^ 128) (2 ^ 128) (ξ + c.F + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.thl + B) (ξ + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.H + B) (ξ + B) +
  smTcrExclBound (2 ^ 128) (2 ^ 128) (ξ + c.th2 + B) (ξ + B)

/-- **Theorem 4.2** with `K = 1` at `q_s := L`, every term replaced by its classical bound, the
SM-TCR and S-TCR(Prop) terms by the sharp rows and `w − 2` SM-UD terms. -/
noncomputable def sfSumSharp (c : SfCharge) (B : ℝ) (L ξ : ℕ) : ℝ :=
  sfRtcr L (ξ + c.msg) + hop ξ + sfCollSharp c B ξ

/-- The sharp stateful bound: `sfSumSharp` instantiated as in Section 6.3 (Convention I,
`Vsf = 497`). -/
noncomputable def sfBoundSharp (L ξ : ℕ) : ℝ := sfSumSharp (.uniform (Vsf shrincs)) 0 L ξ

theorem sfCollSharp_eq (c : SfCharge) (B : ℝ) (ξ : ℕ) :
    sfCollSharp c B ξ =
      (26 * (ξ + B) + 7 + c.grind + 17 * c.F + c.thl + c.H + c.th2) / 2 ^ 128 := by
  unfold sfCollSharp sTcrPropSharp smUdBound smTcrSharp smPreBound smTcrExclBound
  ring

theorem sfSumSharp_eq (c : SfCharge) (B : ℝ) (L ξ : ℕ) :
    sfSumSharp c B L ξ = (28 * ξ + 26 * B + 7 + c.msg + c.grind + 17 * c.F + c.thl + c.H +
      c.th2) / 2 ^ 128 + (ξ + c.msg + 1) / 2 ^ 256 := by
  rw [sfSumSharp, sfRtcr_eq, sfCollSharp_eq, hop, diReproBound]
  ring

/-- Sharp stateful bound, exact form: `(28 ξ + 10445)/2^128 + (ξ + 2)/2^256`, for every `L`
(against `(38 ξ + 13427)/2^128 + (ξ + 2)/2^256` of Claim 6.2, Eq. (3)). -/
theorem sfBoundSharp_eq (L ξ : ℕ) :
    sfBoundSharp L ξ = (28 * ξ + 10445) / 2 ^ 128 + (ξ + 2) / 2 ^ 256 := by
  rw [sfBoundSharp, sfSumSharp_eq, Vsf_shrincs]
  simp only [SfCharge.uniform]
  push_cast
  ring

theorem sfBoundSharp_mono (L : ℕ) : Monotone (sfBoundSharp L) := by
  intro a b h
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [sfBoundSharp_eq, sfBoundSharp_eq]
  gcongr

/-- The paper's stateful sum exceeds the sharp one by exactly
`(10 (ξ + B) + grind + 3 F + thl + H)/2^128` (charges `c.grind`, `c.F`, `c.thl`, `c.H`). -/
theorem sfSum_sub_sfSumSharp (c : SfCharge) (B : ℝ) (L ξ : ℕ) :
    sfSum c B L ξ - sfSumSharp c B L ξ =
      (10 * (ξ + B) + c.grind + 3 * c.F + c.thl + c.H) / 2 ^ 128 := by
  rw [sfSum_eq, sfSumSharp_eq]
  ring

theorem sfSumSharp_le (c : SfCharge) {B : ℝ} (hB : 0 ≤ B) (L ξ : ℕ) :
    sfSumSharp c B L ξ ≤ sfSum c B L ξ := by
  have h := sfSum_sub_sfSumSharp c B L ξ
  have : 0 ≤ (10 * (ξ + B) + c.grind + 3 * c.F + c.thl + c.H) / (2 : ℝ) ^ 128 := by positivity
  linarith

/-- The sharp stateful bound is below the paper's, for every `ξ` and `L`. -/
theorem sfBoundSharp_le (L ξ : ℕ) : sfBoundSharp L ξ ≤ sfBound L ξ :=
  sfSumSharp_le _ le_rfl L ξ

/-! ## Theorem 4.3 (stateless path) -/

/-- The nine collection summands of **Theorem 4.3** (ten with the factor `3`) with the sharp
rows, in the order of `slColl`: `(w − 2) · `SM-UD for `F` (`w − 2 = 14`), sharp SM-TCR for `F`
(`q₃`), sharp SM-TCR for `F` (`q₇`), SM-PRE for `F`, sharp SM-TCR for `H`, `Th_k`, `Th_lsl`,
`3 · `sharp SM-TCR for `F` (`q₈`), and SM-DSPR for `F` (`q₈`), the last given by `dspr`. -/
noncomputable def slCollSharp (dspr : ℝ → ℝ) (c : SlCharge) (B : ℝ) (ξ : ℕ) : ℝ :=
  14 * smUdBound (2 ^ 128) (ξ + c.F + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.F + B) (ξ + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.F + B) (ξ + B) +
  smPreBound (2 ^ 128) (2 ^ 128) (ξ + c.F + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.H + B) (ξ + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.thk + B) (ξ + B) +
  smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.thl + B) (ξ + B) +
  3 * smTcrSharp (2 ^ 128) (2 ^ 128) (ξ + c.F + B) (ξ + B) +
  dspr (ξ + c.F + B)

/-- **Theorem 4.3** at `q_s = 2^40` with the sharp rows and `w − 2` SM-UD terms, the SM-DSPR term
by `dspr`. -/
noncomputable def slSumSharp (dspr : ℝ → ℝ) (c : SlCharge) (B : ℝ) (ξ : ℕ) : ℝ :=
  prfTerms ξ + itsrSl (ξ + c.msg) + slCollSharp dspr c B ξ

/-- The sharp stateless bound: `slSumSharp` instantiated as in Section 6.3 (Convention I,
`Vsl = 2741`) with the **conjectured** SM-DSPR row. -/
noncomputable def slBoundSharp (ξ : ℕ) : ℝ := slSumSharp dsprRow (.uniform (Vsl shrincs)) 0 ξ

/-- The figures for `slBoundSharp` hold for every SM-DSPR bound below the conjectured row. -/
theorem slSumSharp_le_slSumSharp {dspr : ℝ → ℝ} (h : ∀ q, dspr q ≤ dsprRow q) (c : SlCharge)
    (B : ℝ) (ξ : ℕ) : slSumSharp dspr c B ξ ≤ slSumSharp dsprRow c B ξ := by
  unfold slSumSharp slCollSharp
  linarith [h (ξ + c.F + B)]

theorem slSumSharp_le_slBoundSharp {dspr : ℝ → ℝ} (h : ∀ q, dspr q ≤ dsprRow q) (ξ : ℕ) :
    slSumSharp dspr (.uniform (Vsl shrincs)) 0 ξ ≤ slBoundSharp ξ :=
  slSumSharp_le_slSumSharp h _ _ ξ

theorem slCollSharp_eq (c : SlCharge) (B : ℝ) (ξ : ℕ) :
    slCollSharp dsprRow c B ξ =
      (34 * (ξ + B) + 11 + 23 * c.F + c.H + c.thk + c.thl) / 2 ^ 128 := by
  unfold slCollSharp dsprRow smDsprBound smUdBound smTcrSharp smPreBound
  ring

theorem slSumSharp_eq (c : SlCharge) (B : ℝ) (ξ : ℕ) :
    slSumSharp dsprRow c B ξ =
      (36 * ξ + 34 * B + 11 + 23 * c.F + c.H + c.thk + c.thl) / 2 ^ 128 +
        itsrSl (ξ + c.msg) := by
  rw [slSumSharp, slCollSharp_eq, prfTerms_eq]
  ring

/-- Sharp stateless bound, exact form: `(36 ξ + 71277)/2^128 + itsrSl (ξ + 1)`, with
`itsrSl (ξ + 1) = (ξ + 2) Γ + P_{45,10,2^13}(ξ + 1, 2^40)` (against `(54 ξ + 98687)/2^128` of
Claim 6.1, Eq. (1)). Rests on the conjectured SM-DSPR row. -/
theorem slBoundSharp_eq (ξ : ℕ) :
    slBoundSharp ξ = (36 * ξ + 71277) / 2 ^ 128 + itsrSl (ξ + 1) := by
  rw [slBoundSharp, slSumSharp_eq, Vsl_shrincs]
  simp only [SlCharge.uniform]
  push_cast
  ring

theorem slBoundSharp_mono : Monotone slBoundSharp := by
  intro a b h
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [slBoundSharp_eq, slBoundSharp_eq]
  gcongr ?_ + ?_
  · gcongr
  · exact itsrSl_mono (by omega)

/-- The paper's stateless collection terms exceed the sharp ones by exactly
`(18 (ξ + B) + 7 F + H + thk + thl)/2^128`, whatever the SM-DSPR bound `dspr`. -/
theorem slColl_sub_slCollSharp (dspr : ℝ → ℝ) (c : SlCharge) (B : ℝ) (ξ : ℕ) :
    slColl dspr c B ξ - slCollSharp dspr c B ξ =
      (18 * (ξ + B) + 7 * c.F + c.H + c.thk + c.thl) / 2 ^ 128 := by
  unfold slColl slCollSharp smUdBound smTcrBound smTcrSharp
  ring

theorem slSum_sub_slSumSharp (dspr : ℝ → ℝ) (c : SlCharge) (B : ℝ) (ξ : ℕ) :
    slSum dspr c B ξ - slSumSharp dspr c B ξ =
      (18 * (ξ + B) + 7 * c.F + c.H + c.thk + c.thl) / 2 ^ 128 := by
  rw [← slColl_sub_slCollSharp]
  unfold slSum slSumSharp
  ring

theorem slSumSharp_le (dspr : ℝ → ℝ) (c : SlCharge) {B : ℝ} (hB : 0 ≤ B) (ξ : ℕ) :
    slSumSharp dspr c B ξ ≤ slSum dspr c B ξ := by
  have h := slSum_sub_slSumSharp dspr c B ξ
  have : 0 ≤ (18 * (ξ + B) + 7 * c.F + c.H + c.thk + c.thl) / (2 : ℝ) ^ 128 := by positivity
  linarith

/-- The sharp stateless bound is below the paper's, for every `ξ`. -/
theorem slBoundSharp_le (ξ : ℕ) : slBoundSharp ξ ≤ slBound ξ :=
  slSumSharp_le _ _ le_rfl ξ

/-! ## Theorem 4.1 (full scheme), Claim 6.3 Eq. (6) -/

/-- **Claim 6.3**, Eq. (6), with the sharp rows and `w − 2` SM-UD terms on both paths:
`T₀ + q_h/2^n + Σsf + Σsl + ε_ds` as in `fullSum`, the stateful collection terms by
`sfCollSharp` and the stateless ones by `slCollSharp`. -/
noncomputable def fullSumSharp (dspr : ℝ → ℝ) (eds : ℝ) (cs : SfCharge) (cl : SlCharge)
    (L ξ : ℕ) : ℝ :=
  prfTerms ξ + sfRtcr L (ξ + cs.msg) + hop ξ + sfCollSharp cs 0 ξ + itsrSl (ξ + cl.msg) +
    slCollSharp dspr cl 0 ξ + eds

/-- The sharp full-scheme bound: Section 6.3 instantiation with the **conjectured** SM-DSPR row
and `ε_ds ≤ 2^-128 + 10 · 2^-256`. -/
noncomputable def fullBoundSharp (L ξ : ℕ) : ℝ :=
  fullSumSharp dsprRow epsDs (.uniform (Vsf shrincs)) (.uniform (Vsl shrincs)) L ξ

theorem fullSumSharp_le_fullBoundSharp {dspr : ℝ → ℝ} (h : ∀ q, dspr q ≤ dsprRow q) {eds : ℝ}
    (he : eds ≤ epsDs) (L ξ : ℕ) :
    fullSumSharp dspr eds (.uniform (Vsf shrincs)) (.uniform (Vsl shrincs)) L ξ ≤
      fullBoundSharp L ξ := by
  unfold fullBoundSharp fullSumSharp slCollSharp
  linarith [h (ξ + (SlCharge.uniform (Vsl shrincs)).F + 0)]

theorem fullSumSharp_eq (eds : ℝ) (cs : SfCharge) (cl : SlCharge) (L ξ : ℕ) :
    fullSumSharp dsprRow eds cs cl L ξ =
      (64 * ξ + 7 + cs.msg + cs.grind + 17 * cs.F + cs.thl + cs.H + cs.th2 +
        11 + 23 * cl.F + cl.H + cl.thk + cl.thl) / 2 ^ 128 +
        itsrSl (ξ + cl.msg) + (ξ + cs.msg + 1) / 2 ^ 256 + eds := by
  rw [fullSumSharp, prfTerms_eq, sfRtcr_eq, hop, diReproBound, sfCollSharp_eq, slCollSharp_eq]
  ring

/-- Sharp full-scheme bound, exact form:
`(64 ξ + 81723)/2^128 + itsrSl (ξ + 1) + (ξ + 12)/2^256`, for every `L` (against
`(92 ξ + 112115)/2^128` of Claim 6.4, Eq. (9)). Rests on the conjectured SM-DSPR row. -/
theorem fullBoundSharp_eq (L ξ : ℕ) :
    fullBoundSharp L ξ =
      (64 * ξ + 81723) / 2 ^ 128 + itsrSl (ξ + 1) + (ξ + 12) / 2 ^ 256 := by
  rw [fullBoundSharp, fullSumSharp_eq, Vsf_shrincs, Vsl_shrincs, epsDs]
  simp only [SfCharge.uniform, SlCharge.uniform]
  push_cast
  ring

theorem fullBoundSharp_mono (L : ℕ) : Monotone (fullBoundSharp L) := by
  intro a b h
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [fullBoundSharp_eq, fullBoundSharp_eq]
  gcongr ?_ + ?_ + ?_
  · gcongr
  · exact itsrSl_mono (by omega)
  · gcongr

/-- The paper's full-scheme sum exceeds the sharp one by exactly the stateful and stateless
differences at `B = 0`, whatever `dspr` and `ε_ds`. -/
theorem fullSum_sub_fullSumSharp (dspr : ℝ → ℝ) (eds : ℝ) (cs : SfCharge) (cl : SlCharge)
    (L ξ : ℕ) :
    fullSum dspr eds cs cl L ξ - fullSumSharp dspr eds cs cl L ξ =
      (28 * ξ + cs.grind + 3 * cs.F + cs.thl + cs.H + 7 * cl.F + cl.H + cl.thk + cl.thl) /
        2 ^ 128 := by
  have hs := sfSum_sub_sfSumSharp cs 0 L ξ
  have hl := slColl_sub_slCollSharp dspr cl 0 ξ
  unfold sfSum sfSumSharp at hs
  unfold fullSum fullSumSharp
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at hs hl
  linear_combination hs + hl

theorem fullSumSharp_le (dspr : ℝ → ℝ) (eds : ℝ) (cs : SfCharge) (cl : SlCharge) (L ξ : ℕ) :
    fullSumSharp dspr eds cs cl L ξ ≤ fullSum dspr eds cs cl L ξ := by
  have h := fullSum_sub_fullSumSharp dspr eds cs cl L ξ
  have : 0 ≤ (28 * ξ + cs.grind + 3 * cs.F + cs.thl + cs.H + 7 * cl.F + cl.H + cl.thk +
    cl.thl) / (2 : ℝ) ^ 128 := by positivity
  linarith

/-- The sharp full-scheme bound is below the paper's, for every `ξ` and `L`. -/
theorem fullBoundSharp_le (L ξ : ℕ) : fullBoundSharp L ξ ≤ fullBound L ξ :=
  fullSumSharp_le _ _ _ _ L ξ

/-! ## Convention M (Section 6.8) -/

/-- Charging a collection budget `B` to every stateful collection term adds exactly
`26 B/2^128` with the sharp rows (`36 B/2^128` in Section 6.8). -/
theorem sfSumSharp_budget (c : SfCharge) (B : ℝ) (L ξ : ℕ) :
    sfSumSharp c B L ξ = sfSumSharp c 0 L ξ + 26 * B / 2 ^ 128 := by
  rw [sfSumSharp_eq, sfSumSharp_eq]; ring

/-- Charging a collection budget `B` to every stateless collection term adds exactly
`34 B/2^128` with the sharp rows (`52 B/2^128` in Section 6.8). -/
theorem slSumSharp_budget (c : SlCharge) (B : ℝ) (ξ : ℕ) :
    slSumSharp dsprRow c B ξ = slSumSharp dsprRow c 0 ξ + 34 * B / 2 ^ 128 := by
  rw [slSumSharp_eq, slSumSharp_eq]; ring

end ShrincsSecurity.Concrete.Sharp

end
