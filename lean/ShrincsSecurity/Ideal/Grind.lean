module

public import ShrincsSecurity.Ideal.Primitives

/-!
# The patch of `H_grind` and `ε_gc` (Lemma 3.2)

`SHRINCS-Security-Analysis.pdf`, Lemma 3.2 (grind-completeness in the ideal model) and Lemma 3.1.
The ideal `H_grind` reads its table through `patchG` (`Ideal/Primitives.lean`): a grinding row on
which no counter meets the WOTS+C target sum is replaced by a constant valid row. The patch changes
a uniformly random table only if some grinding row has no valid counter. There are `2^72` grinding
tweaks (one byte of height, eight bytes of index) and `|Digest|` digests, and the public seed
carries its own table, so no `|PK.seed|` factor arises: by the union bound and Lemma 3.1 (ii)

`Pr[patchG G ≠ G] ≤ 2^72 · |Digest| · (1 − p_sum)^(2^c) ≤ ε_gc`

(`prob_patchG_ne_le`, `prob_patchG_ne_le_epsGc`). The constant row needs one value meeting the
target sum, which exists because `p_sum > 0` (`exists_targetSum_rawPr`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Grinding
open SLHDSA (Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

open scoped Classical in
/-- If the patch changes the table, some grinding row `(T, md)` has no valid counter. -/
theorem exists_fail_of_patchG_ne (G : GrTab vp.params Yt Dg)
    (h : patchG vp.params K Yt Dg MB yb G ≠ G) :
    ∃ x : GrindTweak × Dg, ∀ c, ¬ WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb)
      (G (encA (SfAdrs.grindAdrs x.1.leafId).toAdrs, x.2) c) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  unfold patchG at hx
  split_ifs at hx with hc
  · obtain ⟨⟨T, hT⟩, hbad⟩ := hc
    refine ⟨(T, x.2), ?_⟩
    rw [← hT]
    exact hbad
  · exact absurd rfl hx

variable [Fintype Yt]

variable (K Dg MB) in
/-- The encoding part of Assumption 3.1 for the ideal bundle: `Y` has `2^n` elements and its byte
encoding is injective. -/
theorem nBitEncoding_rawPr (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hinj : Function.Injective yb) :
    NBitEncoding (rawPr vp.params K Yt Dg MB yb) :=
  ⟨hcard, hinj⟩

variable (K Dg MB) in
/-- **A value meets the target sum**: under the encoding part of Assumption 3.1, the values of
`Y` meeting the target sum have density `p_sum`, so one exists when `p_sum > 0` (Lemma 3.1). -/
theorem exists_targetSum_rawPr (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hinj : Function.Injective yb) (hp : 0 < pSum vp.params) :
    ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y := by
  have hcount := card_targetSum vp.valid (rawPr vp.params K Yt Dg MB yb)
    (nBitEncoding_rawPr K Dg MB hcard hinj)
  have hpos : 0 < targetSumCount vp.params.w vp.params.lsf vp.params.Swn := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [pSum, pSumOf, h0] at hp
  rw [← hcount] at hpos
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  exact ⟨y, (Finset.mem_filter.1 hy).2⟩

variable [SampleableType Yt] [Fintype Dg] [DecidableEq Dg]

variable (K Dg MB) in
/-- **Lemma 3.2 for the patched `H_grind`**: the patch changes a uniform `H_grind` table with
probability at most `2^72 · |Digest| · (1 − p_sum)^(2^c)` (union bound over the grinding rows,
Lemma 3.1 (ii) for each). -/
theorem prob_patchG_ne_le (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hinj : Function.Injective yb) :
    Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] ≤
      ENNReal.ofReal (2 ^ 72 * Fintype.card Dg * (1 - pSum vp.params) ^ 2 ^ vp.params.c) := by
  classical
  let pr := rawPr vp.params K Yt Dg MB yb
  have henc := nBitEncoding_rawPr K Dg MB hcard hinj
  let row : GrindTweak × Dg → Option AdrsCode × Dg :=
    fun x => (encA (SfAdrs.grindAdrs x.1.leafId).toAdrs, x.2)
  have hmono : Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] ≤
      Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[∃ x : GrindTweak × Dg,
        ∀ c, ¬ WotsC.TargetSum pr (G (row x) c)] :=
    prEvent_mono _ _ _ fun G hG => exists_fail_of_patchG_ne G hG
  refine hmono.trans ((prEvent_exists_le_card_mul _ _ fun x =>
    (prob_search_fail (Y := Yt) (WotsC.TargetSum pr) (2 ^ vp.params.c) (row x)).le).trans_eq ?_)
  rw [prob_not_targetSum vp.valid pr henc, ← ENNReal.ofReal_pow one_sub_pSum_nonneg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Fintype.card_prod,
    card_grindTweak]
  push_cast
  ring_nf

variable (K Dg MB) in
/-- **Lemma 3.2, `ε_gc` form**: with at most `2^(2n)` digests the patch changes a uniform
`H_grind` table with probability at most `ε_gc`. -/
theorem prob_patchG_ne_le_epsGc (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hinj : Function.Injective yb) (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) :
    Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] ≤
      ENNReal.ofReal (epsGc vp.params) := by
  refine (prob_patchG_ne_le K Dg MB hcard hinj).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (1 : ℝ) ≤ 2 ^ vp.params.n := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ (1 - pSum vp.params) ^ 2 ^ vp.params.c := pow_nonneg one_sub_pSum_nonneg _
  have hd : (Fintype.card Dg : ℝ) ≤ 2 ^ (2 * vp.params.n) := by exact_mod_cast hdig
  rw [epsGc]
  calc (2 : ℝ) ^ 72 * Fintype.card Dg * (1 - pSum vp.params) ^ 2 ^ vp.params.c
      ≤ 1 * 2 ^ 72 * 2 ^ (2 * vp.params.n) * (1 - pSum vp.params) ^ 2 ^ vp.params.c := by
        rw [one_mul]; gcongr
    _ ≤ _ := by gcongr

end ShrincsSecurity.Ideal

end
