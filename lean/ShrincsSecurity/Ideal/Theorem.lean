module

public import ShrincsSecurity.Ideal.Assembly
public import ShrincsSecurity.Ideal.Grind
public import ShrincsSecurity.Ideal.PrfAccess
public import ShrincsSecurity.Ideal.Itsr

/-!
# Theorem 4.1 in the classical ideal model

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 with every named function an independent uniformly
random function (Assumption 4.1, Section 6.3), except that `H_grind` is read through a patch that
makes Conjecture 3.1 hold (cost `ε_gc`, see below), and every term replaced by its classical
generic bound at the query counts the Lean reductions make (Table 6, p. 77, with the sharper
SM-TCR / S-TCR(Prop) / SM-TCR-EXCL rows of `Notions/Generic/Rows/`).

## The model

* The bundle is `idealPr` (`Ideal/Primitives.lean`): `Th_λ`, `H_grind` and `H_msg^sl` read uniform
  tables carried by the public seed, `PRF` and `PRF_msg` read uniform tables carried by the secret
  keys (with a uniform index naming the key), `H_msg^sf` is the lazily sampled random oracle.
  `H_grind` is read through `patchG`: grinding rows without a valid counter are replaced, which
  changes the uniform table with probability at most `ε_gc` (Lemma 3.2); this is how `ε_gc`
  replaces Conjecture 3.1 (`grindComplete_idealPr`).
* The forger is an oracle algorithm (`IdealForgerX`, `Ideal/PrfAccess/Forger.lean`) on the visible
  part of `PK.seed`, with oracles at the session seed for `H_msg^sf` (`q_h` queries), the signing
  oracle (`q_s`), `Th_λ` incl. `H_grind`, `H_msg^sl`, and `PRF`, `PRF_msg` on keys of its choice
  (`ξ` queries each). `trueSuccSk` is its success in the game where a keyed query at the honest key
  index reads the honest table.

## Narrowings of the adversary class

* Oracles are available at the session seed only (other seeds are independent slices,
  Lemma 4.2 style, simulable with the forger's coins).
* The structure phase makes no oracle query (a query needs a guess of `PK.seed`, which would cost
  `q₁/|P|`, Lemma C.9).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

theorem idealBound_mono_gc (N D : ℝ≥0∞) (w Vsf Vsl qh ξ : ℕ) (itsr dspr : ℝ≥0∞) {ε ε' : ℝ≥0∞}
    (h : ε ≤ ε') :
    idealBound N D w Vsf Vsl qh ξ itsr dspr ε ≤ idealBound N D w Vsf Vsl qh ξ itsr dspr ε' := by
  unfold idealBound; gcongr

/-- **Theorem 4.1 in the classical ideal model.** For every ideal-model forger `A` (`q_s` signing
queries, `q_h` queries to `H_msg^sf`, `ξ` queries to each of `Th_λ`, `H_msg^sl`, `PRF`, `PRF_msg`,
structures with at most `L` anchors), its success is at most `idealBound` (the 21 generic rows at
`ξ + V_sf` / `ξ + V_sl`, with `ε_gc` for Conjecture 3.1 and the conjectured SM-DSPR row `dspr`) plus
the two keyed-function terms `ξ/|K|`.

Hypotheses: `hinj`, `hcard` (the `n`-bit encoding of Assumption 3.1, used by Lemma 3.2 and the
target-sum value of the patch), `hdig` (`2n`-bit digests, Lemma 3.2), `hp` (`p_sum > 0`), `henc`
(message encoding injective), `hfit` (encoded messages fit `MB` bytes; `Msg` is finite), the
address-width facts `hWsf`, `hWsl`, `hlsf`, `hab` and `hlsf2 : lsf ≠ 2` (all true at the SHRINCS
parameters), and `hconj`, the paper's SM-DSPR conjecture in this ideal game. The ITSR term is
ITSR-Classical Theorem 2 (`Concrete.itsrBound`, `θ = 2^-h`, `p = q_s` challenges, `q = ξ`
queries to `H_msg^sl`, `Ideal.itsr_lift_le`). -/
theorem theorem_4_1_ideal (hinj : Function.Injective yb) (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    {qs qh L ξ : ℕ} (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    trueSuccSk enc A ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a) qs
            (Fintype.card Yt) ξ))
          (dspr (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K := by
  rw [trueSuccSk_eq]
  refine trueSucc_le_of enc A ((succ_lift_le_idealBound_of enc hinj henc
    (exists_targetSum_rawPr K Dg MB hcard hinj hp) hfit hWsf hWsl hlsf hab hlsf2 _
    (itsr_lift_le enc (fun pkSf m => (hfit default pkSf m).1) _)
    hconj).trans (idealBound_mono_gc _ _ _ _ _ _ _ _ _
      (prob_patchG_ne_le_epsGc K Dg MB hcard hinj hdig)))

/-- **Corollary at the SHRINCS parameters** (Claim 6.4): with `|Y| = |K| = 2^128`,
`|Digest| = 2^256`, `q_h ≤ ξ` and the SM-DSPR
conjecture at most the paper's row, `q_s = 2^40`, the success of every ideal-model forger is at most
the paper's
figure `Concrete.fullBound L ξ`. The parameter facts `hn … hlsf2` hold at `shrincsValidated`
(`n = 128`, `w = 16`, `Concrete.Vsf_shrincs`, `Concrete.Vsl_shrincs`, `pSum_shrincs_bounds`,
`sfWordsFit_shrincs`, `slWordsFit_shrincs`, `approvedAddressBounds_shrincs`, `lsf = 32`,
`epsGc_shrincs_lt`).

The total signing budget is fixed at `q_s = 2^40`, which the paper uses as the stateless cap
`q_s^sl` in the ITSR term (M §6.3, `q_s = q_s^sl + L`); a forger with `q_s = 2^40 + L` total
queries of which at most `2^40` are stateless is not covered by this corollary (the main
theorem `theorem_4_1_ideal` holds for every `q_s`, with the ITSR term at `p = q_s`). -/
theorem theorem_4_1_ideal_le_fullBound (hinj : Function.Injective yb)
    (hn : vp.params.n = 128) (hw : vp.params.w = 16) (hV1 : Complexity.Vsf vp.params = 497)
    (hV2 : Slhdsa.Vsl vp.params = 2741) (hp : 0 < Grinding.pSum vp.params)
    (heps : Grinding.epsGc vp.params < 1 / 2 ^ 994)
    (hWsf : SfWordsFit vp.params) (hWsl : SlWordsFit vp.params.slParams)
    (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    (hK : Fintype.card K = 2 ^ 128) (hcard : Fintype.card Yt = 2 ^ 128)
    (hdig : Fintype.card Dg = 2 ^ 256) (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    (hdspr : ∀ q : ℕ, dspr q ≤ ENNReal.ofReal (Concrete.dsprRow q))
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)
    {qh L ξ : ℕ} (hqh : qh ≤ ξ) (A : IdealForgerX K Yt Dg MB yb Msg (2 ^ 40) qh L ξ) :
    trueSuccSk enc A ≤ ENNReal.ofReal (Concrete.fullBound L ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  refine (theorem_4_1_ideal enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2 hconj
    A).trans ?_
  have hitsr : ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k
      (2 ^ vp.sl.params.a) (2 ^ 40) (2 ^ 128) ξ) ≤
      ENNReal.ofReal (Concrete.itsrSl (ξ + 1)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh, hk, ha]
    exact Concrete.itsrSl_mono (Nat.le_succ ξ)
  rw [hK, hcard, hdig, hV1, hV2, hw]
  have hd : dspr (ξ + 2741) ≤ ENNReal.ofReal (Concrete.dsprRow ((ξ : ℝ) + 2741)) := by
    have := hdspr (ξ + 2741)
    rwa [Nat.cast_add, Nat.cast_ofNat] at this
  have e1 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e1, e2]
  exact idealBound_le_fullBound L hqh hitsr hd (ENNReal.ofReal_le_ofReal heps.le)

/-- **Corollary against the sharpened figure** (`Concrete.Sharp.fullBoundSharp`, slope 64): the
same hypotheses and conclusion `≤ fullBoundSharp L ξ`. The sharpened sum keeps the `q₁/|P|`
summands of the paper's adversary model, in which the structure phase may query the functions at
a guessed seed; it is therefore the right figure for that model. The closed form of
`theorem_4_1_ideal` (slope 51 with the two keyed-function terms) is smaller only because the
ideal forger's `chooseShape` makes no oracle query, so those summands vanish here. The signing
budget restriction `q_s = 2^40` is as in `theorem_4_1_ideal_le_fullBound`. -/
theorem theorem_4_1_ideal_le_fullBoundSharp (hinj : Function.Injective yb)
    (hn : vp.params.n = 128) (hw : vp.params.w = 16) (hV1 : Complexity.Vsf vp.params = 497)
    (hV2 : Slhdsa.Vsl vp.params = 2741) (hp : 0 < Grinding.pSum vp.params)
    (heps : Grinding.epsGc vp.params < 1 / 2 ^ 994)
    (hWsf : SfWordsFit vp.params) (hWsl : SlWordsFit vp.params.slParams)
    (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    (hK : Fintype.card K = 2 ^ 128) (hcard : Fintype.card Yt = 2 ^ 128)
    (hdig : Fintype.card Dg = 2 ^ 256) (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    (hdspr : ∀ q : ℕ, dspr q ≤ ENNReal.ofReal (Concrete.dsprRow q))
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)
    {qh L ξ : ℕ} (hqh : qh ≤ ξ) (A : IdealForgerX K Yt Dg MB yb Msg (2 ^ 40) qh L ξ) :
    trueSuccSk enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  refine (theorem_4_1_ideal enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2 hconj
    A).trans ?_
  have hitsr : ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k
      (2 ^ vp.sl.params.a) (2 ^ 40) (2 ^ 128) ξ) ≤
      ENNReal.ofReal (Concrete.itsrSl (ξ + 1)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh, hk, ha]
    exact Concrete.itsrSl_mono (Nat.le_succ ξ)
  rw [hK, hcard, hdig, hV1, hV2, hw]
  have hd : dspr (ξ + 2741) ≤ ENNReal.ofReal (Concrete.dsprRow ((ξ : ℝ) + 2741)) := by
    have := hdspr (ξ + 2741)
    rwa [Nat.cast_add, Nat.cast_ofNat] at this
  have e1 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e1, e2]
  exact idealBound_le_fullBoundSharp L hqh hitsr hd (ENNReal.ofReal_le_ofReal heps.le)

end ShrincsSecurity.Ideal

end
