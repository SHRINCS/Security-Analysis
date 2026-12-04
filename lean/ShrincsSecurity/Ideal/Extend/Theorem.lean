module

public import ShrincsSecurity.Ideal.Extend.Global.Compare
public import ShrincsSecurity.Ideal.Extend.Figures

/-!
# Theorem 4.1 in the classical ideal model: global oracles and the stateless cap

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 in the classical ideal model of Assumption 4.1 and
Section 6.3, for the adversary class of the paper:

* the seed-carrying functions (`Th_λ` with `H_grind`, `H_msg^sl`, `H_msg^sf`) are global random
  functions, queried at any seed, in the structure phase and in the signing phase
  (`IdealForgerG`, faithful game `trueSuccG`);
* the stateless signing queries are capped by `q_s^sl` (`IdealForgerG.slSignBound`), and the ITSR
  term is evaluated at `p = q_s^sl` (M §6.3, `q_s = q_s^sl + L`);
* the structure phase's queries count towards the per-function budgets (`ξ`, `ξ`, `q_h`), and
  cost `q₁/|K|` with `q₁ = th₁ + hsl₁ + sro₁ ≤ 2ξ + q_h` (Lemma C.9, hidden slice).

`theorem_4_1_ideal_full`: `trueSuccG ≤ idealBound(…, ITSR at q_s^sl, …) + ξ/|K| + ξ/|K| + q₁/|K|`.

Proof: `trueSuccG_le` (the faithful game against the session-seed game of `A.toXS`, cost
`q₁/|K|`; queries at seeds other than the session's cost nothing) and
`theorem_4_1_ideal_slcap` (the session-seed game with the ITSR term at the stateless cap).

Corollaries at the SHRINCS parameters with the paper's budget (`q_s^sl ≤ 2^40`, any `q_s`, any
`L`, `q_h ≤ ξ`; then `q₁ ≤ 3ξ`): at most `Extend.boundG ξ` (slope 54, certified
`log₂ ξ* ∈ [122.23, 122.24]`, `Extend.figure_boundG`), hence at most the paper's
`Concrete.fullBound L ξ` (121.47) and the sharpened `Concrete.Sharp.fullBoundSharp L ξ` (121.99).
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

/-- **Theorem 4.1 in the classical ideal model, for forgers with global oracles in both stages
and a stateless signing cap.** For every `A : IdealForgerG` (signing budget `q_s`, at most
`q_s^sl` stateless; `H_msg^sf` budget `q_h`; `Th_λ`, `H_msg^sl` budgets `ξ`, each shared between
the structure phase and the signing phase and queried at any seed; `PRF`, `PRF_msg` at keys of
its choice, `ξ` each), its success in the faithful game is at most the closed form of
`theorem_4_1_ideal` with the ITSR term at `p = q_s^sl`, plus `q₁/|K|`.

Hypotheses: those of `theorem_4_1_ideal` (`hinj`, `hcard`, `hdig`, `hp`, `henc`, `hfit`, the
address-width facts, `lsf ≠ 2`, and the SM-DSPR conjecture `hconj`). -/
theorem theorem_4_1_ideal_full (hinj : Function.Injective yb)
    (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    {qs qsl qh L ξ : ℕ} (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccG enc A ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a)
            qsl (Fintype.card Yt) ξ))
          (dspr (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K +
        (A.q₁ : ℝ≥0∞) / Fintype.card K :=
  (trueSuccG_le enc A).trans (add_le_add (theorem_4_1_ideal_slcap enc hinj hcard hdig hp
    henc hfit hWsf hWsl hlsf hab hlsf2 hconj (A.toXS K Yt Dg MB yb Msg)) le_rfl)

/-- A forger with a stateless cap `qsl ≤ qsl'` is one with cap `qsl'`. -/
def IdealForgerG.relaxSl {qs qsl qsl' qh L ξ : ℕ} (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ)
    (h : qsl ≤ qsl') : IdealForgerG K Yt Dg MB yb Msg qs qsl' qh L ξ :=
  { A with slSignBound := fun st S pk => (A.slSignBound st S pk).mono h }

omit [Fintype Msg] [Nontrivial Msg] in
theorem trueSuccG_relaxSl {qs qsl qsl' qh L ξ : ℕ}
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) (h : qsl ≤ qsl') :
    trueSuccG enc (A.relaxSl h) = trueSuccG enc A := rfl

/-- **Corollary at the SHRINCS parameters, the closed form `boundG`** (slope 54): with the
paper's budget (`q_s^sl ≤ 2^40`, any `q_s`, any `L`, `q_h ≤ ξ`), `|K| = |Y| = 2^128`,
`|Digest| = 2^256` and the SM-DSPR conjecture at most the paper's row, the success of every forger
with global oracles is at most `Extend.boundG ξ = (54 ξ + 81722)/2^128 + itsrSl(ξ + 1) +
(ξ + 12)/2^256`. Here `q₁ ≤ 2ξ + q_h ≤ 3ξ` (`IdealForgerG.q₁_le`). The parameter facts `hn … hlsf2`
hold at `shrincsValidated` (see `theorem_4_1_ideal_le_fullBound`). -/
theorem theorem_4_1_ideal_full_le_boundG (hinj : Function.Injective yb)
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
    {qs qsl qh L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40) (hqh : qh ≤ ξ)
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccG enc A ≤ ENNReal.ofReal (Extend.boundG ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  rw [← trueSuccG_relaxSl enc A hqsl]
  refine (theorem_4_1_ideal_full enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2
    hconj (A.relaxSl hqsl)).trans ?_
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
  have hq₁ : (A.relaxSl hqsl).q₁ ≤ 3 * ξ := (A.q₁_le).trans (by omega)
  exact Extend.idealBound_add_le_boundG hqh hq₁ hitsr hd (ENNReal.ofReal_le_ofReal heps.le)

/-- **Corollary against the paper's figure** (Claim 6.4, `Concrete.fullBound`): same hypotheses
as `theorem_4_1_ideal_full_le_boundG`. -/
theorem theorem_4_1_ideal_full_le_fullBound (hinj : Function.Injective yb)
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
    {qs qsl qh L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40) (hqh : qh ≤ ξ)
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccG enc A ≤ ENNReal.ofReal (Concrete.fullBound L ξ) :=
  (theorem_4_1_ideal_full_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit hconj hdspr hh hk ha hqsl hqh A).trans
    (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBound L ξ))

/-- **Corollary against the sharpened figure** (`Concrete.Sharp.fullBoundSharp`, slope 64): same
hypotheses as `theorem_4_1_ideal_full_le_boundG`. The sharpened sum charges the structure phase
`q₁/|P|` in every collection term; here the structure phase costs `q₁/|K| ≤ 3ξ/|K|` once. -/
theorem theorem_4_1_ideal_full_le_fullBoundSharp (hinj : Function.Injective yb)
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
    {qs qsl qh L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40) (hqh : qh ≤ ξ)
    (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccG enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) :=
  (theorem_4_1_ideal_full_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit hconj hdspr hh hk ha hqsl hqh A).trans
    (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBoundSharp L ξ))

end ShrincsSecurity.Ideal

end
