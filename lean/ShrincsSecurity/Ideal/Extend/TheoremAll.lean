module

public import ShrincsSecurity.Ideal.Extend.All.Compare
public import ShrincsSecurity.Ideal.Extend.Theorem

/-!
# Theorem 4.1 in the classical ideal model, every function a global oracle

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 in the classical ideal model of Assumption 4.1 and
Section 6.3, for the adversary class of the paper: every named function is a global random
function that the forger may evaluate at inputs of its choice in both stages of Definition 4.15
(`IdealForgerA`, faithful game `trueSuccA`):

* `Th_λ` (with `H_grind`), `H_msg^sl`, `H_msg^sf` at any seed;
* `PRF` at any key, any seed, any address; `PRF_msg` at any key and input;
* the signing oracle, at most `q_s^sl` stateless queries (ITSR at `p = q_s^sl`, M §6.3).

The structure phase's queries count towards the per-function budgets (`ξ` for `Th_λ`,
`H_msg^sl`, `PRF`, `PRF_msg`; `q_h` for `H_msg^sf`).

`theorem_4_1_ideal_all`: `trueSuccA ≤ idealBound(…, ITSR at q_s^sl, …) + ξ/|K| + ξ/|K| + q₁/|K|`,
`q₁ = th₁ + hsl₁ + sro₁` the structure phase's seed-carrying queries. The keyed queries of both
stages are covered by the two `ξ/|K|` terms: an honest index is hit by one of the at most `ξ` keys
of its kind, queried before or after key generation (`trueSuccA_le`). Signing-phase queries at seeds
other than the session's cost nothing.

Corollaries at the SHRINCS parameters with the paper's budget (`q_s^sl ≤ 2^40`, any `q_s`, any
`L`, `q_h ≤ ξ`, hence `q₁ ≤ 3ξ`): at most `Extend.boundG ξ` (the same closed form as
`theorem_4_1_ideal_full`, slope 54, certified `log₂ ξ* ∈ [122.23, 122.24]`, `Extend.figure_boundG`),
hence at most `Concrete.fullBound L ξ` and `Concrete.Sharp.fullBoundSharp L ξ`.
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

/-- **The lifted game of an ideal forger with a stateless cap**: at most the closed form with the
ITSR term at `p = qsl` (the body of `theorem_4_1_ideal_slcap` before its keyed-function step). -/
theorem succ_lift_le_idealBound_slcap (hinj : Function.Injective yb)
    (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    {qs qsl qh L ξ : ℕ} (B : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (hsl : ∀ st S pk, (B.forge st S pk).IsQueryBoundP (IsSlSignQ K Yt Dg MB yb Msg) qsl) :
    Shrincs.succ I Msg enc (lift enc B).toShrincsAdversary ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a)
            qsl (Fintype.card Yt) ξ))
          (dspr (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) :=
  (succ_lift_le_idealBound_of enc hinj henc (exists_targetSum_rawPr K Dg MB hcard hinj hp) hfit
    hWsf hWsl hlsf hab hlsf2 B (itsr_lift_le_cap enc (fun pkSf m => (hfit default pkSf m).1) B hsl)
    hconj).trans (idealBound_mono_gc _ _ _ _ _ _ _ _ _
      (prob_patchG_ne_le_epsGc K Dg MB hcard hinj hdig))

/-- **Theorem 4.1 in the classical ideal model, every function a global oracle in both stages,
with a stateless signing cap.** For every `A : IdealForgerA` (signing budget `q_s`, at most
`q_s^sl` stateless; `H_msg^sf` budget `q_h`; `Th_λ`, `H_msg^sl`, `PRF`, `PRF_msg` budgets `ξ`;
each budget shared between the structure phase and the signing phase; every function at inputs of
its choice), its success in the faithful game is at most the closed form of `theorem_4_1_ideal`
with the ITSR term at `p = q_s^sl`, plus `q₁/|K|` for the structure phase's seed-carrying queries.

Hypotheses: those of `theorem_4_1_ideal`. -/
theorem theorem_4_1_ideal_all (hinj : Function.Injective yb)
    (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    {qs qsl qh L ξ : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a)
            qsl (Fintype.card Yt) ξ))
          (dspr (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K +
        (A.q₁ : ℝ≥0∞) / Fintype.card K := by
  refine (trueSuccA_le enc A).trans (le_of_le_of_eq (add_le_add
    (succ_lift_le_idealBound_slcap enc hinj hcard hdig hp henc hfit hWsf hWsl hlsf hab hlsf2 hconj
      (A.toIdeal K Yt Dg MB yb Msg) (A.toIdeal_slSignBound)) le_rfl) ?_)
  ring

/-- A forger with a stateless cap `qsl ≤ qsl'` is one with cap `qsl'`. -/
def IdealForgerA.relaxSl {qs qsl qsl' qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) (h : qsl ≤ qsl') :
    IdealForgerA K Yt Dg MB yb Msg qs qsl' qh L ξ :=
  { A with slSignBound := fun st S pk => (A.slSignBound st S pk).mono h }

omit [Fintype Msg] [Nontrivial Msg] in
theorem trueSuccA_relaxSl {qs qsl qsl' qh L ξ : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) (h : qsl ≤ qsl') :
    trueSuccA enc (A.relaxSl h) = trueSuccA enc A := rfl

/-- **Corollary at the SHRINCS parameters, the closed form `boundG`** (slope 54), with the
paper's budget (`q_s^sl ≤ 2^40`, any `q_s`, any `L`, `q_h ≤ ξ`; then `q₁ ≤ 2ξ + q_h ≤ 3ξ`),
`|K| = |Y| = 2^128`, `|Digest| = 2^256` and the SM-DSPR conjecture at most the paper's row. -/
theorem theorem_4_1_ideal_all_le_boundG (hinj : Function.Injective yb)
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
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  rw [← trueSuccA_relaxSl enc A hqsl]
  refine (theorem_4_1_ideal_all enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2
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
as `theorem_4_1_ideal_all_le_boundG`. -/
theorem theorem_4_1_ideal_all_le_fullBound (hinj : Function.Injective yb)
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
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.fullBound L ξ) :=
  (theorem_4_1_ideal_all_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit hconj hdspr hh hk ha hqsl hqh A).trans
    (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBound L ξ))

/-- **Corollary against the sharpened figure** (`Concrete.Sharp.fullBoundSharp`): same hypotheses
as `theorem_4_1_ideal_all_le_boundG`. -/
theorem theorem_4_1_ideal_all_le_fullBoundSharp (hinj : Function.Injective yb)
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
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) :=
  (theorem_4_1_ideal_all_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit hconj hdspr hh hk ha hqsl hqh A).trans
    (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBoundSharp L ξ))

end ShrincsSecurity.Ideal

end
