module

public import ShrincsSecurity.Ideal.Pointwise
public import ShrincsSecurity.Ideal.Rom
public import ShrincsSecurity.Ideal.Bound
public import ShrincsSecurity.Ideal.Terms
public import ShrincsSecurity.Ideal.Prf
public import ShrincsSecurity.Ideal.PrfMsg
public import ShrincsSecurity.Ideal.Games.Pre

/-!
# Summing the terms

`Ideal.succ_lift_le` bounds the success of a lifted ideal forger by the 21 terms of Theorem 4.1;
`succ_lift_le_idealBound_of` replaces every term by its ideal-model bound and sums them into the
closed form `idealBound`. The terms whose bounds live in other files are hypotheses of this
lemma; `Ideal/Theorem.lean` discharges them.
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

/-- **Assembly**: given the bound of the ITSR term and the SM-DSPR conjecture,
the success of the lifted forger is at most the closed form. -/
theorem succ_lift_le_idealBound_of (hinj : Function.Injective yb) (henc : enc.Injective)
    (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) {itsr : ℝ≥0∞}
    (hitsr : Notions.itsrSucc (Slhdsa.slHmsg I) (Slhdsa.slMap vp)
      (Slhdsa.B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
        (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤ itsr)
    {dsprF : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dsprF) :
    Shrincs.succ I Msg enc (lift enc A).toShrincsAdversary ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
        (Slhdsa.Vsl vp.params) qh ξ itsr (dsprF (ξ + Slhdsa.Vsl vp.params))
        Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] := by
  refine (succ_lift_le enc hinj henc hy A).trans ?_
  rw [prfAdv_prf_lift_eq_zero enc hWsl hlsf A, prfAdv_prfMsg_lift_eq_zero enc hfit A]
  have hsum3 : ∑ γ ∈ Finset.range (vp.params.w - 2),
      SM_DT_UD_Advantage (B3SPre I Msg enc γ (lift enc A).toForger) ≤
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt) := by
    refine (Finset.sum_le_sum fun γ _ => term_B3 enc hWsf A γ).trans_eq ?_
    simp
  have hsumud : ∑ γ ∈ Finset.range (vp.params.w - 2),
      SM_DT_UD_Advantage (Slhdsa.B_ud I
        (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
        (Slhdsa.wotsStage2 I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) γ) ≤
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt) := by
    refine (Finset.sum_le_sum fun γ _ => term_ud enc hab A γ).trans_eq ?_
    simp
  have h1 := rtcr_lift_le enc A
  have h2 := repro_lift_le enc A
  have hB2 := term_B2 enc hy A
  have hB4 := term_B4 enc hWsf A
  have hB6 := term_B6 enc A
  have hB7 := term_B7 enc A
  have hB8 := term_B8 enc hlsf2 A
  have t1 := term_tcrF_wots enc hab A
  have t2 := term_tcrH_xmss enc hab A
  have t3 := term_tcrThK enc hab A
  have t4 := term_tcrThLsl enc hab A
  have t5 := term_tcrH_fors enc hab A
  have t6 := term_tcrF_fors enc hab A
  have hD := Games.term_dspr enc hab hconj A
  have h5 := Games.pre_B5SPre_le enc hWsf A
  have hpre := Games.pre_B_pre_le enc hab A
  calc _ ≤ 0 + 0 + ((((qh + 1 : ℕ) : ℝ≥0∞) + 1) / Fintype.card Dg +
          ((qh + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt) + (qh : ℝ≥0∞) / Fintype.card Yt +
        ((((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G]) +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt) +
        (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
        (((ξ + Complexity.Vsf vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt +
          ((ξ + Complexity.Vsf vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt) +
        (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
        (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
        (((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
        (itsr + ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
            (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt) +
          (((ξ + Slhdsa.Vsl vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt +
            ((ξ + Slhdsa.Vsl vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt) +
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          (((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt +
          3 * ((((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) + 1) / Fintype.card Yt) +
          dsprF (ξ + Slhdsa.Vsl vp.params)) := by
        gcongr
    _ = _ := by
        unfold idealBound
        push_cast
        ring

end ShrincsSecurity.Ideal

end
