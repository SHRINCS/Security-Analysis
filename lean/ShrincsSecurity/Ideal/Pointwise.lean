module

public import ShrincsSecurity.Ideal.Forger

/-!
# Theorem 4.1 at the ideal bundle

`Complexity.theorem_4_1_full_precomp` applied once to `idealPr` and the lifted forger. Conjecture
3.1 holds for `idealPr` (`grindComplete_idealPr`), given one value meeting the WOTS+C target sum.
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

/-- **Theorem 4.1 at the ideal bundle**: the 21-term bound of
`Complexity.theorem_4_1_full_precomp` for the lifted ideal forger. -/
theorem succ_lift_le (hinj : Function.Injective yb) (henc : enc.Injective)
    (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Shrincs.succ I Msg enc (lift enc A).toShrincsAdversary ≤
      Notions.prfAdv (Notions.KeyedHash.toPRF (prfF I)) (BprfAdv I Msg enc (lift enc A).toForger) +
      Notions.prfAdv (Notions.KeyedHash.toPRF (prfMsgF I))
        (BprfmsgAdv I Msg enc (lift enc A).toShrincsAdversary) +
      Notions.Generic.RandomSamplingTCR.advantage (fun _ => true) 1
        (Fxmss.Rom.B0 I (BMsg I Msg) (slKeygenS I) (AF I Msg enc (lift enc A).toForger)) +
      ENNReal.ofReal (Repro.diAdvantage (B1S I Msg enc (lift enc A).toForger)) +
      Notions.STCR_Succ (B2SPre I Msg enc (lift enc A).toForger) +
      ∑ γ ∈ Finset.range (vp.params.w - 2),
        SM_DT_UD_Advantage (B3SPre I Msg enc γ (lift enc A).toForger) +
      SM_DT_TCR_Advantage (B4SPre I Msg enc (lift enc A).toForger) +
      SM_DT_PRE_Advantage (B5SPre I Msg enc (lift enc A).toForger) +
      SM_DT_TCR_Advantage (B6SPre I Msg enc (lift enc A).toForger) +
      SM_DT_TCR_Advantage (B7SPre I Msg enc (lift enc A).toForger) +
      Notions.SMTCRExcl_Succ (B8SPre I Msg enc (lift enc A).toForger) +
      (Notions.itsrSucc (Slhdsa.slHmsg I) (Slhdsa.slMap vp)
          (Slhdsa.B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
            (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        ∑ γ ∈ Finset.range (vp.params.w - 2),
          SM_DT_UD_Advantage (Slhdsa.B_ud I
            (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
            (Slhdsa.wotsStage2 I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) γ) +
        SM_DT_PRE_Advantage (Slhdsa.B_pre I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (Slhdsa.wotsStage2 I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary))) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrF_wots I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrH_xmss I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrThK I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrThLsl I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrH_fors I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        3 * SM_DT_TCR_Advantage (Slhdsa.B_tcrF_fors I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) +
        SM_DT_DSPR_Advantage (Slhdsa.B_dsprF_fors I
          (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary))) :=
  theorem_4_1_full_precomp I Msg enc hinj henc (grindComplete_idealPr _ _ _ _ _ _ hy)
    (lift enc A).toForger

end ShrincsSecurity.Ideal

end
