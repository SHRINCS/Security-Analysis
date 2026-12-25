module

public import ShrincsSecurity.Ideal.Games.Tcr
public import ShrincsSecurity.Ideal.Oblivious.Stateful
public import ShrincsSecurity.Ideal.Oblivious.Stateless
public import ShrincsSecurity.Ideal.Range.Stateful
public import ShrincsSecurity.Ideal.Range.Stateless
public import ShrincsSecurity.Ideal.Range.Cache
public import ShrincsSecurity.Ideal.Range.Grind
public import ShrincsSecurity.Ideal.Games.STcr
public import ShrincsSecurity.Ideal.Games.Excl
public import ShrincsSecurity.Ideal.Games.UdPre
public import ShrincsSecurity.Ideal.Games.Dspr

/-!
# The collection terms of Theorem 4.1 in the ideal model

Each collection term of `Ideal.succ_lift_le` bounded by its ideal-model row, at the Stage-2 count
`ξ + V_sf` (stateful, `Complexity.theorem_4_1_stateful_stage2Bounds`) or `ξ + V_sl` (stateless,
`Complexity.theorem_4_1_stateless_stage2Bounds`). The ingredients: the generic game bounds
(`Ideal/Games/`), the obliviousness of the Stage-2 programs (`Ideal/Oblivious/`), the empty
first-stage caches (`Ideal/Range/Cache.lean`, `Ideal/Oblivious/Stateless.lean`) and the
challenge ranges (`Ideal/Range/`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity Games
open SLHDSA (Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- **Claim 4.7 term** (`B₆⁺`, SM-TCR of `Th_lsf`): `≤ (ξ + V_sf + 1)/|Y|`. -/
theorem term_B6 {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (B6SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_B6SPre_le enc A (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.2.2.2.1
    (thOblivious_stateful enc A).2.2.2.2.1
    (fun _ hst => B6SPre_choose_cache I Msg enc _ hst)
    (B6SPre_choose_inRange I Msg enc _)

/-- **Claim 4.3 term** (`B₂⁺`, S-TCR(Prop) of `H_grind`): `≤ (ξ + V_sf + 1)/|Y| + Pr[patch]`. -/
theorem term_B2 (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.STCR_Succ (B2SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) + 1) / Fintype.card Yt +
        Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] :=
  stcr_succ_le hy _ (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).1
    (thOblivious_stateful enc A).1
    (fun _ hst => B2SPre_choose_cache I Msg enc _ hst)
    (B2SPre_choose_chalGrind I Msg enc _)

/-- **Claim 4.5 term** (`B₄⁺`, SM-TCR of `F`): `≤ (ξ + V_sf + 1)/|Y|`. -/
theorem term_B4 (hW : SfWordsFit vp.params) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (B4SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcrF_advantage_le _ (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.2.1
    (thOblivious_stateful enc A).2.2.1
    (fun _ hst => B4SPre_choose_cache I Msg enc _ hst)
    (B4SPre_choose_inRange I Msg enc hW _)

/-- **Claim 4.8 term** (`B₇⁺`, SM-TCR of `H`): `≤ (ξ + V_sf + 1)/|Y|`. -/
theorem term_B7 {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (B7SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcrH_advantage_le _ (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.2.2.2.2.1
    (thOblivious_stateful enc A).2.2.2.2.2.1
    (fun _ hst => B7SPre_choose_cache I Msg enc _ hst)
    (B7SPre_choose_inRange I Msg enc _)

/-- **Claim 4.9 term** (`B₈⁺`, SM-TCR-EXCL of `Th_{2∪lsf}`): `≤ (ξ + V_sf + 1)/|Y|`. -/
theorem term_B8 (hlsf : vp.params.lsf ≠ 2) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.SMTCRExcl_Succ (B8SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) + 1) / Fintype.card Yt :=
  excl_B8SPre_le enc hlsf A (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.2.2.2.2.2
    (thOblivious_stateful enc A).2.2.2.2.2.2
    (fun _ hst => B8SPre_choose_cache I Msg enc _ hst)
    (B8SPre_choose_inRange I Msg enc _)

/-- **Claim 4.4 terms** (`B₃,γ⁺`, SM-UD of `F`): `≤ (ξ + V_sf)/|Y|`. -/
theorem term_B3 (hW : SfWordsFit vp.params) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) (γ : ℕ) :
    SM_DT_UD_Advantage (B3SPre I Msg enc γ (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt :=
  ud_advantage_le _ ((theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.1 γ)
    ((thOblivious_stateful enc A).2.1 γ)
    (fun _ hst => B3SPre_pick_cache I Msg enc γ _ hst)
    (B3SPre_pick_inRange I Msg enc hW γ _)

/-- **Stateless SM-UD terms** `B_ud γ` (Claim 4.16): `≤ (ξ + V_sl)/|Y|`. -/
theorem term_ud (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) (γ : ℕ) :
    SM_DT_UD_Advantage (Slhdsa.B_ud I
      (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) γ) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) : ℝ≥0∞) / Fintype.card Yt :=
  ud_advantage_le _ ((theorem_4_1_stateless_stage2Bounds I (lift enc A)).ud γ)
    (thOblivious_ud enc A γ)
    (fun _ hst => cache_eq_empty_of_mem_support_ud enc A γ hst)
    (B_ud_pick_inRange I Msg enc hb _ _ γ)

/-- **Stateless SM-TCR term** `B_tcrF_wots` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrF_wots (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrF_wots I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .F (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrF_wots
    (thOblivious_tcrF_wots enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrF_wots_choose_inRange I Msg enc hb _ _)

/-- **Stateless SM-TCR term** `B_tcrH_xmss` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrH_xmss (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrH_xmss I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .H (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrH_xmss
    (thOblivious_tcrH_xmss enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrH_xmss_choose_inRange I Msg enc hb _ _)

/-- **Stateless SM-TCR term** `B_tcrThK` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrThK (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrThK I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .thK (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrThK
    (thOblivious_tcrThK enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrThK_choose_inRange I Msg enc hb _ _)

/-- **Stateless SM-TCR term** `B_tcrThLsl` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrThLsl (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrThLsl I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .thLsl (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrThLsl
    (thOblivious_tcrThLsl enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrThLsl_choose_inRange I Msg enc hb _ _)

/-- **Stateless SM-TCR term** `B_tcrH_fors` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrH_fors (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrH_fors I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .H (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrH_fors
    (thOblivious_tcrH_fors enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrH_fors_choose_inRange I Msg enc hb _ _)

/-- **Stateless SM-TCR term** `B_tcrF_fors` (Claim 4.16): `≤ (ξ + V_sl + 1)/|Y|`. -/
theorem term_tcrF_fors (hb : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_TCR_Advantage (Slhdsa.B_tcrF_fors I (sfStageShrincs I Msg enc
      (lift enc A).toShrincsAdversary) (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ((ξ + Slhdsa.Vsl vp.params : ℕ) + 1) / Fintype.card Yt :=
  tcr_member_advantage_le .F (by decide) _
    (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrF_fors
    (thOblivious_tcrF_fors enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_routedTcr enc A _ _ _ _ hst)
    (B_tcrF_fors_choose_inRange I Msg enc hb _ _)

end ShrincsSecurity.Ideal

end
