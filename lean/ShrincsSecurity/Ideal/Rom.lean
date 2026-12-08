module

public import ShrincsSecurity.Ideal.Forger

/-!
# The `H_msg^sf` terms at the ideal bundle

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1: the SM-rTCR term of `B₀(A_F)` (Corollary G.1) and
the reprogramming term of `B₁⁺` (Corollary C.2/C.3). `H_msg^sf` is already a lazily sampled random
oracle in the pointwise theorem, so these bounds hold at every bundle, in particular at
`idealPr`; the lifted forger makes `q_{h,1} = 0` structure-phase and `q_{h,2} = qh` signing-phase
queries to `H_msg^sf`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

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

omit [Fintype Msg] in
/-- **SM-rTCR term** (Corollary G.1, `K = 1`): `≤ (q_h + 2)/|Digest| + (q_h + 1)/|Y|`. -/
theorem rtcr_lift_le {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.Generic.RandomSamplingTCR.advantage (fun _ => true) 1
        (Fxmss.Rom.B0 I (BMsg I Msg) (slKeygenS I) (AF I Msg enc (lift enc A).toForger)) ≤
      (((qh + 1 : ℕ) : ℝ≥0∞) + 1) / Fintype.card Dg + ((qh + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt := by
  simpa using Notions.Generic.RandomSamplingTCR.advantage_le_of_one (fun _ => true)
    (Fxmss.Rom.B0 I (BMsg I Msg) (slKeygenS I) (AF I Msg enc (lift enc A).toForger))

/-- **Reprogramming term** of `B₁⁺` (Corollary C.2/C.3): `≤ q_h/|Y|`. -/
theorem repro_lift_le {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    ENNReal.ofReal (Repro.diAdvantage (B1S I Msg enc (lift enc A).toForger)) ≤
      (qh : ℝ≥0∞) / Fintype.card Yt := by
  simpa using B1S_diAdvantage_le I Msg enc (lift enc A).toForger

end ShrincsSecurity.Ideal

end
