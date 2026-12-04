module

public import ShrincsSecurity.Ideal.Games.Common
public import ShrincsSecurity.Ideal.Pointwise
public import ShrincsSecurity.Ideal.Oblivious.Stateless
public import ShrincsSecurity.Ideal.Range.Stateless

/-!
# SM-DSPR of `F` in the ideal model: the conjectured row as a hypothesis

`SHRINCS-Security-Analysis.pdf`, **Definition 4.10** (SM-DSPR) with the collection of
**Definition 4.12**, and the classical SM-DSPR row of **Table 6** (p. 77), which the paper does not
prove but conjectures.

## The hypothesis

`DsprConj dspr` states the conjectured row for the ideal model as a statement about the SM-DSPR
game of `F ∈ Th_λ` at the ideal bundle (the VCVio collection game `SM_DT_DSPR_Advantage`, in which
the `Th` table of the public seed is a uniformly random function): every adversary whose second
stage makes at most `q` queries to `Th_λ`, reads the hidden tables only through these queries
(`ThObliviousOn`, on the states its first stage reaches) and whose first stage challenges only
in-range tweaks has advantage at most `dspr q`. The adversary class is the one that every other
collection term of `Ideal.succ_lift_le` is bounded over (`Ideal/Games/Tcr.lean`); the hypothesis is
stated on the VCVio game rather than on the eager generic game of `Ideal/Games/Common.lean`.

## The term

`term_dspr`: under `DsprConj dspr`, the SM-DSPR term of `Ideal.succ_lift_le` (the reduction
`Slhdsa.B_dsprF_fors` of Claim 4.16 built from the lifted forger) is at most
`dspr (ξ + V_sl)`, from its Stage-2 bound (`theorem_4_1_stateless_stage2Bounds`), its obliviousness
(`thOblivious_dsprF_fors`, empty `H_msg^sf` cache after Stage 1) and its in-range challenges
(`B_dsprF_fors_choose_inRange`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity Shrincs
open SLHDSA (Adrs Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

variable (K Yt Dg MB yb) in
/-- **The conjectured SM-DSPR row in the ideal model** (Table 6, conjectured): every SM-DSPR
adversary against `F ∈ Th_λ` at the ideal bundle, with any target cap, whose second stage makes at
most `q` `Th_λ` queries and reads the hidden tables only through them, and whose first stage
challenges only in-range tweaks, has advantage at most `dspr q`. -/
def DsprConj (dspr : ℕ → ℝ≥0∞) : Prop :=
  ∀ (p : ℕ) (B : SM_DT_DSPR_Adversary (Notions.smDsprMemberProblem
      ((I).member ($ᵗ (Seed vp.params K Yt Dg MB)) .F) (I).collection p)) (q : ℕ)
    (hb : Stage2ThBound I B.guess q) (Good : B.State → Prop),
    ThObliviousOn K Yt Dg MB yb Good hb.progM → (∀ st ∈ support B.choose, Good st) →
      B.choose.AllQueriesSatisfy ChalInRange₂ → SM_DT_DSPR_Advantage B ≤ dspr q

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

/-- **The SM-DSPR term of `Ideal.succ_lift_le`** under the conjectured row: the reduction
`B_dsprF_fors` of Claim 4.16 built from the lifted forger has advantage at most
`dspr (ξ + V_sl)`. -/
theorem term_dspr (happ : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) {dspr : ℕ → ℝ≥0∞}
    (hconj : DsprConj K Yt Dg MB yb dspr) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_DSPR_Advantage (Slhdsa.B_dsprF_fors I
        (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
        (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      dspr (ξ + Slhdsa.Vsl vp.params) :=
  hconj _ _ _ (theorem_4_1_stateless_stage2Bounds I (lift enc A)).dsprF_fors _
    (thOblivious_dsprF_fors enc A) (fun _ hst => cache_eq_empty_of_mem_support_dsprF_fors enc A hst)
    (B_dsprF_fors_choose_inRange I Msg enc happ _ _)

end ShrincsSecurity.Ideal.Games

end
