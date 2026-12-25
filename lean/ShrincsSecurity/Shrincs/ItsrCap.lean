module

public import ShrincsSecurity.Shrincs.Theorem41

/-!
# The ITSR term at the stateless signing cap `q_s^sl` (Claim 4.16, Theorem 4.1)

M Theorem 4.1 (p. 47) carries the ITSR term `InSec^ITSR(H_msg^sl; ξ̃''_sl, q_s^sl, q̃_h^sl)`, and
M §6.3 evaluates it at `p = q_s^sl = 2^40`. `Shrincs.claim_4_16` and `Shrincs.theorem_4_1_full` type
the ITSR reduction `Slhdsa.B_itsr` with the aggregate signing cap `q_s = q_s^sf + q_s^sl` of
`Notions.ShrincsAdversary` (DEVIATIONS §4.6, "ITSR query cap"), because the adversary class carries
no separate bound on its stateless signing queries.

This file adds that bound and recovers the paper's cap:

* `IsSlSignQueryS`: a stateless signing query `(m, true)` of a SHRINCS adversary.
* `SlCapForger qs qh₁ qh₂ L qsl`: a `Forger` with at most `qsl` stateless signing queries.
* `shrincsSlAdvCap`: the post-PRF stateless adversary of Claim 4.16 (`shrincsSlAdv`, the same
  program), certified to make at most `qsl` signing queries (`shrincsSlAdvCap_run`).
* `B_itsr_chalBound_cap`: `Slhdsa.B_itsr` built from it makes at most `qsl` ITSR challenge
  queries; `itsrSucc_B_itsr_cap` shows its success is that of the reduction in `claim_4_16`.
* `claim_4_16_itsrCap`, `theorem_4_1_full_itsrCap`: Claim 4.16 and Theorem 4.1 with the ITSR term
  at cap `qsl`; every other term is literally the one of `claim_4_16` / `theorem_4_1_full`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Shrincs

open Scheme Slhdsa SLHDSA.Security
open Fxmss.Rom (Setup)
open ShrincsSecurity.Scheme.Grinding (GrindComplete)

/-- A stateless signing query `(m, true)` of a SHRINCS adversary (`(m, false)` is stateful). -/
def IsSlSignQueryS {ι M : Type} : ι ⊕ (M × Bool) → Prop
  | .inr (_, b) => b = true
  | .inl _ => False

instance {ι M : Type} : DecidablePred (IsSlSignQueryS (ι := ι) (M := M))
  | .inl _ => isFalse id
  | .inr (_, b) => inferInstanceAs (Decidable (b = true))

section ItsrCap

variable {vp : ValidatedParams} (pr : Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [Fintype pr.Y] [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [Fintype pr.PkSeed] [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [Fintype pr.Digest] [DecidableEq pr.Digest] [SampleableType pr.Digest] [Inhabited pr.Digest]
  [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg]

/-- **Forgers with a stateless signing cap**: a `Forger` (Definition 4.15) that makes at most
`qsl = q_s^sl` stateless signing queries on every path (and at most `qs` signing queries in all). -/
structure SlCapForger (qs qh₁ qh₂ L qsl : ℕ) extends Forger pr Msg enc qs qh₁ qh₂ L where
  /-- At most `q_s^sl` stateless signing queries. -/
  slSignBound : ∀ st sh pk, (forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl

omit [Fintype pr.Y] [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [Fintype pr.PkSeed] [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [Fintype pr.Digest] [DecidableEq pr.Digest] [SampleableType pr.Digest] [Inhabited pr.Digest]
  [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] in
theorem isQueryBoundP_liftProb_slAdvSpec {α : Type} (p : ProbComp α) :
    (liftM p : OracleComp (Slhdsa.SlAdvSpec pr) α).IsQueryBoundP Slhdsa.IsSlSignQuery 0 :=
  AFBounds.isQueryBoundP_liftComp (p' := fun _ : ℕ => False) (fun _ h => h)
    (isQueryBoundP_false p 0)

omit [Fintype pr.Y] [Inhabited pr.Y] [Fintype pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf] [Fintype pr.Digest] [DecidableEq pr.Digest]
  [Fintype Msg] [Nontrivial Msg] in
/-- `slSimImpl` forwards exactly the stateless signing queries to the post-PRF signing oracle:
one per stateless query, none otherwise. -/
theorem slSimImpl_slStep {State : Type} (d : Setup pr (BMsg pr Msg) State)
    (sf : Slhdsa.SfPrecomp pr) (pk : pr.PkSeed) (pkSl : pr.Y)
    (t : (advSpec pr Msg).Domain) (s : SlSimSt pr Msg) :
    ((slSimImpl pr Msg enc d sf pk pkSl t).run s).IsQueryBoundP Slhdsa.IsSlSignQuery
      (if IsSlSignQueryS t then 1 else 0) := by
  rcases t with (n | x) | ⟨m, b⟩
  · change ((liftM ((Slhdsa.SlAdvSpec pr).query (.inl n)) :
      StateT (SlSimSt pr Msg) (OracleComp (Slhdsa.SlAdvSpec pr)) _).run s).IsQueryBoundP _ 0
    simp [StateT.run_monadLift, Slhdsa.IsSlSignQuery]
  · change (match s.roCache x with
      | some dig => pure (dig, s)
      | none => (fun dig => (dig, { s with roCache := s.roCache.cacheQuery x dig })) <$>
          (liftM ($ᵗ pr.Digest : ProbComp pr.Digest) :
            OracleComp (Slhdsa.SlAdvSpec pr) pr.Digest)).IsQueryBoundP Slhdsa.IsSlSignQuery 0
    cases s.roCache x with
    | some dig => simp
    | none =>
      rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_liftProb_slAdvSpec pr ($ᵗ pr.Digest)
  · unfold slSimImpl
    simp only [QueryImpl.add_apply_inr, IsSlSignQueryS, StateT.run_bind, StateT.run_get, pure_bind]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases d.S.leafSelect s.ctr with
      | none => simp
      | some v =>
        dsimp only
        split_ifs
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          exact isQueryBoundP_bind (n := 0) (m := 0)
            (isQueryBoundP_liftProb_slAdvSpec pr ($ᵗ pr.Y)) fun _ _ => by simp
        · simp
    · simp only [↓reduceIte, StateT.run_bind, StateT.run_monadLift, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc]
      simp [Slhdsa.IsSlSignQuery]

omit [Fintype pr.Y] [Fintype pr.PkSeed] [Fintype pr.Digest] [DecidableEq pr.Digest]
  [Fintype Msg] in
/-- **The Claim 4.16 post-PRF adversary at the stateless cap**: `shrincsSlAdv` (the same program)
as a `qsl`-query post-PRF adversary, for every `A` with at most `qsl` stateless signing queries. -/
noncomputable def shrincsSlAdvCap {qs qsl : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (hsl : ∀ st sh pk, (A.forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl) :
    Slhdsa.PostPrfAdv pr (Setup pr (BMsg pr Msg) A.State) (Slhdsa.SfPrecomp pr) qsl where
  run := (shrincsSlAdv pr Msg enc A).run
  signBound d sf pk pkSl := by
    unfold shrincsSlAdv
    dsimp only
    split_ifs
    · rw [bind_pure_comp, isQueryBoundP_map_iff]
      exact IsQueryBoundP.simulateQ_run_StateT_of_step (hsl d.st d.S _)
        (slSimImpl_slStep pr Msg enc d sf pk pkSl) _
    · exact isQueryBoundP_pure (p := Slhdsa.IsSlSignQuery) none qsl

omit [Fintype pr.Y] [Fintype pr.PkSeed] [Fintype pr.Digest] [DecidableEq pr.Digest]
  [Fintype Msg] [Nontrivial Msg] in
theorem shrincsSlAdvCap_run {qs qsl : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (hsl : ∀ st sh pk, (A.forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl) :
    (shrincsSlAdvCap pr Msg enc A hsl).run = (shrincsSlAdv pr Msg enc A).run := rfl

omit [Fintype pr.Y] [Fintype pr.PkSeed] [Fintype pr.Digest] [DecidableEq pr.Digest]
  [Fintype Msg] [Nontrivial Msg] in
/-- **`B_itsr` at the stateless cap**: built from `shrincsSlAdvCap`, the ITSR reduction of
Claim 4.16 makes at most `qsl = q_s^sl` challenge queries. -/
theorem B_itsr_chalBound_cap {qs qsl : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (hsl : ∀ st sh pk, (A.forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl) :
    (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A) (shrincsSlAdvCap pr Msg enc A hsl)).run.IsQueryBoundP
      Notions.IsITSRChal qsl :=
  (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A) (shrincsSlAdvCap pr Msg enc A hsl)).chalBound

omit [Fintype pr.Y] [Fintype pr.PkSeed] [Fintype pr.Digest] [DecidableEq pr.Digest]
  [Fintype Msg] [Nontrivial Msg] in
/-- The capped reduction is the reduction of `claim_4_16` (same program, same success); only its
certified challenge budget changes from `qs` to `qsl`. -/
theorem itsrSucc_B_itsr_cap {qs qsl : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (hsl : ∀ st sh pk, (A.forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl) :
    Notions.itsrSucc (Slhdsa.slHmsg pr) (Slhdsa.slMap vp)
        (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A) (shrincsSlAdvCap pr Msg enc A hsl)) =
      Notions.itsrSucc (Slhdsa.slHmsg pr) (Slhdsa.slMap vp)
        (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A) (shrincsSlAdv pr Msg enc A)) := rfl

omit [Fintype pr.PkSeed] [Fintype pr.Digest] [DecidableEq pr.Digest] [Fintype Msg] in
/-- **Claim 4.16 with the ITSR term at the stateless cap `q_s^sl`**: as `claim_4_16`, with the ITSR
reduction typed at cap `qsl` for every adversary making at most `qsl` stateless signing queries. -/
theorem claim_4_16_itsrCap (hinj : Function.Injective pr.yToBytes) (henc : enc.Injective)
    {qs qsl : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (hsl : ∀ st sh pk, (A.forge st sh pk).IsQueryBoundP IsSlSignQueryS qsl) :
    Pr{let o ← gameHybS pr Msg enc A}[HEv Wsl o] ≤
      Notions.itsrSucc (Slhdsa.slHmsg pr) (Slhdsa.slMap vp)
        (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A) (shrincsSlAdvCap pr Msg enc A hsl)) +
      ∑ γ ∈ Finset.range (vp.params.w - 2),
        SM_DT_UD_Advantage (Slhdsa.B_ud pr (sfStageShrincs pr Msg enc A)
          (Slhdsa.wotsStage2 pr (shrincsSlAdv pr Msg enc A)) γ) +
      SM_DT_PRE_Advantage (Slhdsa.B_pre pr (sfStageShrincs pr Msg enc A)
        (Slhdsa.wotsStage2 pr (shrincsSlAdv pr Msg enc A))) +
      SM_DT_TCR_Advantage (Slhdsa.B_tcrF_wots pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      SM_DT_TCR_Advantage (Slhdsa.B_tcrH_xmss pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      SM_DT_TCR_Advantage (Slhdsa.B_tcrThK pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      SM_DT_TCR_Advantage (Slhdsa.B_tcrThLsl pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      SM_DT_TCR_Advantage (Slhdsa.B_tcrH_fors pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      3 * SM_DT_TCR_Advantage (Slhdsa.B_tcrF_fors pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) +
      SM_DT_DSPR_Advantage (Slhdsa.B_dsprF_fors pr (sfStageShrincs pr Msg enc A)
        (shrincsSlAdv pr Msg enc A)) :=
  (pr_gameHybS_Wsl_le_postPrf pr Msg enc henc A).trans
    (Slhdsa.postPrf_bound pr hinj (sfStageShrincs pr Msg enc A) (shrincsSlAdvCap pr Msg enc A hsl))

/-- **Theorem 4.1 (full) with the ITSR term at the stateless cap `q_s^sl`**: as
`theorem_4_1_full`, for forgers with at most `qsl` stateless signing queries, with the ITSR
reduction typed at cap `qsl` (M §6.3 evaluates this term at `p = q_s^sl`). -/
theorem theorem_4_1_full_itsrCap (hinj : Function.Injective pr.yToBytes) (henc : enc.Injective)
    (hgc : GrindComplete pr) {qs qh₁ qh₂ L qsl : ℕ} (A : SlCapForger pr Msg enc qs qh₁ qh₂ L qsl) :
    succ pr Msg enc A.toShrincsAdversary ≤
      Notions.prfAdv (Notions.KeyedHash.toPRF (prfF pr)) (BprfAdv pr Msg enc A.toForger) +
      Notions.prfAdv (Notions.KeyedHash.toPRF (prfMsgF pr))
        (BprfmsgAdv pr Msg enc A.toShrincsAdversary) +
      Notions.Generic.RandomSamplingTCR.advantage (fun _ => true) 1
        (Fxmss.Rom.B0 pr (BMsg pr Msg) (slKeygenS pr) (AF pr Msg enc A.toForger)) +
      ENNReal.ofReal (Repro.diAdvantage (B1S pr Msg enc A.toForger)) +
      Notions.STCR_Succ (B2S pr Msg enc A.toForger) +
      ∑ γ ∈ Finset.range (vp.params.w - 2), SM_DT_UD_Advantage (B3S pr Msg enc γ A.toForger) +
      SM_DT_TCR_Advantage (B4S pr Msg enc A.toForger) +
      SM_DT_PRE_Advantage (B5S pr Msg enc A.toForger) +
      SM_DT_TCR_Advantage (B6S pr Msg enc A.toForger) +
      SM_DT_TCR_Advantage (B7S pr Msg enc A.toForger) +
      Notions.SMTCRExcl_Succ (B8S pr Msg enc A.toForger) +
      (Notions.itsrSucc (Slhdsa.slHmsg pr) (Slhdsa.slMap vp)
          (Slhdsa.B_itsr pr (sfStageShrincs pr Msg enc A.toShrincsAdversary)
            (shrincsSlAdvCap pr Msg enc A.toShrincsAdversary A.slSignBound)) +
        ∑ γ ∈ Finset.range (vp.params.w - 2),
          SM_DT_UD_Advantage (Slhdsa.B_ud pr
            (sfStageShrincs pr Msg enc A.toShrincsAdversary)
            (Slhdsa.wotsStage2 pr (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) γ) +
        SM_DT_PRE_Advantage (Slhdsa.B_pre pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (Slhdsa.wotsStage2 pr (shrincsSlAdv pr Msg enc A.toShrincsAdversary))) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrF_wots pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrH_xmss pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrThK pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrThLsl pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        SM_DT_TCR_Advantage (Slhdsa.B_tcrH_fors pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        3 * SM_DT_TCR_Advantage (Slhdsa.B_tcrF_fors pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary)) +
        SM_DT_DSPR_Advantage (Slhdsa.B_dsprF_fors pr
          (sfStageShrincs pr Msg enc A.toShrincsAdversary)
          (shrincsSlAdv pr Msg enc A.toShrincsAdversary))) :=
  theorem_4_1 pr Msg enc hinj hgc A.toForger
    (claim_4_16_itsrCap pr Msg enc hinj henc A.toShrincsAdversary A.slSignBound)

end ItsrCap

end ShrincsSecurity.Shrincs

end
