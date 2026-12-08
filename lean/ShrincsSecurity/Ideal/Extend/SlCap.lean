module

public import ShrincsSecurity.Ideal.Theorem

/-!
# Theorem 4.1 in the classical ideal model with the stateless signing cap `q_s^sl`

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 (the term `Succ^{itsr}_{H_msg^sl, q_s^sl}(B_itsr)`)
and M §6.3 (p. 78): the paper splits the signing budget as `q_s = q_s^sl + L` (at most `L`
stateful signatures, one per anchor, and at most `q_s^sl = 2^40` stateless ones) and evaluates the
ITSR term (`ITSR-Classical.pdf`, Theorem 2) at `p = q_s^sl` challenges, not at the total `q_s`.

`Ideal.theorem_4_1_ideal` evaluates the ITSR term at `p = q_s`, and its corollaries fix the total
budget `q_s = 2^40`. Only the stateless signing queries `(m, true)` of the forger become ITSR
challenge queries in the simulation `advO` (`Ideal/ItsrSim.lean`); this file adds a separate
bound on them and recovers the paper's cap:

* `IsSlSignQ`: a stateless signing query `(m, true)` of an ideal forger.
* `IdealForgerXS qs qsl qh L ξ`: an `IdealForgerX` with at most `qsl` stateless signing queries
  (and at most `qs` signing queries in all); `toIdeal_slSignBound`: `toIdeal` keeps the cap.
* `itsrAdvCap`: the ITSR adversary `itsrAdv` (the same program `itsrRun`) typed with `qsl`
  challenge queries; `itsr_lift_le_cap`: the ITSR term at `p = qsl`.
* `theorem_4_1_ideal_slcap`: `theorem_4_1_ideal` with the ITSR term at `p = q_s^sl`, every other
  term literally as there.
* `theorem_4_1_ideal_slcap_le_fullBound`, `theorem_4_1_ideal_slcap_le_fullBoundSharp`: the
  corollaries at the SHRINCS parameters for `q_s^sl ≤ 2^40` and an arbitrary total `q_s` (in
  particular the paper's `q_s = 2^40 + L`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity Slhdsa
open SLHDSA (Bytes)
open SLHDSA.Security (BottomPosition)

section Cap

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}

section Predicates

variable (K Yt Dg MB yb Msg)

/-- A stateless signing query `(m, true)` of an ideal forger (`(m, false)` is stateful). -/
def IsSlSignQ : (ISpec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr (_, b)) => b = true
  | _ => False

instance : DecidablePred (IsSlSignQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | ⟨_, _⟩) | (_ | _) <;> simp only [IsSlSignQ] <;> infer_instance

end Predicates

variable (K Yt Dg MB yb Msg) in
/-- **Ideal forgers with keyed access and a stateless signing cap**: an `IdealForgerX` with at
most `qs` signing queries in all, of which at most `qsl = q_s^sl` are stateless (M §6.3,
`q_s = q_s^sl + L`). -/
structure IdealForgerXS (qs qsl qh L ξ : ℕ) extends IdealForgerX K Yt Dg MB yb Msg qs qh L ξ where
  /-- At most `q_s^sl` stateless signing queries. -/
  slSignBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (OnBase K Yt Dg MB yb Msg (IsSlSignQ K Yt Dg MB yb Msg)) qsl

/-- `toIdeal` keeps the stateless signing cap (its keyed handler forwards every `ISpec` query). -/
theorem toIdeal_slSignBound [DecidableEq K] [DecidableEq Yt] [Fintype K] [SampleableType Yt]
    {qs qsl qh L ξ : ℕ} (A : IdealForgerXS K Yt Dg MB yb Msg qs qsl qh L ξ) :
    ∀ st S pk, ((A.toIdealForgerX.toIdeal K Yt Dg MB yb Msg).forge st S pk).IsQueryBoundP
      (IsSlSignQ K Yt Dg MB yb Msg) qsl := fun st S pk =>
  simX_run'_bound pk.1 _ (fun _ => id) (A.slSignBound st S pk) _

end Cap

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The ITSR digest space of SHRINCS-sl. -/
local notation "Dgt" =>
  ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a)

/-! ## The ITSR adversary at the stateless cap -/

/-- **The ITSR adversary at the cap** `q_s^sl`: the program `itsrRun A` of `itsrAdv A`, which
makes one challenge query per stateless signing query of the forger at most (`advO_bound` with
`IsSlSignQ`), hence at most `qsl` challenge queries. -/
noncomputable def itsrAdvCap {qs qsl qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (hsl : ∀ st S pk, (A.forge st S pk).IsQueryBoundP (IsSlSignQ K Yt Dg MB yb Msg) qsl) :
    ITSR.Adversary Yt (ItsrMsg Yt MB) Dgt ξ qsl where
  run := itsrRun enc A
  hashBound := (itsrAdv enc A).hashBound
  chalBound := by
    unfold itsrRun
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine isQueryBoundP_bind (n := qsl) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    exact IsQueryBoundP.simulateQ_run_StateT_of_step
      (advO_bound enc A _ _ _ _ (IsOSign K Yt Dg MB yb Msg) (IsSlSignQ K Yt Dg MB yb Msg)
        (fun _ h => h) (fun _ _ => rfl) (fun _ h => h.elim) hsl)
      (bImpl_step enc _ _ _ _ _ _ _ (fun _ h => h) (fun _ _ _ => trivial) (fun _ h => h.elim)) _

/-- The ITSR experiment reads only the program, so `itsrAdvCap A` and `itsrAdv A` have the same
advantage. -/
theorem advantage_itsrAdvCap {qs qsl qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (hsl : ∀ st S pk, (A.forge st S pk).IsQueryBoundP (IsSlSignQ K Yt Dg MB yb Msg) qsl) :
    ITSR.advantage (itsrAdvCap enc A hsl) = ITSR.advantage (itsrAdv enc A) :=
  rfl

/-- **The ITSR term at the stateless cap** (Theorem 4.1, `Succ^{itsr}_{H_msg^sl, q_s^sl}(B_itsr)`;
`ITSR-Classical.pdf` Theorem 2 at `θ = 2^{-h}`, `t = 2^a`, `k` trees, `p = q_s^sl` challenges,
`q = ξ` direct queries and `|K| = |Y|`), for a forger with at most `qsl` stateless signing
queries, assuming every stateless message `slMsg PK.sf M` has at most `MB` bytes. -/
theorem itsr_lift_le_cap (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB)
    {qs qsl qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (hsl : ∀ st S pk, (A.forge st S pk).IsQueryBoundP (IsSlSignQ K Yt Dg MB yb Msg) qsl) :
    Notions.itsrSucc (slHmsg I) (slMap vp)
        (B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a) qsl
        (Fintype.card Yt) ξ) := by
  refine (itsrSucc_le_advantage enc hMB A).trans ?_
  rw [← advantage_itsrAdvCap enc A hsl]
  have h := ITSR.advantage_le_mainBound (itsrAdvCap enc A hsl)
  rw [theta_bottomPosition] at h
  exact h

/-! ## Theorem 4.1 with the ITSR term at `q_s^sl` -/

/-- **Theorem 4.1 in the classical ideal model, ITSR term at the stateless cap** (M §6.3,
`q_s = q_s^sl + L`): `theorem_4_1_ideal` for a forger with at most `qsl` stateless signing
queries, with the ITSR term at `p = q_s^sl` (`itsr_lift_le_cap`) instead of `p = q_s`. Every other
term, and every hypothesis, is literally the one of `theorem_4_1_ideal`. -/
theorem theorem_4_1_ideal_slcap (hinj : Function.Injective yb)
    (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    {qs qsl qh L ξ : ℕ} (A : IdealForgerXS K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccSk enc A.toIdealForgerX ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a)
            qsl (Fintype.card Yt) ξ))
          (dspr (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K := by
  rw [trueSuccSk_eq]
  refine trueSucc_le_of enc A.toIdealForgerX ((succ_lift_le_idealBound_of enc hinj henc
    (exists_targetSum_rawPr K Dg MB hcard hinj hp) hfit hWsf hWsl hlsf hab hlsf2 _
    (itsr_lift_le_cap enc (fun pkSf m => (hfit default pkSf m).1)
      (A.toIdealForgerX.toIdeal K Yt Dg MB yb Msg) (toIdeal_slSignBound A))
    hconj).trans (idealBound_mono_gc _ _ _ _ _ _ _ _ _
      (prob_patchG_ne_le_epsGc K Dg MB hcard hinj hdig)))

/-- **Corollary at the SHRINCS parameters with the paper's budget split** (Claim 6.4, M §6.3):
the hypotheses of `theorem_4_1_ideal_le_fullBound`, but for a forger with at most
`q_s^sl ≤ 2^40` stateless signing queries and an arbitrary total signing budget `q_s` (in
particular `q_s = 2^40 + L`): its success is at most `Concrete.fullBound L ξ`. -/
theorem theorem_4_1_ideal_slcap_le_fullBound (hinj : Function.Injective yb)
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
    (A : IdealForgerXS K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccSk enc A.toIdealForgerX ≤ ENNReal.ofReal (Concrete.fullBound L ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  let A' : IdealForgerXS K Yt Dg MB yb Msg qs (2 ^ 40) qh L ξ :=
    { A with slSignBound := fun st S pk => (A.slSignBound st S pk).mono hqsl }
  refine (theorem_4_1_ideal_slcap enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2
    hconj A').trans ?_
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

/-- **Corollary against the sharpened figure with the paper's budget split**
(`Concrete.Sharp.fullBoundSharp`): the hypotheses of `theorem_4_1_ideal_slcap_le_fullBound`
(`q_s^sl ≤ 2^40` stateless signing queries, any total `q_s`) and conclusion
`≤ fullBoundSharp L ξ`; see `theorem_4_1_ideal_le_fullBoundSharp` for the role of the `q₁/|P|`
summands. -/
theorem theorem_4_1_ideal_slcap_le_fullBoundSharp (hinj : Function.Injective yb)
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
    (A : IdealForgerXS K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccSk enc A.toIdealForgerX ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  let A' : IdealForgerXS K Yt Dg MB yb Msg qs (2 ^ 40) qh L ξ :=
    { A with slSignBound := fun st S pk => (A.slSignBound st S pk).mono hqsl }
  refine (theorem_4_1_ideal_slcap enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2
    hconj A').trans ?_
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
