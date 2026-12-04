module

public import ShrincsSecurity.Ideal.Oblivious.StatelessSim

/-!
# The stateless Stage-2 programs read the hidden tables only through their queries

`SHRINCS-Security-Analysis.pdf`, Claim 4.16: the nine stateless collection summands of Theorem 4.3
(SM-UD for each `γ`, SM-PRE, SM-TCR for `F` (WOTS), `H` (XMSS), `Th_k`, `Th_lsl`, `H` (FORS), `F`
(FORS leaves), SM-DSPR for `F`), whose reductions run the forger in Stage 2 with
`ξ̃_sl ≤ ξ + V_sl` evaluations of `Th_λ` (`Complexity.theorem_4_1_stateless_stage2Bounds`), read in
the classical ideal model of Section 6.3 (`Ideal/Primitives.lean`).

**Main result** (`thOblivious_stateless`): for a lifted ideal forger, each of the nine explicit-`Th_λ`
Stage-2 programs `progM` satisfies `ThObliviousOn` on the states whose Stage-1 `H_msg^sf` cache
(`st.1.cache`, the cache of `Fxmss.Rom.Setup`) is empty. In fact the two programs are *equal*
(`progM st pk₁ = progM st pk₂`) for seeds that agree on the visible part and the `H_msg^sl` table.

**Route.** Relabelling by the transposition of `pk₁` and `pk₂` through the three handler layers
(`Ideal/Oblivious/StatelessSim.lean`), plus: every pure function of the seed on the way
(`hybSign`, `slSignTable`, `findHybWotsPreM`, `verifyAndExtractTableM`, `chosenForsTree`, the ITSR
images, the extraction post-processing) reads the seed only through `H_msg^sl`. In particular no
code evaluates `Th` or `H_grind` at the seed outside the explicit `Th_λ` queries:
`slSignTable` answers its `thash` calls from the Stage-1 table (`tablePubQ` ignores the seed),
`hybSign` reads the hybrid tree, and the extractors query `thSpec`.

**Why a state restriction.** `slSimImpl` starts from the Stage-1 cache `d.cache`; a cache with an
entry at `pk₁` but none at `pk₂` gives a cache hit at one seed and a fresh sample at the other.
The first stages of these reductions (`sfStageShrincs.g₁ = setupHybS`) run the forger's structure
phase, which for a lifted forger makes no oracle query, so the cache is empty on their support:
`cache_eq_empty_of_mem_support_ud`, `_pre`, `_routedTcr` (all six SM-TCR reductions are
`routedTcrAdv`), `_dsprF_fors`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Bytes Byte)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

section Pure

variable {pk₁ pk₂ : Seed vp.params K Yt Dg MB}

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- The keyless hybrid-tree signer reads the seed only through `H_msg^sl`. -/
theorem hybSign_eq (h : SameVisible pk₁ pk₂) (hyb : Slhdsa.HybTree I)
    (u : SlSecAdrs vp → Yt) :
    Slhdsa.hybSign I pk₁ hyb u = Slhdsa.hybSign I pk₂ hyb u := by
  funext msg R
  unfold Slhdsa.hybSign
  rw [hmsgSl_eq h]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] in
/-- The WOTS-preimage extractor reads the seed only through `H_msg^sl` (its `Th_λ` evaluations
are explicit queries). -/
theorem findHybWotsPreM_eq (h : SameVisible pk₁ pk₂) (hyb : Slhdsa.HybTree I) (msg : List Byte)
    (sig : Stateless.Sig I) :
    Slhdsa.findHybWotsPreM I pk₁ hyb msg sig = Slhdsa.findHybWotsPreM I pk₂ hyb msg sig := by
  unfold Slhdsa.findHybWotsPreM
  rw [hmsgSl_eq h]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] in
/-- The table-driven verifier/extractor reads the seed only through `H_msg^sl`. -/
theorem verifyAndExtractTableM_eq (h : SameVisible pk₁ pk₂) (pkSl : Yt)
    (tbl : SLHDSA.Adrs → Option Yt) (u : SlSecAdrs vp → Yt) (msg : List Byte)
    (sig : Stateless.Sig I) (target : Fin vp.sl.params.k) :
    Slhdsa.verifyAndExtractTableM I pk₁ pkSl tbl u msg sig target =
      Slhdsa.verifyAndExtractTableM I pk₂ pkSl tbl u msg sig target := by
  unfold Slhdsa.verifyAndExtractTableM
  rw [hmsgSl_eq h]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- The ITSR digest of a log entry is invariant under the transposition. -/
theorem itsrG_swap (h : SameVisible pk₁ pk₂) (e : Yt × (Seed vp.params K Yt Dg MB × Yt × List Byte)) :
    Notions.itsrG (Slhdsa.slHmsg I) (Slhdsa.slMap vp) (e.1, (swapSeed pk₁ pk₂ e.2.1, e.2.2)) =
      Notions.itsrG (Slhdsa.slHmsg I) (Slhdsa.slMap vp) e := by
  exact congrArg (Slhdsa.slMap vp) (hmsgSl_swapSeed (yb := yb) h e.2.1 e.1 e.2.2.1 e.2.2.2)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- The ITSR digest agrees at two seeds with the same `H_msg^sl` table. -/
theorem itsrG_eq (h : SameVisible pk₁ pk₂) (r pkSl : Yt) (m : List Byte) :
    Notions.itsrG (Slhdsa.slHmsg I) (Slhdsa.slMap vp) (r, (pk₁, pkSl, m)) =
      Notions.itsrG (Slhdsa.slHmsg I) (Slhdsa.slMap vp) (r, (pk₂, pkSl, m)) := by
  exact congrArg (Slhdsa.slMap vp) (hmsgSl_eq (yb := yb) h r pkSl m)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Inhabited Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] in
/-- The image of a relabelled list under a relabelling-invariant map. -/
theorem image_map_eq {α β : Type} {_ : DecidableEq α} {_ : DecidableEq β} (l : List α)
    (g : α → α) (G : α → β) (hG : ∀ a, G (g a) = G a) :
    (l.map g).toFinset.image G = l.toFinset.image G := by
  ext x
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, (hG e).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, hG e⟩

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- The target FORS tree is invariant under relabelling the seed and the ITSR log. -/
theorem chosenForsTree_swap (h : SameVisible pk₁ pk₂) (pkSl : Yt) (s : Slhdsa.SlSignSt I)
    (msg : List Byte) (sig : Stateless.Sig I) :
    Slhdsa.chosenForsTree I pk₂ pkSl (swapSign pk₁ pk₂ s).itLog msg sig =
      Slhdsa.chosenForsTree I pk₁ pkSl s.itLog msg sig := by
  unfold Slhdsa.chosenForsTree
  rw [show (swapSign pk₁ pk₂ s).itLog = s.itLog.map _ from rfl,
    image_map_eq _ _ _ (itsrG_swap h), itsrG_eq h]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- **The table signer reads the seed only through `H_msg^sl`**: its `F`, `H`, `T_l` calls are
answered by `tablePubQ` from the Stage-1 table, which ignores the seed argument. -/
theorem slSignTable_eq (h : SameVisible pk₁ pk₂) (tbl : SLHDSA.Adrs → Option Yt) (pkSl : Yt)
    (u : SlSecAdrs vp → Yt) :
    slSignTable I tbl pk₁ pkSl u = slSignTable I tbl pk₂ pkSl u := by
  funext msg R
  unfold slSignTable SLHDSA.GeneralScheme.signInternalWithSecretRandomizerM
    SLHDSA.forsSignWithSecretM SLHDSA.forsPkFromSigM SLHDSA.GeneralHypertree.signWithSecretM
  let _ := tablePubQ I tbl Id
  have hf : (SLHDSA.PublicHash.f (I).toSLHDSA.core pk₁ : SLHDSA.Adrs → Yt → Id Yt) =
      SLHDSA.PublicHash.f (I).toSLHDSA.core pk₂ := rfl
  have hh : (SLHDSA.PublicHash.h (I).toSLHDSA.core pk₁ : SLHDSA.Adrs → Yt → Yt → Id Yt) =
      SLHDSA.PublicHash.h (I).toSLHDSA.core pk₂ := rfl
  have htl : (SLHDSA.PublicHash.tl (I).toSLHDSA.core pk₁ : SLHDSA.Adrs → List Yt → Id Yt) =
      SLHDSA.PublicHash.tl (I).toSLHDSA.core pk₂ := rfl
  have hm : (SLHDSA.PublicHash.hmsg (I).toSLHDSA.core R pk₁ pkSl msg : Id _) =
      SLHDSA.PublicHash.hmsg (I).toSLHDSA.core R pk₂ pkSl msg :=
    congrArg (pure : _ → Id _) (hmsgSl_eq (yb := yb) h R pkSl msg)
  rw [hf, hh, htl, hm]

end Pure

section Assembly

variable {pk₁ pk₂ : Seed vp.params K Yt Dg MB}

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] in
/-- The shape of every stateless Stage-2 program: the post-PRF adversary run against the
stateless signing oracle, then an explicit-`Th_λ` extractor. Relabelling the signing log turns
the run at `pk₁` into the run at `pk₂`. -/
theorem progShape_eq {Out : Type}
    (Z : OracleComp (WithThSpec I (Slhdsa.SlAdvSpec I)) (Option (List Byte × Stateless.Sig I)))
    (pkSl : Yt) (f : List Byte → Yt → Stateless.Sig I)
    (e₁ e₂ : Option (List Byte × Stateless.Sig I) × Slhdsa.SlSignSt I →
      OracleComp (Slhdsa.thSpec I) Out)
    (he : ∀ mid, e₂ (mid.1, swapSign pk₁ pk₂ mid.2) = e₁ mid) :
    (do
      let mid ← (simulateQ (liftStateThImpl I (Slhdsa.slSignImpl I pk₁ pkSl f)) Z).run
        (Slhdsa.SlSignSt.init I)
      liftTh I (e₁ mid)) =
    (do
      let mid ← (simulateQ (liftStateThImpl I (Slhdsa.slSignImpl I pk₂ pkSl f)) Z).run
        (Slhdsa.SlSignSt.init I)
      liftTh I (e₂ mid)) := by
  rw [runSign_swap pk₁ pk₂, bind_map_left]
  exact bind_congr fun mid => by rw [← he mid]; rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- `ThObliviousOn` from equality of the programs at the two seeds. -/
theorem thObliviousOn_of_eq {St Out : Type} (Good : St → Prop)
    (progM : St → Seed vp.params K Yt Dg MB → OracleComp (Stage2ThSpec I) Out)
    (heq : ∀ st, Good st → ∀ pk₁ pk₂, SameVisible pk₁ pk₂ → progM st pk₁ = progM st pk₂) :
    ThObliviousOn K Yt Dg MB yb Good progM := by
  intro st hst pk₁ pk₂ h O
  rw [heq st hst pk₁ pk₂ h]

end Assembly

section Components

variable {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)

/-- SM-UD (`B_ud γ`). -/
theorem thOblivious_ud (γ : ℕ) :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      ((theorem_4_1_stateless_stage2Bounds I (lift enc A)).ud γ).progM := by
  refine thObliviousOn_of_eq _ _ fun st hst pk₁ pk₂ h => ?_
  simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_ud_stage2Bound,
    Stage2ThBound.bindTh, runPostPrf_stage2Bound]
  rw [runM_lift_swap enc A st.1 hst st.2.1 _ h, hybSign_eq h]
  refine progShape_eq _ _ _ _ _ fun mid => ?_
  rcases mid with ⟨_ | ⟨msg, sig⟩, s⟩
  · rfl
  · simp only [findHybWotsPreM_eq h]
    rfl

/-- SM-PRE (`B_pre`). -/
theorem thOblivious_pre :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).pre.progM := by
  refine thObliviousOn_of_eq _ _ fun st hst pk₁ pk₂ h => ?_
  simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_pre_stage2Bound,
    Stage2ThBound.bindTh, runPostPrf_stage2Bound]
  rw [runM_lift_swap enc A st.1 hst st.2.1 _ h, hybSign_eq h]
  refine progShape_eq _ _ _ _ _ fun mid => ?_
  rcases mid with ⟨_ | ⟨msg, sig⟩, s⟩
  · rfl
  · simp only [findHybWotsPreM_eq h]
    rfl

/-- The Stage-2 program of a routed SM-TCR reduction (`routedTcrAdv`, shared by the six SM-TCR
terms) is the same at two seeds with the same visible part and `H_msg^sl` table, for an empty
Stage-1 cache, whenever its post-processing is invariant under the relabelling. -/
theorem routedTcr_progM_eq (mem : Primitives.Member) {_ : DecidableEq ((I).MemberMsg mem)}
    {_ : Inhabited ((I).MemberMsg mem)} (isTarget : SLHDSA.Adrs → Bool) (p : ℕ)
    (cand : (I).PkSeed → (SlSecAdrs vp → (I).Y) → ((I).Y × (SLHDSA.Adrs → Option (I).Y)) →
      Option (List Byte × Stateless.Sig I) → Slhdsa.SlSignSt I →
        Option (SLHDSA.Adrs × (I).MemberMsg mem))
    (post : (I).PkSeed → ((I).Y × (SLHDSA.Adrs → Option (I).Y)) → List Byte → Stateless.Sig I →
      Slhdsa.SlSignSt I → Bool × Option (SLHDSA.Security.Witness vp.sl (Slhdsa.prEager I)) →
        Option (SLHDSA.Adrs × (I).MemberMsg mem))
    (hpost : _)
    {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    (hswap : ∀ vt msg sig s r,
      post pk₂ vt msg sig (swapSign pk₁ pk₂ s) r = post pk₁ vt msg sig s r)
    (st : (Slhdsa.routedTcrAdv I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf.toPostPrfAdv mem isTarget p (Slhdsa.idxExtract I cand)).State)
    (hst : st.1.cache = ∅) :
    (routedTcr_tableExtract_stage2Bound I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf mem isTarget p cand post hpost).progM st pk₁ =
    (routedTcr_tableExtract_stage2Bound I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf mem isTarget p cand post hpost).progM st pk₂ := by
  obtain ⟨d, sf, u, vt, savedQ⟩ := st
  simp only [routedTcr_tableExtract_stage2Bound, Stage2ThBound.bindTh, runPostPrf_stage2Bound]
  rw [runM_lift_swap enc A d hst sf _ h, slSignTable_eq h]
  refine progShape_eq _ _ _ _ _ fun mid => ?_
  rcases mid with ⟨_ | ⟨msg, sig⟩, s⟩
  · rfl
  · simp only [chosenForsTree_swap h, hswap, verifyAndExtractTableM_eq h]

/-- SM-TCR for `Th_k` (FORS roots). -/
theorem thOblivious_tcrThK :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrThK.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrThK_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ _ _ => by rw [h.2]) st hst

/-- SM-TCR for `H` (FORS nodes). -/
theorem thOblivious_tcrH_fors :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrH_fors.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrH_fors_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ _ _ => by rw [h.2]) st hst

/-- SM-TCR for `H` (XMSS nodes). -/
theorem thOblivious_tcrH_xmss :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrH_xmss.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrH_xmss_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ _ _ => by rw [h.2]) st hst

/-- SM-TCR for `Th_lsl` (WOTS public keys). -/
theorem thOblivious_tcrThLsl :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrThLsl.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrThLsl_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ _ _ => by rw [h.2]) st hst

/-- SM-TCR for `F` (WOTS chains). -/
theorem thOblivious_tcrF_wots :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrF_wots.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrF_wots_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ _ _ => by rw [h.2]) st hst

/-- SM-TCR for `F` (FORS leaves); the post-processing reads the signing log and the ITSR
images. -/
theorem thOblivious_tcrF_fors :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).tcrF_fors.progM :=
  thObliviousOn_of_eq _ _ fun st hst _ _ h => by
    simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_tcrF_fors_stage2Bound]
    exact routedTcr_progM_eq enc A _ _ _ _ _ _ h (fun _ _ _ s _ => by
      simp only [show (swapSign _ _ s).log = s.log from rfl,
        show (swapSign _ _ s).itLog = s.itLog.map _ from rfl,
        image_map_eq _ _ _ (itsrG_swap h)]
      rw [itsrG_eq h, h.2]) st hst

/-- SM-DSPR for `F` (FORS leaves). -/
theorem thOblivious_dsprF_fors :
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅)
      (theorem_4_1_stateless_stage2Bounds I (lift enc A)).dsprF_fors.progM := by
  refine thObliviousOn_of_eq _ _ fun st hst pk₁ pk₂ h => ?_
  obtain ⟨d, sf, u, vt, savedQ⟩ := st
  simp only [theorem_4_1_stateless_stage2Bounds, postPrf_stage2Bounds, B_dsprF_fors_stage2Bound,
    Stage2ThBound.bindTh, runPostPrf_stage2Bound]
  rw [runM_lift_swap enc A d hst sf _ h, slSignTable_eq h]
  refine progShape_eq _ _ _ _ _ fun mid => ?_
  rcases mid with ⟨_ | ⟨msg, sig⟩, s⟩
  · rfl
  · simp only [chosenForsTree_swap h, verifyAndExtractTableM_eq h]
    simp only [show (swapSign pk₁ pk₂ s).log = s.log from rfl,
      show (swapSign pk₁ pk₂ s).itLog = s.itLog.map _ from rfl,
      image_map_eq _ _ _ (itsrG_swap h)]
    rw [itsrG_eq h, h.2]

/-- **All nine stateless Stage-2 programs read the hidden tables only through their queries.** -/
theorem thOblivious_stateless :
    let hb := theorem_4_1_stateless_stage2Bounds I (lift enc A)
    (∀ γ, ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) (hb.ud γ).progM) ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.pre.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrF_wots.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrH_xmss.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrThK.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrThLsl.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrH_fors.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.tcrF_fors.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.cache = ∅) hb.dsprF_fors.progM :=
  ⟨thOblivious_ud enc A, thOblivious_pre enc A, thOblivious_tcrF_wots enc A,
    thOblivious_tcrH_xmss enc A, thOblivious_tcrThK enc A, thOblivious_tcrThLsl enc A,
    thOblivious_tcrH_fors enc A, thOblivious_tcrF_fors enc A, thOblivious_dsprF_fors enc A⟩

end Components

section Discharge

variable {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)

set_option synthInstance.maxSize 1024 in
omit [Fintype Msg] [Nontrivial Msg] in
/-- The stateful Stage-1 setup of a lifted forger has an empty `H_msg^sf` cache: the structure
phase of an ideal forger makes no oracle query. -/
theorem cache_eq_empty_of_mem_support_setupHybS
    {d : Fxmss.Rom.Setup I (BMsg I Msg) (lift enc A).State}
    (hd : d ∈ support (setupHybS I Msg enc (lift enc A).toShrincsAdversary)) : d.cache = ∅ := by
  obtain ⟨z, hz, h1⟩ := mem_support_bind_peel _ _ hd
  obtain ⟨_, _, h2⟩ := mem_support_bind_peel _ _ h1
  obtain ⟨_, _, h3⟩ := mem_support_bind_peel _ _ h2
  rw [eq_of_mem_support_pure _ h3]
  unfold stage1S at hz
  erw [OracleSpec.simulateQ_romImpl_liftM_run] at hz
  obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
  rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Inhabited Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Inhabited Dg] [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] in
/-- Support of a `ProbComp` lifted into a larger oracle specification. -/
theorem mem_support_of_liftM {ι : Type} {spec : OracleSpec ι}
    [unifSpec ⊂ₒ spec] [unifSpec ˡ⊂ₒ spec] {α : Type} (g : ProbComp α) {x : α}
    (h : x ∈ support (liftM g : OracleComp spec α)) : x ∈ support g := by
  rwa [← liftComp_eq_liftM, support_liftComp] at h

/-- Stage 1 of `B_ud γ` built from a lifted forger leaves an empty `H_msg^sf` cache. -/
theorem cache_eq_empty_of_mem_support_ud (γ : ℕ)
    {st : (Slhdsa.B_ud I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (lift enc A).toPostPrf.toPostPrfAdv) γ).State}
    (hst : st ∈ support (Slhdsa.B_ud I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (lift enc A).toPostPrf.toPostPrfAdv) γ).pick) :
    st.1.cache = ∅ := by
  obtain ⟨d, hd, h1⟩ := mem_support_bind_peel _ _ hst
  obtain ⟨_, _, h2⟩ := mem_support_bind_peel _ _ h1
  obtain ⟨_, _, h3⟩ := mem_support_bind_peel _ _ h2
  obtain ⟨_, _, h4⟩ := mem_support_bind_peel _ _ h3
  rw [eq_of_mem_support_pure _ h4]
  exact cache_eq_empty_of_mem_support_setupHybS enc A (mem_support_of_liftM _ hd)

/-- Stage 1 of `B_pre` built from a lifted forger leaves an empty `H_msg^sf` cache. -/
theorem cache_eq_empty_of_mem_support_pre
    {st : (Slhdsa.B_pre I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (lift enc A).toPostPrf.toPostPrfAdv)).State}
    (hst : st ∈ support (Slhdsa.B_pre I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (lift enc A).toPostPrf.toPostPrfAdv)).choose) :
    st.1.cache = ∅ := by
  obtain ⟨d, hd, h1⟩ := mem_support_bind_peel _ _ hst
  obtain ⟨_, _, h2⟩ := mem_support_bind_peel _ _ h1
  obtain ⟨_, _, h3⟩ := mem_support_bind_peel _ _ h2
  obtain ⟨⟨_, _⟩, _, h4⟩ := mem_support_bind_peel _ _ h3
  rw [eq_of_mem_support_pure _ h4]
  exact cache_eq_empty_of_mem_support_setupHybS enc A (mem_support_of_liftM _ hd)

/-- Stage 1 of every routed SM-TCR reduction built from a lifted forger leaves an empty
`H_msg^sf` cache. -/
theorem cache_eq_empty_of_mem_support_routedTcr (mem : Primitives.Member)
    {_ : DecidableEq ((I).MemberMsg mem)} (isTarget : SLHDSA.Adrs → Bool) (p : ℕ)
    (extract : (I).PkSeed → (SlSecAdrs vp → (I).Y) → ((I).Y × (SLHDSA.Adrs → Option (I).Y)) →
      List (SLHDSA.Adrs × (I).MemberMsg mem) → Option (List Byte × Stateless.Sig I) →
        Slhdsa.SlSignSt I → ℕ × (I).MemberMsg mem)
    {st : (Slhdsa.routedTcrAdv I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf.toPostPrfAdv mem isTarget p extract).State}
    (hst : st ∈ support (Slhdsa.routedTcrAdv I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf.toPostPrfAdv mem isTarget p extract).choose) :
    st.1.cache = ∅ := by
  obtain ⟨d, hd, h1⟩ := mem_support_bind_peel _ _ hst
  obtain ⟨_, _, h2⟩ := mem_support_bind_peel _ _ h1
  obtain ⟨_, _, h3⟩ := mem_support_bind_peel _ _ h2
  obtain ⟨⟨_, _⟩, _, h4⟩ := mem_support_bind_peel _ _ h3
  rw [eq_of_mem_support_pure _ h4]
  exact cache_eq_empty_of_mem_support_setupHybS enc A (mem_support_of_liftM _ hd)

/-- Stage 1 of `B_dsprF_fors` built from a lifted forger leaves an empty `H_msg^sf` cache. -/
theorem cache_eq_empty_of_mem_support_dsprF_fors
    {st : (Slhdsa.B_dsprF_fors I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf.toPostPrfAdv).State}
    (hst : st ∈ support (Slhdsa.B_dsprF_fors I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (lift enc A).toPostPrf.toPostPrfAdv).choose) :
    st.1.cache = ∅ := by
  obtain ⟨d, hd, h1⟩ := mem_support_bind_peel _ _ hst
  obtain ⟨_, _, h2⟩ := mem_support_bind_peel _ _ h1
  obtain ⟨_, _, h3⟩ := mem_support_bind_peel _ _ h2
  obtain ⟨⟨_, _⟩, _, h4⟩ := mem_support_bind_peel _ _ h3
  rw [eq_of_mem_support_pure _ h4]
  exact cache_eq_empty_of_mem_support_setupHybS enc A (mem_support_of_liftM _ hd)

end Discharge

end ShrincsSecurity.Ideal

end
