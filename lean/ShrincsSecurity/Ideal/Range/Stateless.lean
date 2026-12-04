module

public import ShrincsSecurity.Ideal.Range.Basic

/-!
# Stateless collection reductions query in-range challenge tweaks

`SHRINCS-Security-Analysis.pdf`, Claim 4.16 (the stateless collection reductions of Theorem 4.1,
the reductions of Theorem 4.3 run with SHRINCS's stateful Stage-1 hook). The ideal-model bounds of
the collection games (`Ideal/Range.lean`) need every challenge query of the reduction's first stage
to name an in-range tweak. The first stage of every stateless reduction
(`Slhdsa/WotsHybrid.lean`, `Slhdsa/PostPrf.lean`) draws coins, runs the stateful precomputation
`sfStageShrincs` (collection oracle only), and builds the virtual SLH-DSA hypertree, asking the
challenge oracle only at addresses of the hypertree: VCVio's construction ledger
`constructionAddresses` (`slTreeAddresses` for the routed `SM-TCR`/`SM-DSPR` reductions, a
`WOTS_HASH` step address for `SM-UD`/`SM-PRE`).

Every construction address is in range when the parameter set meets VCVio's
`ApprovedAddressBounds` (the widths of the compressed `ADRSc`, M §2.2;
`approvedAddressBounds_shrincs` at the SHRINCS parameters): `inRange_of_mem_constructionAddresses`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Slhdsa RangeAux TweakableHash SLHDSA.Security
open SLHDSA (Adrs wotsChainAdrs wotsPkAdrs)

/-! ## Construction addresses are in range -/

/-- The SHRINCS stateless parameter set meets the compressed address widths. -/
theorem approvedAddressBounds_shrincs : ApprovedAddressBounds shrincs.slParams := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- **Every address of the SLH-DSA construction ledger is in range** under the compressed widths. -/
theorem inRange_of_mem_constructionAddresses {vp : SLHDSA.ValidatedParams}
    (hb : ApprovedAddressBounds vp.params) {a : Adrs} (ha : a ∈ constructionAddresses vp) :
    InRange a := by
  have hf := addressFacts_of_mem_constructionAddresses hb.toCanonicalAddressBounds ha
  obtain ⟨hcan, hl, ht⟩ := sha2Domain_of_addressFacts hb hf
  have hty := type_le_four_of_mem_constructionAddresses ha
  simp only [SLHDSA.Adrs.isCanonical, Bool.and_eq_true, SLHDSA.Adrs.fits_iff] at hcan
  rw [SLHDSA.Adrs.fits_iff] at hl ht
  have h32 : (256 : ℕ) ^ 4 = 2 ^ 32 := by norm_num
  exact ⟨by simpa using hl, by simpa using ht, by omega, h32 ▸ hcan.1.1.1.1.2,
    h32 ▸ hcan.1.1.1.2, h32 ▸ hcan.1.1.2⟩

theorem mem_constructionAddresses_of_mem_slTreeAddresses {vp : ValidatedParams} {a : Adrs}
    (ha : a ∈ slTreeAddresses vp) : a ∈ constructionAddresses vp.sl := by
  rw [mem_constructionAddresses_iff]
  simp only [slTreeAddresses, List.mem_append] at ha
  tauto

/-! ## Monad-generic builders of the hypertree -/

section Builders

variable {m : Type → Type} [Monad m] [LawfulMonad m] (G : ∀ {α : Type}, m α → Prop)
  (hpure : ∀ {α : Type} (x : α), G (pure x))
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), G x → (∀ a, G (f a)) → G (x >>= f))
  {vp : ValidatedParams} (pr : Primitives vp.params)
  {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → m pr.Y}

omit [LawfulMonad m] in
include hpure hbind in
theorem slChainM_pred (hc : ∀ i a msg, G (collCall i a msg)) (chAdrs : Adrs) (x : pr.Y)
    (start : ℕ) : ∀ steps, G (slChainM pr collCall chAdrs x start steps)
  | 0 => hpure _
  | steps + 1 => hbind _ _ (slChainM_pred hc chAdrs x start steps) fun _ => hc _ _ _

include hpure hbind in
/-- **The hypertree builder** asks `chainStart` at digits `b < w` and otherwise only `collCall`. -/
theorem buildHybTreeM_pred [Inhabited pr.Y] (hc : ∀ i a msg, G (collCall i a msg))
    {chainStart : SLHDSA.LayerPosition vp.sl → Fin vp.sl.params.len → ℕ → m pr.Y}
    (hs : ∀ pos c b, b < vp.sl.params.w → G (chainStart pos c b))
    (u : SlSecAdrs vp → pr.Y) : G (buildHybTreeM pr collCall chainStart u) := by
  have hleaf : ∀ acc pos, G (buildLeafM pr collCall chainStart acc pos) := fun acc pos => by
    unfold buildLeafM
    exact hbind _ _ (ofFnM_pred G hpure hbind _ fun c => hbind _ _
      (hs pos c _ (SLHDSA.chainStepsCore_lt _ _ _)) fun _ => hbind _ _
        (slChainM_pred G hpure hbind pr hc _ _ _ _) fun _ => hpure _) fun _ =>
      hbind _ _ (hc _ _ _) fun _ => hpure _
  have htree : ∀ acc coord, G (buildTreeM pr collCall chainStart acc coord) := fun acc coord => by
    unfold buildTreeM
    exact hbind _ _ (foldlM_pred G hpure hbind _ _ (fun a _ _ => hleaf a _) _) fun _ =>
      hbind _ _ (foldlM_pred G hpure hbind _ _ (fun _ _ _ => hbind _ _ (hc _ _ _) fun _ =>
        hpure _) _) fun _ => hpure _
  unfold buildHybTreeM
  exact hbind _ _ (foldlM_pred G hpure hbind _ _ (fun _ a _ => hbind _ _
    (evalNodeM_pred G hpure pr a (fun _ _ => hc _ _ _) u _) fun _ => hpure _) _) fun _ =>
      hbind _ _ (foldlM_pred G hpure hbind _ _ (fun a c _ => htree a c) _) fun _ => hpure _

omit [LawfulMonad m] in
include hpure hbind in
theorem sfGrindAuxM_pred (hc : ∀ i a msg, G (collCall i a msg)) (id : LeafId) (md : pr.Digest) :
    ∀ k, G (sfGrindAuxM pr collCall id md k)
  | 0 => hpure _
  | k + 1 => by
    unfold sfGrindAuxM
    refine hbind _ _ (sfGrindAuxM_pred hc id md k) fun r => ?_
    rcases r with _ | v
    · dsimp only
      split_ifs
      · exact hbind _ _ (hc _ _ _) fun _ => by split_ifs <;> exact hpure _
      · exact hpure _
    · exact hpure _

omit [LawfulMonad m] in
include hpure hbind in
theorem sfChainM_pred (hc : ∀ i a msg, G (collCall i a msg)) (id : LeafId) (ch : ℕ) (x : pr.Y) :
    ∀ start steps, G (sfChainM pr collCall id ch x start steps)
  | _, 0 => hpure _
  | start, steps + 1 => hbind _ _ (sfChainM_pred hc id ch x start steps) fun _ => hc _ _ _

omit [LawfulMonad m] in
include hpure hbind in
theorem sfTreeNodeM_pred (hc : ∀ i a msg, G (collCall i a msg)) (S : Structure)
    (leafTbl : LeafId → pr.Y) :
    ∀ z i tbl, G (sfTreeNodeM pr collCall S leafTbl z i tbl)
  | 0, i, tbl => by
    unfold sfTreeNodeM
    split_ifs <;> exact hpure _
  | z + 1, i, tbl => by
    unfold sfTreeNodeM
    split_ifs
    · exact hpure _
    · refine hbind _ _ (sfTreeNodeM_pred hc S leafTbl z _ _) fun p => hbind _ _
        (sfTreeNodeM_pred hc S leafTbl z _ _) fun q => ?_
      rcases p with ⟨_ | l, _⟩ <;> rcases q with ⟨_ | r, _⟩
      · exact hpure _
      · exact hpure _
      · exact hpure _
      · exact hbind _ _ (hc _ _ _) fun _ => hpure _
    · exact hpure _

include hpure hbind in
/-- **The stateful precomputation `sfPrecompM` only calls `collCall`** (Claim 4.16). -/
theorem sfPrecompM_pred [Inhabited pr.Y] [Inhabited pr.Digest]
    (hc : ∀ i a msg, G (collCall i a msg))
    (S : Structure) (ys : Fxmss.Rom.Anchor vp.params S → pr.Digest)
    (u : Fxmss.Rom.SkIdx vp.params S → pr.Y) : G (sfPrecompM pr collCall S ys u) := by
  have hanchor : ∀ dig id, G (sfAnchorM pr collCall S dig u id) := fun dig id => by
    unfold sfAnchorM
    refine hbind _ _ (sfGrindAuxM_pred G hpure hbind pr hc _ _ _) fun g => ?_
    rcases g with _ | ⟨d, c⟩
    · exact hbind _ _ (ofFnM_pred G hpure hbind _ fun _ =>
        sfChainM_pred G hpure hbind pr hc _ _ _ _ _) fun _ => hbind _ _ (hc _ _ _) fun _ =>
          hpure _
    · exact hbind _ _ (ofFnM_pred G hpure hbind _ fun _ =>
        sfChainM_pred G hpure hbind pr hc _ _ _ _ _) fun _ => hbind _ _
          (ofFnM_pred G hpure hbind _ fun _ => sfChainM_pred G hpure hbind pr hc _ _ _ _ _)
          fun _ => hbind _ _ (hc _ _ _) fun _ => hpure _
  unfold sfPrecompM
  exact hbind _ _ (foldlM_pred G hpure hbind _ _ (fun _ id _ => hbind _ _ (hanchor _ id)
    fun _ => hpure _) _) fun _ => hbind _ _ (sfTreeNodeM_pred G hpure hbind pr hc S _ _ _ _)
      fun _ => hpure _

end Builders

/-! ## `AllQueriesSatisfy` on `OracleComp` and on `StateT σ OracleComp` -/

section Instances

variable {ι : Type} {spec : OracleSpec ι} {Q : ι → Prop} {σ : Type}

/-- Every run of a stateful program makes only `Q`-queries. -/
def StQ (Q : ι → Prop) {α : Type} (x : StateT σ (OracleComp spec) α) : Prop :=
  ∀ s, (x.run s).AllQueriesSatisfy Q

theorem stQ_pure {α : Type} (x : α) : StQ (σ := σ) (spec := spec) Q (pure x) :=
  fun _ => allQueriesSatisfy_pure _ _

theorem stQ_bind {α β : Type} (x : StateT σ (OracleComp spec) α)
    (f : α → StateT σ (OracleComp spec) β) (hx : StQ Q x) (hf : ∀ a, StQ Q (f a)) :
    StQ Q (x >>= f) := fun s => by
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (hx s) fun p => hf p.1 p.2

theorem stQ_lift {α : Type} {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy Q) :
    StQ (σ := σ) Q (liftM oa : StateT σ (OracleComp spec) α) := fun s => by
  change ((StateT.lift oa).run s).AllQueriesSatisfy Q
  rw [StateT.run_lift]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

theorem stQ_modify (f : σ → σ) :
    StQ (spec := spec) Q (modify f : StateT σ (OracleComp spec) Unit) :=
  fun _ => allQueriesSatisfy_pure _ _

end Instances

section OracleCompBuilders

variable {ι : Type} {spec : OracleSpec ι} {Q : ι → Prop} {vp : ValidatedParams}
  (pr : Primitives vp.params)
  {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → OracleComp spec pr.Y}

theorem allQ_slChainM (hc : ∀ i a msg, (collCall i a msg).AllQueriesSatisfy Q) (chAdrs : Adrs)
    (x : pr.Y) (start steps : ℕ) :
    (slChainM pr collCall chAdrs x start steps).AllQueriesSatisfy Q :=
  slChainM_pred (fun {α} (oa : OracleComp spec α) => oa.AllQueriesSatisfy Q)
    (fun _ => allQueriesSatisfy_pure _ _) (fun _ _ h₁ h₂ => allQueriesSatisfy_bind h₁ h₂) pr hc
    chAdrs x start steps

theorem allQ_buildHybTreeM [Inhabited pr.Y]
    (hc : ∀ i a msg, (collCall i a msg).AllQueriesSatisfy Q)
    {chainStart : SLHDSA.LayerPosition vp.sl → Fin vp.sl.params.len → ℕ → OracleComp spec pr.Y}
    (hs : ∀ pos c b, b < vp.sl.params.w → (chainStart pos c b).AllQueriesSatisfy Q)
    (u : SlSecAdrs vp → pr.Y) : (buildHybTreeM pr collCall chainStart u).AllQueriesSatisfy Q :=
  buildHybTreeM_pred (fun {α} (oa : OracleComp spec α) => oa.AllQueriesSatisfy Q)
    (fun _ => allQueriesSatisfy_pure _ _) (fun _ _ h₁ h₂ => allQueriesSatisfy_bind h₁ h₂) pr hc
    hs u

theorem allQ_sfPrecompM [Inhabited pr.Y] [Inhabited pr.Digest]
    (hc : ∀ i a msg, (collCall i a msg).AllQueriesSatisfy Q) (S : Structure)
    (ys : Fxmss.Rom.Anchor vp.params S → pr.Digest) (u : Fxmss.Rom.SkIdx vp.params S → pr.Y) :
    (sfPrecompM pr collCall S ys u).AllQueriesSatisfy Q :=
  sfPrecompM_pred (fun {α} (oa : OracleComp spec α) => oa.AllQueriesSatisfy Q)
    (fun _ => allQueriesSatisfy_pure _ _) (fun _ _ h₁ h₂ => allQueriesSatisfy_bind h₁ h₂) pr hc
    S ys u

end OracleCompBuilders

/-! ## `SM-UD` and `SM-PRE` (`B_ud γ`, `B_pre`) -/

section UdPre

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]
  [SampleableType pr.PkSeed]

theorem allQ_hybCollCall (i : Primitives.Member) (a : Adrs) (msg : pr.MemberMsg i) :
    (hybCollCall pr i a msg).AllQueriesSatisfy (ChalInRange₁ (ι := _)) :=
  allQ_qret _ trivial

omit [Inhabited pr.Y] [SampleableType pr.PkSeed] in
/-- A `WOTS_HASH` step of a reachable chain below `w - 1` is in range. -/
theorem inRange_wotsStep (hb : ApprovedAddressBounds vp.params.slParams)
    (pos : SLHDSA.LayerPosition vp.sl) (c : Fin vp.sl.params.len) {k : ℕ}
    (hk : k < vp.sl.params.w - 1) :
    InRange ((wotsChainAdrs (SLHDSA.Security.wotsInstanceAdrs pos) c.val).setHashAddress k) :=
  inRange_of_mem_constructionAddresses hb
    (wotsChainAdrs_setHashAddress_mem_constructionAddresses pos c hk)

variable [SampleableType pr.Y]

/-- The Stage-1 builder of `B_ud γ` asks the `SM-UD` challenge oracle at `WOTS_HASH` steps. -/
theorem allQ_udBuildM (hb : ApprovedAddressBounds vp.params.slParams) (γ : ℕ)
    (u : SlSecAdrs vp → pr.Y) :
    (udBuildM pr γ u).AllQueriesSatisfy (ChalInRange₁ (ι := _)) := by
  refine allQ_buildHybTreeM pr (allQ_hybCollCall pr) (fun pos c b hbw => ?_) u
  unfold udChainStart
  split_ifs with h
  · exact allQ_query_bind (inRange_wotsStep hb pos c (by omega)) fun _ =>
      allQ_slChainM pr (allQ_hybCollCall pr) _ _ _ _
  · exact allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
      allQ_slChainM pr (allQ_hybCollCall pr) _ _ _ _

/-- The Stage-1 builder of `B_pre` asks the `SM-PRE` challenge oracle at `WOTS_HASH` steps. -/
theorem allQ_preBuildM (hb : ApprovedAddressBounds vp.params.slParams)
    (u : SlSecAdrs vp → pr.Y) :
    (preBuildM pr u).AllQueriesSatisfy (ChalInRange₁ (ι := _)) := by
  refine buildHybTreeM_pred (StQ (ChalInRange₁ (ι := _))) stQ_pure stQ_bind pr
    (fun i a msg => stQ_lift (allQ_hybCollCall pr i a msg)) (fun pos c b hbw => ?_) u []
  unfold preChainStart
  split_ifs with h
  · exact stQ_bind _ _ (stQ_lift (allQ_query (inRange_wotsStep hb pos c (by omega))))
      fun _ => stQ_bind _ _ (stQ_modify _) fun _ => stQ_pure _
  · intro s
    exact allQ_liftComp_prob _ fun _ => trivial

end UdPre

/-! ## The reductions for a generic stateful Stage-1 hook -/

section Generic

variable {vp : ValidatedParams} (pr : Primitives vp.params)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y] [SampleableType pr.PkSeed]

/-- **`B_ud γ` asks only in-range challenge tweaks**, for a Stage-1 hook whose stateful
precomputation only calls the collection oracle. -/
theorem B_ud_pick_inRange' (hb : ApprovedAddressBounds vp.params.slParams) {D E : Type}
    (sfStage : SfStage1 pr D E)
    (hsf : ∀ d, (sfStage.sfRun (hybCollCall pr) d).AllQueriesSatisfy (ChalInRange₁ (ι := _)))
    (stage2 : D → E → pr.PkSeed → (SlSecAdrs vp → pr.Y) → HybTree pr →
      ProbComp (Option (List SLHDSA.Byte × Stateless.Sig pr))) (γ : ℕ) :
    (B_ud pr sfStage stage2 γ).pick.AllQueriesSatisfy ChalInRange₁ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun d =>
    allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun u =>
      allQueriesSatisfy_bind (hsf d) fun _ => allQueriesSatisfy_bind (allQ_udBuildM pr hb γ u)
        fun _ => allQueriesSatisfy_pure _ _

/-- **`B_pre` asks only in-range challenge tweaks**, for a Stage-1 hook whose stateful
precomputation only calls the collection oracle. -/
theorem B_pre_choose_inRange' (hb : ApprovedAddressBounds vp.params.slParams) {D E : Type}
    (sfStage : SfStage1 pr D E)
    (hsf : ∀ d, (sfStage.sfRun (hybCollCall pr) d).AllQueriesSatisfy (ChalInRange₁ (ι := _)))
    (stage2 : D → E → pr.PkSeed → (SlSecAdrs vp → pr.Y) → HybTree pr →
      ProbComp (Option (List SLHDSA.Byte × Stateless.Sig pr))) :
    (B_pre pr sfStage stage2).choose.AllQueriesSatisfy ChalInRange₁ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun d =>
    allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun u =>
      allQueriesSatisfy_bind (hsf d) fun _ => allQueriesSatisfy_bind (allQ_preBuildM pr hb u)
        fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Y] [SampleableType pr.Y] in
/-- The routed `SM-TCR` callback asks the challenge oracle only at the hypertree address it is
called at. -/
theorem allQ_routedTcrCall (hb : ApprovedAddressBounds vp.params.slParams)
    (mem : Primitives.Member) (isTarget : Adrs → Bool) (p : ℕ) (i : Primitives.Member) (a : Adrs)
    (msg : pr.MemberMsg i) (ha : a ∈ slTreeAddresses vp) :
    (routedTcrCall pr mem isTarget p i a msg).AllQueriesSatisfy ChalInRange₂ := by
  unfold routedTcrCall
  dsimp only
  split
  · exact allQ_qret _ (inRange_of_mem_constructionAddresses hb
      (mem_constructionAddresses_of_mem_slTreeAddresses ha))
  · exact allQ_qret _ trivial

/-- **The routed `SM-TCR` reductions ask only in-range challenge tweaks** (at addresses of the
virtual hypertree), for a Stage-1 hook whose stateful precomputation only calls the collection
oracle. -/
theorem routedTcrAdv_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {D E : Type}
    {qs : ℕ} (sfStage : SfStage1 pr D E) (adv : PostPrfAdv pr D E qs) (mem : Primitives.Member)
    {_ : DecidableEq (pr.MemberMsg mem)} (isTarget : Adrs → Bool) (p : ℕ)
    (extract : pr.PkSeed → (SlSecAdrs vp → pr.Y) → (pr.Y × (Adrs → Option pr.Y)) →
      List (Adrs × pr.MemberMsg mem) →
      Option (List SLHDSA.Byte × Stateless.Sig pr) → SlSignSt pr → ℕ × pr.MemberMsg mem)
    (hsf : ∀ d, (sfStage.sfRun (sfTcrCall pr mem p) d).AllQueriesSatisfy (ChalInRange₂ (ι := _))) :
    (routedTcrAdv pr sfStage adv mem isTarget p extract).choose.AllQueriesSatisfy
      ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun d =>
    allQueriesSatisfy_bind (hsf d) fun _ =>
      allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun u =>
        allQueriesSatisfy_bind (allQ_recordTcr _ (allQ_slVirtualTreeM pr
          (fun i a msg ha => allQ_routedTcrCall pr hb mem isTarget p i a msg ha) u) _) fun _ =>
            allQueriesSatisfy_pure _ _

/-- **`B_dsprF_fors` asks only in-range challenge tweaks**, for a Stage-1 hook whose stateful
precomputation only calls the collection oracle. -/
theorem B_dsprF_fors_choose_inRange' (hb : ApprovedAddressBounds vp.params.slParams)
    {D E : Type} {qs : ℕ} (sfStage : SfStage1 pr D E) (adv : PostPrfAdv pr D E qs)
    (hsf : ∀ d, (sfStage.sfRun (sfDsprCall pr) d).AllQueriesSatisfy (ChalInRange₂ (ι := _))) :
    (B_dsprF_fors pr sfStage adv).choose.AllQueriesSatisfy ChalInRange₂ := by
  refine allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun d =>
    allQueriesSatisfy_bind (hsf d) fun _ =>
      allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun u =>
        allQueriesSatisfy_bind (allQ_recordDspr _ (allQ_slVirtualTreeM pr
          (fun i a msg ha => ?_) u) _) fun _ => allQueriesSatisfy_pure _ _
  unfold routedDsprCall
  dsimp only
  split
  · exact allQ_qret _ (inRange_of_mem_constructionAddresses hb
      (mem_constructionAddresses_of_mem_slTreeAddresses ha))
  · exact allQ_qret _ trivial

end Generic

/-! ## The reductions with SHRINCS's stateful Stage-1 hook `sfStageShrincs` (Claim 4.16) -/

section Shrincs

variable {vp : ValidatedParams} (pr : Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [SampleableType pr.Digest] [Inhabited pr.Digest] [DecidableEq Msg]

/-- The stateful Stage-1 hook of SHRINCS only calls the collection callback. -/
theorem allQ_sfRun_shrincs {qs : ℕ} (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    {ι : Type} {spec : OracleSpec ι} {Q : ι → Prop}
    {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → OracleComp spec pr.Y}
    (hc : ∀ i a msg, (collCall i a msg).AllQueriesSatisfy Q)
    (d : Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) :
    ((sfStageShrincs pr Msg enc A).sfRun collCall d).AllQueriesSatisfy Q :=
  allQ_sfPrecompM pr hc _ _ _

/-- **`B_ud γ` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_ud_pick_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (stage2 : Fxmss.Rom.Setup pr (BMsg pr Msg) A.State → SfPrecomp pr → pr.PkSeed →
      (SlSecAdrs vp → pr.Y) → HybTree pr → ProbComp (Option (List SLHDSA.Byte × Stateless.Sig pr)))
    (γ : ℕ) :
    (B_ud pr (sfStageShrincs pr Msg enc A) stage2 γ).pick.AllQueriesSatisfy ChalInRange₁ :=
  B_ud_pick_inRange' pr hb _ (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)
    stage2 γ

/-- **`B_pre` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_pre_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (stage2 : Fxmss.Rom.Setup pr (BMsg pr Msg) A.State → SfPrecomp pr → pr.PkSeed →
      (SlSecAdrs vp → pr.Y) → HybTree pr →
        ProbComp (Option (List SLHDSA.Byte × Stateless.Sig pr))) :
    (B_pre pr (sfStageShrincs pr Msg enc A) stage2).choose.AllQueriesSatisfy ChalInRange₁ :=
  B_pre_choose_inRange' pr hb _ (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)
    stage2

/-- **`B_tcrF_wots` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrF_wots_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrF_wots pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_tcrH_xmss` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrH_xmss_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrH_xmss pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_tcrThK` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrThK_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrThK pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_tcrThLsl` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrThLsl_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrThLsl pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_tcrH_fors` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrH_fors_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrH_fors pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_tcrF_fors` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_tcrF_fors_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_tcrF_fors pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  routedTcrAdv_choose_inRange pr hb _ adv _ _ _ _
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

/-- **`B_dsprF_fors` of Claim 4.16 asks only in-range challenge tweaks.** -/
theorem B_dsprF_fors_choose_inRange (hb : ApprovedAddressBounds vp.params.slParams) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme pr Msg enc) qs)
    (adv : PostPrfAdv pr (Fxmss.Rom.Setup pr (BMsg pr Msg) A.State) (SfPrecomp pr) qs) :
    (B_dsprF_fors pr (sfStageShrincs pr Msg enc A) adv).choose.AllQueriesSatisfy ChalInRange₂ :=
  B_dsprF_fors_choose_inRange' pr hb _ adv
    (allQ_sfRun_shrincs pr Msg enc A fun _ _ _ => allQ_qret _ trivial)

end Shrincs

end ShrincsSecurity.Ideal

end
