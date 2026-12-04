module

public import ShrincsSecurity.Ideal.Games.UdPre
public import ShrincsSecurity.Ideal.Oblivious.Stateful
public import ShrincsSecurity.Ideal.Oblivious.Stateless
public import ShrincsSecurity.Ideal.Range.Stateful
public import ShrincsSecurity.Ideal.Range.Stateless
public import ShrincsSecurity.Ideal.Range.Cache

/-!
# SM-PRE of `F ∈ Th_λ` in the ideal model

`SHRINCS-Security-Analysis.pdf`, Definition 4.5 (SM-PRE) for the member `F` of the collection
`Th_λ` (Definition 4.12; Claim 4.6 of the stateful hop chain and the SM-PRE term of the stateless
chain), with the classical row of Table 6 (p. 77), `InSec^{sm-pre}(F; q) ≤ (q+1)/|N| + (q+1)/|M|`,
here with `N = M = Y` (`F : Y → Y`), in the ideal model of Section 6.3 (the `Th` table is part of
the public seed, `Ideal/Primitives.lean`).

## Statement

For an adversary `B` of `Fxmss.Rom.probPre I p` — the problem of the reductions `B5SPre` and
`Slhdsa.B_pre` — given

* `hb : Stage2ThBound I B.invert q₂`: the second stage is an explicit program with at most
  `q₂` evaluations of `Th_λ`;
* `hob : ThObliviousOn … Good hb.progM` and `hgood`: the program reads the hidden tables only
  through its evaluations, on the states the first stage produces;
* `hr : B.choose.AllQueriesSatisfy ChalInRange₁`: every challenge tweak is in range;

`pre_advantage_le : SM_DT_PRE_Advantage B ≤ (q₂+1)/|Y| + (q₂+1)/|Y|`.

The collection queries of the first stage cost nothing (Lemma 4.1 with `q₁ = 0`).

## Proof

The experiment is the real frame game of `Ideal/Games/UdPreCore.lean` (fresh hidden inputs) whose
second stage is followed by the winning check, one more evaluation of `F` compared with the answer
recorded for the named target (`pre_exp_eq`; on the real records the answer is the table at the
hidden point, `real_inv`). The SM-UD hop `Frame.ud_le` at `q₂ + 1` evaluations replaces it by the
simulated game (fresh answers, unpatched fresh challenge rows); there every evaluation of a fresh
point of a challenge row hits the recorded answer with probability `1/|Y|` (`Frame.preimage_le`;
the recorded answer of a named target is the answer of its row since the challenge tweaks are
in range and distinct, `sim_inv`, `tgt_of_mem`).

The two applications (`pre_B5SPre_le`, `pre_B_pre_le`) are the SM-PRE terms of
`Ideal.succ_lift_le` at `q₂ = ξ + V_sf` and `q₂ = ξ + V_sl`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity UdPre
open SLHDSA (Adrs Bytes)

/-- The second stage followed by the winning check, evaluated: the check reads its point once. -/
theorem simulateQ_checkProg {Qd Y β : Type} [DecidableEq Y] (ev : Qd → Y)
    (prog : OracleComp (Spec2 Qd Y) β) (fin : β → Option (Qd × Y)) :
    simulateQ (O2 ev) (checkProg prog fin) =
      (fun o => (fin o).elim false fun qy => decide (ev qy.1 = qy.2)) <$>
        simulateQ (O2 ev) prog := by
  unfold checkProg
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases h : fin o <;> simp [O2, h]

/-- A refused query to the SM-PRE challenge oracle leaves the state unchanged. -/
theorem SM_DT_PRE_challengeOracle_run_of_refused {ι PkSeed Tweak M M' Y : Type} [DecidableEq Tweak]
    [SampleableType M'] {prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {t : Tweak}
    {qsChal : List (Tweak × M')} {twsColl : List Tweak}
    (h : prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh Prod.fst qsChal twsColl t) :
    (SM_DT_PRE_challengeOracle prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_PRE_challengeOracle, h]

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

local notation "FF" => frameF (vp := vp) (K := K) (Yt := Yt) (Dg := Dg) (MB := MB) yb

/-! ## The SM-PRE oracles as frame oracles -/

/-- The SM-PRE state: challenge records `(tweak, hidden input)` and collection tweaks. -/
def preProj (s : St Adrs Yt) : List (Adrs × Yt) × List Adrs :=
  (s.1.map fun e => (e.1, e.2.1), s.2)

/-- **The SM-PRE oracles** are the frame's oracles with fresh hidden inputs, read through
`preProj`. -/
theorem pre_proj (p : ℕ) (k : K) (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg) (hsl : HslTab vp.params Yt MB) {σ : Type}
    (pick : OracleComp (Spec1 Adrs Yt (CQ vp K Yt Dg MB yb)) σ) (s : St Adrs Yt) :
    Prod.map id preProj <$>
        (simulateQ ((FF gr).impl p ((FF gr).freshGen th) th) pick).run s =
      (simulateQ (SM_DT_PRE_oracles (Fxmss.Rom.probPre I p) (k, th, gr, hsl)) pick).run
        (preProj s) := by
  refine Notions.Generic.CollectionLemma.map_run_simulateQ_eq_of_allQueriesSatisfy _ _ _
    (fun _ => True) (fun i _ s => ?_) pick (allQueriesSatisfy_true pick) s
  rcases i with n | t | q
  · rw [Frame.impl_inl]
    simp [SM_DT_PRE_oracles, preProj]
  · have e : (SM_DT_PRE_oracles (Fxmss.Rom.probPre I p) (k, th, gr, hsl) (.inr (.inl t))) =
        SM_DT_PRE_challengeOracle (Fxmss.Rom.probPre I p) (k, th, gr, hsl) t := rfl
    have hiff := refused_iff (p := p) (s := s) t Prod.fst (preProj s).1
      (by simp [preProj, Function.comp_def]) (by simp [preProj])
    rw [Frame.impl_chal, e]
    by_cases h : Frame.Refused p s t
    · rw [ite_eq_left h]
      have := SM_DT_PRE_challengeOracle_run_of_refused (prob := Fxmss.Rom.probPre I p)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (t := t)
        (qsChal := (preProj s).1) (twsColl := (preProj s).2) (hiff.1 h)
      refine Eq.trans ?_ this.symm
      simp
    · have h' := (not_or.1 (mt hiff.2 h))
      rw [ite_eq_right h]
      have := SM_DT_PRE_challengeOracle_run_of_fresh (prob := Fxmss.Rom.probPre I p)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (t := t)
        (qsChal := (preProj s).1) (twsColl := (preProj s).2) (Nat.lt_of_not_le h'.1)
        (not_not.1 h'.2)
      refine Eq.trans ?_ this.symm
      simp [Frame.freshGen, preProj, frameF, Fxmss.Rom.thF, TweakableHash.ofFun,
        Primitives.F]
  · have e : (SM_DT_PRE_oracles (Fxmss.Rom.probPre I p) (k, th, gr, hsl) (.inr (.inr q))) =
        collectionOracle Prod.fst (Fxmss.Rom.probPre I p).thColl (k, th, gr, hsl) q := rfl
    have hiff : (FF gr).qtw q ∈ s.1.map Prod.fst ↔ TweakReserved Prod.fst (preProj s).1 q.2.1 := by
      simp [preProj, TweakReserved, frameF]
    rw [Frame.impl_coll, e]
    by_cases h : (FF gr).qtw q ∈ s.1.map Prod.fst
    · rw [ite_eq_left h]
      have := collectionOracle_run_of_challenge_clash Prod.fst
        (thColl := (Fxmss.Rom.probPre I p).thColl)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (twsColl := (preProj s).2) q
        (hiff.1 h)
      refine Eq.trans ?_ this.symm
      simp
    · rw [ite_eq_right h]
      have := collectionOracle_run_of_fresh Prod.fst (thColl := (Fxmss.Rom.probPre I p).thColl)
        (pk := ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) (twsColl := (preProj s).2) q
        (mt hiff.2 h)
      refine Eq.trans ?_ this.symm
      simp only [map_pure, Prod.map, id, preProj, Prod.mk.injEq, pure_inj]
      exact ⟨congrArg some (cons_eval_eq k th gr hsl q).symm, trivial, rfl⟩

/-! ## Invariants of the first stage -/

/-- **The real records**: every recorded answer is the table at the hidden point. -/
theorem real_inv (p : ℕ) (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg) {σ : Type}
    (pick : OracleComp (Spec1 Adrs Yt (CQ vp K Yt Dg MB yb)) σ) :
    ∀ z ∈ support ((simulateQ ((FF gr).impl p ((FF gr).freshGen th) th) pick).run ([], [])),
      ∀ e ∈ z.2.1, e.2.2 = th (encA e.1, encL (thLen vp.params) [e.2.1]) := by
  refine Notions.Generic.CollectionLemma.simulateQ_run_preserves_inv_of_allQueriesSatisfy _
    (fun s : St Adrs Yt => ∀ e ∈ s.1, e.2.2 = th (encA e.1, encL (thLen vp.params) [e.2.1]))
    (fun _ => True) (fun i _ s hs y hy => ?_) pick (allQueriesSatisfy_true pick) _ (by simp)
  rcases i with n | t | q
  · rw [Frame.impl_inl] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact hs
  · rw [Frame.impl_chal] at hy
    split_ifs at hy
    · rw [mem_support_pure_iff] at hy
      subst hy
      exact hs
    · simp only [Frame.freshGen, support_map, Set.mem_image] at hy
      obtain ⟨xy, hxy, rfl⟩ := hy
      simp only [support_bind, support_uniformSample, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff, Set.mem_univ, exists_true_left] at hxy
      obtain ⟨x, rfl⟩ := hxy
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hs e he
      · rw [List.mem_singleton] at he
        subst he
        rfl
  · rw [Frame.impl_coll] at hy
    split_ifs at hy <;>
    · rw [mem_support_pure_iff] at hy
      subst hy
      exact hs

/-- **The simulated records**: the challenge tweaks are in range and pairwise distinct. -/
theorem sim_inv (p : ℕ) (u₀ : Option AdrsCode → Yt)
    (th : Tab (Option AdrsCode) (ListCode Yt (thLen vp.params)) Yt)
    (gr : GrTab vp.params Yt Dg) {σ : Type}
    (pick : OracleComp (Spec1 Adrs Yt (CQ vp K Yt Dg MB yb)) σ)
    (hpick : pick.AllQueriesSatisfy (ChalGood (FF gr))) :
    ∀ z ∈ support ((simulateQ ((FF gr).impl p ((FF gr).simGen u₀) th) pick).run ([], [])),
      (∀ e ∈ z.2.1, InRange e.1) ∧ (z.2.1.map Prod.fst).Nodup := by
  refine Notions.Generic.CollectionLemma.simulateQ_run_preserves_inv_of_allQueriesSatisfy _
    (fun s : St Adrs Yt => (∀ e ∈ s.1, InRange e.1) ∧ (s.1.map Prod.fst).Nodup)
    (ChalGood (FF gr)) (fun i hi s hs y hy => ?_) pick hpick _ (by simp)
  rcases i with n | t | q
  · rw [Frame.impl_inl] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact hs
  · rw [Frame.impl_chal] at hy
    split_ifs at hy with h
    · rw [mem_support_pure_iff] at hy
      subst hy
      exact hs
    · simp only [support_map, Set.mem_image] at hy
      obtain ⟨xy, -, rfl⟩ := hy
      have ht : t ∉ s.1.map Prod.fst := fun ht => h (Or.inr (Or.inl ht))
      refine ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact hs.1 e he
        · rw [List.mem_singleton] at he
          subst he
          exact hi
      · simp only [List.map_append, List.map_cons, List.map_nil]
        exact hs.2.append (List.nodup_singleton _) (List.disjoint_singleton.2 ht)
  · rw [Frame.impl_coll] at hy
    split_ifs at hy <;>
    · rw [mem_support_pure_iff] at hy
      subst hy
      exact hs

/-- On in-range, pairwise distinct challenge tweaks, the answer recorded for the row of a record is
the answer of that record. -/
theorem tgt_of_mem (gr : GrTab vp.params Yt Dg) {Q : List (Adrs × Yt × Yt)}
    (hg : ∀ e ∈ Q, InRange e.1) (hn : (Q.map Prod.fst).Nodup) {e : Adrs × Yt × Yt} (he : e ∈ Q) :
    (FF gr).tgt Q (encA e.1) = some e.2.2 := by
  unfold Frame.tgt
  cases h : Q.find? (fun e' => decide ((FF gr).row e'.1 = encA e.1)) with
  | none =>
    exact absurd (List.find?_eq_none.1 h e he) (by simp [frameF])
  | some e' =>
    have hm := List.mem_of_find?_eq_some h
    have hp₀ := List.find?_some h
    have hp : encA e'.1 = encA e.1 := of_decide_eq_true hp₀
    have he' : e' = e := List.inj_on_of_nodup_map hn hm he (encA_inj (hg e' hm) (hg e he) hp)
    simp [he']

/-! ## The experiment as a frame game -/

/-- The winning check of SM-PRE on the records `l` (tweak, answer): the output `(j, m)` evaluates
`F` at the tweak of the `j`-th record and `m`, to be compared with its answer. -/
def finPre (l : List (Adrs × Yt)) (o : ℕ × Yt) : Option (Slhdsa.ThQuery I × Yt) :=
  l[o.1]?.map fun e => (⟨.F, e.1, o.2⟩, e.2)

/-- **The SM-PRE experiment of `F ∈ Th_λ` as a real frame game** with the winning check appended
to the second stage, at the visible part, `H_grind` and `H_msg^sl` tables of the seed. -/
theorem pre_exp_eq {p q₂ : ℕ} (B : SM_DT_PRE_Adversary (Fxmss.Rom.probPre I p))
    (hb : Stage2ThBound I B.invert q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM) (hgood : ∀ st ∈ support B.choose, Good st) :
    SM_DT_PRE_Experiment B =ᵈ ($ᵗ (Seed vp.params K Yt Dg MB) >>= fun pk =>
      (simulateQ ((FF pk.gr).impl p ((FF pk.gr).freshGen pk.th) pk.th) B.choose).run ([], [])
        >>= fun z => simulateQ (O2 (Frame.evT thPt (fun q => grVal pk.gr q.1 q.2.1 q.2.2) pk.th))
          (checkProg (hb.progM z.1 (blank pk)) (finPre (Frame.recs z.2)))) := by
  unfold SM_DT_PRE_Experiment
  refine EvalDistEq.bind_right _ fun pk => ?_
  obtain ⟨k, th, gr, hsl⟩ := pk
  have hproj := pre_proj p k th gr hsl B.choose ([], [])
  simp only [preProj, List.map_nil] at hproj
  rw [← hproj, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hst : Good z.1 := hgood _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  have hinv := real_inv p th gr B.choose z hz
  rw [simulateQ_checkProg, ← stage2ThImpl_eq k th gr hsl]
  refine ((forge_evalDistEq hb hob hst (sameVisible_blank (k, th, gr, hsl))).bind_left _).trans ?_
  refine evalDistEq_of_eq ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  obtain ⟨j, m⟩ := o
  simp only [finPre, Frame.recs, List.getElem?_map]
  cases h : z.2.1[j]? with
  | none => simp [h]
  | some e =>
    have he := hinv e (List.mem_of_getElem? h)
    simp [h, Frame.evT, thPt, thList, he, Fxmss.Rom.thF, TweakableHash.ofFun, Primitives.F,
      Option.elim, Seed.th]
    exact decide_eq_decide.2 Iff.rfl

/-! ## SM-PRE: the main theorem -/

/-- **SM-PRE of `F ∈ Th_λ` in the ideal model** (Definition 4.5; Table 6, classical row
`(q+1)/|N| + (q+1)/|M|`, here `N = M = Y` and `q = q₂`): for every adversary of
`Fxmss.Rom.probPre I p` whose second stage makes at most `q₂` evaluations of `Th_λ` (and reads
the hidden tables only through them) and whose challenge tweaks are in range,
`Adv ≤ (q₂+1)/|Y| + (q₂+1)/|Y|`. The first stage's collection queries are free (Lemma 4.1 with
`q₁ = 0`). -/
theorem pre_advantage_le {p q₂ : ℕ} (B : SM_DT_PRE_Adversary (Fxmss.Rom.probPre I p))
    (hb : Stage2ThBound I B.invert q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM) (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₁) :
    SM_DT_PRE_Advantage B ≤
      ((q₂ + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt + ((q₂ + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt := by
  set u₀ : Option AdrsCode → Yt := fun _ => default
  have hpick : ∀ gr : GrTab vp.params Yt Dg, B.choose.AllQueriesSatisfy (ChalGood (FF gr)) :=
    fun gr => hr.mono fun t h => by
      rcases t with _ | t | _ <;> trivial
  have hq₀ : ∀ (k : K) (hsl : HslTab vp.params Yt MB) st,
      (hb.progM st (k, th₀, gr₀, hsl)).IsQueryBoundP (IsEval (Qd := Slhdsa.ThQuery I) (Y := Yt))
        q₂ := fun k hsl st =>
    IsQueryBoundP.of_imp isEval_of_isThQuery (hb.queryBound st _)
  unfold SM_DT_PRE_Advantage
  rw [evalDist_true_eq, pTrue, (pre_exp_eq B hb hob hgood).prEvent_eq]
  refine prEvent_seed_le_th _ fun k gr hsl => ?_
  change pTrue ((FF gr).game p (FF gr).freshGen B.choose
    (Frame.evT thPt (fun q => grVal gr q.1 q.2.1 q.2.2))
    (fun st l => checkProg (hb.progM st (k, th₀, gr₀, hsl)) (finPre l))) ≤ _
  refine ((FF gr).ud_le p u₀ (frameF_col_injective gr) B.choose (hpick gr) thPt _ _
    (fun st l => isQueryBoundP_checkProg _ _ (hq₀ k hsl st))).1.trans ?_
  simp only [div_eq_mul_inv]
  rw [add_comm]
  refine add_le_add_right ?_ _
  rw [pTrue, ((FF gr).game_sim_nf p u₀ B.choose (hpick gr) _ _).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun th => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  obtain ⟨hg, hn⟩ := sim_inv p u₀ th gr B.choose (hpick gr) z hz
  refine (FF gr).preimage_le thPt _ z.2.1 th u₀ _ (hq₀ k hsl z.1) _ fun o qy h => ?_
  simp only [finPre, Frame.recs, List.getElem?_map, Option.map_map, Option.map_eq_some_iff,
    Function.comp_apply] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨(encA e.1, encL (thLen vp.params) [o.2]), by simp [thPt, thList],
    tgt_of_mem gr hg hn (List.mem_of_getElem? he)⟩

/-! ## Instantiation at the SM-PRE terms of `Ideal.succ_lift_le` -/

section Instances

open scoped Classical
open Shrincs

variable [Fintype K] [DecidableEq K] [DecidableEq Dg] [SampleableType Dg] {Msg : Type}
  [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

/-- **Claim 4.6 term** (`B₅⁺`, SM-PRE of `F`): `≤ (ξ + V_sf + 1)/|Y| + (ξ + V_sf + 1)/|Y|`. -/
theorem pre_B5SPre_le (hW : SfWordsFit vp.params) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_PRE_Advantage (B5SPre I Msg enc (lift enc A).toForger) ≤
      ((ξ + Complexity.Vsf vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt +
        ((ξ + Complexity.Vsf vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt :=
  pre_advantage_le _ (theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)).2.2.2.1
    (thOblivious_stateful enc A).2.2.2.1
    (fun _ hst => B5SPre_choose_cache I Msg enc _ hst)
    (B5SPre_choose_inRange I Msg enc hW _)

/-- **Stateless SM-PRE term** `B_pre` (Claim 4.16):
`≤ (ξ + V_sl + 1)/|Y| + (ξ + V_sl + 1)/|Y|`. -/
theorem pre_B_pre_le (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    SM_DT_PRE_Advantage (Slhdsa.B_pre I
      (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
      (Slhdsa.wotsStage2 I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary))) ≤
      ((ξ + Slhdsa.Vsl vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt +
        ((ξ + Slhdsa.Vsl vp.params + 1 : ℕ) : ℝ≥0∞) / Fintype.card Yt :=
  pre_advantage_le _ (theorem_4_1_stateless_stage2Bounds I (lift enc A)).pre
    (thOblivious_pre enc A)
    (fun _ hst => cache_eq_empty_of_mem_support_pre enc A hst)
    (B_pre_choose_inRange I Msg enc hab _ _)

end Instances

end ShrincsSecurity.Ideal.Games

end
