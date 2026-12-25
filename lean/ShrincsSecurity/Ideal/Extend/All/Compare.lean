module

public import ShrincsSecurity.Ideal.Extend.All.Logs
public import ShrincsSecurity.Ideal.Extend.Global.Compare

/-!
# The faithful game against the lifted session-seed game

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 in the classical ideal model, for a forger with
global oracles for every function (`IdealForgerA`): Lemma C.9 (hidden slice, classical case)
for the structure phase's seed-carrying queries, and the keyed-function terms `ξ/|K|` for the
keyed queries of both stages, in one identical-until-bad argument:

`trueSuccA A ≤ Succ(lift (A.toIdeal)) + q₁/|K| + (ξ/|K| + ξ/|K|)` (`trueSuccA_le`).

**Proof.** For a fixed structure phase (run on the global tables, `stage1`) and fixed keys:

* if the session's visible seed `k` is among the seeds the structure phase queried, the faithful
  game succeeds with probability at most `1`; `k` is uniform and drawn afterwards, so this costs
  `q₁/|K|`;
* if a key index of the structure phase is an honest index, likewise at most `1`;
* otherwise the session tables are fresh (`sliceAt`), the scheme's random oracle starts empty
  (`progC`), the honest rows are the secret keys' tables (`patchP`, `patchM`), and the two signing
  phases agree until a keyed query at an honest index (`agreeUntilBad_bigA`).

The bad event of the keyed functions is that an honest index is among the keys queried in either
stage, at most `ξ` of each kind (`stage1_inv`, `bigA_logs_le`). The session-seed game never reads
the honest indices (`oracles_index`), which are uniform, so each is hit with probability at most
`ξ/|K|` (`prob_index_le`). Signing-phase queries at seeds other than `k` cost nothing: both games
answer them from the same global tables (and, for `PRF` at the honest index, the faithful game's
answer differs only on the bad event).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

/-! ## A uniform index, unread by the run, lies in a short list -/

section Index

variable {K : Type} [SampleableType K]

/-- **Index independence.** If a run `G` on a uniform pair `(i, t)` reads the index `i` only in
its output (`G (i, s.2) = out i <$> H s`, for some run `H` on a pair), then an event of the output
has probability at most any bound `ε` on the probability, over a uniform `i`, of the event at
each possible output of `H`. -/
theorem prob_index_le {T β γ : Type} [SampleableType T] (G : K × T → ProbComp β)
    (H : K × T → ProbComp γ) (out : K → γ → β) (hG : ∀ i s, G (i, s.2) = out i <$> H s)
    (P : β → Prop) {ε : ℝ≥0∞}
    (hε : ∀ s, ∀ x ∈ support (H s), Pr{let i ← ($ᵗ K : ProbComp K)}[P (out i x)] ≤ ε) :
    Pr{let w ← ($ᵗ (K × T)) >>= G}[P w] ≤ ε := by
  rw [← (uniform_index_mix G).prEvent_eq]
  simp only [hG]
  have hswap : (($ᵗ K : ProbComp K) >>= fun i => ($ᵗ (K × T)) >>= fun s => out i <$> H s) =ᵈ
      (($ᵗ (K × T)) >>= fun s => H s >>= fun x => ($ᵗ K : ProbComp K) >>= fun i =>
        pure (out i x)) := by
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun s => ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun s _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun x hx => ?_
  rw [prEvent_bind_pure_eq]
  exact hε s x hx

end Index

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) instDecEqRoInAllCompare :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

variable {qs qsl qh L ξ : ℕ}

/-- The signing phase of the session-seed game, flattened, from the structure phase's tables. -/
noncomputable def runB (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ)
    (z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg)
    (key : Shrincs.PK I × Shrincs.SK I × ℕ) :
    ProbComp ((Msg × Shrincs.Sig I) × BigStA K Yt Dg MB yb Msg) :=
  (simulateQ (bigA enc key.2.1 key.1.1 (a2Impl K Yt Dg MB yb Msg key.1.1.k (kAns K Yt Dg MB)))
    (A.forge z.1.2 z.1.1 (key.1.1.k, key.1.2.1, key.1.2.2))).run (z.2, ((key.2.2, []), ∅))

/-- The session-seed signing phase does not read the key indices. -/
theorem runB_index (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ)
    (z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg) (sh : Structure)
    (i i' j j' : K) (t : PrfTab K Yt) (u : PrfMsgTab K Yt MB) (pk : Seed vp.params K Yt Dg MB) :
    runB enc A z (keyOf sh (i, t) (j, u) pk) = runB enc A z (keyOf sh (i', t) (j', u) pk) := by
  simp only [runB, keyOf, bigA, outerO]
  rw [show Stateless.root I (i, t) pk = Stateless.root I (i', t) pk from rfl,
    show Fxmss.prfSecret I pk (i, t) sh = Fxmss.prfSecret I pk (i', t) sh from rfl,
    oracles_index enc sh i i' j j' t u pk _ _]

omit [Fintype K] [DecidableEq K] [Inhabited Yt] [SampleableType Dg] [Inhabited Dg] in
/-- The draw of `PK.seed`: its visible part, then its tables. -/
theorem uniformSample_mkSeed :
    ($ᵗ (Seed vp.params K Yt Dg MB) : ProbComp _) =
      (do let k ← $ᵗ K; let s ← $ᵗ (Slice vp.params Yt Dg MB); pure (mkSeed k s)) :=
  Repro.uniformSample_prod_eq K (Slice vp.params Yt Dg MB)

/-- The error of the comparison: the visible seed `k`, the seeds of the structure phase, the
honest indices and the keys queried in the session-seed game. -/
noncomputable def errA (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ)
    (z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg) :
    ProbComp (K × List K × K × K × KSt K Yt MB) := do
  let skSeed ← $ᵗ (K × PrfTab K Yt)
  let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
  let k ← $ᵗ K
  let s ← $ᵗ (Slice vp.params Yt Dg MB)
  let r ← runB enc A z (keyOf z.1.1 skSeed skPrf (mkSeed k s))
  pure (k, z.2.1.log, skSeed.1, skPrf.1, r.2.1.2)

/-- The bad event: `k` among the structure phase's seeds, or an honest index among the keys. -/
def QA (w : K × List K × K × K × KSt K Yt MB) : Prop :=
  w.1 ∈ w.2.1 ∨ BadK w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- **The error is small**: `k` is among the at most `q₁` seeds of the structure phase with
probability at most `q₁/|K|`; each honest index is among the at most `ξ` keys of its kind with
probability at most `ξ/|K|`. -/
theorem prob_errA_le (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ)
    {z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) :
    Pr{let w ← errA enc A z}[QA w] ≤
      (A.q₁ : ℝ≥0∞) / Fintype.card K +
        ((ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K) := by
  obtain ⟨hq, -, hP₁, hM₁, -⟩ := A.stage1_inv hz
  have hlog : ∀ key, ∀ r ∈ support (runB enc A z key),
      r.2.1.2.logP.length ≤ ξ ∧ r.2.1.2.logM.length ≤ ξ := by
    intro key r hr
    have h := bigA_logs_le enc key.2.1 key.1.1 key.1.1.k _ (A.prfBound _ _ _)
      (A.prfMsgBound _ _ _) _ r hr
    have h1 := A.prf₁_le
    have h2 := A.prfMsg₁_le
    simp only at h
    omega
  change Pr{let w ← errA enc A z}[w.1 ∈ w.2.1 ∨
    (w.2.2.1 ∈ w.2.2.2.2.logP ∨ w.2.2.2.1 ∈ w.2.2.2.2.logM)] ≤ _
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ((prEvent_or_le _ _ _).trans
    (add_le_add ?_ ?_)))
  · unfold errA
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skSeed _ => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skPrf _ => ?_
    refine (prEvent_bind_mono_of_forall_le_of_support _ _ (fun k => (pure k : ProbComp K)) _
      (fun k => k ∈ z.2.1.log) fun k _ => ?_).trans ?_
    · by_cases hk : k ∈ z.2.1.log
      · exact (prEvent_le_one _).trans (by simp [hk])
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' => ?_)
          zero_le
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
        obtain ⟨_, _, _, _, rfl⟩ := hw
        exact hk hw'
    · rw [bind_pure]
      exact prob_mem_list_le _ hq
  · unfold errA
    refine prob_index_le _
      (fun s' : K × PrfTab K Yt => do
        let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
        let k ← $ᵗ K
        let s ← $ᵗ (Slice vp.params Yt Dg MB)
        let r ← runB enc A z (keyOf z.1.1 s' skPrf (mkSeed k s))
        pure (k, skPrf.1, r.2.1.2))
      (fun i x => (x.1, z.2.1.log, i, x.2.1, x.2.2)) (fun i s' => ?_) _ (fun s' x hx => ?_)
    · obtain ⟨i', t⟩ := s'
      simp only [map_bind, map_pure]
      refine bind_congr fun skPrf => bind_congr fun k => bind_congr fun s => ?_
      obtain ⟨j, u⟩ := skPrf
      rw [runB_index enc A z z.1.1 i i' j j t u (mkSeed k s)]
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, _, _, _, _, _, r, hr, rfl⟩ := hx
      exact prob_mem_list_le _ (hlog _ r hr).1
  · unfold errA
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skSeed _ => ?_
    refine prob_index_le _
      (fun s' : K × PrfMsgTab K Yt MB => do
        let k ← $ᵗ K
        let s ← $ᵗ (Slice vp.params Yt Dg MB)
        let r ← runB enc A z (keyOf z.1.1 skSeed s' (mkSeed k s))
        pure (k, r.2.1.2))
      (fun j x => (x.1, z.2.1.log, skSeed.1, j, x.2)) (fun j s' => ?_) _ (fun s' x hx => ?_)
    · obtain ⟨j', u⟩ := s'
      obtain ⟨i, t⟩ := skSeed
      simp only [map_bind, map_pure]
      refine bind_congr fun k => bind_congr fun s => ?_
      rw [runB_index enc A z z.1.1 i i j j' t u (mkSeed k s)]
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, _, _, _, r, hr, rfl⟩ := hx
      exact prob_mem_list_le _ (hlog _ r hr).2

/-- **The faithful game against the lifted session-seed game.** -/
theorem trueSuccA_le [Fintype Msg] [Nontrivial Msg]
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤
      Shrincs.succ I Msg enc (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary +
        ((A.q₁ : ℝ≥0∞) / Fintype.card K +
          ((ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K)) := by
  rw [trueSuccA, Shrincs.succ, Notions.ShrincsScheme.succ, runtime_evalDist_true,
    experiment_lift_eq]
  simp only [simulateQ_bind, StateT.run_bind, OracleComp.liftComp_eq_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  have hc : ∀ {β : Type}
      (G : Structure × (A.toIdeal K Yt Dg MB yb Msg).State → ProbComp β),
      (A.toIdeal K Yt Dg MB yb Msg).chooseShape >>= G =
        A.stage1 K Yt Dg MB yb Msg >>= fun z => G (z.1.1, (z.1.2, z.2)) := fun G => by
    exact bind_map_left (fun z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg =>
      (z.1.1, (z.1.2, z.2))) _ G
  rw [hc]
  unfold gameA
  refine (prEvent_bind_le_add_supp (A.stage1 K Yt Dg MB yb Msg) (e := errA enc A)
    _ _ QA fun z hz => ?_).trans
    (add_le_add le_rfl (prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz =>
      prob_errA_le enc A hz))
  dsimp only
  by_cases hv : (scheme I Msg enc).ValidShape z.1.1
  swap
  · simp [hv]
  simp only [hv, not_true_eq_false, ↓reduceIte, keygen_eq_keyOf, simulateQ_bind,
    StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, pure_bind,
    uniformSample_mkSeed, bind_assoc]
  obtain ⟨-, hfresh, -, -, hkf⟩ := A.stage1_inv hz
  unfold errA
  refine prEvent_bind_le_add_supp _ _ _ QA fun skSeed _ => ?_
  refine prEvent_bind_le_add_supp _ _ _ QA fun skPrf _ => ?_
  refine prEvent_bind_le_add_supp _ _ _ QA fun k _ => ?_
  by_cases hk : k ∈ z.2.1.log
  · refine (prEvent_le_one _).trans (le_add_left (le_of_eq (Eq.symm ?_)))
    refine (prEvent_eq_one_iff _ _).2 fun w hw => ?_
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw
    exact .inl hk
  obtain ⟨hC, hT⟩ := hfresh k hk
  have hS : sliceAt z.2.1.C k = $ᵗ (Slice vp.params Yt Dg MB) := by simp [sliceAt, hC]
  have hP : ∀ s : Slice vp.params Yt Dg MB, progC (yb := yb) z.2.1.T (mkSeed k s) = ∅ :=
    fun s => by
      ext y
      simp [progC, mkSeed, hT]
  simp only [hS, hP]
  refine prEvent_bind_le_add_supp _ _ _ QA fun s _ => ?_
  obtain ⟨iP, tP⟩ := skSeed
  obtain ⟨iM, tM⟩ := skPrf
  by_cases hb : BadK iP iM z.2.2
  · refine (prEvent_le_one _).trans (le_add_left (le_of_eq (Eq.symm ?_)))
    refine (prEvent_eq_one_iff _ _).2 fun w hw => ?_
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    refine .inr (simulateQ_run_preservesInv _ (BadA (yb := yb) iP iM)
      (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAns_ext t s hz) _ _ ?_ r hr)
    exact hb
  have hpP : patchP z.2.2 iP tP = tP := funext fun x => by
    have : z.2.2.cacheP (iP, x) = none := by
      by_contra hne
      exact hb (.inl (hkf.1 iP x hne))
    simp [patchP, this]
  have hpM : patchM z.2.2 iM tM = tM := funext fun x => by
    have : z.2.2.cacheM (iM, x) = none := by
      by_contra hne
      exact hb (.inr (hkf.2 iM x hne))
    simp [patchM, this]
  simp only [hpP, hpM]
  rw [show (A.toIdeal K Yt Dg MB yb Msg).forge (z.1.2, z.2) z.1.1 = fun pkv =>
    (simulateQ (a2Impl K Yt Dg MB yb Msg pkv.1 (kAns K Yt Dg MB)) (A.forge z.1.2 z.1.1 pkv)).run'
      z.2 from rfl]
  rw [prEvent_bind_pure_eq]
  rw [run_tailA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s))
      (fun k' => a2Impl K Yt Dg MB yb Msg k' (kAnsH K Yt Dg MB iP iM tP tM))
      (A.forge z.1.2 z.1.1) z.2 ∅,
    run_tailA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s))
      (fun k' => a2Impl K Yt Dg MB yb Msg k' (kAns K Yt Dg MB)) (A.forge z.1.2 z.1.1) z.2 ∅]
  refine (UntilBad.prEvent_bind_le_add_bad
    (agreeUntilBad_bigA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).2.1 (mkSeed k s) k iP
      iM tP tM)
    (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAnsH_ext iP iM tP tM t s hz)
    (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAns_ext t s hz) _ _ _ _).trans
    (add_le_add le_rfl ?_)
  rw [show runB enc A z (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)) =
    (simulateQ (bigA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).2.1 (mkSeed k s)
      (a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB)))
      (A.forge z.1.2 z.1.1 (k, (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).1.2.1,
        (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).1.2.2))).run (z.2, ((0, []), ∅)) from rfl,
    prEvent_bind_pure_eq]
  exact prEvent_mono_of_support _ _ _ fun r _ hr => .inr hr

end ShrincsSecurity.Ideal

end
