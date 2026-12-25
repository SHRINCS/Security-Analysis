module

public import ShrincsSecurity.Ideal.Oblivious

/-!
# The stateful Stage-2 programs are `Th`-oblivious

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, the seven stateful collection reductions of
Claim 4.15 (`B₂⁺ … B₈⁺`, Lean `Complexity.B2SPre … B8SPre`) run against a lifted ideal forger
(`Ideal.lift`), in the classical ideal model of Assumption 4.1 / Section 6.3 (`Ideal/Primitives`).

Main result: `thOblivious_stateful`. For every lifted ideal forger, the explicit Stage-2 programs
`progM` of the seven components of `Complexity.theorem_4_1_stateful_stage2Bounds` satisfy
`ThObliviousOn` on the states whose structure-phase `H_msg^sf` cache (`st.1.1.cache`) is empty.
The first stages of these reductions produce such states for a lifted forger, whose structure phase
makes no oracle query (`setupHyb_lift_cache`).

## Proof

The two seeds `pk₁, pk₂` agree on `k` and the `H_msg^sl` table. With `e = swap pk₁ pk₂`:

* the forger sees only `k`, and its `H_msg^sl` answers agree; `liftImpl pk₂` is `liftImpl pk₁`
  followed by the relabelling `e` of the seed in every `H_msg^sf` query (`liftImpl_ren`);
* `A_F`'s handler passes the relabelling through; its stateless signer reads the seed only through
  `H_msg^sl` (`slSignTable_seed`, by computation) (`implAFDet_ren`);
* the verification query and the completion of Remark 4.6 relabel in the same way
  (`stage2ProgM_seed`);
* the signing-phase handler `implHybPre` at `pk₂` on relabelled queries is the handler at `pk₁`
  with its `H_msg^sf` cache relabelled by `e` (`implHybPre_ren`); `e` is an involution, so lookups
  and insertions commute with the relabelling (`roStep_ren`, `signStep_ren`); an empty initial cache
  is fixed by the relabelling;
* the transcript then differs only in the keys and the final state, which none of the seven
  extractors reads, and the trace extraction `fxmssExtractTableM` takes no seed.

Hence the two programs are *equal* (`progM_seed_eq`), not only equal in distribution.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

namespace SfObl

/-! ## Simulation through a relabelling of queries -/

section Generic

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A handler that is another handler followed by a relabelling `ρ` of the output queries. -/
theorem simulateQ_eq_simulateQ_ren {α : Type} (h₁ h₂ : QueryImpl spec (OracleComp spec'))
    (ρ : QueryImpl spec' (OracleComp spec')) (hstep : ∀ t, h₂ t = simulateQ ρ (h₁ t))
    (oa : OracleComp spec α) : simulateQ h₂ oa = simulateQ ρ (simulateQ h₁ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [hstep, ih]

/-- A stateful handler on relabelled input queries is the other handler followed by a relabelling
`ρ'` of its output queries. -/
theorem run_simulateQ_ren {σ α : Type} (h₁ h₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    (ρ : QueryImpl spec (OracleComp spec)) (ρ' : QueryImpl spec' (OracleComp spec'))
    (hstep : ∀ t s, (simulateQ h₂ (ρ t)).run s = simulateQ ρ' ((h₁ t).run s))
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ h₂ (simulateQ ρ oa)).run s = simulateQ ρ' ((simulateQ h₁ oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep]
    exact bind_congr fun z => ih z.1 z.2

/-- A stateful handler on relabelled input queries is the other handler with its state mapped by
`f`. -/
theorem run_simulateQ_map {σ α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (h₁ h₂ : QueryImpl spec (StateT σ m)) (ρ : QueryImpl spec (OracleComp spec)) (f : σ → σ)
    (hstep : ∀ t s, (simulateQ h₂ (ρ t)).run (f s) = Prod.map id f <$> (h₁ t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ h₂ (simulateQ ρ oa)).run (f s) = Prod.map id f <$> (simulateQ h₁ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep, bind_map_left,
      map_bind]
    exact bind_congr fun z => ih z.1 z.2

end Generic

/-! ## Relabelling the seed in `H_msg^sf` queries -/

section Ren

variable {P : Scheme.Params} (pr : Scheme.Primitives P) (M : Type)

/-- Relabel the seed of an `H_msg^sf` input. -/
def renRo (e : pr.PkSeed → pr.PkSeed) (x : Fxmss.Rom.RoIn pr M) : Fxmss.Rom.RoIn pr M :=
  (x.1, (e x.2.1, x.2.2))

/-- Relabel the seed of every `H_msg^sf` query. -/
def renImpl {ι₂ : Type} (S : OracleSpec ι₂) (e : pr.PkSeed → pr.PkSeed) :
    QueryImpl (Fxmss.Rom.spec pr M + S) (OracleComp (Fxmss.Rom.spec pr M + S))
  | .inl (.inl n) => liftM ((Fxmss.Rom.spec pr M + S).query (.inl (.inl n)))
  | .inl (.inr x) => liftM ((Fxmss.Rom.spec pr M + S).query (.inl (.inr (renRo pr M e x))))
  | .inr q => liftM ((Fxmss.Rom.spec pr M + S).query (.inr q))

/-- Relabel the seed of every `H_msg^sf` query, with an extra summand. -/
def renImplW {ι₂ ι₃ : Type} (S : OracleSpec ι₂) (T : OracleSpec ι₃) (e : pr.PkSeed → pr.PkSeed) :
    QueryImpl ((Fxmss.Rom.spec pr M + S) + T) (OracleComp ((Fxmss.Rom.spec pr M + S) + T))
  | .inl (.inl (.inl n)) => liftM (((Fxmss.Rom.spec pr M + S) + T).query (.inl (.inl (.inl n))))
  | .inl (.inl (.inr x)) =>
    liftM (((Fxmss.Rom.spec pr M + S) + T).query (.inl (.inl (.inr (renRo pr M e x)))))
  | .inl (.inr q) => liftM (((Fxmss.Rom.spec pr M + S) + T).query (.inl (.inr q)))
  | .inr q => liftM (((Fxmss.Rom.spec pr M + S) + T).query (.inr q))

/-- Relabelling commutes with `liftLeftWithTh`. -/
theorem simulateQ_renImplW_liftLeft {ι₂ : Type} (S : OracleSpec ι₂) (e : pr.PkSeed → pr.PkSeed)
    {α : Type} (oa : OracleComp (Fxmss.Rom.spec pr M + S) α) :
    simulateQ (renImplW pr M S (Slhdsa.thSpec pr) e) (liftLeftWithTh pr oa) =
      liftLeftWithTh pr (simulateQ (renImpl pr M S e) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [liftLeftWithTh]
  | query_bind t k ih =>
    simp only [liftLeftWithTh] at ih ⊢
    rcases t with (n | x) | q <;> simp [renImpl, renImplW, ih]

/-- A `ProbComp` lifted into the state monad of `A_F` makes no `H_msg^sf` query. -/
theorem simulateQ_renImpl_run_liftM {ι₂ : Type} (S : OracleSpec ι₂) (e : pr.PkSeed → pr.PkSeed)
    {σ α : Type} (pc : ProbComp α) (s : σ) :
    simulateQ (renImpl pr M S e)
        ((liftM pc : StateT σ (OracleComp (Fxmss.Rom.spec pr M + S)) α).run s) =
      (liftM pc : StateT σ (OracleComp (Fxmss.Rom.spec pr M + S)) α).run s := by
  change simulateQ _ (liftComp (liftComp (pc >>= fun a => pure (a, s))
      (unifSpec + (Fxmss.Rom.roSpec pr M + S))) (Fxmss.Rom.spec pr M + S)) =
    liftComp (liftComp (pc >>= fun a => pure (a, s)) (unifSpec + (Fxmss.Rom.roSpec pr M + S)))
      (Fxmss.Rom.spec pr M + S)
  generalize (pc >>= fun a => pure (a, s)) = pc'
  induction pc' using OracleComp.inductionOn with
  | pure x => simp only [liftComp_pure, simulateQ_pure]
  | query_bind t k ih =>
    simp only [liftComp_bind, simulateQ_bind, ih]
    congr 1

end Ren

/-! ## The handler of the lifted forger -/

section Lift

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- **The forger's oracles at two seeds**: `liftImpl pk₂` is `liftImpl pk₁` followed by the
relabelling `e` (`e pk₁ = pk₂`) of the seed in the `H_msg^sf` queries. -/
theorem liftImpl_ren {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    (e : Seed vp.params K Yt Dg MB → Seed vp.params K Yt Dg MB) (he : e pk₁ = pk₂)
    (t : (ISpec K Yt Dg MB yb Msg).Domain) :
    liftImpl K Yt Dg MB yb Msg pk₂ t =
      simulateQ (renImplW I (BMsg I Msg) (Notions.ShrincsScheme.signSpec Msg (Shrincs.Sig I))
        (Slhdsa.thSpec I) e) (liftImpl K Yt Dg MB yb Msg pk₁ t) := by
  rcases t with ((n | x) | q) | (q | x)
  · simp [liftImpl, renImplW]
  · simp [liftImpl, renImplW, renRo]; rw [he]
  · simp [liftImpl, renImplW]
  · simp [liftImpl, renImplW]
  · simp [liftImpl, h.2]

/-- The Stage-2 stateless signer reads the public seed only through `H_msg^sl` (by computation:
`Th` queries are answered from the precomputed table). -/
theorem slSignTable_seed (tbl : Adrs → Option Yt) {pk₁ pk₂ : Seed vp.params K Yt Dg MB}
    (h : SameVisible pk₁ pk₂) (pkSl : Yt) (u : SlSecAdrs vp → Yt) (m : List Byte) (R : Yt) :
    slSignTable I tbl pk₂ pkSl u m R =
      slSignTable I tbl pk₁ pkSl u m R := by
  obtain ⟨k, th, gr, hsl⟩ := pk₁
  obtain ⟨k', th', gr', hsl'⟩ := pk₂
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Lift

/-! ## The handler of `A_F` -/

section AF

variable {vp : ValidatedParams} (pr : Scheme.Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [DecidableEq pr.PkSeed]

/-- **`A_F`'s handler at two seeds**: on relabelled queries, the handler at `pk₂` is the handler at
`pk₁` followed by the relabelling, when the stateless signer agrees at the two seeds. -/
theorem implAFDet_ren
    (signFn : pr.PkSeed → pr.Y → List Byte → pr.Y → Stateless.Sig pr)
    (e : pr.PkSeed → pr.PkSeed) (S : Structure) (pk₁ pk₂ : pr.PkSeed) (pkSl pkSf : pr.Y)
    (hsign : ∀ a b c, signFn pk₂ a b c = signFn pk₁ a b c)
    (t : (WithThSpec pr (Shrincs.advSpec pr Msg)).Domain) (s : AFStEager pr Msg) :
    (simulateQ (liftStateThPassImpl pr (implAFDet pr Msg enc signFn ⟨S, pk₂, pkSl, pkSf⟩))
        (renImplW pr (BMsg pr Msg) (Notions.ShrincsScheme.signSpec Msg (Shrincs.Sig pr))
          (Slhdsa.thSpec pr) e t)).run s =
      simulateQ (renImplW pr (BMsg pr Msg)
          (Notions.FxmssScheme.signSpec (BMsg pr Msg) LeafId (Fxmss.Rom.Sig pr))
          (Slhdsa.thSpec pr) e)
        ((liftStateThPassImpl pr (implAFDet pr Msg enc signFn ⟨S, pk₁, pkSl, pkSf⟩) t).run s) := by
  rcases t with ((n | x) | q) | q
  · simp [renImplW, renImpl, liftStateThPassImpl, implAFDet, simulateQ_renImplW_liftLeft]
  · simp [renImplW, renImpl, liftStateThPassImpl, implAFDet, simulateQ_renImplW_liftLeft]
  · simp only [renImplW, liftStateThPassImpl, implAFDet, simulateQ_spec_query, StateT.run_mk,
      simulateQ_renImplW_liftLeft, QueryImpl.add_apply_inr]
    congr 1
    rcases q with ⟨m, _ | _⟩
    · simp only [signAFDet, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind]
      cases S.leafSelect s.ctr with
      | none => simp
      | some v => simp [renImpl]
    · simp only [signAFDet, slStepDet, hsign, StateT.run_bind, StateT.run_get, pure_bind,
        ↓reduceIte, simulateQ_bind, simulateQ_renImpl_run_liftM]
      simp
  · simp [renImplW, liftStateThPassImpl]

end AF

/-! ## The signing-phase handler and its cache -/

section Hyb

variable {P : Scheme.Params} (pr : Scheme.Primitives P) (M : Type)

/-- Relabel the seeds of the keys of the `H_msg^sf` cache of the signing-phase state. -/
def relabSt (e : pr.PkSeed → pr.PkSeed) (s : Fxmss.Rom.St pr M) : Fxmss.Rom.St pr M :=
  { s with cache := QueryCache.ofFn fun y => s.cache (renRo pr M e y) }

/-- Relabelling by an involution is an involution. -/
theorem renRo_renRo {e : pr.PkSeed → pr.PkSeed} (he : Function.Involutive e)
    (x : Fxmss.Rom.RoIn pr M) : renRo pr M e (renRo pr M e x) = x := by
  simp [renRo, he _]

/-- The completion of Remark 4.6 makes signing queries only. -/
theorem simulateQ_renImpl_completion (e : pr.PkSeed → pr.PkSeed) (m : M) (ids : List LeafId) :
    simulateQ (renImpl pr M (Notions.FxmssScheme.signSpec M LeafId (Fxmss.Rom.Sig pr)) e)
      (Fxmss.Rom.completion pr M m ids) = Fxmss.Rom.completion pr M m ids := by
  induction ids with
  | nil => simp [Fxmss.Rom.completion]
  | cons id ids ih => simp [Fxmss.Rom.completion, ih, renImpl]

variable [DecidableEq pr.Y] [SampleableType pr.Y] [DecidableEq pr.PkSeed]
  [SampleableType pr.Digest] [DecidableEq M]

omit [SampleableType pr.Y] [SampleableType pr.Digest] in
/-- Relabelling an involution commutes with inserting into the cache. -/
theorem relab_cacheQuery {e : pr.PkSeed → pr.PkSeed} (he : Function.Involutive e)
    (c : (Fxmss.Rom.roSpec pr M).QueryCache) (x : Fxmss.Rom.RoIn pr M) (d : pr.Digest) :
    (QueryCache.ofFn fun y => (c.cacheQuery x d) (renRo pr M e y) :
        (Fxmss.Rom.roSpec pr M).QueryCache) =
      (QueryCache.ofFn fun y => c (renRo pr M e y) : (Fxmss.Rom.roSpec pr M).QueryCache).cacheQuery
        (renRo pr M e x) d := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = renRo pr M e x
  · subst hy
    show (c.cacheQuery x d) (renRo pr M e (renRo pr M e x)) = _
    rw [renRo_renRo pr M he]
    simp
  · have hy' : renRo pr M e y ≠ x := fun h => hy (by rw [← h, renRo_renRo pr M he])
    simp [hy, hy']

omit [SampleableType pr.Y] in
/-- The lazily sampled `H_msg^sf` at a relabelled input, on the relabelled cache. -/
theorem roStep_ren (e : pr.PkSeed → pr.PkSeed) (he : Function.Involutive e)
    (x : Fxmss.Rom.RoIn pr M) (s : Fxmss.Rom.St pr M) :
    (Fxmss.Rom.roStep pr M (renRo pr M e x)).run (relabSt pr M e s) =
      Prod.map id (relabSt pr M e) <$> (Fxmss.Rom.roStep pr M x).run s := by
  have hc : (relabSt pr M e s).cache (renRo pr M e x) = s.cache x := by
    show s.cache (renRo pr M e (renRo pr M e x)) = _
    rw [renRo_renRo pr M he]
  simp only [Fxmss.Rom.roStep, StateT.run_mk, hc]
  cases s.cache x with
  | some d => simp
  | none =>
    simp only [Functor.map_map]
    congr 1
    funext d
    simp only [Prod.map, id, relabSt, relab_cacheQuery pr M he]

omit [SampleableType pr.Digest] in
/-- The signing oracle at `pk₂` on the relabelled cache (it programs `H_msg^sf` at the relabelled
input). -/
theorem signStep_ren (e : pr.PkSeed → pr.PkSeed) (he : Function.Involutive e) (S : Structure)
    (pk₁ pk₂ : pr.PkSeed) (pkSl pkSf : pr.Y) (hpk : e pk₁ = pk₂)
    (dig : LeafId → pr.Digest) (sig : LeafId → Option (Scheme.Fxmss.Sig pr))
    (q : M × LeafId) (s : Fxmss.Rom.St pr M) :
    (Fxmss.Rom.signStep pr M ⟨S, pk₂, pkSl, pkSf⟩ (fun id x => Fxmss.Rom.progStep pr M x (dig id))
        (fun id _ => sig id) q).run (relabSt pr M e s) =
      Prod.map id (relabSt pr M e) <$>
        (Fxmss.Rom.signStep pr M ⟨S, pk₁, pkSl, pkSf⟩
          (fun id x => Fxmss.Rom.progStep pr M x (dig id)) (fun id _ => sig id) q).run s := by
  have hu : (relabSt pr M e s).used = s.used := rfl
  by_cases h : q.2 ∈ Structure.leafIds P.hsf S ∧ q.2 ∉ s.used
  · subst hpk
    simp [Fxmss.Rom.signStep, Fxmss.Rom.progStep, hu, h]
    congr 1
    funext a
    simp only [relabSt, relab_cacheQuery pr M he]
    rfl
  · simp [Fxmss.Rom.signStep, h, relabSt]

/-- **The signing-phase handler at two seeds**: on relabelled queries and the relabelled state, the
handler at `pk₂` is the handler at `pk₁` with its state relabelled. -/
theorem implHybPre_ren (e : pr.PkSeed → pr.PkSeed) (he : Function.Involutive e) (S : Structure)
    (pk₁ pk₂ : pr.PkSeed) (pkSl pkSf : pr.Y) (hpk : e pk₁ = pk₂)
    (dig : LeafId → pr.Digest) (sig : LeafId → Option (Scheme.Fxmss.Sig pr))
    (t : (WithThSpec pr (Fxmss.Rom.fullSpec pr M)).Domain) (s : Fxmss.Rom.St pr M) :
    (simulateQ (liftStateThImpl pr (implHybPre pr M ⟨S, pk₂, pkSl, pkSf⟩ dig sig))
        (renImplW pr M (Notions.FxmssScheme.signSpec M LeafId (Fxmss.Rom.Sig pr))
          (Slhdsa.thSpec pr) e t)).run (relabSt pr M e s) =
      Prod.map id (relabSt pr M e) <$>
        (liftStateThImpl pr (implHybPre pr M ⟨S, pk₁, pkSl, pkSf⟩ dig sig) t).run s := by
  rcases t with ((n | x) | q) | q
  · simp [renImplW, liftStateThImpl, implHybPre, Fxmss.Rom.impl, liftProb]
  · simp only [renImplW, liftStateThImpl, implHybPre, Fxmss.Rom.impl, simulateQ_spec_query,
      StateT.run_mk, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    rw [roStep_ren pr M e he, liftProb, liftProb, simulateQ_map]
  · simp only [renImplW, liftStateThImpl, implHybPre, Fxmss.Rom.impl, simulateQ_spec_query,
      StateT.run_mk, QueryImpl.add_apply_inr]
    rw [signStep_ren pr M e he S pk₁ pk₂ pkSl pkSf hpk, liftProb, liftProb, simulateQ_map]
  · simp [renImplW, liftStateThImpl]

end Hyb

end SfObl

open SfObl

/-! ## The seven stateful Stage-2 programs -/

section Assembly

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- **The signing phase of `A_F` at two seeds** (`A_F` built from a lifted forger): the program at
`pk₂` is the program at `pk₁` with the seed of every `H_msg^sf` query relabelled. -/
theorem stage2ProgM_seed {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (u : SlSecAdrs vp → Yt) (pkSlA : Yt) (vt : Adrs → Option Yt)
    (e : Seed vp.params K Yt Dg MB → Seed vp.params K Yt Dg MB)
    {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂) (hpk : e pk₁ = pk₂)
    (st : A.State) (S : Structure) (pkSl pkSf : Yt) :
    stage2ProgM I (BMsg I Msg)
        (slKeygenS I)
        (BudgetedShrincsForger.toAFTable I (lift enc A) u pkSlA vt)
        st ⟨S, pk₂, pkSl, pkSf⟩ =
      simulateQ (renImplW I (BMsg I Msg)
          (Notions.FxmssScheme.signSpec (BMsg I Msg) LeafId
            (Fxmss.Rom.Sig I))
          (Slhdsa.thSpec I) e)
        (stage2ProgM I (BMsg I Msg)
          (slKeygenS I)
          (BudgetedShrincsForger.toAFTable I (lift enc A) u pkSlA vt)
          st ⟨S, pk₁, pkSl, pkSf⟩) := by
  simp only [stage2ProgM, BudgetedShrincsForger.toAFTable, lift, liftForgeM, Fxmss.Rom.Keys.toPK]
  rw [show pk₂.k = pk₁.k from h.1.symm,
    simulateQ_eq_simulateQ_ren _ _ _ (liftImpl_ren h e hpk),
    run_simulateQ_ren _ _ _ _ (fun t s => implAFDet_ren _ Msg enc _ e S pk₁ pk₂ pkSlA pkSf
      (fun a b c => slSignTable_seed (yb := yb) vt h a u b c) t s)]
  have hout : outOf I Msg ⟨S, pk₂, pkSlA, pkSf⟩ =
      outOf I Msg ⟨S, pk₁, pkSlA, pkSf⟩ := by
    funext m σ
    cases σ <;> rfl
  rw [hout, ← simulateQ_map, simulateQ_bind]
  refine bind_congr fun out => ?_
  subst hpk
  simp [simulateQ_renImplW_liftLeft, simulateQ_renImpl_completion, renImpl, renRo,
    Fxmss.Rom.roIn]

/-- **The Stage-2 program of a stateful reduction does not depend on the hidden tables**: for a
lifted forger, a state with empty structure-phase cache, and a post-processing that reads only the
forgery of the transcript, the programs at two seeds with the same visible part are equal. -/
theorem progM_seed_eq {S α : Type} {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (uOf : S → SlSecAdrs vp → Yt) (rOf : S → Yt) (vOf : S → Adrs → Option Yt)
    (tblOf : S → SfFullTable I)
    (dOf : (st : S) → Fxmss.Rom.Setup I
      (BMsg I Msg) A.State)
    (post : S → Option (Fxmss.Rom.Transcript I
      (BMsg I Msg) × Option (FxmssTrace I)) → α)
    (hpost : ∀ st K K' z s s' x,
      post st (some (Fxmss.Rom.Transcript.ofRun _ _ K (z, s), x)) =
        post st (some (Fxmss.Rom.Transcript.ofRun _ _ K' (z, s'), x)))
    (st : S) (hgood : (dOf st).cache = ∅) {pk₁ pk₂ : Seed vp.params K Yt Dg MB}
    (h : SameVisible pk₁ pk₂) :
    (stage2RunWithTrace_stage2Bound I
        (BMsg I Msg) (slKeygenS I)
        (fun st => BudgetedShrincsForger.toAFTable I (lift enc A)
          (uOf st) (rOf st) (vOf st)) tblOf dOf post).progM st pk₂ =
      (stage2RunWithTrace_stage2Bound I
        (BMsg I Msg) (slKeygenS I)
        (fun st => BudgetedShrincsForger.toAFTable I (lift enc A)
          (uOf st) (rOf st) (vOf st)) tblOf dOf post).progM st pk₁ := by
  simp only [stage2RunWithTrace_stage2Bound, Stage2ThBound.bindTh, stageHybPre_stage2Bound]
  by_cases hS : (dOf st).S.TreeValid vp.params.hsf
  · simp only [hS, not_true_eq_false, ↓reduceIte, slKeygenS, liftProb, simulateQ_pure, pure_bind,
      bind_assoc]
    set e := Equiv.swap pk₁ pk₂
    have he : Function.Involutive e := fun x => Equiv.swap_apply_self _ _ x
    rw [stage2ProgM_seed enc A (uOf st) (rOf st) (vOf st) e h (Equiv.swap_apply_left _ _)]
    have hinit : Fxmss.Rom.St.init I
        (BMsg I Msg) (dOf st).cache =
        relabSt _ _ e (Fxmss.Rom.St.init _ _ (dOf st).cache) := by
      rw [hgood]
      rfl
    conv_lhs => rw [hinit]
    rw [run_simulateQ_map _ _ _ _ (fun t s => implHybPre_ren _ _ e he _ pk₁ pk₂ _ _
      (Equiv.swap_apply_left _ _) _ _ t s), bind_map_left]
    refine bind_congr fun r => ?_
    rcases r with ⟨z, s⟩
    have h1 := hpost st ⟨(dOf st).S, pk₂, default, (tblOf st).pkSf⟩
      ⟨(dOf st).S, pk₁, default, (tblOf st).pkSf⟩ z (relabSt _ _ e s) s
    simp only [Fxmss.Rom.Transcript.ofRun] at h1
    rcases hσ : z.2.2.1.2 with _ | w
    · simp only [Fxmss.Rom.Transcript.ofRun, Prod.map, id, hσ, h1]
    · simp only [Fxmss.Rom.Transcript.ofRun, Prod.map, id, hσ, h1]
  · simp only [hS, not_false_eq_true, ↓reduceIte]

/-- `ThObliviousOn` for every Stage-2 program of the shape `stage2RunWithTrace_stage2Bound` over
`A_F` built from a lifted forger, on the states with empty structure-phase cache. -/
theorem thObliviousOn_stage2RunWithTrace {S α : Type} {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (uOf : S → SlSecAdrs vp → Yt) (rOf : S → Yt) (vOf : S → Adrs → Option Yt)
    (tblOf : S → SfFullTable I)
    (dOf : (st : S) → Fxmss.Rom.Setup I
      (BMsg I Msg) A.State)
    (post : S → Option (Fxmss.Rom.Transcript I
      (BMsg I Msg) × Option (FxmssTrace I)) → α)
    (hpost : ∀ st K K' z s s' x,
      post st (some (Fxmss.Rom.Transcript.ofRun _ _ K (z, s), x)) =
        post st (some (Fxmss.Rom.Transcript.ofRun _ _ K' (z, s'), x))) :
    ThObliviousOn K Yt Dg MB yb (fun st => (dOf st).cache = ∅)
      (stage2RunWithTrace_stage2Bound I
        (BMsg I Msg) (slKeygenS I)
        (fun st => BudgetedShrincsForger.toAFTable I (lift enc A)
          (uOf st) (rOf st) (vOf st)) tblOf dOf post).progM := by
  intro st hst pk₁ pk₂ h O
  rw [progM_seed_eq enc A uOf rOf vOf tblOf dOf post hpost st hst h]

/-- **The seven stateful Stage-2 programs of Theorem 4.1 are `Th`-oblivious** (Claim 4.15:
`B₂⁺` S-TCR(Prop), `B₃,γ⁺` SM-UD, `B₄⁺, B₆⁺, B₇⁺` SM-TCR, `B₅⁺` SM-PRE, `B₈⁺` SM-TCR-EXCL), for a
lifted ideal forger, on the states whose structure-phase `H_msg^sf` cache `st.1.1.cache` is
empty. -/
theorem thOblivious_stateful {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    let hb := theorem_4_1_stateful_stage2Bounds I Msg enc (lift enc A)
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.1.progM ∧
    (∀ γ, ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) (hb.2.1 γ).progM) ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.2.2.1.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.2.2.2.1.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.2.2.2.2.1.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.2.2.2.2.2.1.progM ∧
    ThObliviousOn K Yt Dg MB yb (fun st => st.1.1.cache = ∅) hb.2.2.2.2.2.2.progM :=
  ⟨thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl,
   fun _ => thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by
     cases x <;> rfl,
   thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl,
   thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl,
   thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl,
   thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl,
   thObliviousOn_stage2RunWithTrace enc A _ _ _ _ _ _ fun _ _ _ _ _ _ x => by cases x <;> rfl⟩

omit [Fintype Msg] [Nontrivial Msg] in
/-- **The structure-phase cache of a lifted forger is empty**: `chooseShape` of `lift enc A` makes
no `H_msg^sf` query, so every setup of the block games starts from the empty cache. -/
theorem setupHyb_lift_cache {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    {d : Fxmss.Rom.Setup I (BMsg I Msg)
      A.State}
    (hd : d ∈ support (Fxmss.Rom.setupHyb I
      (BMsg I Msg) (slKeygenS I)
      (AFAdv I Msg enc (lift enc A).toShrincsAdversary))) :
    d.cache = ∅ := by
  simp only [Fxmss.Rom.setupHyb, Fxmss.Rom.stage1, AFAdv, lift, liftComp_eq_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run] at hd
  simp at hd
  obtain ⟨_, hd⟩ := Set.mem_iUnion.1 hd
  obtain ⟨_, hd⟩ := Set.mem_iUnion.1 hd
  obtain ⟨_, hd⟩ := Set.mem_iUnion.1 hd
  obtain ⟨_, rfl⟩ := hd
  rfl

end Assembly

end ShrincsSecurity.Ideal

end
