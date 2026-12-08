module

public import ShrincsSecurity.Notions.Generic.CollectionLemma
public import ShrincsSecurity.Notions.Generic.ExclusiveTweaks
public import ShrincsSecurity.Ideal.Oblivious
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Common tools for the ideal-model collection games

`SHRINCS-Security-Analysis.pdf`, Assumption 4.1 (the named functions are independent uniformly
random functions), **Lemma 4.1** (collection queries are harmless, classical part) and the
classical rows of **Table 6**, applied to the collection reductions of **Theorem 4.1**.

## Eager tables and the hidden-slice games at a trivial parameter

The generic rows (`Notions/Generic/Rows/`, `Notions/Generic/ExclusiveTweaks.lean`) and Lemma 4.1
(`Notions/Generic/CollectionLemma.lean`) are stated for `HiddenSlice.game0`, where the hashed
function is a *lazily* sampled random oracle on `P × D` and `P` is a uniformly sampled public
parameter. In the ideal model (`Ideal/Primitives.lean`) the hashed function is a table `f : D → N`
that is part of the public seed and is sampled *eagerly*; the reductions' first stages never see
the seed, so the parameter of the generic games is trivial (`P = Unit`, `q₁ = 0`, and the terms
`q₁/|P|` and `2q₁/|P|` vanish).

* `eagerGame I A f`: Game 0 of Lemma C.9 at `P = Unit`, with every evaluation of the hashed
  function answered from the fixed table `f`.
* `game0_evalDistEq`: Game 0 at `P = Unit` is equal in distribution to `eagerGame` at a
  uniformly sampled table (lazy sampling, `run_evalDistEq_of_step`).

## The ideal bundle

* `prEvent_seed_le_th`, `prEvent_seed_le_gr`: the public seed `(k, Th, H_grind, H_msg^sl)` drawn
  with one hidden table innermost.
* `forge_evalDistEq`: by `ThObliviousOn`, the second stage at the true seed is its explicit
  program at a seed with replaced hidden tables, its `Th_λ` queries answered at the true seed.
* `stage2Th`, `simulateQ_roE_stage2Th`, `isQueryBoundP_stage2Th`: the second stage against the
  hidden `Th` table (its `Th`-member queries become evaluations of the hashed function at the
  encoded input `ThDom = Option AdrsCode × ListCode`, `H_grind` is answered from a fixed table).
* `collQ`, `stage1Th`, `collQ_run`, `isQueryBoundP_stage1Th`: the first stage against the hidden
  `Th` table (collection queries become generic collection queries at encoded inputs).
* `map_run_simulateQ_eq_of_inv` (state projection under an invariant),
  `prEvent_bind_le_add_bad` (identical until a bad draw), `uniform_map_equiv`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal.Games

open Notions.Generic HiddenSlice CollectionLemma

/-! ## Simulation through a randomized state map -/

section Simulation

variable {ι : Type} {spec : OracleSpec ι} {σL σE α : Type}

/-- **Simulation through a randomized state map, with the final state.** If drawing an eager state
from `κ sL` and taking one eager step is equal in distribution to taking one lazy step and then
drawing the eager state from `κ`, then the same holds for whole simulations. (The `run'` form is
`Repro.run'_evalDistEq_of_step`; the `run` form lets consecutive phases share the state.) -/
theorem run_evalDistEq_of_step
    (implL : QueryImpl spec (StateT σL ProbComp)) (implE : QueryImpl spec (StateT σE ProbComp))
    (κ : σL → ProbComp σE)
    (hstep : ∀ t sL, (κ sL >>= fun sE => (implE t).run sE) =ᵈ
      ((implL t).run sL >>= fun z => (z.1, ·) <$> κ z.2))
    (oa : OracleComp spec α) (sL : σL) :
    (κ sL >>= fun sE => (simulateQ implE oa).run sE) =ᵈ
      ((simulateQ implL oa).run sL >>= fun z => (z.1, ·) <$> κ z.2) := by
  induction oa using OracleComp.inductionOn generalizing sL with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    have e : ∀ (σ : Type) (impl : QueryImpl spec (StateT σ ProbComp)) (s : σ),
        (simulateQ impl (liftM (spec.query t) >>= k)).run s =
          (impl t).run s >>= fun z => (simulateQ impl (k z.1)).run z.2 := by
      intro σ impl s
      simp
    simp only [e]
    calc (κ sL >>= fun sE => (implE t).run sE >>= fun z => (simulateQ implE (k z.1)).run z.2)
        = ((κ sL >>= fun sE => (implE t).run sE) >>= fun z =>
            (simulateQ implE (k z.1)).run z.2) := by rw [bind_assoc]
      _ =ᵈ (((implL t).run sL >>= fun z => (z.1, ·) <$> κ z.2) >>= fun z =>
            (simulateQ implE (k z.1)).run z.2) := EvalDistEq.bind_left (hstep t sL) _
      _ = ((implL t).run sL >>= fun z => κ z.2 >>= fun sE =>
            (simulateQ implE (k z.1)).run sE) := by simp [bind_assoc, bind_map_left]
      _ =ᵈ ((implL t).run sL >>= fun z => (simulateQ implL (k z.1)).run z.2 >>= fun w =>
            (w.1, ·) <$> κ w.2) := EvalDistEq.bind_right _ fun z => ih z.1 z.2
      _ = _ := by simp [bind_assoc]

/-- A stateful handler that reads a fixed parameter `ρ` from its state and never changes it. -/
def readerImpl {ρ σ : Type} (impl : ρ → QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (ρ × σ) ProbComp) :=
  fun t => StateT.mk fun s => (fun z => (z.1, (s.1, z.2))) <$> (impl s.1 t).run s.2

theorem run_simulateQ_readerImpl {ρ σ : Type} (impl : ρ → QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec α) (r : ρ) (s : σ) :
    (simulateQ (readerImpl impl) oa).run (r, s) =
      (fun z => (z.1, (r, z.2))) <$> (simulateQ (impl r) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    simp only [readerImpl, StateT.run_mk, bind_map_left, ih]

/-- A stateless handler family read from the state. -/
def readerImpl₀ {ρ : Type} (impl : ρ → QueryImpl spec ProbComp) :
    QueryImpl spec (StateT ρ ProbComp) :=
  fun t => StateT.mk fun r => (·, r) <$> impl r t

theorem readerImpl₀_run {ρ : Type} (impl : ρ → QueryImpl spec ProbComp) (t : ι) (r : ρ) :
    (readerImpl₀ impl t).run r = (·, r) <$> impl r t := rfl

theorem readerImpl_run {ρ σ : Type} (impl : ρ → QueryImpl spec (StateT σ ProbComp)) (t : ι)
    (s : ρ × σ) :
    (readerImpl impl t).run s = (fun z => (z.1, (s.1, z.2))) <$> (impl s.1 t).run s.2 := rfl

theorem run_simulateQ_readerImpl₀ {ρ : Type} (impl : ρ → QueryImpl spec ProbComp)
    (oa : OracleComp spec α) (r : ρ) :
    (simulateQ (readerImpl₀ impl) oa).run r = (·, r) <$> simulateQ (impl r) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    simp only [readerImpl₀, StateT.run_mk, bind_map_left, ih]

/-- **State projection under an invariant**, for a computation whose queries all satisfy `Pq`:
the projection need only commute with the admitted steps from states satisfying an invariant that
these steps preserve. -/
theorem map_run_simulateQ_eq_of_inv {σ₁ σ₂ β : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₁ → σ₂) (Pq : ι → Prop) (inv : σ₁ → Prop)
    (hproj : ∀ t, Pq t → ∀ s, inv s →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (hinv : ∀ t, Pq t → ∀ s, inv s → ∀ y ∈ support ((impl₁ t).run s), inv y.2)
    (oa : OracleComp spec β) (hoa : oa.AllQueriesSatisfy Pq) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hoa
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [← hproj t hoa.1 s hs, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun x hx => by
        simpa using ih x.1 (hoa.2 x.1) x.2 (hinv t hoa.1 s hs x hx)

/-- A simulation whose every step makes no `q`-query makes no `q`-query. -/
theorem isQueryBoundP_simulateQ_zero {ι' : Type} {spec' : OracleSpec ι'} {q : ι' → Prop}
    [DecidablePred q] {impl : QueryImpl spec (OracleComp spec')}
    (h : ∀ t, (impl t).IsQueryBoundP q 0) (oa : OracleComp spec α) :
    (simulateQ impl oa).IsQueryBoundP q 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact isQueryBoundP_bind_zero _ _ (h t) ih

/-- **Identical until a bad draw**: if two continuations agree wherever the draw is not bad,
their events differ by at most the probability of a bad draw. -/
theorem prEvent_bind_le_add_bad {β : Type} (mx : ProbComp β) (f g : β → ProbComp Bool)
    (bad : β → Prop) (h : ∀ b, ¬ bad b → f b = g b) :
    Pr{let x ← (mx >>= f)}[x = true] ≤
      Pr{let x ← (mx >>= g)}[x = true] + Pr{let b ← mx}[bad b] := by
  classical
  let _ : MeasurableSpace β := ⊤
  have hbad : Pr{let b ← mx}[bad b] = Pr{let b ← (mx >>= fun b => pure b)}[bad b] := by
    rw [bind_pure]
  rw [hbad, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
    prEvent_bind_eq_lintegral_of_discrete, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun b => ?_
  by_cases hb : bad b
  · refine le_trans (prEvent_le_one _) ?_
    rw [prEvent_pure b bad]
    simp [hb]
  · rw [h b hb]
    exact le_self_add

/-- Two independent draws commute. -/
theorem coin_swap {β σL σE : Type} (q : ProbComp β) (κ : σL → ProbComp σE) (s : σL) :
    (κ s >>= fun e => (·, e) <$> q) =ᵈ
      ((q >>= fun u => pure (u, s)) >>= fun z => (z.1, ·) <$> κ z.2) := by
  simp only [bind_assoc, pure_bind]
  simp only [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_bind_swap _ _ _

end Simulation

/-! ## Uniform tables -/

section Tables

variable {D N : Type} [Fintype D] [DecidableEq D] [SampleableType N] [SampleableType (D → N)]

/-- **Uniform-cell resampling**: overwriting one cell of a uniform table with an independent
uniform value leaves the table uniform. -/
theorem resample (x : D) {β : Type} (f : (D → N) → ProbComp β) :
    (do let u ← ($ᵗ N); let g ← ($ᵗ (D → N)); f (Function.update g x u)) =ᵈ
      ($ᵗ (D → N) >>= f) := by
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace N := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample x f)

omit [Fintype D] [DecidableEq D] [SampleableType N] [SampleableType (D → N)] in
/-- A uniform draw transported along an equivalence is a uniform draw. -/
theorem uniform_map_equiv {α β : Type} [SampleableType α] [SampleableType β] (e : α ≃ β) :
    (e <$> ($ᵗ α)) =ᵈ ($ᵗ β) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample, ProbabilityTheory.uniformOn_univ_map_equiv]

/-- A partial table at the trivial parameter completed by a full table. -/
def fill (tbl : Table Unit D N) (g : D → N) : D → N := fun d => (tbl ((), d)).getD (g d)

omit [Fintype D] [DecidableEq D] [SampleableType N] [SampleableType (D → N)] in
@[simp] theorem fill_empty (g : D → N) : fill (fun _ => none) g = g := rfl

/-- The randomized state map: complete the lazy table by a uniform full table. -/
noncomputable def fillκ (tbl : Table Unit D N) : ProbComp (D → N) :=
  fill tbl <$> ($ᵗ (D → N))

/-- One lazy evaluation is one read of the completed table. -/
theorem lazy_step (tbl : Table Unit D N) (x : Unit × D) :
    (fillκ tbl >>= fun f => pure (f x.2, f)) =ᵈ
      (lazyStep ($ᵗ N) tbl x >>= fun z => (z.1, ·) <$> fillκ z.2) := by
  have hx : tbl ((), x.2) = tbl x := rfl
  unfold lazyStep fillκ
  cases h : tbl x with
  | some v =>
    have e1 : ∀ g, fill tbl g x.2 = v := fun g => by simp [fill, hx, h]
    simp only [pure_bind, bind_map_left, e1, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  | none =>
    simp only [bind_map_left, Functor.map_map]
    have key : ∀ u g, fill (Function.update tbl x (some u)) g =
        fill tbl (Function.update g x.2 u) := by
      intro u g
      funext d
      by_cases hd : d = x.2
      · subst hd; simp [fill, hx, h]
      · have : ((), d) ≠ x := fun e => hd (by rw [← e])
        simp [fill, hd, this]
    have hu : ∀ (u : N) g, fill tbl (Function.update g x.2 u) x.2 = u := by
      intro u g
      simp [fill, hx, h]
    have r := resample x.2 (fun h => (pure (fill tbl h x.2, fill tbl h) : ProbComp _))
    simp only [hu] at r
    simp only [key, map_eq_bind_pure_comp, Function.comp_def]
    exact r.symm

end Tables

/-! ## Game 0 at the trivial parameter, eagerly -/

section EagerGame

variable {D N : Type} [Fintype D] [DecidableEq D] [SampleableType N] [SampleableType (D → N)]
variable {ιI : Type} {ISpec : OracleSpec ιI} {σ α S : Type}

/-- Evaluations of the hashed function answered from a fixed table `f`, at the trivial
parameter. -/
def roE (f : D → N) : QueryImpl (unifSpec + ROSpec Unit D N) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun x => pure (f x.2) : QueryImpl (ROSpec Unit D N) ProbComp)

/-- The first stage of Game 0 with every evaluation answered from a fixed table `f`. -/
def phase1E (I : Interface D N ISpec σ α) (f : D → N) :
    QueryImpl (unifSpec + (ROSpec Unit D N + ISpec)) (StateT σ ProbComp) :=
  coinImpl σ + ((fun x => (pure (f x.2) : StateT σ ProbComp N) :
      QueryImpl (ROSpec Unit D N) (StateT σ ProbComp)) +
    (fun i => (StateT.mk fun s => simulateQ (fixedSliceImpl f) ((I.impl i).run s) :
      StateT σ ProbComp (ISpec.Range i)) : QueryImpl ISpec (StateT σ ProbComp)))

/-- **Game 0 of Lemma C.9 at the trivial parameter, on a fixed table** `f`: the first stage runs
against `Σ` on `f`, the second stage evaluates `f`, and `Φ` reads `f`. -/
def eagerGame {q : ℕ} (I : Interface D N ISpec σ α) (A : Adversary Unit D N ISpec S α q)
    (f : D → N) : ProbComp Bool := do
  let z ← (simulateQ (phase1E I f) A.A1).run I.init
  let w ← simulateQ (roE f) (A.A2 z.1 ())
  simulateQ (fixedSliceImpl f) (I.pred z.2 w)

theorem slice_step (t : ℕ ⊕ D) (tbl : Table Unit D N) :
    (fillκ tbl >>= fun f => (readerImpl₀ (fixedSliceImpl (D := D) (N := N)) t).run f) =ᵈ
      ((sliceImpl₀ (P := Unit) () t).run tbl >>= fun z => (z.1, ·) <$> fillκ z.2) := by
  rcases t with n | d
  · simp only [readerImpl₀_run]
    exact coin_swap (liftM (unifSpec.query n)) fillκ tbl
  · simp only [readerImpl₀_run]
    change _ =ᵈ (lazyStep ($ᵗ N) tbl ((), d) >>= _)
    refine EvalDistEq.trans ?_ (lazy_step tbl ((), d))
    simp [fixedSliceImpl]

theorem ro_step (t : ℕ ⊕ (Unit × D)) (tbl : Table Unit D N) :
    (fillκ tbl >>= fun f => (readerImpl₀ (roE (D := D) (N := N)) t).run f) =ᵈ
      ((roImpl₀ (P := Unit) t).run tbl >>= fun z => (z.1, ·) <$> fillκ z.2) := by
  rcases t with n | x
  · simp only [readerImpl₀_run]
    exact coin_swap (liftM (unifSpec.query n)) fillκ tbl
  · simp only [readerImpl₀_run]
    change _ =ᵈ (lazyStep ($ᵗ N) tbl x >>= _)
    refine EvalDistEq.trans ?_ (lazy_step tbl x)
    simp [roE]

/-- The randomized state map of the first stage. -/
noncomputable def fillκ₁ (st : Table Unit D N × σ) : ProbComp ((D → N) × σ) :=
  (fun f => (f, st.2)) <$> fillκ st.1

theorem phase1_step (I : Interface D N ISpec σ α) (t : ℕ ⊕ ((Unit × D) ⊕ ιI))
    (st : Table Unit D N × σ) :
    (fillκ₁ st >>= fun sE => (readerImpl (phase1E I) t).run sE) =ᵈ
      ((phase1₀ I () t).run st >>= fun z => (z.1, ·) <$> fillκ₁ z.2) := by
  rcases t with n | x | i
  · have e : ∀ sE : (D → N) × σ, (readerImpl (phase1E I) (.inl n)).run sE =
        (·, sE) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      intro sE
      simp [readerImpl_run, phase1E, coinImpl_run]
    simp only [e]
    exact coin_swap (liftM (unifSpec.query n)) fillκ₁ st
  · have e : ∀ sE : (D → N) × σ, (readerImpl (phase1E I) (.inr (.inl x))).run sE =
        pure (sE.1 x.2, sE) := by
      intro sE
      simp [readerImpl_run, phase1E]
    have h := EvalDistEq.map (lazy_step st.1 x) (Prod.map id (·, st.2))
    have e' : (phase1₀ I () (.inr (.inl x))).run st =
        (fun z => (z.1, (z.2, st.2))) <$> lazyStep ($ᵗ N) st.1 x := rfl
    simp only [e, e']
    convert h using 1 <;> simp [fillκ₁, map_bind, Functor.map_map]
  · have e : ∀ sE : (D → N) × σ, (readerImpl (phase1E I) (.inr (.inr i))).run sE =
        (fun z => (z.1, (sE.1, z.2))) <$> simulateQ (fixedSliceImpl sE.1) ((I.impl i).run sE.2) := by
      intro sE
      rfl
    have h := EvalDistEq.map (run_evalDistEq_of_step _ _ fillκ slice_step
      ((I.impl i).run st.2) st.1) (fun z => (z.1.1, (z.2, z.1.2)))
    have e' : (phase1₀ I () (.inr (.inr i))).run st =
        (fun z => (z.1.1, (z.2, z.1.2))) <$>
          (simulateQ (sliceImpl₀ ()) ((I.impl i).run st.2)).run st.1 := rfl
    simp only [e, e']
    convert h using 1 <;> simp [fillκ₁, map_bind, Functor.map_map, run_simulateQ_readerImpl₀]

theorem slice_tail (oa : OracleComp (unifSpec + SliceSpec D N) Bool) (tbl : Table Unit D N) :
    (fillκ tbl >>= fun f => simulateQ (fixedSliceImpl f) oa) =ᵈ
      ((simulateQ (sliceImpl₀ (P := Unit) ()) oa).run tbl >>= fun v => pure v.1) := by
  have h := EvalDistEq.map (run_evalDistEq_of_step _ _ fillκ slice_step oa tbl) Prod.fst
  simp only [run_simulateQ_readerImpl₀, map_bind, Functor.map_map, id_map'] at h
  refine h.trans (EvalDistEq.bind_right _ fun z => ?_)
  exact EvalDistEq.map_const _ _

theorem tail_evalDistEq {q : ℕ} (I : Interface D N ISpec σ α)
    (A : Adversary Unit D N ISpec S α q) (x : S) (s : σ) (tbl : Table Unit D N) :
    (fillκ tbl >>= fun f => simulateQ (roE f) (A.A2 x ()) >>= fun w =>
        simulateQ (fixedSliceImpl f) (I.pred s w)) =ᵈ
      ((simulateQ roImpl₀ (A.A2 x ())).run tbl >>= fun w =>
        (simulateQ (sliceImpl₀ ()) (I.pred s w.1)).run w.2 >>= fun v => pure v.1) := by
  have hR := run_evalDistEq_of_step _ _ fillκ ro_step (A.A2 x ()) tbl
  calc (fillκ tbl >>= fun f => simulateQ (roE f) (A.A2 x ()) >>= fun w =>
        simulateQ (fixedSliceImpl f) (I.pred s w))
      = (fillκ tbl >>= fun f => (simulateQ (readerImpl₀ roE) (A.A2 x ())).run f) >>= fun w =>
          simulateQ (fixedSliceImpl w.2) (I.pred s w.1) := by
        simp [run_simulateQ_readerImpl₀, bind_assoc, bind_map_left]
    _ =ᵈ ((simulateQ roImpl₀ (A.A2 x ())).run tbl >>= fun z => (z.1, ·) <$> fillκ z.2) >>=
          fun w => simulateQ (fixedSliceImpl w.2) (I.pred s w.1) := EvalDistEq.bind_left hR _
    _ = (simulateQ roImpl₀ (A.A2 x ())).run tbl >>= fun z => fillκ z.2 >>= fun f =>
          simulateQ (fixedSliceImpl f) (I.pred s z.1) := by
        simp [bind_assoc, bind_map_left]
    _ =ᵈ _ := EvalDistEq.bind_right _ fun z => slice_tail _ _

/-- **Lazy sampling for Game 0 at the trivial parameter**: Game 0 of Lemma C.9 with `P = Unit` is
equal in distribution to the game on a uniformly sampled full table. -/
theorem game0_evalDistEq {q : ℕ} (I : Interface D N ISpec σ α)
    (A : Adversary Unit D N ISpec S α q) :
    game0 I A =ᵈ ($ᵗ (D → N) >>= eagerGame I A) := by
  have h1 := run_evalDistEq_of_step _ _ fillκ₁ (phase1_step I) A.A1 (fun _ => none, I.init)
  let tailE : S × ((D → N) × σ) → ProbComp Bool := fun z =>
    simulateQ (roE z.2.1) (A.A2 z.1 ()) >>= fun w => simulateQ (fixedSliceImpl z.2.1) (I.pred z.2.2 w)
  calc game0 I A
      =ᵈ ((simulateQ (phase1₀ I ()) A.A1).run (fun _ => none, I.init) >>= fun z =>
          (simulateQ roImpl₀ (A.A2 z.1 ())).run z.2.1 >>= fun w =>
            (simulateQ (sliceImpl₀ ()) (I.pred z.2.2 w.1)).run w.2 >>= fun v => pure v.1) := by
        unfold game0
        exact EvalDistEq.bind_const ($ᵗ Unit) (do
          let z ← (simulateQ (phase1₀ I ()) A.A1).run (fun _ => none, I.init)
          let w ← (simulateQ roImpl₀ (A.A2 z.1 ())).run z.2.1
          let v ← (simulateQ (sliceImpl₀ ()) (I.pred z.2.2 w.1)).run w.2
          pure v.1)
    _ =ᵈ ((simulateQ (phase1₀ I ()) A.A1).run (fun _ => none, I.init) >>= fun z =>
          fillκ z.2.1 >>= fun f => tailE (z.1, (f, z.2.2))) :=
        EvalDistEq.bind_right _ fun z => (tail_evalDistEq I A z.1 z.2.2 z.2.1).symm
    _ = (((simulateQ (phase1₀ I ()) A.A1).run (fun _ => none, I.init) >>= fun z =>
          (z.1, ·) <$> fillκ₁ z.2) >>= tailE) := by
        simp [fillκ₁, bind_assoc, bind_map_left]
    _ =ᵈ ((fillκ₁ (fun _ => none, I.init) >>= fun sE =>
          (simulateQ (readerImpl (phase1E I)) A.A1).run sE) >>= tailE) :=
        EvalDistEq.bind_left h1.symm _
    _ = ($ᵗ (D → N) >>= eagerGame I A) := by
        simp [fillκ₁, fillκ, bind_assoc, bind_map_left, run_simulateQ_readerImpl, tailE]
        rfl

end EagerGame

/-! ## The ideal bundle: seeds, members, translations -/

section Ideal

open Scheme Complexity TweakableHash
open SLHDSA (Adrs Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The domain of the `Th` table: encoded addresses and encoded messages. -/
abbrev ThDom (P : Params) (Yt : Type) : Type := Option AdrsCode × ListCode Yt (thLen P)

/-- A uniform pair is a uniform first component followed by an independent uniform second. -/
theorem uniformSample_prod_eq (A B : Type) [SampleableType A] [SampleableType B] :
    ($ᵗ (A × B) : ProbComp (A × B)) =
      (do let a ← ($ᵗ A); let b ← ($ᵗ B); pure (a, b)) := by
  change (·, ·) <$> ($ᵗ A) <*> ($ᵗ B) = _
  simp [seq_eq_bind_map, map_eq_bind_pure_comp]

omit [Fintype K] [DecidableEq K] [Inhabited Yt] [DecidableEq Dg] [Inhabited Dg] in
/-- The public seed sampled with the `Th` table innermost. -/
theorem prEvent_seed_le_th (F : Seed vp.params K Yt Dg MB → ProbComp Bool) {ε : ℝ≥0∞}
    (h : ∀ k gr hsl, Pr{let b ← ($ᵗ (ThTab vp.params Yt) >>= fun th => F (k, th, gr, hsl))}[
      b = true] ≤ ε) :
    Pr{let b ← ($ᵗ (Seed vp.params K Yt Dg MB) >>= F)}[b = true] ≤ ε := by
  have e : ($ᵗ (Seed vp.params K Yt Dg MB) >>= F) =
      ($ᵗ (K × ThTab vp.params Yt × GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>=
        fun x => F x) := rfl
  rw [e, uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k => ?_
  rw [uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  have hswap := EvalDistEq.bind_bind_swap ($ᵗ (ThTab vp.params Yt))
    ($ᵗ (GrTab vp.params Yt Dg × HslTab vp.params Yt MB)) (fun th r => F (k, th, r))
  rw [hswap.prEvent_eq]
  exact prEvent_bind_le_of_forall_le _ _ _ fun r => h k r.1 r.2

omit [Fintype K] [DecidableEq K] [Inhabited Yt] [DecidableEq Dg] [Inhabited Dg] in
/-- The public seed sampled with the `H_grind` table innermost. -/
theorem prEvent_seed_le_gr (F : Seed vp.params K Yt Dg MB → ProbComp Bool) {ε : ℝ≥0∞}
    (h : ∀ k th hsl, Pr{let b ← ($ᵗ (GrTab vp.params Yt Dg) >>= fun gr => F (k, th, gr, hsl))}[
      b = true] ≤ ε) :
    Pr{let b ← ($ᵗ (Seed vp.params K Yt Dg MB) >>= F)}[b = true] ≤ ε := by
  have e : ($ᵗ (Seed vp.params K Yt Dg MB) >>= F) =
      ($ᵗ (K × ThTab vp.params Yt × GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>=
        fun x => F x) := rfl
  rw [e, uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k => ?_
  rw [uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun th => ?_
  rw [uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  have hswap := EvalDistEq.bind_bind_swap ($ᵗ (GrTab vp.params Yt Dg))
    ($ᵗ (HslTab vp.params Yt MB)) (fun gr hsl => F (k, th, gr, hsl))
  rw [hswap.prEvent_eq]
  exact prEvent_bind_le_of_forall_le _ _ _ fun hsl => h k th hsl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
/-- **Stage 2 at a seed with replaced hidden tables**: by `ThObliviousOn`, the second stage at
`pk` is its explicit program at any seed `pk'` with the same visible part, with the `Th_λ`
queries answered at `pk`. -/
theorem forge_evalDistEq {St Out : Type} {forge : St → Seed vp.params K Yt Dg MB → ProbComp Out}
    {q : ℕ} (hb : Stage2ThBound I forge q) {Good : St → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM) {st : St} (hst : Good st)
    {pk pk' : Seed vp.params K Yt Dg MB} (hvis : SameVisible pk pk') :
    forge st pk =ᵈ simulateQ (stage2ThImpl I pk) (hb.progM st pk') := by
  rw [← hb.simulate_eq st pk]
  exact hob st hst pk pk' hvis _

/-! ### Members of `Th_λ` read from the `Th` table -/

/-- The message of a `Th`-member of the collection as a list (`[]` for `H_grind`, which does not
read the `Th` table). -/
def thList : (i : Primitives.Member) → (I).MemberMsg i → List Yt
  | .F, x => [x]
  | .H, x => [x.1, x.2]
  | .thK, v => v.toList
  | .thLsl, v => v.toList
  | .thLsf, v => v.toList
  | .grind, _ => []

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
theorem memberEval_of_ne_grind (i : Primitives.Member) (hi : i ≠ .grind)
    (pk : Seed vp.params K Yt Dg MB) (a : Adrs) (x : (I).MemberMsg i) :
    (I).memberEval i pk a x = pk.th (encA a, encL (thLen vp.params) (thList i x)) := by
  cases i <;> first | exact absurd rfl hi | rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
theorem memberEval_grind (pk : Seed vp.params K Yt Dg MB) (a : Adrs)
    (x : (I).MemberMsg .grind) :
    (I).memberEval .grind pk a x = patchG vp.params K Yt Dg MB yb pk.gr (encA a, x.1) x.2 := rfl

/-! ### Second stage with the `Th` table hidden -/

/-- **Stage-2 queries against the hidden `Th` table**: coins are forwarded, every query to a
`Th`-member becomes one evaluation of the hashed function at its encoded input, and `H_grind`
queries are answered from the fixed table `gr` (read through the patch). -/
noncomputable def stage2Th (gr : GrTab vp.params Yt Dg) :
    QueryImpl (Stage2ThSpec I) (OracleComp (unifSpec + ROSpec Unit (ThDom vp.params Yt) Yt))
  | .inl n => liftM ((unifSpec + ROSpec Unit (ThDom vp.params Yt) Yt).query (.inl n))
  | .inr ⟨.grind, a, x⟩ => pure (patchG vp.params K Yt Dg MB yb gr (encA a, x.1) x.2)
  | .inr ⟨i, a, x⟩ => liftM ((unifSpec + ROSpec Unit (ThDom vp.params Yt) Yt).query
      (.inr ((), (encA a, encL (thLen vp.params) (thList i x)))))

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Fintype Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
/-- Answering the translated second stage from the table `th` is answering the original second
stage at the seed `(k, th, gr, hsl)`. -/
theorem simulateQ_roE_stage2Th {α : Type} (k : K) (th : ThTab vp.params Yt)
    (gr : GrTab vp.params Yt Dg) (hsl : HslTab vp.params Yt MB)
    (oa : OracleComp (Stage2ThSpec I) α) :
    simulateQ (roE th) (simulateQ (stage2Th gr) oa) =
      simulateQ (stage2ThImpl I ((k, th, gr, hsl) : Seed vp.params K Yt Dg MB)) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | ⟨i, a, x⟩
  · simp [stage2Th, roE, stage2ThImpl]
  · cases i <;> simp [stage2Th, roE, stage2ThImpl, Slhdsa.thRealImpl, thList] <;> rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Fintype Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
/-- The translated second stage makes at most as many evaluations as the original makes
`Th_λ` queries. -/
theorem isQueryBoundP_stage2Th {α : Type} (gr : GrTab vp.params Yt Dg)
    {oa : OracleComp (Stage2ThSpec I) α} {q : ℕ} (h : oa.IsQueryBoundP (IsThQuery I) q) :
    (simulateQ (stage2Th gr) oa).IsQueryBoundP
      (Notions.Generic.SmTcrExcl.IsRO₂Query Unit (Option AdrsCode) (ListCode Yt (thLen vp.params))) q := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | ⟨i, a, x⟩
    · exact absurd ht (by simp [IsThQuery])
    · cases i <;> simp [stage2Th, isQueryBoundP_query_iff]
  · rcases t with n | q'
    · simp [stage2Th, isQueryBoundP_query_iff, Notions.Generic.SmTcrExcl.IsRO₂Query]
    · exact absurd trivial ht

/-! ### First stage with the `Th` table hidden -/

/-- The oracles of a first stage of the generic collection games at the trivial parameter, on
encoded tweaks and messages, with challenge oracle `cs`. -/
abbrev GSpec {ιc : Type} (P : Params) (Yt : Type) (cs : OracleSpec ιc) :=
  CSpec Unit (Option AdrsCode) (ListCode Yt (thLen P)) Yt cs

/-- One query of the generic collection oracle at an encoded tweak and message. -/
def collQuery {ιc : Type} {cs : OracleSpec ιc} (x : ThDom vp.params Yt) :
    OracleComp (GSpec vp.params Yt cs) (Option Yt) :=
  liftM ((GSpec vp.params Yt cs).query (.inr (.inr (.inr x))))

/-- **Collection queries against the hidden `Th` table**: a query to the attacked member (index
`none`, messages listed by `toList`) or to a `Th`-member becomes one query of the generic
collection oracle at its encoded input; an `H_grind` query reserves its tweak through a dummy
collection query and is answered from the fixed table `gr` (read through the patch). -/
noncomputable def collQ {M : Type} (toList : M → List Yt)
    (th : TweakableHash (Seed vp.params K Yt Dg MB) Adrs M Yt) (gr : GrTab vp.params Yt Dg)
    {ιc : Type} (cs : OracleSpec ιc) :
    QueryImpl (collectionSpec (TweakableHashCollection.cons th (I).collection))
      (OracleComp (GSpec vp.params Yt cs))
  | ⟨none, a, m⟩ => collQuery (encA a, encL (thLen vp.params) (toList m))
  | ⟨some .grind, a, x⟩ =>
      Option.map (fun _ => patchG vp.params K Yt Dg MB yb gr (encA a, x.1) x.2) <$>
        collQuery (encA a, encL (thLen vp.params) [])
  | ⟨some i, a, x⟩ => collQuery (encA a, encL (thLen vp.params) (thList i x))

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
/-- A translated collection query on the generic collection experiment with the eager table. -/
theorem collQ_run {M : Type} (toList : M → List Yt)
    (th : TweakableHash (Seed vp.params K Yt Dg MB) Adrs M Yt)
    (heval : ∀ pk a m, th.eval pk a m = pk.th (encA a, encL (thLen vp.params) (toList m)))
    (pk : Seed vp.params K Yt Dg MB) {ιc σ α : Type} {cs : OracleSpec ιc}
    (Iface : Interface (ThDom vp.params Yt) Yt cs σ α) (R : Reservation cs σ (Option AdrsCode))
    (q : (collectionSpec (TweakableHashCollection.cons th (I).collection)).Domain)
    (st : σ × List (Option AdrsCode)) :
    (simulateQ (phase1E (collInterface Iface R) pk.th) (collQ toList th pk.gr cs q)).run st =
      if R.res st.1 (encA q.2.1) then pure (none, st) else
        pure (some ((TweakableHashCollection.cons th (I).collection).eval q.1 pk q.2.1 q.2.2),
          (st.1, encA q.2.1 :: st.2)) := by
  rcases q with ⟨_ | i, a, x⟩
  · simp only [collQ, collQuery, phase1E, collInterface, collEval, fixedSliceImpl]
    simp
    rw [heval pk a x]
  · cases i <;> simp [collQ, collQuery, phase1E, collInterface, collEval, fixedSliceImpl] <;>
      first | rfl | (split_ifs <;> rfl)

/-- **The first stage against the hidden `Th` table**: coins forwarded, challenge queries
translated by `chal`, collection queries by `collQ`. -/
noncomputable def stage1Th {M : Type} (toList : M → List Yt)
    (th : TweakableHash (Seed vp.params K Yt Dg MB) Adrs M Yt) (gr : GrTab vp.params Yt Dg)
    {ιc ιc' : Type} {cs : OracleSpec ιc} {cs' : OracleSpec ιc'}
    (chal : QueryImpl cs (OracleComp (GSpec vp.params Yt cs'))) :
    QueryImpl (unifSpec + (cs + collectionSpec (TweakableHashCollection.cons th (I).collection)))
      (OracleComp (GSpec vp.params Yt cs'))
  | .inl n => liftM ((GSpec vp.params Yt cs').query (.inl n))
  | .inr (.inl d) => chal d
  | .inr (.inr q) => collQ toList th gr cs' q

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Fintype Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
/-- The translated first stage makes no direct evaluation of the hashed function, if the
translated challenges make none. -/
theorem isQueryBoundP_stage1Th {M : Type} (toList : M → List Yt)
    (th : TweakableHash (Seed vp.params K Yt Dg MB) Adrs M Yt) (gr : GrTab vp.params Yt Dg)
    {ιc ιc' : Type} {cs : OracleSpec ιc} {cs' : OracleSpec ιc'}
    (chal : QueryImpl cs (OracleComp (GSpec vp.params Yt cs')))
    (hchal : ∀ d, (chal d).IsQueryBoundP (IsROQuery Unit (ThDom vp.params Yt)) 0)
    {β : Type} (oa : OracleComp (unifSpec + (cs + collectionSpec
      (TweakableHashCollection.cons th (I).collection))) β) :
    (simulateQ (stage1Th toList th gr chal) oa).IsQueryBoundP
      (IsROQuery Unit (ThDom vp.params Yt)) 0 := by
  refine isQueryBoundP_simulateQ_zero (fun t => ?_) oa
  rcases t with n | d | ⟨_ | i, a, x⟩
  · simp [stage1Th, isQueryBoundP_query_iff, IsROQuery]
  · exact hchal d
  · simp [stage1Th, collQ, collQuery, isQueryBoundP_query_iff, IsROQuery]
  · cases i <;> simp [stage1Th, collQ, collQuery, isQueryBoundP_query_iff, IsROQuery,
      isQueryBoundP_map_iff]

end Ideal

end ShrincsSecurity.Ideal.Games

end
