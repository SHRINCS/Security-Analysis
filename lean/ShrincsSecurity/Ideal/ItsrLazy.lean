module

public import ShrincsSecurity.ITSR.Presample
public import ShrincsSecurity.Repro.Lazy
public import ShrincsSecurity.Fxmss.Lift

/-!
# The ITSR experiment with an eagerly sampled random oracle

`ITSR-Classical.pdf`, Definition 4: the experiment of `ShrincsSecurity.ITSR.Game` samples the
random oracle `H'` lazily. Over a finite domain this is the same as sampling the whole table
`G : K × M → D` up front and answering every direct query, every challenge and the final
verification query from `G` (`experiment_evalDistEq_eager`). The induction vehicle is
`run_evalDistEq_of_step`, a variant of `Repro.run'_evalDistEq_of_step` that keeps the final state;
the randomized state map completes the partial table with a uniform full table, and commutation
with a fresh point is the uniform-cell resampling `Repro.resample`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace ShrincsSecurity.Ideal

/-! ## Simulation through a randomized state map, keeping the state -/

section RunStep

variable {ι : Type} {spec : OracleSpec ι} {σL σE α : Type}

/-- **Simulation through a randomized state map** (state-keeping form of
`Repro.run'_evalDistEq_of_step`). -/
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
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, ← bind_pure_comp]
    exact EvalDistEq.refl _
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
      _ = _ := by rw [bind_assoc]

end RunStep

/-! ## The eager ITSR game -/

section Eager

variable {K M D : Type} [DecidableEq K] [DecidableEq M] [SampleableType K] [SampleableType D]

/-- The state of the eager game: the full table of `H'` and the challenge list. -/
abbrev EState (K M D : Type) : Type := (K × M → D) × List ((K × M) × D)

/-- **The eager ITSR oracles**: coins; a direct query reads the table; a challenge draws a
uniform key, reads the table and records the pair with its digest. -/
def eagerImpl : QueryImpl (ITSR.AdvSpec K M D) (StateT (EState K M D) ProbComp) :=
  Fxmss.unifFwd (EState K M D) +
    ((fun x => StateT.mk fun s => pure (s.1 x, s) :
        QueryImpl (ITSR.HashSpec K M D) (StateT (EState K M D) ProbComp)) +
      (fun m => StateT.mk fun s => ($ᵗ K : ProbComp K) >>= fun key =>
          pure ((key, s.1 (key, m)), (s.1, s.2 ++ [((key, m), s.1 (key, m))])) :
        QueryImpl (ITSR.ChalSpec K M D) (StateT (EState K M D) ProbComp)))

/-- The adversary's run followed by the verification query at its output. -/
def withVerifyQ (oa : OracleComp (ITSR.AdvSpec K M D) (K × M)) :
    OracleComp (ITSR.AdvSpec K M D) ((K × M) × D) := do
  let x ← oa
  let d ← (liftM ((ITSR.AdvSpec K M D).query (.inr (.inl x))) : OracleComp (ITSR.AdvSpec K M D) D)
  return (x, d)

variable [Fintype K] [Fintype M]

/-- Complete a partial table with a full table. -/
def fillWith (c : K × M → Option D) (g : K × M → D) : K × M → D := fun x => (c x).getD (g x)

/-- The randomized state map: complete the lazy table with a uniform full table. -/
noncomputable def fillState (s : ITSR.GameState K M D) : ProbComp (EState K M D) :=
  (fun g => (fillWith s.table g, s.challenges)) <$> ($ᵗ (K × M → D))

omit [SampleableType K] [SampleableType D] [Fintype K] [Fintype M] in
theorem fillWith_update_of_none (c : K × M → Option D) (g : K × M → D) {x : K × M}
    (hc : c x = none) (d : D) :
    fillWith c (Function.update g x d) = fillWith (Function.update c x (some d)) g := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [fillWith, hc]
  · simp [fillWith, hy]

omit [SampleableType K] [SampleableType D] [Fintype K] [Fintype M] in
theorem fillWith_update_self (c : K × M → Option D) (g : K × M → D) {x : K × M}
    (hc : c x = none) (d : D) : fillWith c (Function.update g x d) x = d := by
  simp [fillWith, hc]

omit [DecidableEq K] [DecidableEq M] [SampleableType K] [SampleableType D] [Fintype K]
  [Fintype M] in
theorem fillWith_of_some (c : K × M → Option D) (g : K × M → D) {x : K × M} {d : D}
    (hc : c x = some d) : fillWith c g x = d := by
  simp [fillWith, hc]

/-- The lazy cell at `x`, then the fill, is the fill (cell resampling). -/
theorem fresh_fill {β : Type} (s : ITSR.GameState K M D) {x : K × M} (hx : s.table x = none)
    (f : (K × M → D) → ProbComp β) :
    (($ᵗ D : ProbComp D) >>= fun d => ($ᵗ (K × M → D)) >>= fun g =>
        f (fillWith (Function.update s.table x (some d)) g)) =ᵈ
      (($ᵗ (K × M → D)) >>= fun g => f (fillWith s.table g)) := by
  refine EvalDistEq.trans ?_ (Repro.resample x (fun g => f (fillWith s.table g)))
  refine EvalDistEq.bind_right _ fun d => EvalDistEq.bind_right _ fun g => ?_
  rw [fillWith_update_of_none _ _ hx]

/-- **One step**: the lazy game and the eager game commute with the fill. -/
theorem eager_step (t : (ITSR.AdvSpec K M D).Domain) (s : ITSR.GameState K M D) :
    (fillState s >>= fun sE => (eagerImpl t).run sE) =ᵈ
      ((ITSR.gameImpl t).run s >>= fun z => (z.1, ·) <$> fillState z.2) := by
  rcases t with n | x | m
  · rw [ITSR.gameImpl_unif_run]
    simp only [fillState, eagerImpl, QueryImpl.add_apply_inl, 
      ← bind_pure_comp, bind_assoc, pure_bind]
    exact EvalDistEq.bind_bind_swap _ _ _
  · rw [ITSR.gameImpl_hash_run, ITSR.hashImpl_run]
    rcases hx : s.table x with _ | d
    · simp only [fillState, eagerImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, StateT.run_mk, bind_map_left, Functor.map_map,
        ]
      refine EvalDistEq.symm (EvalDistEq.trans ?_ (fresh_fill s hx fun G =>
        pure (G x, (G, s.challenges))))
      simp only [← bind_pure_comp]
      refine EvalDistEq.bind_right _ fun d => EvalDistEq.bind_right _ fun g => ?_
      rw [← fillWith_update_of_none _ _ hx, fillWith_update_self _ _ hx]
    · simp only [fillState, eagerImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, StateT.run_mk, bind_map_left, pure_bind,
        fillWith_of_some _ _ hx]
      simp only [← bind_pure_comp, bind_assoc, pure_bind]
      exact EvalDistEq.refl _
  · rw [ITSR.gameImpl_chal_run, ITSR.chalImpl_run]
    simp only [fillState, eagerImpl, QueryImpl.add_apply_inr, StateT.run_mk, bind_map_left, bind_assoc]
    refine EvalDistEq.trans (EvalDistEq.bind_bind_swap ($ᵗ (K × M → D) : ProbComp _)
      ($ᵗ K : ProbComp K) _) (EvalDistEq.bind_right _ fun key => ?_)
    unfold ITSR.chalAt
    rcases hx : s.table (key, m) with _ | d
    · simp only [← bind_pure_comp, bind_assoc, pure_bind]
      refine EvalDistEq.symm (EvalDistEq.trans ?_ (fresh_fill s hx fun G =>
        pure ((key, G (key, m)), (G, s.challenges ++ [((key, m), G (key, m))]))))
      refine EvalDistEq.bind_right _ fun d => EvalDistEq.bind_right _ fun g => ?_
      rw [← fillWith_update_of_none _ _ hx, fillWith_update_self _ _ hx]
    · simp only [pure_bind, ← bind_pure_comp, fillWith_of_some _ _ hx, bind_assoc]
      exact EvalDistEq.refl _

/-! ## The experiment -/

section Experiment

variable {ι : Type} [DecidableEq ι] {k t : ℕ} [SampleableType (ITSR.Digest ι k t)]

/-- The winning condition of Definition 4 read off the eager final state: the output pair is
not a challenge pair and its digest is covered by the challenge digests. -/
def eagerWins (z : ((K × M) × ITSR.Digest ι k t) × EState K M (ITSR.Digest ι k t)) : Bool :=
  decide (z.1.1 ∉ z.2.2.map Prod.fst ∧ ITSR.Covered (z.2.2.map Prod.snd).toFinset z.1.2)

/-- **The eager ITSR experiment**: a uniform full table, then the adversary and the
verification query against it. -/
noncomputable def eagerExperiment
    (oa : OracleComp (ITSR.AdvSpec K M (ITSR.Digest ι k t)) (K × M)) : ProbComp Bool := do
  let G ← $ᵗ (K × M → ITSR.Digest ι k t)
  let z ← (simulateQ eagerImpl (withVerifyQ oa)).run (G, [])
  return eagerWins z

/-- **Lazy equals eager**: the ITSR experiment with the lazily sampled oracle has the output
distribution of the eager experiment. -/
theorem experiment_evalDistEq_eager {q r : ℕ}
    (A : ITSR.Adversary K M (ITSR.Digest ι k t) q r) :
    ITSR.experiment A =ᵈ eagerExperiment A.run := by
  have h1 : ITSR.experiment A =
      ((simulateQ ITSR.gameImpl (withVerifyQ A.run)).run ITSR.GameState.init >>= fun z =>
        pure (decide (ITSR.Wins z.2 z.1.1 z.1.2))) := by
    simp only [ITSR.experiment, withVerifyQ, simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun z => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    simp
    rfl
  have h2 := run_evalDistEq_of_step ITSR.gameImpl eagerImpl fillState eager_step
    (withVerifyQ A.run) ITSR.GameState.init
  have h3 := EvalDistEq.map h2 eagerWins
  rw [h1]
  refine EvalDistEq.symm (EvalDistEq.trans ?_ (EvalDistEq.trans h3 ?_))
  · simp only [eagerExperiment, fillState, map_bind, bind_map_left]
    refine EvalDistEq.bind_right _ fun g => ?_
    have hfill : fillWith (ITSR.GameState.init : ITSR.GameState K M (ITSR.Digest ι k t)).table g =
        g := by funext x; rfl
    simp only [ITSR.GameState.init, ← bind_pure_comp]
    exact EvalDistEq.refl _
  · simp only [map_bind]
    refine EvalDistEq.bind_right _ fun z => ?_
    simp only [fillState, Functor.map_map]
    have hc : (fun a => eagerWins (z.1, fillWith z.2.table a, z.2.challenges)) =
        fun _ => decide (ITSR.Wins z.2 z.1.1 z.1.2) := by
      funext a; rfl
    rw [hc]
    exact EvalDistEq.map_const _ _

/-- The ITSR advantage is the success probability of the eager experiment. -/
theorem advantage_eq_eager {q r : ℕ} (A : ITSR.Adversary K M (ITSR.Digest ι k t) q r) :
    ITSR.advantage A = Pr{let b ← eagerExperiment A.run}[b = true] :=
  (experiment_evalDistEq_eager A).prEvent_eq _

end Experiment

end Eager

end ShrincsSecurity.Ideal

end
