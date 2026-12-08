module

public import ShrincsSecurity.Shrincs.CachedPRF
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.EvalDist.Measure

/-!
# A keyed function whose key is its table

`SHRINCS-Security-Analysis.pdf`, Definition 4.3 (PRF advantage) in the classical ideal model of
Assumption 4.1. In the ideal bundle (`Ideal/Primitives.lean`) the keys `SK.seed` and `SK.prf` are
uniformly random tables, and the keyed functions read them through encodings:
`PRF(PK.seed, SK.seed, ADRS) = SK.seed (k, encA ADRS)`, `PRF_msg(SK.prf, x) = SK.prf (encPrfMsg x)`.
The real oracle of the PRF experiment is then a uniformly random function of the *encoded* input,
the ideal oracle a lazily sampled random function of the input. They agree as long as the
distinguisher's queries are encoded injectively.

`prfAdvantage_eq_zero`: if the distinguisher consists of a coin-only prefix `p` followed by a
program `B' a` whose function queries all lie in a set on which the encoding is injective, its
advantage is `0`.

The proof couples the eager table with the lazy oracle (as in VCVio's lazy/eager lemma
`evalDist_simulateQ_randomOracle_run'_eq_tableExtending`): the answer function is the cache
overlaid on the table read through the encoding (`ext`), and a fresh query consumes one table cell
(`evalDist_bind_bind_update`), which no other query reads by injectivity.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace ShrincsSecurity.Ideal.PrfTable

open Shrincs.CachedPRF (PSpec Cache)

variable {D C R : Type}

/-- Every function query satisfies `G` (coins are unrestricted). -/
def FunQ (G : D → Prop) : ℕ ⊕ D → Prop
  | .inl _ => True
  | .inr d => G d

theorem allQ_map {ι : Type} {spec : OracleSpec ι} {P : ι → Prop} {α β : Type}
    {oa : OracleComp spec α} (f : α → β) (h : oa.AllQueriesSatisfy P) :
    (f <$> oa).AllQueriesSatisfy P := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

/-- The PRF with the single key `()` evaluating to `f`. -/
def constPRF (f : D → R) : PRFScheme Unit D R := ⟨pure (), fun _ => f⟩

/-- The handler answering the function oracle by `f` (the real handler of `constPRF f`). -/
def ansImpl (f : D → R) : QueryImpl (PSpec D R) ProbComp := (constPRF f).prfRealQueryImpl ()

theorem ansImpl_inl (f : D → R) (n : ℕ) :
    ansImpl f (.inl n) = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) := by
  rw [ansImpl, PRFScheme.prfRealQueryImpl, QueryImpl.passthrough_add, QueryImpl.add_apply_inl]
  rfl

theorem ansImpl_inr (f : D → R) (d : D) : ansImpl f (.inr d) = pure (f d) :=
  PRFScheme.prfRealQueryImpl_apply_inr _ _ _

/-- The answers of the real world before the query of a cached input: the cache overlaid on the
table read through the encoding. -/
def ext (e : D → C) (c : Cache D R) (t : C → R) : D → R := fun x => (c x).getD (t (e x))

/-- Two answer functions that agree on `G` give the same run of a program querying only `G`. -/
theorem simulateQ_ansImpl_congr {G : D → Prop} {f g : D → R} (hfg : ∀ x, G x → f x = g x)
    {α : Type} : ∀ (oa : OracleComp (PSpec D R) α), oa.AllQueriesSatisfy (FunQ G) →
      simulateQ (ansImpl f) oa = simulateQ (ansImpl g) oa := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _; simp
  | query_bind t k ih =>
    intro h
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query]
    rcases t with n | d
    · rw [ansImpl_inl, ansImpl_inl]
      exact bind_congr fun u => ih u (h.2 u)
    · rw [ansImpl_inr, ansImpl_inr, hfg d h.1]
      exact bind_congr fun u => ih u (h.2 u)

/-- The real handler is transparent on a lifted coin computation. -/
theorem simulateQ_ansImpl_liftM (f : D → R) {α : Type} (p : ProbComp α) :
    simulateQ (ansImpl f) (liftM p : OracleComp (PSpec D R) α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    have hq : (liftM (liftM (unifSpec.query n) : ProbComp _) : OracleComp (PSpec D R) _) =
        liftM ((PSpec D R).query (.inl n)) := rfl
    simp only [liftM_bind, simulateQ_bind, hq, simulateQ_spec_query, ansImpl_inl, ih]

variable [DecidableEq D] [SampleableType R]

/-- The ideal handler is transparent on a lifted coin computation. -/
theorem simulateQ_ideal_liftM_run {α : Type} (p : ProbComp α) (c : Cache D R) :
    (simulateQ (D →ₒ R).romImpl (liftM p : OracleComp (PSpec D R) α)).run c =
      (fun a => (a, c)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    have hq : (liftM (liftM (unifSpec.query n) : ProbComp _) : OracleComp (PSpec D R) _) =
        liftM ((PSpec D R).query (.inl n)) := rfl
    simp only [liftM_bind, simulateQ_bind, hq, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [Shrincs.CachedPRF.idealImpl_inl, bind_map_left]
    exact bind_congr fun u => ih u

variable [Fintype C] [DecidableEq C] [Fintype R] [SampleableType (C → R)]

/-- **Eager table through an injective encoding = lazy oracle**, from any cache whose inputs lie
in `G`, for a program whose function queries lie in `G`, when `e` is injective on `G`. -/
theorem table_evalDistEq_lazy (e : D → C) (G : D → Prop) (hinj : Set.InjOn e {x | G x}) {α : Type} :
    ∀ (oa : OracleComp (PSpec D R) α) (c : Cache D R), oa.AllQueriesSatisfy (FunQ G) →
      (∀ x v, c x = some v → G x) →
      (($ᵗ (C → R)) >>= fun t => simulateQ (ansImpl (ext e c t)) oa) =ᵈ
        (simulateQ (D →ₒ R).romImpl oa).run' c := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace R := ⊤
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c _ _
    refine EvalDistEq.of_evalDist_eq ?_
    simp
  | query_bind t k ih =>
    intro c h hc
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    rcases t with n | x
    · rw [Shrincs.CachedPRF.idealImpl_inl, bind_map_left]
      simp only [ansImpl_inl]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun u => ?_)
      have := ih u c (h.2 u) hc
      simpa only [StateT.run'_eq] using this
    · have hx : G x := h.1
      rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
      simp only [ansImpl_inr, pure_bind]
      rcases hcx : c x with _ | v
      · -- a fresh query: one table cell is consumed
        simp only [bind_assoc, pure_bind]
        have hR : 𝒟[$ᵗ R] = ProbabilityTheory.uniformOn Set.univ :=
          SampleableType.evalDist_uniformSample
        have hT : 𝒟[$ᵗ (C → R)] = ProbabilityTheory.uniformOn Set.univ :=
          SampleableType.evalDist_uniformSample
        have hstep : ∀ u t, simulateQ (ansImpl (ext e c (Function.update t (e x) u))) (k u) =
            simulateQ (ansImpl (ext e (c.cacheQuery x u) t)) (k u) := by
          intro u t
          refine simulateQ_ansImpl_congr (G := G) (fun y hy => ?_) _ (h.2 u)
          by_cases hyx : y = x
          · subst hyx; simp [ext, hcx]
          · rw [ext, ext, QueryCache.cacheQuery_of_ne _ _ hyx]
            rcases c y with _ | w
            · have hne : e y ≠ e x := fun he => hyx (hinj hy hx he)
              simp [Function.update_of_ne hne]
            · rfl
        have hL : (($ᵗ (C → R)) >>= fun t =>
            simulateQ (ansImpl (ext e c t)) (k (ext e c t x))) =ᵈ
            (($ᵗ R) >>= fun u => ($ᵗ (C → R)) >>= fun t =>
              simulateQ (ansImpl (ext e (c.cacheQuery x u) t)) (k u)) := by
          refine EvalDistEq.of_evalDist_eq ?_
          rw [← evalDist_bind_bind_update ($ᵗ R) ($ᵗ (C → R)) hR hT (e x)]
          refine congrArg _ (bind_congr fun u => bind_congr fun t => ?_)
          rw [← hstep u t]
          simp [ext, hcx]
        refine hL.trans (EvalDistEq.bind_right _ fun u => ?_)
        have := ih u (c.cacheQuery x u) (h.2 u) fun y w hy => by
          by_cases hyx : y = x
          · subst hyx; exact hx
          · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hy; exact hc y w hy
        simpa only [StateT.run'_eq] using this
      · simp only [pure_bind]
        have hv : ∀ t, ext e c t x = v := fun t => by simp [ext, hcx]
        simp only [hv]
        simpa only [StateT.run'_eq] using ih v c (h.2 v) hc

/-- **Eager table through an injective encoding = lazy oracle** from the empty cache. -/
theorem table_evalDistEq_lazy_empty (e : D → C) (G : D → Prop) (hinj : Set.InjOn e {x | G x})
    {α : Type} (oa : OracleComp (PSpec D R) α) (h : oa.AllQueriesSatisfy (FunQ G)) :
    (($ᵗ (C → R)) >>= fun t => simulateQ (ansImpl fun x => t (e x)) oa) =ᵈ
      (simulateQ (D →ₒ R).romImpl oa).run' ∅ :=
  table_evalDistEq_lazy e G hinj oa ∅ h (fun _ _ hv => by simp at hv)

/-- The real and ideal worlds of a distinguisher agree in distribution. -/
def IdealEq (e : D → C) (B : OracleComp (PSpec D R) Bool) : Prop :=
  (($ᵗ (C → R)) >>= fun t => simulateQ (ansImpl fun x => t (e x)) B) =ᵈ
    (simulateQ (D →ₒ R).romImpl B).run' ∅

theorem idealEq_of_allQ (e : D → C) (G : D → Prop) (hinj : Set.InjOn e {x | G x})
    {B : OracleComp (PSpec D R) Bool} (h : B.AllQueriesSatisfy (FunQ G)) : IdealEq e B :=
  table_evalDistEq_lazy_empty e G hinj B h

theorem idealEq_pure (e : D → C) (b : Bool) : IdealEq e (pure b : OracleComp (PSpec D R) Bool) :=
  idealEq_of_allQ e (fun _ => False) (fun _ h => h.elim) (allQueriesSatisfy_pure _ _)

omit [Fintype C] [DecidableEq C] [Fintype R] in
/-- A coin-only prefix keeps the two worlds equal. -/
theorem idealEq_liftM_bind (e : D → C) {α : Type} (p : ProbComp α)
    {B' : α → OracleComp (PSpec D R) Bool} (h : ∀ a ∈ support p, IdealEq e (B' a)) :
    IdealEq e ((liftM p : OracleComp (PSpec D R) α) >>= B') := by
  unfold IdealEq
  simp only [simulateQ_bind, simulateQ_ansImpl_liftM, StateT.run'_eq, StateT.run_bind,
    simulateQ_ideal_liftM_run, bind_map_left, map_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.of_evalDist_eq
    (evalDist_bind_congr_of_support _ _ _ fun a ha => ?_))
  have := h a ha
  unfold IdealEq at this
  simpa only [StateT.run'_eq] using this.evalDist_eq

omit [Fintype C] [DecidableEq C] [Fintype R] in
/-- **Advantage zero**: a PRF whose key carries a uniform table (`tab <$> keygen` is uniform)
and evaluates by reading that table through `e`, against a distinguisher whose two worlds
agree. -/
theorem prfAdvantage_eq_zero {Key : Type} (e : D → C) (prf : PRFScheme Key D R)
    (tab : Key → C → R) (hkey : (tab <$> prf.keygen) =ᵈ ($ᵗ (C → R)))
    (heval : ∀ k x, prf.eval k x = tab k (e x))
    {B : OracleComp (PSpec D R) Bool} (h : IdealEq e B) : prf.prfAdvantage B = 0 := by
  have hreal : prf.prfRealExperiment B =
      ((tab <$> prf.keygen) >>= fun t => simulateQ (ansImpl fun x => t (e x)) B) := by
    unfold PRFScheme.prfRealExperiment
    rw [bind_map_left]
    refine bind_congr fun k => ?_
    have hf : prf.eval k = fun x => tab k (e x) := funext (heval k)
    simp only [PRFScheme.prfRealQueryImpl, ansImpl, constPRF, hf]
  have hd : 𝒟[prf.prfRealExperiment B] = 𝒟[PRFScheme.prfIdealExperiment B] := by
    rw [hreal]
    exact ((EvalDistEq.bind_left hkey _).trans h).evalDist_eq
  rw [PRFScheme.prfAdvantage, hd, Measure.boolDist_self]

/-- The second component of a uniform pair is uniform. -/
theorem snd_uniformSample_prod {A T : Type} [SampleableType A] [SampleableType T] :
    (Prod.snd <$> ($ᵗ (A × T))) =ᵈ ($ᵗ T) := by
  let : MeasurableSpace T := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp

end ShrincsSecurity.Ideal.PrfTable

end
