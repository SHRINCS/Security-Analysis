module

public import ShrincsSecurity.Ideal.Oblivious
public import ShrincsSecurity.Complexity.Slhdsa

/-!
# Seed relabelling through the stateless Stage-2 simulators

`SHRINCS-Security-Analysis.pdf`, Claim 4.16 (the ten stateless summands of Theorem 4.3 for a
SHRINCS forger, at `ξ̃_sl ≤ ξ + V_sl`) read in the classical ideal model of Section 6.3.

The Stage-2 program of every stateless collection reduction built from a lifted ideal forger
(`Ideal/Forger.lean`) runs three handler layers at the game seed `pk`:

1. `liftImpl pk` answers the forger: it inserts `pk` into the inputs of `H_msg^sf` and reads
   `H_msg^sl` from `pk`;
2. `Shrincs.slSimImpl … pk …` simulates the stateful branch, keeping a lazily sampled `H_msg^sf`
   cache keyed by inputs that contain `pk` (programmed at `roIn R pk PK.sf id M`);
3. `Slhdsa.slSignImpl pk …` answers stateless signing queries and logs `(R, (pk, PK.sl, M))`
   for the ITSR term.

For two seeds `pk₁, pk₂` that agree on the visible part and the `H_msg^sl` table
(`SameVisible`), the transposition `swapSeed pk₁ pk₂` of the seed space relabels every layer:

* `liftForgeM_swap`: the forger's program at `pk₂` is the program at `pk₁` with its `H_msg^sf`
  inputs relabelled (`swapQ`), since `H_msg^sl` answers agree;
* `runM_lift_swap`: through `slSimImpl`, the relabelled program run from the relabelled cache
  (`swapSim`) is the original run with its cache relabelled; from an empty Stage-1 cache the
  post-PRF adversary is *the same program* at both seeds (its output never reads the cache);
* `runSign_swap`: the signing run at `pk₂` is the run at `pk₁` with its ITSR log relabelled
  (`swapSign`).

Every equality is exact (no distributional step): all randomness is drawn by forwarded queries.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Bytes Byte)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-! ## The transposition of two seeds -/

open Classical in
/-- The transposition exchanging the seeds `pk₁` and `pk₂`. -/
noncomputable def swapSeed (pk₁ pk₂ p : Seed vp.params K Yt Dg MB) : Seed vp.params K Yt Dg MB :=
  if p = pk₁ then pk₂ else if p = pk₂ then pk₁ else p

omit [Inhabited Yt] [Inhabited Dg] in
/-- The transposition sends `pk₁` to `pk₂`. -/
theorem swapSeed_left (pk₁ pk₂ : Seed vp.params K Yt Dg MB) : swapSeed pk₁ pk₂ pk₁ = pk₂ := by
  simp [swapSeed]

omit [Inhabited Yt] [Inhabited Dg] in
/-- The transposition is an involution. -/
theorem swapSeed_swapSeed (pk₁ pk₂ p : Seed vp.params K Yt Dg MB) :
    swapSeed pk₁ pk₂ (swapSeed pk₁ pk₂ p) = p := by
  unfold swapSeed
  by_cases h1 : p = pk₁
  · subst h1; by_cases h2 : p = pk₂ <;> simp [h2]
  · by_cases h2 : p = pk₂
    · subst h2; simp
    · simp [h1, h2]

omit [Inhabited Yt] [Inhabited Dg] in
/-- The transposition preserves the `H_msg^sl` table when `pk₁, pk₂` share it. -/
theorem hsl_swapSeed {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    (p : Seed vp.params K Yt Dg MB) : (swapSeed pk₁ pk₂ p).hsl = p.hsl := by
  unfold swapSeed
  split_ifs with h1 h2
  · subst h1; exact h.2.symm
  · subst h2; exact h.2
  · rfl

/-- `H_msg^sl` is invariant under the transposition. -/
theorem hmsgSl_swapSeed {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    (p : Seed vp.params K Yt Dg MB) (r a : Yt) (m : List Byte) :
    (I).HmsgSl r (swapSeed pk₁ pk₂ p) a m = (I).HmsgSl r p a m := by
  show (swapSeed pk₁ pk₂ p).hsl _ = p.hsl _
  rw [hsl_swapSeed h]

/-- `H_msg^sl` agrees at two seeds with the same `H_msg^sl` table. -/
theorem hmsgSl_eq {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    (r a : Yt) (m : List Byte) : (I).HmsgSl r pk₁ a m = (I).HmsgSl r pk₂ a m := by
  show pk₁.hsl _ = pk₂.hsl _
  rw [h.2]

/-! ## Layer 1: the lifted forger -/

section Layer1

variable (Msg : Type)

/-- The `H_msg^sf` input with its seed transposed. -/
noncomputable def swapKey (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (x : Fxmss.Rom.RoIn I (BMsg I Msg)) : Fxmss.Rom.RoIn I (BMsg I Msg) :=
  (x.1, (swapSeed pk₁ pk₂ x.2.1, x.2.2))

/-- Relabelling `H_msg^sf` inputs is an involution. -/
theorem swapKey_swapKey (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (x : Fxmss.Rom.RoIn I (BMsg I Msg)) :
    swapKey Msg pk₁ pk₂ (swapKey Msg pk₁ pk₂ x) = x := by
  simp [swapKey, swapSeed_swapSeed]

/-- Relabel the `H_msg^sf` queries of a program of `WithThSpec I (advSpec I Msg)`. -/
noncomputable def swapQ (pk₁ pk₂ : Seed vp.params K Yt Dg MB) :
    QueryImpl (WithThSpec I (Shrincs.advSpec I Msg))
      (OracleComp (WithThSpec I (Shrincs.advSpec I Msg)))
  | .inl (.inl (.inr x)) =>
    liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query (.inl (.inl (.inr (swapKey Msg pk₁ pk₂ x)))))
  | t => liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query t)

variable {Msg}

/-- **Layer 1.** The lifted forger at `pk₂` is the lifted forger at `pk₁` with its `H_msg^sf`
inputs relabelled. -/
theorem liftForgeM_swap {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) (st : A.State) (S : Structure)
    (a b : Yt) :
    liftForgeM K Yt Dg MB yb Msg A st S (pk₂, a, b) =
      simulateQ (swapQ Msg pk₁ pk₂) (liftForgeM K Yt Dg MB yb Msg A st S (pk₁, a, b)) := by
  unfold liftForgeM
  dsimp only
  rw [← h.1]
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) _).symm
  rcases t with ((n | x) | q) | (q | x)
  · simp [liftImpl, swapQ]
  · simp only [liftImpl, swapQ, swapKey, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rw [swapSeed_left]
  · simp [liftImpl, swapQ]
  · simp [liftImpl, swapQ]
  · simp only [liftImpl, simulateQ_pure]
    exact congrArg pure (hmsgSl_eq (yb := yb) h _ _ _)

end Layer1

/-! ## Layer 2: the stateful-branch simulator `slSimImpl` -/

section Layer2

variable [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

variable (Msg) in
/-- An `H_msg^sf` cache with its keys relabelled. -/
noncomputable def swapCache (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (c : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache) : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache :=
  QueryCache.ofFn fun x => c (swapKey Msg pk₁ pk₂ x)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Fintype Msg]
  [DecidableEq Msg] [Nontrivial Msg] in
/-- Reading a relabelled cache. -/
theorem swapCache_apply (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (c : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache) (x : Fxmss.Rom.RoIn I (BMsg I Msg)) :
    swapCache Msg pk₁ pk₂ c x = c (swapKey Msg pk₁ pk₂ x) := rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Fintype Msg]
  [DecidableEq Msg] [Nontrivial Msg] in
/-- The empty cache is invariant under relabelling. -/
theorem swapCache_empty (pk₁ pk₂ : Seed vp.params K Yt Dg MB) :
    swapCache Msg pk₁ pk₂ (∅ : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache) = ∅ := rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Fintype Msg]
  [DecidableEq Msg] [Nontrivial Msg] in
/-- Relabelling commutes with caching an answer. -/
theorem swapCache_cacheQuery {_ : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg))}
    (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (c : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache) (x : Fxmss.Rom.RoIn I (BMsg I Msg))
    (v : Dg) :
    swapCache Msg pk₁ pk₂ (c.cacheQuery x v) =
      (swapCache Msg pk₁ pk₂ c).cacheQuery (swapKey Msg pk₁ pk₂ x) v := by
  ext y
  by_cases hy : y = swapKey Msg pk₁ pk₂ x
  · subst hy
    rw [swapCache_apply, swapKey_swapKey, QueryCache.cacheQuery_self,
      QueryCache.cacheQuery_self]
  · have hy' : swapKey Msg pk₁ pk₂ y ≠ x := fun h => hy (by rw [← h, swapKey_swapKey])
    rw [QueryCache.cacheQuery_of_ne _ _ hy, swapCache_apply, swapCache_apply,
      QueryCache.cacheQuery_of_ne _ _ hy']

variable (Msg) in
/-- The simulator state with the keys of its `H_msg^sf` cache relabelled. -/
noncomputable def swapSim (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (s : SlSimSt I Msg) :
    SlSimSt I Msg :=
  { s with roCache := swapCache Msg pk₁ pk₂ s.roCache }

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Fintype Msg]
  [DecidableEq Msg] [Nontrivial Msg] in
/-- The programmed `H_msg^sf` input at `pk₁` is relabelled to the one at `pk₂`. -/
theorem swapKey_roIn (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (R pkSf : Yt) (id : LeafId)
    (M : BMsg I Msg) :
    swapKey Msg pk₁ pk₂ (Fxmss.Rom.roIn I (BMsg I Msg) R pk₁ pkSf id M) =
      Fxmss.Rom.roIn I (BMsg I Msg) R pk₂ pkSf id M := by
  simp only [swapKey, Fxmss.Rom.roIn, swapSeed_left]

omit [Fintype K] [SampleableType K] [DecidableEq Dg] [Fintype Msg] [Nontrivial Msg] in
/-- `slSimImpl` on an `H_msg^sf` query, relabelled. -/
theorem slSimImpl_ro_swap {State : Type} (d : Fxmss.Rom.Setup I (BMsg I Msg) State)
    (sf : Slhdsa.SfPrecomp I) (pkSl : Yt) (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (x : Fxmss.Rom.RoIn I (BMsg I Msg)) (s : SlSimSt I Msg) :
    Prod.map id (swapSim Msg pk₁ pk₂) <$> (slSimImpl I Msg enc d sf pk₁ pkSl (.inl (.inr x))).run s =
      (slSimImpl I Msg enc d sf pk₂ pkSl (.inl (.inr (swapKey Msg pk₁ pk₂ x)))).run
        (swapSim Msg pk₁ pk₂ s) := by
  simp only [slSimImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, StateT.run_mk]
  have hc : (swapSim Msg pk₁ pk₂ s).roCache.toFn (swapKey Msg pk₁ pk₂ x) = s.roCache.toFn x := by
    change s.roCache (swapKey Msg pk₁ pk₂ (swapKey Msg pk₁ pk₂ x)) = _
    rw [swapKey_swapKey]
  rw [hc]
  cases s.roCache.toFn x with
  | some dig => simp
  | none =>
    simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun dig => ?_)
    simp only [Prod.map_apply, id_eq, swapSim]
    exact congrArg (fun c => (dig, ({ roCache := c, used := s.used, ctr := s.ctr, log := s.log } :
      SlSimSt I Msg))) (swapCache_cacheQuery pk₁ pk₂ s.roCache x dig)

omit [Fintype K] [SampleableType K] [DecidableEq Dg] [Fintype Msg] [Nontrivial Msg] in
/-- `slSimImpl` on a coin query, relabelled. -/
theorem slSimImpl_unif_swap {State : Type} (d : Fxmss.Rom.Setup I (BMsg I Msg) State)
    (sf : Slhdsa.SfPrecomp I) (pkSl : Yt) (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (n : ℕ) (s : SlSimSt I Msg) :
    Prod.map id (swapSim Msg pk₁ pk₂) <$> (slSimImpl I Msg enc d sf pk₁ pkSl (.inl (.inl n))).run s =
      (slSimImpl I Msg enc d sf pk₂ pkSl (.inl (.inl n))).run (swapSim Msg pk₁ pk₂ s) := by
  simp only [slSimImpl, QueryImpl.add_apply_inl, StateT.run_monadLift]
  simp

omit [Fintype K] [SampleableType K] [DecidableEq Dg] [Fintype Msg] [Nontrivial Msg] in
/-- `slSimImpl` on a signing query, relabelled: the stateful branch programs the cache at
`roIn R pk PK.sf id M`, the stateless branch forwards the query. -/
theorem slSimImpl_sign_swap {State : Type} (d : Fxmss.Rom.Setup I (BMsg I Msg) State)
    (sf : Slhdsa.SfPrecomp I) (pkSl : Yt) (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (q : Msg × Bool) (s : SlSimSt I Msg) :
    Prod.map id (swapSim Msg pk₁ pk₂) <$> (slSimImpl I Msg enc d sf pk₁ pkSl (.inr q)).run s =
      (slSimImpl I Msg enc d sf pk₂ pkSl (.inr q)).run (swapSim Msg pk₁ pk₂ s) := by
  rcases q with ⟨m, b⟩
  unfold slSimImpl
  simp only [QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : (swapSim Msg pk₁ pk₂ s).ctr = s.ctr := rfl
    have hu : (swapSim Msg pk₁ pk₂ s).used = s.used := rfl
    rw [hc, hu]
    rcases d.S.leafSelect s.ctr with _ | v
    · simp [swapSim]
    · dsimp only
      split_ifs
      · simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure,
          pure_bind, map_bind, bind_assoc, map_pure]
        refine bind_congr fun R => ?_
        simp only [Prod.map_apply, id_eq, swapSim]
        rw [swapCache_cacheQuery, swapKey_roIn]
      · simp [swapSim]
  · simp [swapSim]

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] in
/-- `liftLeftWithTh` commutes with `map`. -/
theorem map_liftLeftWithTh {ι : Type} {spec : OracleSpec ι} {α β : Type} (f : α → β)
    (oa : OracleComp spec α) :
    f <$> liftLeftWithTh I oa = liftLeftWithTh I (f <$> oa) := by
  unfold liftLeftWithTh
  rw [simulateQ_map]

omit [Fintype K] [SampleableType K] [DecidableEq Dg] [Fintype Msg] [Nontrivial Msg] in
/-- One step of the pass-through simulator, relabelled. -/
theorem passStep_swap {State : Type} (d : Fxmss.Rom.Setup I (BMsg I Msg) State)
    (sf : Slhdsa.SfPrecomp I) (pkSl : Yt) (pk₁ pk₂ : Seed vp.params K Yt Dg MB)
    (t : (WithThSpec I (Shrincs.advSpec I Msg)).Domain) (s : SlSimSt I Msg) :
    Prod.map id (swapSim Msg pk₁ pk₂) <$>
        (liftStateThPassImpl I (slSimImpl I Msg enc d sf pk₁ pkSl) t).run s =
      ((liftStateThPassImpl I (slSimImpl I Msg enc d sf pk₂ pkSl) ∘ₛ swapQ Msg pk₁ pk₂) t).run
        (swapSim Msg pk₁ pk₂ s) := by
  rcases t with ((n | x) | q) | q
  · simp only [QueryImpl.apply_compose, swapQ, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, liftStateThPassImpl, StateT.run_mk, map_liftLeftWithTh]
    rw [slSimImpl_unif_swap]
  · simp only [QueryImpl.apply_compose, swapQ, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, liftStateThPassImpl, StateT.run_mk, map_liftLeftWithTh]
    exact congrArg (liftLeftWithTh I) (slSimImpl_ro_swap enc d sf pkSl pk₁ pk₂ x s)
  · simp only [QueryImpl.apply_compose, swapQ, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, liftStateThPassImpl, StateT.run_mk, map_liftLeftWithTh]
    rw [slSimImpl_sign_swap]
  · simp only [QueryImpl.apply_compose, swapQ, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, liftStateThPassImpl, StateT.run_mk, Functor.map_map]
    rfl

/-- **Layer 2. The post-PRF stateless adversary of a lifted forger does not depend on the hidden
tables**: with an empty Stage-1 `H_msg^sf` cache, its explicit-`Th_λ` program is the same at two seeds
that agree on the visible part and the `H_msg^sl` table. -/
theorem runM_lift_swap {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Fxmss.Rom.Setup I (BMsg I Msg) A.State) (hd : d.cache = ∅) (sf : Slhdsa.SfPrecomp I)
    (pkSl : Yt) {pk₁ pk₂ : Seed vp.params K Yt Dg MB} (h : SameVisible pk₁ pk₂) :
    (lift enc A).toPostPrf.runM d sf pk₁ pkSl = (lift enc A).toPostPrf.runM d sf pk₂ pkSl := by
  simp only [BudgetedShrincsForger.toPostPrf]
  by_cases hS : d.S.TreeValid vp.params.hsf
  · simp only [hS, not_true_eq_false, ↓reduceIte]
    change (do
        let o ← (simulateQ (liftStateThPassImpl I (slSimImpl I Msg enc d sf pk₁ pkSl))
          (liftForgeM K Yt Dg MB yb Msg A d.st d.S (pk₁, pkSl, sf.pkSf))).run ⟨d.cache, [], 0, []⟩
        _) = (do
        let o ← (simulateQ (liftStateThPassImpl I (slSimImpl I Msg enc d sf pk₂ pkSl))
          (liftForgeM K Yt Dg MB yb Msg A d.st d.S (pk₂, pkSl, sf.pkSf))).run ⟨d.cache, [], 0, []⟩
        _)
    rw [liftForgeM_swap h, ← QueryImpl.simulateQ_compose]
    have hs₀ : (⟨d.cache, [], 0, []⟩ : SlSimSt I Msg) =
        swapSim Msg pk₁ pk₂ ⟨d.cache, [], 0, []⟩ := by
      simp only [swapSim, hd, swapCache_empty]
    rw [hs₀, ← map_run_simulateQ_eq_of_query_map_eq _ _ _ (passStep_swap enc d sf pkSl pk₁ pk₂),
      bind_map_left, ← hs₀]
    rfl
  · simp only [hS, not_false_eq_true, ↓reduceIte]

end Layer2

/-! ## Layer 3: the stateless signing oracle `slSignImpl` -/

section Layer3

variable [Fintype K] [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg]

/-- The signing-oracle state with the seeds of its `ITSR` log transposed. -/
noncomputable def swapSign (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (s : Slhdsa.SlSignSt I) :
    Slhdsa.SlSignSt I :=
  { s with itLog := s.itLog.map fun e => (e.1, (swapSeed pk₁ pk₂ e.2.1, e.2.2)) }

omit [Fintype K] [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] in
/-- `liftProb` commutes with `map`. -/
theorem map_liftProb {α β : Type} (f : α → β) (oa : ProbComp α) :
    f <$> liftProb I oa = liftProb I (f <$> oa) := by
  unfold liftProb
  rw [simulateQ_map]

omit [Fintype K] [DecidableEq K] [Fintype Dg] [DecidableEq Dg] [Fintype Yt] in
/-- One stateless signing query (`Slhdsa.slSignImpl`, unfolded). -/
theorem slSignImpl_run_inr (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt)
    (signFn : List Byte → Yt → Stateless.Sig I) (m : List Byte) (s : Slhdsa.SlSignSt I) :
    (Slhdsa.slSignImpl I pk pkSl signFn (.inr m)).run s = (do
      let optRand ← $ᵗ Yt
      match s.rnd (optRand, m) with
      | some R => pure (signFn m R, { s with log := s.log ++ [m] })
      | none =>
          let R ← $ᵗ Yt
          pure (signFn m R, {
            log := s.log ++ [m]
            rnd := s.rnd.cacheQuery (optRand, m) R
            itLog := s.itLog ++ [(R, (pk, pkSl, m))]
          })) := by
  dsimp only [Slhdsa.slSignImpl, HAdd.hAdd, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_get, bind_assoc,
    pure_bind]
  refine bind_congr fun optRand => ?_
  cases s.rnd (optRand, m) with
  | some R => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | none => simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]

omit [Fintype K] [DecidableEq K] [Fintype Dg] [DecidableEq Dg] [Fintype Yt] in
/-- One stateless signing query, relabelled: the ITSR log entry carries the seed. -/
theorem slSignImpl_swap (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (pkSl : Yt)
    (f : List Byte → Yt → Stateless.Sig I) (q : ℕ ⊕ List Byte) (s : Slhdsa.SlSignSt I) :
    Prod.map id (swapSign pk₁ pk₂) <$> (Slhdsa.slSignImpl I pk₁ pkSl f q).run s =
      (Slhdsa.slSignImpl I pk₂ pkSl f q).run (swapSign pk₁ pk₂ s) := by
  rcases q with n | m
  · change Prod.map id (swapSign pk₁ pk₂) <$>
        (StateT.lift (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n))).run s =
      (StateT.lift (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n))).run (swapSign pk₁ pk₂ s)
    simp [StateT.run_lift]
  · rw [slSignImpl_run_inr, slSignImpl_run_inr, map_bind]
    refine bind_congr fun optRand => ?_
    have hr : (swapSign pk₁ pk₂ s).rnd = s.rnd := rfl
    rw [hr]
    cases s.rnd (optRand, m) with
    | some R => simp [swapSign]
    | none =>
      simp only [map_bind, map_pure]
      refine bind_congr fun R => ?_
      simp [swapSign, swapSeed_left]

omit [Fintype K] [DecidableEq K] [Fintype Dg] [DecidableEq Dg] [Fintype Yt] in
/-- One step of `liftStateThImpl (slSignImpl …)`, relabelled. -/
theorem liftStateThSign_swap (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (pkSl : Yt)
    (f : List Byte → Yt → Stateless.Sig I) (t : (WithThSpec I (Slhdsa.SlAdvSpec I)).Domain)
    (s : Slhdsa.SlSignSt I) :
    Prod.map id (swapSign pk₁ pk₂) <$>
        (liftStateThImpl I (Slhdsa.slSignImpl I pk₁ pkSl f) t).run s =
      (liftStateThImpl I (Slhdsa.slSignImpl I pk₂ pkSl f) t).run (swapSign pk₁ pk₂ s) := by
  rcases t with q | q
  · simp only [liftStateThImpl, StateT.run_mk, map_liftProb]
    rw [slSignImpl_swap]
  · simp only [liftStateThImpl, StateT.run_mk, Functor.map_map]
    rfl

omit [Fintype K] [DecidableEq K] [Fintype Dg] [DecidableEq Dg] [Fintype Yt] in
/-- The stateless signing run at `pk₂` is the run at `pk₁` with its `ITSR` log relabelled. -/
theorem runSign_swap (pk₁ pk₂ : Seed vp.params K Yt Dg MB) (pkSl : Yt)
    (f : List Byte → Yt → Stateless.Sig I) {α : Type}
    (Z : OracleComp (WithThSpec I (Slhdsa.SlAdvSpec I)) α) :
    (simulateQ (liftStateThImpl I (Slhdsa.slSignImpl I pk₂ pkSl f)) Z).run (Slhdsa.SlSignSt.init I) =
      Prod.map id (swapSign pk₁ pk₂) <$>
        (simulateQ (liftStateThImpl I (Slhdsa.slSignImpl I pk₁ pkSl f)) Z).run
          (Slhdsa.SlSignSt.init I) := by
  rw [map_run_simulateQ_eq_of_query_map_eq _ _ _ (liftStateThSign_swap pk₁ pk₂ pkSl f)]
  rfl

end Layer3

end ShrincsSecurity.Ideal

end
