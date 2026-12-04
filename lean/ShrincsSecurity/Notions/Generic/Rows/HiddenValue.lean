module

public import ShrincsSecurity.Notions.Generic.ExclusiveTweaks
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.EvalDist.Monad.UniformTable

/-!
# Hidden uniform values

Generic lemmas behind the classical rows PRF, SM-UD and SM-PRE of **Table 6** (main paper, p. 77).

* `HiddenValue.evalDist_presample`: a stateful game that draws a fresh uniform `m ←$ M` at a
  tweak `T` and never draws at `T` again (the refusal guard of Definitions 4.5 and 4.6, p. 34–35)
  is distributed as the game that reads `u T` from one uniform function `u : T → M` drawn up
  front.
* `HiddenValue.prEvent_simulateQ_run_le_of_potential`: the per-query hazard bound with a potential,
  `Pr[bad] ≤ Φ(s₀) + q·ε`, where a step may also raise the bad event at an uncharged query if it
  pays from the potential.
* `HiddenValue.prEvent_uniformFun_apply_eq`: a coordinate of a uniform function is uniform.
* `HiddenValue.prEvent_realImpl_le_add_and_ge`: VCVio's hidden-seed coupling
  (`SecretEncoding`, real game against ideal game), in two-sided form for an event of the output.
* `HiddenValue.run_simulateQ_realImpl_lift` and `HiddenValue.run_simulateQ_idealImpl_lift`: a
  program without derivation queries runs in the real and in the ideal hidden-seed game as in the
  random-oracle model, and the ideal game leaves its derivation table untouched.

## Challenges on hidden messages

For `Th : P × T × M → N` (`SmTcrExcl.ROSpec`), the challenge oracle of Definitions 4.5 and 4.6
refuses (`Refused`) once `p` tweaks are challenged or the tweak was challenged before, and
otherwise records the tweak (with its answer, through `mk`). `freshChal` is its `b = 0` form, which
draws a fresh hidden message `m ←$ M` and evaluates `Th(P, T, m)` on the shared random oracle;
`derProg` is a two-stage game in the derivation world, where the hidden value of an admitted tweak
is a derivation query, and `tweakEnc` reads that derivation at `(P, T, u T)`.

* `HiddenValue.evalDist_real_eq`: the game with fresh hidden messages is distributed as the real
  hidden-seed game of `derProg` for presampled messages `u : T → M` (`[Fintype T]`).
* `HiddenValue.prEvent_derProg_le_add_and_ge`: the real and ideal hidden-seed games of `derProg`
  output any event with probabilities within `(q₁ + q₂)/|M|`, where `q₁` and `q₂` bound the
  evaluations of `Th` by the two stages.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace HiddenValue

/-! ## Presampling a function that is read once per coordinate -/

section Presample

variable {ι : Type} {spec : OracleSpec ι} {σ T M : Type} [DecidableEq T]

/-- `v` on the coordinates of `S`, `u` elsewhere. -/
def mix (S : Finset T) (v u : T → M) : T → M := fun x => if x ∈ S then v x else u x

theorem mix_empty (v u : T → M) : mix (∅ : Finset T) v u = u := by
  funext x
  simp [mix]

theorem mix_update {S : Finset T} {c : T} (hc : c ∉ S) (v u : T → M) (m : M) :
    mix S v (Function.update u c m) = mix (insert c S) (Function.update v c m) u := by
  funext x
  by_cases hx : x = c
  · subst hx
    simp [mix, hc]
  · by_cases hxS : x ∈ S <;> simp [mix, hx, hxS]

/-- One step of the presampling argument. Either the step reads the fresh coordinate `c` of the
function, which the fresh game draws uniformly, and marks `c` as used; or it does not read the
function and keeps the used set. -/
def PresampleStep (impl : (T → M) → QueryImpl spec (StateT σ ProbComp))
    (implF : QueryImpl spec (StateT σ ProbComp)) (used : σ → Finset T) [SampleableType M]
    (t : ι) (s : σ) : Prop :=
  (∃ c ∉ used s, ∃ K : M → ProbComp (spec.Range t × σ),
      (∀ w, (impl w t).run s = K (w c)) ∧ (implF t).run s = ($ᵗ M) >>= K ∧
        ∀ m, ∀ z ∈ support (K m), used z.2 = insert c (used s)) ∨
    ((∀ w, (impl w t).run s = (implF t).run s) ∧
      ∀ z ∈ support ((implF t).run s), used z.2 = used s)

variable [Fintype T] [SampleableType M]

/-- **Presampling.** If every step of `impl u` either reads `u` at a coordinate that is not yet
used, exactly where `implF` draws a fresh uniform value, and marks it used, or does not read `u`
at all, then running `impl` with `u` uniform (overwritten by `v` on the used coordinates) is
distributed as running `implF`. -/
theorem evalDist_presample (impl : (T → M) → QueryImpl spec (StateT σ ProbComp))
    (implF : QueryImpl spec (StateT σ ProbComp)) (used : σ → Finset T)
    (hstep : ∀ t s, PresampleStep impl implF used t s) {α : Type}
    [MeasurableSpace (α × σ)] (oa : OracleComp spec α) (s : σ) (v : T → M) :
    𝒟[do let u ← $ᵗ (T → M); (simulateQ (impl (mix (used s) v u)) oa).run s] =
      𝒟[(simulateQ implF oa).run s] := by
  let _ : MeasurableSpace M := ⊤
  induction oa using OracleComp.inductionOn generalizing s v with
  | pure x => simp
  | query_bind t k ih =>
    simp only [run_simulateQ_query_bind]
    rcases hstep t s with ⟨c, hc, K, himpl, hF, hused⟩ | ⟨himpl, hused⟩
    · have hmix : ∀ u : T → M, mix (used s) v u c = u c := fun u => by simp [mix, hc]
      simp only [himpl, hmix, hF, bind_assoc]
      rw [evalDist_bind_cell_extract ($ᵗ M) ($ᵗ (T → M))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample c
        (fun g m => K m >>= fun z => (simulateQ (impl (mix (used s) v g)) (k z.1)).run z.2)]
      refine evalDist_bind_congr_of_support _ _ _ fun m _ => ?_
      rw [OracleComp.evalDist_bind_bind_swap]
      refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
      simp only [mix_update hc, ← hused m z hz]
      exact ih z.1 z.2 _
    · simp only [himpl]
      rw [OracleComp.evalDist_bind_bind_swap]
      refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
      rw [← hused z hz]
      exact ih z.1 z.2 v

/-- **Presampling** from a state with no used coordinate. -/
theorem evalDist_presample_of_used_eq_empty
    (impl : (T → M) → QueryImpl spec (StateT σ ProbComp))
    (implF : QueryImpl spec (StateT σ ProbComp)) (used : σ → Finset T)
    (hstep : ∀ t s, PresampleStep impl implF used t s) {α : Type}
    [MeasurableSpace (α × σ)] (oa : OracleComp spec α) (s : σ) (hs : used s = ∅) :
    𝒟[do let u ← $ᵗ (T → M); (simulateQ (impl u) oa).run s] =
      𝒟[(simulateQ implF oa).run s] := by
  have h := evalDist_presample impl implF used hstep oa s (fun _ => Classical.arbitrary M)
  simpa only [hs, mix_empty] using h

end Presample

/-! ## Bad events with a potential -/

section Potential

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/-- **The hazard bound with a potential.** From a good state, each step of `impl` raises `bad`
with probability at most `h` and leads to states of potential at most `Φ'`, where
`h + Φ' ≤ Φ s + ε` at a charged query and `h + Φ' ≤ Φ s` at an uncharged one. Then a run with at
most `q` charged queries from a good state `s` ends bad with probability at most `Φ s + q·ε`.
Unlike `OracleComp.prEvent_simulateQ_run_le_sum_of_isQueryBoundP`, an uncharged step may raise
`bad`, provided it pays from the potential. -/
theorem prEvent_simulateQ_run_le_of_potential (impl : QueryImpl spec (StateT σ ProbComp))
    (charged : ι → Prop) [DecidablePred charged] (bad : σ → Prop) (Φ : σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (hstep : ∀ t s, ¬ bad s → ∃ h Φ', (∀ z ∈ support ((impl t).run s), Φ z.2 ≤ Φ') ∧
      Pr{let z ← (impl t).run s}[bad z.2] ≤ h ∧ h + Φ' ≤ Φ s + if charged t then ε else 0)
    {α : Type} (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP charged q) (s : σ)
    (hb : ¬ bad s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤ Φ s + q * ε := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
      rw [mem_support_pure_iff] at hz
      exact hz ▸ hb]
    exact zero_le
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hvalid, hcont⟩ := hq
    obtain ⟨h, Φ', hΦ, hbad, hsum⟩ := hstep t s hb
    rw [run_simulateQ_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => bad z.2) _
      (ε := Φ' + (if charged t then q - 1 else q) * ε) fun z hz hbz =>
        (ih z.1 (hcont z.1) z.2 hbz).trans (add_le_add (hΦ z hz) le_rfl)).trans ?_
    calc _ ≤ h + (Φ' + (if charged t then q - 1 else q) * ε) := add_le_add hbad le_rfl
      _ = (h + Φ') + (if charged t then q - 1 else q) * ε := (add_assoc _ _ _).symm
      _ ≤ (Φ s + if charged t then ε else 0) + (if charged t then q - 1 else q) * ε :=
          add_le_add hsum le_rfl
      _ = Φ s + q * ε := by
          rw [add_assoc]
          congr 1
          by_cases ht : charged t
          · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 :=
              Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 (hvalid.resolve_left (· ht)))
            simp only [ht, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
          · simp only [ht, ↓reduceIte, zero_add]

end Potential

/-! ## Probability helpers -/

section Prob

/-- **A coordinate of a uniform function is uniform.** -/
theorem prEvent_uniformFun_apply_eq {T M : Type} [Fintype T] [DecidableEq T] [SampleableType M]
    [Fintype M] (t : T) (m : M) :
    Pr{let u ← $ᵗ (T → M)}[u t = m] = (Fintype.card M : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace M := ⊤
  have h := evalDist_bind_cell_extract ($ᵗ M) ($ᵗ (T → M))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample t
    (fun _ x => (pure (x = m) : ProbComp Prop))
  rw [OracleComp.evalDist_bind_bind_swap, OracleComp.evalDist_bind_const] at h
  rw [← SampleableType.prEvent_uniformSample_eq_singleton m, prEvent_def, prEvent_def,
    map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact congrArg (· {True}) h

/-- Pointwise additive comparison of two continuations survives a common first draw. -/
theorem prEvent_bind_le_bind_add {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (p : β → Prop) (c : ℝ≥0∞) (h : ∀ a, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[p y] + c) :
    Pr{let a ← mx; let y ← f a}[p y] ≤ Pr{let a ← mx; let y ← g a}[p y] + c := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_bind_eq_lintegral_of_discrete, prEvent_bind_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ a, (Pr{let y ← g a}[p y] + c) ∂𝒟[mx] := MeasureTheory.lintegral_mono h
    _ = _ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
          MeasureTheory.measure_univ, mul_one]

/-- If every event of `mx` is at most the same event of `my` plus `c`, then also conversely. -/
theorem prEvent_le_add_of_forall_le {β : Type} (mx my : ProbComp β) (c : ℝ≥0∞)
    (h : ∀ Q : β → Prop, Pr{let y ← mx}[Q y] ≤ Pr{let y ← my}[Q y] + c) (Q : β → Prop) :
    Pr{let y ← my}[Q y] ≤ Pr{let y ← mx}[Q y] + c := by
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true my Q
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true mx Q
  rw [prEvent_true_eq_one] at e₁ e₂
  refine ENNReal.le_of_add_le_add_right (a := Pr{let y ← my}[¬ Q y]) (prEvent_ne_top _) ?_
  calc _ = Pr{let y ← mx}[Q y] + Pr{let y ← mx}[¬ Q y] := e₁.trans e₂.symm
    _ ≤ Pr{let y ← mx}[Q y] + (Pr{let y ← my}[¬ Q y] + c) := add_le_add le_rfl (h _)
    _ = _ := by ring

end Prob

/-! ## The hidden-seed coupling -/

section Seed

variable {ι : Type} {pub : OracleSpec ι} {S X R : Type}

/-- A public random-oracle query of the derivation world `unifSpec + pub + (X →ₒ R)`. -/
def IsPubQuery : (ℕ ⊕ ι) ⊕ X → Prop
  | .inl (.inr _) => True
  | _ => False

instance : DecidablePred (IsPubQuery (ι := ι) (X := X)) := fun x => by
  rcases x with (_ | _) | _ <;> simp only [IsPubQuery] <;> infer_instance

variable (E : SecretEncoding pub S X R) [DecidableEq ι] [∀ t, SampleableType (pub.Range t)]

/-- A program without derivation queries runs in the real hidden-seed game as in the
random-oracle model. -/
theorem run_simulateQ_realImpl_lift (s : S) {α : Type} (oa : OracleComp (unifSpec + pub) α)
    (C : pub.QueryCache) :
    (simulateQ (E.realImpl s) (simulateQ (pub.withDerivationsLift X R) oa)).run C =
      (simulateQ pub.romImpl oa).run C := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose (E.deriveImpl s), E.deriveImpl_comp_withDerivationsLift,
    simulateQ_id']

variable [DecidableEq X] [SampleableType R]

/-- A program without derivation queries runs in the ideal hidden-seed game as in the
random-oracle model on the public cache, and leaves the derivation table unchanged. -/
theorem run_simulateQ_idealImpl_lift {α : Type} (oa : OracleComp (unifSpec + pub) α)
    (st : SecretEncoding.SplitCache pub X R) :
    (simulateQ (SecretEncoding.idealImpl pub X R) (simulateQ (pub.withDerivationsLift X R) oa)).run
      st = (fun z => (z.1, (z.2, st.2))) <$> (simulateQ pub.romImpl oa).run st.1 := by
  obtain ⟨C, G⟩ := st
  induction oa using OracleComp.inductionOn generalizing C with
  | pure x => simp
  | query_bind t k ih =>
    rcases t with n | x
    · simp [withDerivationsLift, SecretEncoding.idealImpl, ih, unifFwdImpl]
    · simp [withDerivationsLift, SecretEncoding.idealImpl, ih]

omit [DecidableEq X] [SampleableType R] in
/-- A random-oracle step stores its answer at the queried point and changes no other point. -/
theorem mem_support_randomOracle_run {t : ι} {C : pub.QueryCache}
    {z : pub.Range t × pub.QueryCache}
    (hz : z ∈ support ((pub.randomOracle t).run C)) :
    z.2 t = some z.1 ∧ ∀ t', t' ≠ t → z.2 t' = C t' := by
  rw [randomOracle.run_eq] at hz
  cases h : C t with
  | some v =>
    rw [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨h, fun _ _ => rfl⟩
  | none =>
    rw [h, support_bind] at hz
    simp only [support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨QueryCache.cacheQuery_self _ _ _, fun t' ht' => QueryCache.cacheQuery_of_ne _ _ ht'⟩

/-- An ideal derivation step answers a filled point from the table, stores its answer in the table
at the queried point, and changes neither the public cache nor any other point of the table. -/
theorem mem_support_idealImpl_derive {x : X} {st : SecretEncoding.SplitCache pub X R}
    {z : R × SecretEncoding.SplitCache pub X R}
    (hz : z ∈ support ((SecretEncoding.idealImpl pub X R (.inr x)).run st)) :
    z.2.1 = st.1 ∧ z.2.2 x = some z.1 ∧ (∀ x', x' ≠ x → z.2.2 x' = st.2 x') ∧
      ∀ v, st.2 x = some v → z.1 = v := by
  cases h : st.2 x with
  | some v =>
    rw [SecretEncoding.idealImpl_run_derive_some h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, h, fun _ _ => rfl, fun _ hv => Option.some_inj.1 hv⟩
  | none =>
    rw [SecretEncoding.idealImpl_run_derive_none h, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨rfl, QueryCache.cacheQuery_self _ _ _,
      fun x' hx' => QueryCache.cacheQuery_of_ne _ _ hx', fun _ hv => nomatch hv⟩

/-- **Real against ideal hidden-seed game, two-sided.** For a secret drawn from `ms`, under a
budget of `q` public queries, an event of the output has probability within `q·ε` in the real and
in the ideal game, where `ε` bounds, for every public point, the chance that it encodes some
derivation under the secret. -/
theorem prEvent_realImpl_le_add_and_ge {ms : ProbComp S} {ε : ℝ≥0∞}
    (hε : ∀ t, Pr{let s ← ms}[t ∈ Set.range (E.enc s)] ≤ ε) {α : Type}
    {oa : OracleComp (pub.withDerivations X R) α} {q : ℕ} (h : oa.IsQueryBoundP IsPubQuery q)
    (p : α → Prop) :
    Pr{let s ← ms; let z ← (simulateQ (E.realImpl s) oa).run ∅}[p z.1] ≤
        Pr{let z ← (simulateQ (SecretEncoding.idealImpl pub X R) oa).run (∅, ∅)}[p z.1] +
          q * ε ∧
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl pub X R) oa).run (∅, ∅)}[p z.1] ≤
        Pr{let s ← ms; let z ← (simulateQ (E.realImpl s) oa).run ∅}[p z.1] + q * ε := by
  have hle : ∀ Q : α → Prop,
      Pr{let z ← ms >>= fun s => (simulateQ (E.realImpl s) oa).run ∅}[Q z.1] ≤
        Pr{let z ← (simulateQ (SecretEncoding.idealImpl pub X R) oa).run (∅, ∅)}[Q z.1] +
          q * ε := fun Q => by
    have h' := E.prEvent_realImpl_le_add_mul hε (p := IsPubQuery) (fun _ _ => trivial) h
      (fun _ z => Q z.1)
    rw [map_bind]
    refine h'.trans (add_le_add (le_of_eq ?_) le_rfl)
    dsimp only
    exact OracleComp.prEvent_bind_const ms _
  have hfst : ∀ Q : α → Prop,
      Pr{let y ← Prod.fst <$> (ms >>= fun s => (simulateQ (E.realImpl s) oa).run ∅)}[Q y] ≤
        Pr{let y ← Prod.fst <$>
          (simulateQ (SecretEncoding.idealImpl pub X R) oa).run (∅, ∅)}[Q y] + q * ε :=
    fun Q => by simpa only [Functor.map_map, Function.comp_def] using hle Q
  refine ⟨by simpa only [map_bind] using hle p, ?_⟩
  have h₂ := prEvent_le_add_of_forall_le _ _ _ hfst p
  simpa only [Functor.map_map, Function.comp_def, map_bind] using h₂

end Seed

/-! ## Challenges on hidden messages of a tweakable hash function -/

section Tweak

open SmTcrExcl (ROSpec IsRO₂Query)

variable (P T M N : Type)

/-- The challenge oracle `O(T)` of Definitions 4.5 and 4.6: `none` is `⊥`. -/
abbrev ChalSpec : OracleSpec T := T →ₒ Option N

/-- The derivation world of `Th`: private coins, evaluations of `Th`, and derivation queries `T`
answered in `N`. -/
abbrev DSpec := (ROSpec P T M N).withDerivations T N

variable {P T M N} {E : Type}

/-- The refusal guard of Definitions 4.5 and 4.6: the target cap `p` is reached, or the tweak has
been challenged. `key` reads the tweak of a recorded challenge. -/
def Refused (key : E → T) (p : ℕ) (Q : List E) (t : T) : Prop :=
  p ≤ Q.length ∨ ∃ e ∈ Q, key e = t

instance [DecidableEq T] (key : E → T) (p : ℕ) (Q : List E) (t : T) :
    Decidable (Refused key p Q t) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The challenged tweaks. -/
def used [DecidableEq T] (key : E → T) (Q : List E) : Finset T := (Q.map key).toFinset

theorem not_mem_used_of_not_refused [DecidableEq T] {key : E → T} {p : ℕ} {Q : List E} {t : T}
    (h : ¬ Refused key p Q t) : t ∉ used key Q := fun ht => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  exact h (.inr ⟨e, he, rfl⟩)

theorem used_append [DecidableEq T] {key : E → T} {mk : T → N → E}
    (hkey : ∀ t y, key (mk t y) = t) (Q : List E) (t : T) (y : N) :
    used key (Q ++ [mk t y]) = insert t (used key Q) := by
  ext x
  simp only [used, List.map_append, List.map_cons, List.map_nil, List.mem_toFinset,
    List.mem_append, List.mem_singleton, hkey, Finset.mem_insert]
  exact or_comm

variable [DecidableEq P] [DecidableEq T] [DecidableEq M] [SampleableType M] [SampleableType N]

/-- **The challenge oracle `O(T)` with a fresh hidden message**, the `b = 0` branch of
Definition 4.6 and the oracle of Definition 4.5: refuse (`none`) if `Refused`; otherwise draw
`m ←$ M`, evaluate `y = Th(P', T, m)` by a query to the random oracle `Th` (the table that the
adversary queries), record `mk T y`, and return `y`. -/
def freshChal (key : E → T) (mk : T → N → E) (p : ℕ) (P' : P) :
    QueryImpl (ChalSpec T N) (StateT (List E) (OracleComp (unifSpec + ROSpec P T M N))) :=
  fun t => StateT.mk fun Q =>
    if Refused key p Q t then pure (none, Q)
    else do
      let m ← liftComp ($ᵗ M) (unifSpec + ROSpec P T M N)
      let y ← (unifSpec + ROSpec P T M N).query (.inr (P', (t, m)))
      pure (some y, Q ++ [mk t y])

/-- The first stage's oracles: private coins and `Th` forwarded, `O` answered by `chal`. -/
def stage1 (chal : QueryImpl (ChalSpec T N)
    (StateT (List E) (OracleComp (unifSpec + ROSpec P T M N)))) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List E) (OracleComp (unifSpec + ROSpec P T M N)))
  | .inl n => liftM ((unifSpec + ROSpec P T M N).query (.inl n))
  | .inr (.inl x) => liftM ((unifSpec + ROSpec P T M N).query (.inr x))
  | .inr (.inr t) => chal t

/-- The challenge oracle in the derivation world: the hidden value of an admitted tweak is a
derivation query. -/
def derChal (key : E → T) (mk : T → N → E) (p : ℕ) :
    QueryImpl (ChalSpec T N) (StateT (List E) (OracleComp (DSpec P T M N))) :=
  fun t => StateT.mk fun Q =>
    if Refused key p Q t then pure (none, Q)
    else (fun y => (some y, Q ++ [mk t y])) <$> (DSpec P T M N).query (.inr t)

/-- The first stage's oracles in the derivation world. -/
def derStage1 (key : E → T) (mk : T → N → E) (p : ℕ) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List E) (OracleComp (DSpec P T M N)))
  | .inl n => liftM ((DSpec P T M N).query (.inl (.inl n)))
  | .inr (.inl x) => liftM ((DSpec P T M N).query (.inl (.inr x)))
  | .inr (.inr t) => derChal key mk p t

/-- A two-stage game in the derivation world: the first stage `A₁` with the challenge oracle,
then a continuation without it, which reads the first stage's output and challenge list. -/
def derProg (key : E → T) (mk : T → N → E) (p : ℕ) {σ β : Type}
    (A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ)
    (cont : σ → List E → OracleComp (unifSpec + ROSpec P T M N) β) :
    OracleComp (DSpec P T M N) β := do
  let z ← (simulateQ (derStage1 key mk p) A1).run []
  simulateQ ((ROSpec P T M N).withDerivationsLift T N) (cont z.1 z.2)

/-- The hidden messages `u : T → M` as a secret encoding: the derivation of `T` is read at
`(P', T, u T)`. -/
def tweakEnc (P' : P) : SecretEncoding (ROSpec P T M N) (T → M) T N where
  enc u t := (P', (t, u t))
  range_eq _ _ := rfl
  injective _ _ _ h := congrArg (fun x : P × (T × M) => x.2.1) h

/-- The real first stage with presampled messages `u`, flattened to the state `(Q, cache)`. -/
noncomputable def realFlat (key : E → T) (mk : T → N → E) (p : ℕ) (P' : P) (u : T → M) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List E × (ROSpec P T M N).QueryCache) ProbComp) :=
  (((tweakEnc P').realImpl u).mapStateTBase (derStage1 key mk p)).flattenStateT

/-- The first stage with fresh hidden messages, flattened to the state `(Q, cache)`. -/
noncomputable def freshFlat (key : E → T) (mk : T → N → E) (p : ℕ) (P' : P) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List E × (ROSpec P T M N).QueryCache) ProbComp) :=
  ((ROSpec P T M N).romImpl.mapStateTBase (stage1 (freshChal key mk p P'))).flattenStateT

/-- The ideal hidden-seed game's first stage, flattened to the state `(Q, (cache, table))`. -/
noncomputable def idealFlat (key : E → T) (mk : T → N → E) (p : ℕ) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List E × SecretEncoding.SplitCache (ROSpec P T M N) T N) ProbComp) :=
  ((SecretEncoding.idealImpl (ROSpec P T M N) T N).mapStateTBase
    (derStage1 key mk p)).flattenStateT

section Run

variable (key : E → T) (mk : T → N → E) (p : ℕ) (P' : P) (Q : List E)
  (C : (ROSpec P T M N).QueryCache)

omit [SampleableType M] in
theorem realFlat_run_unif (u : T → M) (n : ℕ) :
    (realFlat key mk p P' u (.inl n)).run (Q, C) =
      (fun a => (a, (Q, C))) <$> (unifSpec.query n : ProbComp _) := by
  simp [realFlat, derStage1]
  rw [SecretEncoding.realImpl_run_unif]
  simp

theorem freshFlat_run_unif (n : ℕ) :
    (freshFlat key mk p P' (.inl n)).run (Q, C) =
      (fun a => (a, (Q, C))) <$> (unifSpec.query n : ProbComp _) := by
  simp [freshFlat, stage1, unifFwdImpl]

omit [SampleableType M] in
theorem realFlat_run_ro (u : T → M) (x : P × (T × M)) :
    (realFlat key mk p P' u (.inr (.inl x))).run (Q, C) =
      (fun z => (z.1, (Q, z.2))) <$> ((ROSpec P T M N).randomOracle x).run C := by
  simp [realFlat, derStage1]
  rw [SecretEncoding.realImpl_run_pub]
  simp

theorem freshFlat_run_ro (x : P × (T × M)) :
    (freshFlat key mk p P' (.inr (.inl x))).run (Q, C) =
      (fun z => (z.1, (Q, z.2))) <$> ((ROSpec P T M N).randomOracle x).run C := by
  simp [freshFlat, stage1]

omit [SampleableType M] in
theorem realFlat_run_chal (u : T → M) (t : T) :
    (realFlat key mk p P' u (.inr (.inr t))).run (Q, C) =
      if Refused key p Q t then pure (none, (Q, C))
      else (fun z => (some z.1, (Q ++ [mk t z.1], z.2))) <$>
        ((ROSpec P T M N).randomOracle (P', (t, u t))).run C := by
  split_ifs with h
  · simp [realFlat, derStage1, derChal, h]
  · simp only [realFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, derChal, derStage1,
      StateT.run_mk, h, ite_false, simulateQ_map, StateT.run_map, Functor.map_map,
      simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [SecretEncoding.realImpl_run_derive, Functor.map_map]
    rfl

theorem freshFlat_run_chal (t : T) :
    (freshFlat key mk p P' (.inr (.inr t))).run (Q, C) =
      if Refused key p Q t then pure (none, (Q, C))
      else ($ᵗ M) >>= fun m => (fun z => (some z.1, (Q ++ [mk t z.1], z.2))) <$>
        ((ROSpec P T M N).randomOracle (P', (t, m))).run C := by
  split_ifs with h <;> simp [freshFlat, stage1, freshChal, h, roSim.run_liftM]

section Ideal

variable (G : (T →ₒ N).QueryCache)

omit [SampleableType M]

theorem idealFlat_run_unif (n : ℕ) :
    (idealFlat key mk p (.inl n)).run (Q, (C, G)) =
      (fun a => (a, (Q, (C, G)))) <$> (unifSpec.query n : ProbComp _) := by
  simp [idealFlat, derStage1, SecretEncoding.idealImpl]

theorem idealFlat_run_ro (x : P × (T × M)) :
    (idealFlat key mk p (.inr (.inl x))).run (Q, (C, G)) =
      (fun z => (z.1, (Q, (z.2, G)))) <$> ((ROSpec P T M N).randomOracle x).run C := by
  simp [idealFlat, derStage1, SecretEncoding.idealImpl]

theorem idealFlat_run_refused (t : T) (h : Refused key p Q t) :
    (idealFlat (P := P) (M := M) key mk p (.inr (.inr t))).run (Q, (C, G)) =
      pure (none, (Q, (C, G))) := by
  simp [idealFlat, derStage1, derChal, h]

theorem idealFlat_run_chal (t : T) (h : ¬ Refused key p Q t) :
    (idealFlat (P := P) (M := M) key mk p (.inr (.inr t))).run (Q, (C, G)) =
      (fun z => (some z.1, (Q ++ [mk t z.1], z.2))) <$>
        (SecretEncoding.idealImpl (ROSpec P T M N) T N (.inr t)).run (C, G) := by
  simp only [idealFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, derChal, derStage1,
    StateT.run_mk, h, ite_false, simulateQ_map, StateT.run_map, Functor.map_map,
    simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
  rfl

end Ideal

end Run

theorem presampleStep_flat {key : E → T} {mk : T → N → E} (hkey : ∀ t y, key (mk t y) = t)
    (p : ℕ) (P' : P) (t : (unifSpec + (ROSpec P T M N + ChalSpec T N)).Domain)
    (s : List E × (ROSpec P T M N).QueryCache) :
    PresampleStep (realFlat key mk p P') (freshFlat key mk p P') (fun s => used key s.1) t s := by
  obtain ⟨Q, C⟩ := s
  rcases t with n | x | t
  · refine .inr ⟨fun w => by rw [realFlat_run_unif, freshFlat_run_unif], fun z hz => ?_⟩
    rw [freshFlat_run_unif, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · refine .inr ⟨fun w => by rw [realFlat_run_ro, freshFlat_run_ro], fun z hz => ?_⟩
    rw [freshFlat_run_ro, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · by_cases h : Refused key p Q t
    · refine .inr ⟨fun w => by simp only [realFlat_run_chal, freshFlat_run_chal, h, ↓reduceIte],
        fun z hz => ?_⟩
      simp only [freshFlat_run_chal, h, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · refine .inl ⟨t, not_mem_used_of_not_refused h, fun m =>
        (fun z => (some z.1, (Q ++ [mk t z.1], z.2))) <$>
          ((ROSpec P T M N).randomOracle (P', (t, m))).run C,
        fun w => by simp only [realFlat_run_chal, h, ↓reduceIte],
        by simp only [freshFlat_run_chal, h, ↓reduceIte],
        fun m z hz => ?_⟩
      rw [support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      exact used_append hkey Q t a.1

/-- **Fresh hidden messages are presampled messages.** A two-stage game whose challenge oracle
draws a fresh hidden message `m ←$ M` at each admitted tweak is distributed as the derivation-world
game run in the real hidden-seed game for messages `u : T → M` drawn uniformly up front. -/
theorem evalDist_real_eq [Fintype T] {key : E → T} {mk : T → N → E}
    (hkey : ∀ t y, key (mk t y) = t) (p : ℕ) (P' : P) {σ β : Type} [MeasurableSpace β]
    (A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ)
    (cont : σ → List E → OracleComp (unifSpec + ROSpec P T M N) β) :
    𝒟[do
      let u ← $ᵗ (T → M)
      (simulateQ ((tweakEnc P').realImpl u) (derProg key mk p A1 cont)).run' ∅] =
    𝒟[(simulateQ (ROSpec P T M N).romImpl (do
      let z ← (simulateQ (stage1 (freshChal key mk p P')) A1).run []
      cont z.1 z.2)).run' ∅] := by
  let Kc : σ × (List E × (ROSpec P T M N).QueryCache) → ProbComp β := fun w =>
    (simulateQ (ROSpec P T M N).romImpl (cont w.1 w.2.1)).run' w.2.2
  have hL : ∀ u, (simulateQ ((tweakEnc P').realImpl u) (derProg key mk p A1 cont)).run' ∅ =
      (simulateQ (realFlat key mk p P' u) A1).run ([], ∅) >>= Kc := fun u => by
    simp only [derProg, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, map_bind,
      run_simulateQ_realImpl_lift, Kc, realFlat]
  have hR : (simulateQ (ROSpec P T M N).romImpl (do
      let z ← (simulateQ (stage1 (freshChal key mk p P')) A1).run []
      cont z.1 z.2)).run' ∅ = (simulateQ (freshFlat key mk p P') A1).run ([], ∅) >>= Kc := by
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, map_bind, Kc, freshFlat]
  simp only [hL, hR, ← bind_assoc]
  let _ : MeasurableSpace (σ × (List E × (ROSpec P T M N).QueryCache)) := ⊤
  rw [evalDist_bind_of_discrete (_ >>= _) Kc, evalDist_bind_of_discrete _ Kc,
    evalDist_presample_of_used_eq_empty _ _ _ (presampleStep_flat hkey p P') A1 ([], ∅) rfl]

omit [DecidableEq P] [DecidableEq M] [SampleableType M] [SampleableType N] in
/-- The derivation-world game makes at most `q₁ + q₂` evaluations of `Th`, if the first stage
makes at most `q₁` and every continuation at most `q₂`. -/
theorem isQueryBoundP_derProg (key : E → T) (mk : T → N → E) (p : ℕ) {σ β : Type}
    {A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ} {q₁ q₂ : ℕ}
    (h1 : A1.IsQueryBoundP (HiddenSlice.IsROQuery P (T × M)) q₁)
    {cont : σ → List E → OracleComp (unifSpec + ROSpec P T M N) β}
    (h2 : ∀ st Q, (cont st Q).IsQueryBoundP (IsRO₂Query P T M) q₂) :
    (derProg key mk p A1 cont).IsQueryBoundP IsPubQuery (q₁ + q₂) := by
  unfold derProg
  refine isQueryBoundP_bind (IsQueryBoundP.simulateQ_run_of_step h1 ?_ ?_ []) fun z _ =>
    IsQueryBoundP.simulateQ_of_step (h2 _ _) ?_ ?_
  · rintro (n | x | t) ht Q
    · exact absurd ht id
    · simp [derStage1, IsPubQuery]
    · exact absurd ht id
  · rintro (n | x | t) ht Q
    · simp [derStage1, IsPubQuery]
    · exact absurd trivial ht
    · simp only [derStage1, derChal, StateT.run_mk]
      split_ifs <;> simp [IsPubQuery]
  · rintro (n | x) ht
    · exact absurd ht id
    · simp [withDerivationsLift, IsPubQuery]
  · rintro (n | x) ht
    · simp [withDerivationsLift, IsPubQuery]
    · exact absurd trivial ht

omit [DecidableEq P] [DecidableEq M] [SampleableType N] in
/-- A point of `Th` encodes the hidden message of its tweak with probability at most `1/|M|`. -/
theorem prEvent_mem_range_tweakEnc_le [Fintype T] [Fintype M] (P' : P) (x : P × (T × M)) :
    Pr{let u ← $ᵗ (T → M)}[x ∈ Set.range ((tweakEnc (N := N) P').enc u)] ≤
      (Fintype.card M : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ _ fun u hu => ?_) (prEvent_uniformFun_apply_eq x.2.1 x.2.2).le
  obtain ⟨t, rfl⟩ := hu
  rfl

/-- **Real against ideal derivation-world game.** For messages `u : T → M` drawn uniformly, an
event of the output of the derivation-world game has probability within `(q₁ + q₂)/|M|` in the
real and in the ideal hidden-seed game. -/
theorem prEvent_derProg_le_add_and_ge [Fintype T] [Fintype M] (key : E → T) (mk : T → N → E)
    (p : ℕ) (P' : P) {σ β : Type}
    {A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ} {q₁ q₂ : ℕ}
    (h1 : A1.IsQueryBoundP (HiddenSlice.IsROQuery P (T × M)) q₁)
    {cont : σ → List E → OracleComp (unifSpec + ROSpec P T M N) β}
    (h2 : ∀ st Q, (cont st Q).IsQueryBoundP (IsRO₂Query P T M) q₂) (pr : β → Prop) :
    Pr{let u ← $ᵗ (T → M)
        let b ← (simulateQ ((tweakEnc P').realImpl u) (derProg key mk p A1 cont)).run' ∅}[pr b] ≤
        Pr{let b ← (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
          (derProg key mk p A1 cont)).run' (∅, ∅)}[pr b] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
          (derProg key mk p A1 cont)).run' (∅, ∅)}[pr b] ≤
        Pr{let u ← $ᵗ (T → M)
           let b ← (simulateQ ((tweakEnc P').realImpl u) (derProg key mk p A1 cont)).run' ∅}[
             pr b] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ := by
  have h := prEvent_realImpl_le_add_and_ge (tweakEnc P') (prEvent_mem_range_tweakEnc_le P')
    (isQueryBoundP_derProg key mk p h1 h2) pr
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, map_bind] using h

end Tweak

end HiddenValue

end ShrincsSecurity.Notions.Generic.Rows

end
