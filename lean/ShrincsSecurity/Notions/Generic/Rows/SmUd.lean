module

public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue

/-!
# SM-UD in the classical random-oracle model, sharp row

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Definition 4.6** (SM-UD, p. 35) with
`Th` a lazily sampled random oracle, and the classical SM-UD row of **Table 6** (p. 77), `q/|M|`.

## The game

`Th : P × T × M → N` is one lazy random oracle (domain `P × (T × M)`, `SmTcrExcl.ROSpec`), and
`SmUd.experiment p b A` is, for the bit `b`:

1. `Q = []`, `P ←$ P`;
2. `A₁` evaluates `Th` and queries `O(T, b)`, which returns `⊥` (`none`) and leaves `Q` unchanged if
   `|Q| ≥ p` or `T ∈ Q`, and otherwise appends `T` to `Q` and returns, for `b = 0`,
   `y = Th(P, T, m)` for a fresh `m ←$ M`, evaluated by a query to the same random oracle that the
   adversary queries (`HiddenValue.freshChal`), and for `b = 1` a fresh `y ←$ N` (`idealChal`);
3. `b' ← A₂(P)`, with access to `Th`, and the experiment outputs `b'`.

The challenge oracle is a stateful handler (state `Q`) over the random oracle, and the whole game
runs on one lazy table. `SmUd.advantage` is
`Adv^{sm-ud}_{Th,p}(A) = |Pr[⇒ 1 | b = 1] − Pr[⇒ 1 | b = 0]|`, as on p. 35. The adversary's private
randomness is `unifSpec`, which the paper leaves implicit.

## Main statements

* `SmUd.advantage_le`: **SM-UD, classical ROM, sharp**, `Adv ≤ (q₁ + q₂)/|M|`, where `q₁` and `q₂`
  bound the direct evaluations of `Th` by the first and by the second stage (`Adversary.bound₁`,
  `Adversary.bound₂`; challenge queries and private coins are not counted). It holds for every
  target cap `p`.
* `SmUd.advantage_le_of_le`: Table 6's form `q/|M|` for `q₁ + q₂ ≤ q`, i.e. `q` counts the
  evaluations of `Th` of both stages, as in the caption of Table 6.

## Proof

The hidden messages `m_T` are presampled as one uniform `u : T → M`: each tweak is admitted at most
once, so the fresh draws of `b = 0` are distributed as reading `u T`
(`HiddenValue.evalDist_real_eq`). Then `b = 0` is the real game of VCVio's hidden-seed coupling
(`SecretEncoding`) for the encoding `T ↦ (P, T, u T)` (`HiddenValue.tweakEnc`), and its ideal game
answers each admitted tweak from an independent lazily sampled table, which is `b = 1` because each
tweak is admitted at most once (`ideal_eq`). The two games agree until the adversary evaluates `Th`
at a hidden point `(P, T, u T)`; for `u` drawn independently of the ideal game, each of the
`q₁ + q₂` evaluations hits one with probability at most `1/|M|`
(`HiddenValue.prEvent_derProg_le_add_and_ge`).

Hypotheses: `[Fintype T]` to draw `u : T → M` (the paper's `p ∈ [|T|]` presumes `T` finite);
`[Fintype M]` for `|M|`; `DecidableEq` on `P`, `T`, `M` for the lazy table and the guard;
`SampleableType` on `P`, `M`, `N` for the uniform draws of the game.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace SmUd

open HiddenValue
open SmTcrExcl (ROSpec IsRO₂Query)

variable (P T M N : Type)

/-- An SM-UD adversary `A = (A₁, A₂)` with shared state `σ`. The first stage evaluates `Th` at most
`q₁` times and queries `O` freely; the second stage receives `P` and evaluates `Th` at most `q₂`
times, and outputs the guess `b'`. -/
structure Adversary (σ : Type) (q₁ q₂ : ℕ) where
  /-- The first stage, with access to `Th` and `O`. -/
  A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ
  /-- The second stage: it outputs `b'`. -/
  A2 : σ → P → OracleComp (unifSpec + ROSpec P T M N) Bool
  /-- The first stage evaluates `Th` at most `q₁` times. -/
  bound₁ : A1.IsQueryBoundP (HiddenSlice.IsROQuery P (T × M)) q₁
  /-- The second stage evaluates `Th` at most `q₂` times. -/
  bound₂ : ∀ st P', (A2 st P').IsQueryBoundP (IsRO₂Query P T M) q₂

variable {P T M N} [DecidableEq P] [DecidableEq T] [DecidableEq M] [SampleableType M]
  [SampleableType N]

/-- The `b = 1` branch of `O`: refuse if `|Q| ≥ p` or `T ∈ Q`, otherwise record `T` and return a
fresh `y ←$ N`. -/
def idealChal (p : ℕ) :
    QueryImpl (ChalSpec T N) (StateT (List T) (OracleComp (unifSpec + ROSpec P T M N))) :=
  fun t => StateT.mk fun Q =>
    if Refused id p Q t then pure (none, Q)
    else (fun y => (some y, Q ++ [t])) <$> liftComp ($ᵗ N) (unifSpec + ROSpec P T M N)

/-- **The challenge oracle `O(·, b)`** of Definition 4.6. For `b = 0` it draws `m ←$ M` and returns
`Th(P', T, m)` (`HiddenValue.freshChal`, recording `T`); for `b = 1` it returns `y ←$ N`. -/
def chalImpl (p : ℕ) (P' : P) : Bool →
    QueryImpl (ChalSpec T N) (StateT (List T) (OracleComp (unifSpec + ROSpec P T M N)))
  | false => freshChal id (fun t _ => t) p P'
  | true => idealChal p

section Game

variable [SampleableType P]

/-- **The experiment `SM-UD_{Th,p}(A)`** of Definition 4.6, with `Th` a lazily sampled random
oracle, for the bit `b`. -/
def experiment (p : ℕ) (b : Bool) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    ProbComp Bool := do
  let P' ← $ᵗ P
  (simulateQ (ROSpec P T M N).romImpl (do
    let z ← (simulateQ (stage1 (chalImpl p P' b)) A.A1).run []
    A.A2 z.1 P')).run' ∅

/-- **`Adv^{sm-ud}_{Th,p}(A)`** (Definition 4.6). -/
noncomputable def advantage (p : ℕ) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) : ℝ :=
  |(Pr{let b ← experiment p true A}[b = true]).toReal -
    (Pr{let b ← experiment p false A}[b = true]).toReal|

end Game

/-! ## The `b = 1` branch is the ideal hidden-seed game -/

/-- The `b = 1` first stage, flattened to the state `(Q, cache)`. -/
noncomputable def oneFlat (p : ℕ) :
    QueryImpl (unifSpec + (ROSpec P T M N + ChalSpec T N))
      (StateT (List T × (ROSpec P T M N).QueryCache) ProbComp) :=
  ((ROSpec P T M N).romImpl.mapStateTBase (stage1 (idealChal (M := M) p))).flattenStateT

/-- The table of the ideal game is filled only at admitted tweaks. -/
def Inv (s : List T × SecretEncoding.SplitCache (ROSpec P T M N) T N) : Prop :=
  ∀ t, (s.2.2 t).isSome → t ∈ s.1

/-- The projection forgetting the table. -/
def proj (s : List T × SecretEncoding.SplitCache (ROSpec P T M N) T N) :
    List T × (ROSpec P T M N).QueryCache :=
  (s.1, s.2.1)

section Steps

variable (p : ℕ) (Q : List T) (C : (ROSpec P T M N).QueryCache) (G : (T →ₒ N).QueryCache)

omit [SampleableType M] in
theorem oneFlat_run_unif (n : ℕ) :
    (oneFlat (M := M) p (.inl n)).run (Q, C) =
      (fun a => (a, (Q, C))) <$> (unifSpec.query n : ProbComp _) := by
  simp [oneFlat, stage1, unifFwdImpl]

omit [SampleableType M] in
theorem oneFlat_run_ro (x : P × (T × M)) :
    (oneFlat p (.inr (.inl x))).run (Q, C) =
      (fun z => (z.1, (Q, z.2))) <$> ((ROSpec P T M N).randomOracle x).run C := by
  simp [oneFlat, stage1]

omit [SampleableType M] in
theorem idealFlat_run_fresh (t : T) (h : ¬ Refused id p Q t) (hG : G t = none) :
    (idealFlat (P := P) (M := M) id (fun t _ => t) p (.inr (.inr t))).run (Q, (C, G)) =
      (fun y => (some y, (Q ++ [t], (C, G.cacheQuery t y)))) <$> ($ᵗ N) := by
  rw [idealFlat_run_chal _ _ _ _ _ _ _ h, SecretEncoding.idealImpl_run_derive_none hG,
    Functor.map_map]

omit [SampleableType M] in
theorem oneFlat_run_refused (t : T) (h : Refused id p Q t) :
    (oneFlat (P := P) (M := M) p (.inr (.inr t))).run (Q, C) = pure (none, (Q, C)) := by
  simp [oneFlat, stage1, idealChal, h]

omit [SampleableType M] in
theorem oneFlat_run_fresh (t : T) (h : ¬ Refused id p Q t) :
    (oneFlat (P := P) (M := M) p (.inr (.inr t))).run (Q, C) =
      (fun y => (some y, (Q ++ [t], C))) <$> ($ᵗ N) := by
  simp [oneFlat, stage1, idealChal, h, roSim.run_liftM]

end Steps

omit [DecidableEq P] [DecidableEq T] [DecidableEq M] [SampleableType M] [SampleableType N] in
theorem table_none_of_not_refused {p : ℕ}
    {s : List T × SecretEncoding.SplitCache (ROSpec P T M N) T N} (hs : Inv s) {t : T}
    (h : ¬ Refused id p s.1 t) : s.2.2 t = none :=
  Option.not_isSome_iff_eq_none.1 fun ht => h (.inr ⟨t, hs t ht, rfl⟩)

omit [SampleableType M] in
theorem inv_step (p : ℕ) (t : (unifSpec + (ROSpec P T M N + ChalSpec T N)).Domain)
    (s : List T × SecretEncoding.SplitCache (ROSpec P T M N) T N) (hs : Inv s)
    (z : (unifSpec + (ROSpec P T M N + ChalSpec T N)).Range t ×
      (List T × SecretEncoding.SplitCache (ROSpec P T M N) T N))
    (hz : z ∈ support ((idealFlat (M := M) id (fun t _ => t) p t).run s)) : Inv z.2 := by
  obtain ⟨Q, C, G⟩ := s
  rcases t with n | x | t
  · rw [idealFlat_run_unif, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · rw [idealFlat_run_ro, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · by_cases h : Refused id p Q t
    · rw [idealFlat_run_refused _ _ p Q C G t h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    · rw [idealFlat_run_fresh p Q C G t h (table_none_of_not_refused hs h), support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      intro t' ht'
      rw [QueryCache.isSome_cacheQuery_apply_iff] at ht'
      rcases ht' with rfl | ht'
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (hs t' ht')

omit [SampleableType M] in
theorem proj_step (p : ℕ) (t : (unifSpec + (ROSpec P T M N + ChalSpec T N)).Domain)
    (s : List T × SecretEncoding.SplitCache (ROSpec P T M N) T N) (hs : Inv s) :
    Prod.map id proj <$> (idealFlat (M := M) id (fun t _ => t) p t).run s =
      (oneFlat p t).run (proj s) := by
  obtain ⟨Q, C, G⟩ := s
  change _ = (oneFlat p t).run (Q, C)
  rcases t with n | x | t
  · rw [idealFlat_run_unif, oneFlat_run_unif, Functor.map_map]
    rfl
  · rw [idealFlat_run_ro, oneFlat_run_ro, Functor.map_map]
    rfl
  · by_cases h : Refused id p Q t
    · rw [idealFlat_run_refused _ _ p Q C G t h, oneFlat_run_refused p Q C t h, map_pure]
      rfl
    · rw [idealFlat_run_fresh p Q C G t h (table_none_of_not_refused hs h),
        oneFlat_run_fresh p Q C t h, Functor.map_map]
      rfl

omit [SampleableType M] in
/-- **The `b = 1` branch is the ideal hidden-seed game.** Answering each admitted tweak from an
independent lazily sampled table is answering it with a fresh `y ←$ N`, since each tweak is admitted
at most once. -/
theorem ideal_eq (p : ℕ) {σ : Type}
    (A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ)
    (A2 : σ → OracleComp (unifSpec + ROSpec P T M N) Bool) :
    (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
      (derProg id (fun t _ => t) p A1 fun st _ => A2 st)).run' (∅, ∅) =
    (simulateQ (ROSpec P T M N).romImpl (do
      let z ← (simulateQ (stage1 (idealChal (M := M) p)) A1).run []
      A2 z.1)).run' ∅ := by
  let Kc : σ × (List T × (ROSpec P T M N).QueryCache) → ProbComp Bool := fun w =>
    (simulateQ (ROSpec P T M N).romImpl (A2 w.1)).run' w.2.2
  have hL : (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
      (derProg id (fun t _ => t) p A1 fun st _ => A2 st)).run' (∅, ∅) =
      (Prod.map id proj <$>
        (simulateQ (idealFlat id (fun t _ => t) p) A1).run ([], (∅, ∅))) >>= Kc := by
    simp only [derProg, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, map_bind,
      run_simulateQ_idealImpl_lift, Kc, idealFlat, Functor.map_map]
    rfl
  have hR : (simulateQ (ROSpec P T M N).romImpl (do
      let z ← (simulateQ (stage1 (idealChal (M := M) p)) A1).run []
      A2 z.1)).run' ∅ = (simulateQ (oneFlat p) A1).run ([], ∅) >>= Kc := by
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, map_bind, Kc, oneFlat]
  rw [hL, hR, OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ Inv proj (inv_step p)
    (proj_step p) A1 ([], (∅, ∅)) fun _ h => by simp at h]
  rfl

/-! ## The bound -/

/-- The game for a fixed parameter `P'` and bit `b`. -/
def game (p : ℕ) (P' : P) (b : Bool) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    ProbComp Bool :=
  (simulateQ (ROSpec P T M N).romImpl (do
    let z ← (simulateQ (stage1 (chalImpl p P' b)) A.A1).run []
    A.A2 z.1 P')).run' ∅

/-- For a fixed parameter, the two branches output `1` with probabilities within `(q₁ + q₂)/|M|`. -/
theorem prEvent_game_le [Fintype T] [Fintype M] (p : ℕ) (P' : P) {σ : Type} {q₁ q₂ : ℕ}
    (A : Adversary P T M N σ q₁ q₂) :
    Pr{let b ← game p P' false A}[b = true] ≤ Pr{let b ← game p P' true A}[b = true] +
        ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← game p P' true A}[b = true] ≤ Pr{let b ← game p P' false A}[b = true] +
        ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ := by
  have hreal := evalDist_real_eq (M := M) (key := id) (mk := fun t _ => t) (fun _ _ => rfl) p P'
    A.A1 (fun st _ => A.A2 st P')
  have hbd := prEvent_derProg_le_add_and_ge id (fun t _ => t) p P' A.bound₁
    (cont := fun st _ => A.A2 st P') (fun st _ => A.bound₂ st P') (· = true)
  have h0 : Pr{let b ← game p P' false A}[b = true] =
      Pr{let u ← $ᵗ (T → M)
         let b ← (simulateQ ((tweakEnc P').realImpl u)
           (derProg id (fun t _ => t) p A.A1 fun st _ => A.A2 st P')).run' ∅}[b = true] := by
    rw [← map_bind, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hreal]
    rfl
  have h1 : Pr{let b ← game p P' true A}[b = true] =
      Pr{let b ← (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
        (derProg id (fun t _ => t) p A.A1 fun st _ => A.A2 st P')).run' (∅, ∅)}[b = true] := by
    rw [ideal_eq p A.A1 (fun st => A.A2 st P')]
    rfl
  rw [h0, h1]
  exact hbd

section Bound

variable [SampleableType P]

/-- **SM-UD, classical ROM, sharp row.** An SM-UD adversary whose first stage evaluates `Th` at
most `q₁` times and whose second stage evaluates it at most `q₂` times has advantage at most
`(q₁ + q₂)/|M|`, for every target cap `p`. Challenge queries are not counted. -/
theorem advantage_le [Fintype T] [Fintype M] (p : ℕ) {σ : Type} {q₁ q₂ : ℕ}
    (A : Adversary P T M N σ q₁ q₂) :
    advantage p A ≤ ((q₁ + q₂ : ℕ) : ℝ) / Fintype.card M := by
  have hc : ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ =
      ((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card M := (div_eq_mul_inv _ _).symm
  have hle : ∀ b : Bool, Pr{let x ← experiment p b A}[x = true] ≤
      Pr{let x ← experiment p (!b) A}[x = true] +
        ((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card M := fun b => by
    simp only [experiment, map_bind]
    refine prEvent_bind_le_bind_add _ _ _ _ _ fun P' => ?_
    rw [← hc]
    cases b
    · exact (prEvent_game_le p P' A).1
    · exact (prEvent_game_le p P' A).2
  rw [advantage, ← toReal_natCast_div_card]
  exact abs_toReal_sub_le (prEvent_ne_top _) (prEvent_ne_top _)
    (natCast_div_card_ne_top M _) (hle true) (hle false)

/-- **SM-UD, classical ROM**, Table 6's form: an adversary making at most `q` evaluations of `Th`
over both stages has advantage at most `q/|M|`. -/
theorem advantage_le_of_le [Fintype T] [Fintype M] (p : ℕ) {σ : Type} {q₁ q₂ q : ℕ}
    (A : Adversary P T M N σ q₁ q₂) (hq : q₁ + q₂ ≤ q) :
    advantage p A ≤ (q : ℝ) / Fintype.card M :=
  (advantage_le p A).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _))

end Bound

end SmUd

end ShrincsSecurity.Notions.Generic.Rows

end
