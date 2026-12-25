module

public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue

/-!
# SM-PRE in the classical random-oracle model, sharp row

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Definition 4.5** (SM-PRE, p. 34) with
`Th` a lazily sampled random oracle, and the classical SM-PRE row of **Table 6** (p. 77),
`(q + 1)/|N| + (q + 1)/|M|`.

## The game

`Th : P × T × M → N` is one lazy random oracle (domain `P × (T × M)`, `SmTcrExcl.ROSpec`), and
`SmPre.experiment p A` is:

1. `Q = []`, `P ←$ P`;
2. `A₁` evaluates `Th` and queries `O(T)`, which returns `⊥` (`none`) and leaves `Q` unchanged if
   `|Q| ≥ p` or some `(T, y') ∈ Q`, and otherwise draws `m ←$ M`, computes `y = Th(P, T, m)` by a
   query to the same random oracle that the adversary queries, appends `(T, y)` to `Q` and returns
   `y` (`chalImpl`, i.e. `HiddenValue.freshChal` recording `(T, y)`);
3. `(j, m*) ← A₂(P)`, with access to `Th`;
4. output `1` iff `Q[j] = (T_j, y_j)` exists and `Th(P, T_j, m*) = y_j`, where `Th(P, T_j, m*)` is a
   final query to the same random oracle (`win`).

Indices `j` are `0`-based; an index outside `Q` loses. The adversary's private randomness is
`unifSpec`, which the paper leaves implicit.

## Main statements

* `SmPre.succ_le`: **SM-PRE, classical ROM, sharp**,
  `Succ ≤ (q₁ + q₂ + 1)/|N| + (q₁ + q₂ + 1)/|M|`, where `q₁` and `q₂` bound the direct
  evaluations of `Th` by the first and by the second stage (`Adversary.bound₁`, `Adversary.bound₂`;
  challenge queries and private coins are not counted); the `+ 1` is the final evaluation of the
  winning check. It holds for every target cap `p`.
* `SmPre.succ_le_of_le`: Table 6's form `(q + 1)/|N| + (q + 1)/|M|` for `q₁ + q₂ ≤ q`, i.e. `q`
  counts the evaluations of `Th` of both stages, as in the caption of Table 6.

## Proof

*The `|M|` part.* The hidden messages are presampled as one uniform `u : T → M`
(`HiddenValue.evalDist_real_eq`), and the game is the real game of VCVio's hidden-seed coupling
for the encoding `T ↦ (P, T, u T)`. The real and ideal games agree until one of the
`q₁ + q₂ + 1` evaluations of `Th` (the final check included) hits a hidden point `(P, T, u T)`,
each with probability at most `1/|M|` (`HiddenValue.prEvent_derProg_le_add_and_ge`).

*The `|N|` part.* In the ideal game the answers `y_T` of the admitted tweaks are independent
uniform values in a separate table. Winning there means that the public table holds `y_{T_j}` at
`(P, T_j, m*)` (`bad_of_mem_support`), a state that is `Bad`: some challenged tweak's answer
appears in the public table at the same tweak. A fresh public value at a challenged tweak is that
tweak's answer with probability `1/|N|`; a challenge at a tweak whose public row already holds `k`
values hits one with probability at most `k/|N|`. The second hazard happens at an uncharged query
and is paid from the potential `#(public entries at unchallenged tweaks)/|N|`, which each charged
evaluation raises by at most `1/|N|` (`potential_step`,
`HiddenValue.prEvent_simulateQ_run_le_of_potential`). So `Bad` has probability at most
`(q₁ + q₂ + 1)/|N|`.

Hypotheses: `[Fintype T]` to draw `u : T → M` (the paper's `p ∈ [|T|]` presumes `T` finite);
`[Fintype M]`, `[Fintype N]` for `|M|`, `|N|`; `DecidableEq` on `P`, `T`, `M` for the lazy table
and the guard, and on `N` for the winning comparison `Th(P, T_j, m*) = y_j`; `SampleableType` on
`P`, `M`, `N` for the uniform draws of the game.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace SmPre

open HiddenValue
open SmTcrExcl (ROSpec IsRO₂Query)

variable (P T M N : Type)

/-- An SM-PRE adversary `A = (A₁, A₂)` with shared state `σ`. The first stage evaluates `Th` at
most `q₁` times and queries `O` freely; the second stage receives `P`, evaluates `Th` at most `q₂`
times, and outputs `(j, m*)`. -/
structure Adversary (σ : Type) (q₁ q₂ : ℕ) where
  /-- The first stage, with access to `Th` and `O`. -/
  A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ
  /-- The second stage: it outputs `(j, m*)`. -/
  A2 : σ → P → OracleComp (unifSpec + ROSpec P T M N) (ℕ × M)
  /-- The first stage evaluates `Th` at most `q₁` times. -/
  bound₁ : A1.IsQueryBoundP (HiddenSlice.IsROQuery P (T × M)) q₁
  /-- The second stage evaluates `Th` at most `q₂` times. -/
  bound₂ : ∀ st P', (A2 st P').IsQueryBoundP (IsRO₂Query P T M) q₂

variable {P T M N} [DecidableEq P] [DecidableEq T] [DecidableEq M] [DecidableEq N]
  [SampleableType M] [SampleableType N]

/-- **The challenge oracle `O(T)`** of Definition 4.5: refuse if `|Q| ≥ p` or some `(T, y') ∈ Q`;
otherwise draw `m ←$ M`, compute `y = Th(P', T, m)` on the shared random oracle, record `(T, y)`
and return `y`. -/
def chalImpl (p : ℕ) (P' : P) :
    QueryImpl (ChalSpec T N) (StateT (List (T × N)) (OracleComp (unifSpec + ROSpec P T M N))) :=
  freshChal Prod.fst Prod.mk p P'

/-- **The winning condition** of Definition 4.5, steps 5–6: `Q[j] = (T_j, y_j)` exists and
`Th(P', T_j, m*) = y_j`, evaluated by a final query to the random oracle. -/
def win (P' : P) (Q : List (T × N)) (out : ℕ × M) : OracleComp (unifSpec + ROSpec P T M N) Bool :=
  match Q[out.1]? with
  | none => pure false
  | some e => (fun y => decide (y = e.2)) <$>
      (unifSpec + ROSpec P T M N).query (.inr (P', (e.1, out.2)))

/-- The second stage followed by the winning check. -/
def cont {σ : Type} (P' : P) (A2 : σ → P → OracleComp (unifSpec + ROSpec P T M N) (ℕ × M))
    (st : σ) (Q : List (T × N)) : OracleComp (unifSpec + ROSpec P T M N) Bool := do
  let out ← A2 st P'
  win P' Q out

section Game

variable [SampleableType P]

/-- **The experiment `SM-PRE_{Th,p}(A)`** of Definition 4.5, with `Th` a lazily sampled random
oracle. -/
def experiment (p : ℕ) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    ProbComp Bool := do
  let P' ← $ᵗ P
  (simulateQ (ROSpec P T M N).romImpl (do
    let z ← (simulateQ (stage1 (chalImpl p P')) A.A1).run []
    let out ← A.A2 z.1 P'
    win P' z.2 out)).run' ∅

/-- **`Succ^{sm-pre}_{Th,p}(A)`** (Definition 4.5). -/
noncomputable def succ (p : ℕ) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) : ℝ≥0∞ :=
  Pr{let b ← experiment p A}[b = true]

end Game

omit [DecidableEq P] [DecidableEq T] [DecidableEq M] [SampleableType M] [SampleableType N] in
theorem isQueryBoundP_cont {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) (P' : P)
    (st : σ) (Q : List (T × N)) :
    (cont P' A.A2 st Q).IsQueryBoundP (IsRO₂Query P T M) (q₂ + 1) := by
  refine isQueryBoundP_bind (A.bound₂ st P') fun out _ => ?_
  unfold win
  split
  · exact trivial
  · rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun _ => Nat.one_pos

/-! ## The ideal game -/

/-- The bad event: the answer of a challenged tweak appears in the public table at that tweak. -/
def Bad (P' : P) (s : SecretEncoding.SplitCache (ROSpec P T M N) T N) : Prop :=
  ∃ t y m, s.2 t = some y ∧ s.1 (P', (t, m)) = some y

/-- The public entries at unchallenged tweaks. -/
def pending (P' : P) (s : SecretEncoding.SplitCache (ROSpec P T M N) T N) : Set (T × M) :=
  {x | s.2 x.1 = none ∧ (s.1 (P', x)).isSome}

/-- The potential: the public entries at unchallenged tweaks, over `|N|`. -/
noncomputable def pot [Fintype N] (P' : P) (s : SecretEncoding.SplitCache (ROSpec P T M N) T N) :
    ℝ≥0∞ :=
  (Fintype.card N : ℝ≥0∞)⁻¹ * ((pending P' s).encard : ℝ≥0∞)

section Potential

variable (P' : P) (C : (ROSpec P T M N).QueryCache) (G : (T →ₒ N).QueryCache)

omit [DecidableEq N] [SampleableType M] [SampleableType N] in
theorem pending_cacheQuery_of_not (x : P × (T × M)) (u : N)
    (hx : ¬ (x.1 = P' ∧ G x.2.1 = none)) :
    pending P' (C.cacheQuery x u, G) = pending P' (C, G) := by
  ext ⟨t', m'⟩
  simp only [pending, Set.mem_ofPred_eq]
  by_cases hk : (P', (t', m')) = x
  · subst hk
    have hG : G t' ≠ none := fun h => hx ⟨rfl, h⟩
    simp [hG]
  · rw [QueryCache.cacheQuery_of_ne _ _ hk]

omit [DecidableEq N] [SampleableType M] [SampleableType N] in
theorem pending_cacheQuery_subset (x : P × (T × M)) (u : N) :
    pending P' (C.cacheQuery x u, G) ⊆ insert x.2 (pending P' (C, G)) := by
  rintro ⟨t', m'⟩ ⟨hG, hC⟩
  by_cases hk : (P', (t', m')) = x
  · subst hk
    exact Set.mem_insert _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ hk] at hC
    exact Set.mem_insert_of_mem _ ⟨hG, hC⟩

omit [SampleableType M] in
/-- **A fresh public value.** At a challenged tweak it is that tweak's answer with probability
`1/|N|`; at an unchallenged tweak it raises the potential by `1/|N|`. -/
theorem step_pub_none [Fintype N] (x : P × (T × M)) (hCx : C x = none) (hb : ¬ Bad P' (C, G)) :
    ∃ h Φ', (∀ z ∈ support
        ((SecretEncoding.idealImpl (ROSpec P T M N) T N (.inl (.inr x))).run (C, G)),
        pot P' z.2 ≤ Φ') ∧
      Pr{let z ← (SecretEncoding.idealImpl (ROSpec P T M N) T N (.inl (.inr x))).run (C, G)}[
        Bad P' z.2] ≤ h ∧
      h + Φ' ≤ pot P' (C, G) + (Fintype.card N : ℝ≥0∞)⁻¹ := by
  rw [SecretEncoding.idealImpl_run_pub_none (st := (C, G)) hCx]
  have hbad : ∀ u : N, Bad P' (C.cacheQuery x u, G) → x.1 = P' ∧ G x.2.1 = some u := by
    rintro u ⟨t', y, m', hG', hC'⟩
    by_cases hk : (P', (t', m')) = x
    · subst hk
      rw [QueryCache.cacheQuery_self] at hC'
      exact ⟨rfl, hG'.trans (congrArg some (Option.some_inj.1 hC').symm)⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hk] at hC'
      exact absurd ⟨t', y, m', hG', hC'⟩ hb
  by_cases hx : x.1 = P' ∧ G x.2.1 = none
  · refine ⟨0, pot P' (C, G) + (Fintype.card N : ℝ≥0∞)⁻¹, fun z hz => ?_, ?_, by simp⟩
    · rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      calc pot P' _ ≤ (Fintype.card N : ℝ≥0∞)⁻¹ *
            (((insert x.2 (pending P' (C, G))).encard : ℝ≥0∞)) := by
            unfold pot
            gcongr
            exact pending_cacheQuery_subset P' C G x u
        _ ≤ (Fintype.card N : ℝ≥0∞)⁻¹ * (((pending P' (C, G)).encard + 1 : ℕ∞) : ℝ≥0∞) := by
            gcongr
            exact Set.encard_insert_le _ _
        _ = _ := by
            rw [ENat.toENNReal_add, ENat.toENNReal_one, mul_add, mul_one]
            rfl
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => ?_]
      rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      obtain ⟨-, h2⟩ := hbad u hz'
      rw [hx.2] at h2
      exact nomatch h2
  · refine ⟨(Fintype.card N : ℝ≥0∞)⁻¹, pot P' (C, G), fun z hz => ?_, ?_,
      le_of_eq (add_comm _ _)⟩
    · rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact le_of_eq (by unfold pot; rw [pending_cacheQuery_of_not P' C G x u hx])
    · rw [prEvent_map]
      by_cases hG : ∃ y₀, x.1 = P' ∧ G x.2.1 = some y₀
      · obtain ⟨y₀, -, hy₀⟩ := hG
        refine le_trans (prEvent_mono _ _ _ fun u hu => ?_)
          (SampleableType.prEvent_uniformSample_eq_singleton y₀).le
        obtain ⟨-, h2⟩ := hbad u hu
        exact Option.some_inj.1 (h2.symm.trans hy₀)
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_]
        · exact zero_le
        obtain ⟨h1, h2⟩ := hbad u hu
        exact hG ⟨u, h1, h2⟩

omit [DecidableEq N] [SampleableType M] in
/-- **A challenge at an unchallenged tweak.** Its fresh answer hits one of the `k` public values
at that tweak with probability at most `k/|N|`, and the potential drops by `k/|N|`. -/
theorem step_der_none [Fintype N] (t : T) (hGt : G t = none) (hb : ¬ Bad P' (C, G)) :
    ∃ h Φ', (∀ z ∈ support ((SecretEncoding.idealImpl (ROSpec P T M N) T N (.inr t)).run (C, G)),
        pot P' z.2 ≤ Φ') ∧
      Pr{let z ← (SecretEncoding.idealImpl (ROSpec P T M N) T N (.inr t)).run (C, G)}[
        Bad P' z.2] ≤ h ∧
      h + Φ' ≤ pot P' (C, G) := by
  rw [SecretEncoding.idealImpl_run_derive_none (st := (C, G)) hGt]
  set K : Set M := {m | (C (P', (t, m))).isSome} with hK
  set S' : Set (T × M) := {x | x ∈ pending P' (C, G) ∧ x.1 ≠ t} with hS'
  have hpend : ∀ u, pending P' (C, G.cacheQuery t u) = S' := fun u => by
    ext ⟨t', m'⟩
    simp only [pending, hS', Set.mem_ofPred_eq]
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [ht]
  have hsplit : pending P' (C, G) = S' ∪ (fun m => (t, m)) '' K := by
    ext ⟨t', m'⟩
    simp only [pending, hS', hK, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    by_cases ht : t' = t
    · subst ht
      simp [hGt]
    · simp [ht]
      intro _ h
      exact absurd h.symm ht
  have hdisj : Disjoint S' ((fun m => (t, m)) '' K) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨m, -, rfl⟩
    exact hx rfl
  refine ⟨(Fintype.card N : ℝ≥0∞)⁻¹ * (K.encard : ℝ≥0∞),
    (Fintype.card N : ℝ≥0∞)⁻¹ * (S'.encard : ℝ≥0∞), fun z hz => ?_, ?_, ?_⟩
  · rw [support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact le_of_eq (by unfold pot; rw [hpend u])
  · rw [prEvent_map]
    refine le_trans (prEvent_mono _ _ _ fun u hu => ?_)
      (prEvent_exists_mem_le_encard_mul ($ᵗ N) K (fun m u => C (P', (t, m)) = some u)
        fun m _ => ?_)
    · obtain ⟨t', y, m, hG', hC'⟩ := hu
      by_cases ht : t' = t
      · subst ht
        rw [QueryCache.cacheQuery_self] at hG'
        dsimp only at hC'
        refine ⟨m, ?_, ?_⟩
        · simp [hK, hC']
        · rw [hC', ← hG']
      · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hG'
        exact absurd ⟨t', y, m, hG', hC'⟩ hb
    · cases hc : C (P', (t, m)) with
      | none =>
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => nomatch hu]
        exact zero_le
      | some v =>
        refine le_trans (prEvent_mono _ _ _ fun u hu => Option.some_inj.1 hu)
          (SampleableType.prEvent_uniformSample_eq_singleton' v).le
  · unfold pot
    rw [hsplit, Set.encard_union_eq hdisj, (Prod.mk_right_injective t).encard_image,
      ENat.toENNReal_add, mul_add, add_comm]

end Potential

omit [SampleableType M] in
/-- **One step of the ideal game against the potential.** A charged (public) step raises `Bad`
or the potential by at most `1/|N|` together; an uncharged step pays its hazard from the
potential. -/
theorem potential_step [Fintype N] (P' : P) (t : (DSpec P T M N).Domain)
    (s : SecretEncoding.SplitCache (ROSpec P T M N) T N) (hb : ¬ Bad P' s) :
    ∃ h Φ', (∀ z ∈ support ((SecretEncoding.idealImpl (ROSpec P T M N) T N t).run s),
        pot P' z.2 ≤ Φ') ∧
      Pr{let z ← (SecretEncoding.idealImpl (ROSpec P T M N) T N t).run s}[Bad P' z.2] ≤ h ∧
      h + Φ' ≤ pot P' s + if IsPubQuery t then (Fintype.card N : ℝ≥0∞)⁻¹ else 0 := by
  have hstay : ∀ mx : ProbComp ((DSpec P T M N).Range t ×
      SecretEncoding.SplitCache (ROSpec P T M N) T N), (∀ z ∈ support mx, z.2 = s) →
      ∃ h Φ', (∀ z ∈ support mx, pot P' z.2 ≤ Φ') ∧ Pr{let z ← mx}[Bad P' z.2] ≤ h ∧
        h + Φ' ≤ pot P' s + if IsPubQuery t then (Fintype.card N : ℝ≥0∞)⁻¹ else 0 :=
    fun mx hmx => ⟨0, pot P' s, fun z hz => (hmx z hz) ▸ le_rfl,
      (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => (hmx z hz) ▸ hb).le,
      by rw [zero_add]; exact le_self_add⟩
  obtain ⟨C, G⟩ := s
  rcases t with (n | x) | t
  · refine hstay _ fun z hz => ?_
    simp only [SecretEncoding.idealImpl, StateT.run_mk, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · cases hCx : C x with
    | some v =>
      refine hstay _ fun z hz => ?_
      rw [SecretEncoding.idealImpl_run_pub_some (st := (C, G)) hCx, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      obtain ⟨h, Φ', h1, h2, h3⟩ := step_pub_none P' C G x hCx hb
      exact ⟨h, Φ', h1, h2, by simpa [IsPubQuery] using h3⟩
  · cases hGt : G t with
    | some y =>
      refine hstay _ fun z hz => ?_
      rw [SecretEncoding.idealImpl_run_derive_some (st := (C, G)) hGt, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      obtain ⟨h, Φ', h1, h2, h3⟩ := step_der_none P' C G t hGt hb
      exact ⟨h, Φ', h1, h2, by simpa [IsPubQuery] using h3⟩

/-- The recorded answers of the challenge list are stored in the ideal table. -/
def Rec (s : List (T × N) × SecretEncoding.SplitCache (ROSpec P T M N) T N) : Prop :=
  ∀ e ∈ s.1, s.2.2 e.1 = some e.2

omit [DecidableEq N] [SampleableType M] in
theorem preservesInv_rec (p : ℕ) :
    QueryImpl.PreservesInv (idealFlat (P := P) (M := M) (N := N) Prod.fst Prod.mk p)
      (Rec (P := P) (T := T) (M := M) (N := N)) := by
  rintro (n | x | t) ⟨Q, C, G⟩ hs z hz
  · rw [idealFlat_run_unif, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · rw [idealFlat_run_ro, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · by_cases h : Refused Prod.fst p Q t
    · rw [idealFlat_run_refused _ _ p Q C G t h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    · rw [idealFlat_run_chal _ _ p Q C G t h, support_map] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      obtain ⟨-, h1, h2, h3⟩ := mem_support_idealImpl_derive hr
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · by_cases het : e.1 = t
        · have he' := hs e he
          rw [het] at he' ⊢
          rw [h1, h3 _ he']
        · rw [h2 _ het]
          exact hs e he
      · exact h1

omit [SampleableType M] in
/-- **Winning in the ideal game is bad.** If the ideal game outputs `1`, the public table holds the
answer `y_j` of the challenged tweak `T_j` at `(P', T_j, m*)`. -/
theorem bad_of_mem_support (p : ℕ) (P' : P) {σ : Type}
    (A1 : OracleComp (unifSpec + (ROSpec P T M N + ChalSpec T N)) σ)
    (A2 : σ → P → OracleComp (unifSpec + ROSpec P T M N) (ℕ × M))
    {z : Bool × SecretEncoding.SplitCache (ROSpec P T M N) T N}
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
      (derProg Prod.fst Prod.mk p A1 (cont P' A2))).run (∅, ∅))) (hwin : z.1 = true) :
    Bad P' z.2 := by
  simp only [derProg, simulateQ_bind, StateT.run_bind,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hrec : Rec w.2 := simulateQ_run_preservesInv _ _ (preservesInv_rec p) A1 _
    (by simp [Rec]) w hw
  rw [run_simulateQ_idealImpl_lift, support_map] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  simp only [cont, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hv
  obtain ⟨o, -, hv⟩ := hv
  dsimp only at hwin ⊢
  unfold win at hv
  cases hQ : w.2.1[o.1.1]? with
  | none =>
    rw [hQ] at hv
    simp at hv
    rw [hv] at hwin
    exact absurd hwin Bool.false_ne_true
  | some e =>
    rw [hQ] at hv
    simp only [simulateQ_map, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_map, support_map] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    dsimp only at hwin ⊢
    rw [decide_eq_true_eq] at hwin
    have h1 := (mem_support_randomOracle_run hr).1
    rw [hwin] at h1
    exact ⟨e.1, e.2, o.1.2, hrec e (List.mem_of_getElem? hQ), h1⟩

omit [SampleableType M] in
/-- **The ideal game.** With the answers of the admitted tweaks drawn independently of `Th`, the
adversary wins with probability at most `(q₁ + q₂ + 1)/|N|`. -/
theorem prEvent_ideal_le [Fintype N] (p : ℕ) (P' : P) {σ : Type} {q₁ q₂ : ℕ}
    (A : Adversary P T M N σ q₁ q₂) :
    Pr{let b ← (simulateQ (SecretEncoding.idealImpl (ROSpec P T M N) T N)
        (derProg Prod.fst Prod.mk p A.A1 (cont P' A.A2))).run' (∅, ∅)}[b = true] ≤
      ((q₁ + (q₂ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ := by
  have hbad := prEvent_simulateQ_run_le_of_potential
    (SecretEncoding.idealImpl (ROSpec P T M N) T N) IsPubQuery (Bad P') (pot P')
    (Fintype.card N : ℝ≥0∞)⁻¹ (fun t s hb => potential_step P' t s hb) _
    (isQueryBoundP_derProg Prod.fst Prod.mk p A.bound₁ fun st Q => isQueryBoundP_cont A P' st Q)
    (∅, ∅) (by rintro ⟨_, _, _, h, -⟩; exact nomatch h)
  have hpot : pot P' ((∅, ∅) : SecretEncoding.SplitCache (ROSpec P T M N) T N) = 0 := by
    simp [pot, pending]
  rw [hpot, zero_add] at hbad
  rw [StateT.run'_eq, prEvent_map]
  exact (prEvent_mono_of_support _ _ _ fun z hz hwin =>
    bad_of_mem_support p P' A.A1 A.A2 hz hwin).trans hbad

/-! ## The bound -/

/-- The game for a fixed parameter `P'`. -/
def game (p : ℕ) (P' : P) {σ : Type} {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    ProbComp Bool :=
  (simulateQ (ROSpec P T M N).romImpl (do
    let z ← (simulateQ (stage1 (chalImpl p P')) A.A1).run []
    cont P' A.A2 z.1 z.2)).run' ∅

/-- For a fixed parameter, the adversary wins with probability at most
`(q₁ + q₂ + 1)/|N| + (q₁ + q₂ + 1)/|M|`. -/
theorem prEvent_game_le [Fintype T] [Fintype M] [Fintype N] (p : ℕ) (P' : P) {σ : Type}
    {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    Pr{let b ← game p P' A}[b = true] ≤
      ((q₁ + (q₂ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ +
        ((q₁ + (q₂ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ := by
  have hreal := evalDist_real_eq (M := M) (key := Prod.fst) (mk := Prod.mk) (fun _ _ => rfl) p P'
    A.A1 (cont P' A.A2)
  have hbd := (prEvent_derProg_le_add_and_ge Prod.fst Prod.mk p P' A.bound₁
    (cont := cont P' A.A2) (fun st Q => isQueryBoundP_cont A P' st Q) (· = true)).1
  have h0 : Pr{let b ← game p P' A}[b = true] =
      Pr{let u ← $ᵗ (T → M)
         let b ← (simulateQ ((tweakEnc P').realImpl u)
           (derProg Prod.fst Prod.mk p A.A1 (cont P' A.A2))).run' ∅}[b = true] := by
    rw [← map_bind, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hreal]
    rfl
  rw [h0]
  exact hbd.trans (add_le_add (prEvent_ideal_le p P' A) le_rfl)

/-- **SM-PRE, classical ROM, sharp row.** An SM-PRE adversary whose first stage evaluates `Th` at
most `q₁` times and whose second stage evaluates it at most `q₂` times succeeds with probability
at most `(q₁ + q₂ + 1)/|N| + (q₁ + q₂ + 1)/|M|`, for every target cap `p`. Challenge queries are
not counted; the `+ 1` is the final evaluation of the winning check. -/
theorem succ_le [Fintype T] [Fintype M] [Fintype N] [SampleableType P] (p : ℕ) {σ : Type}
    {q₁ q₂ : ℕ} (A : Adversary P T M N σ q₁ q₂) :
    succ p A ≤ (q₁ + q₂ + 1) / Fintype.card N + (q₁ + q₂ + 1) / Fintype.card M := by
  refine prEvent_bind_le_of_forall_le _ _ _ fun P' => (prEvent_game_le p P' A).trans
    (le_of_eq ?_)
  simp only [ENNReal.div_eq_inv_mul, Nat.cast_add, Nat.cast_one, add_assoc, mul_comm]

/-- **SM-PRE, classical ROM**, Table 6's form: an adversary making at most `q` evaluations of
`Th` over both stages succeeds with probability at most `(q + 1)/|N| + (q + 1)/|M|`. -/
theorem succ_le_of_le [Fintype T] [Fintype M] [Fintype N] [SampleableType P] (p : ℕ)
    {σ : Type} {q₁ q₂ q : ℕ} (A : Adversary P T M N σ q₁ q₂) (hq : q₁ + q₂ ≤ q) :
    succ p A ≤ (q + 1) / Fintype.card N + (q + 1) / Fintype.card M := by
  have hq' : (q₁ + q₂ + 1 : ℝ≥0∞) ≤ q + 1 := by
    gcongr
    exact_mod_cast hq
  exact (succ_le p A).trans (add_le_add (ENNReal.div_le_div_right hq' _)
    (ENNReal.div_le_div_right hq' _))

end SmPre

end ShrincsSecurity.Notions.Generic.Rows

end
