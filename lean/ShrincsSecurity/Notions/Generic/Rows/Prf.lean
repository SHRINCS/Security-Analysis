module

public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue

/-!
# PRF in the classical random-oracle model, sharp row

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Definition 4.3** (PRF, pp. 32–33) with
the keyed hash function `F : K × M → N` a lazily sampled random oracle, and the classical PRF row
of **Table 6** (p. 77), `q/|K|`.

## The game

`F` is one lazy random oracle on `K × M` (`HiddenSlice.ROSpec K M N`), which the adversary queries
directly; this is the public function `F(·, ·)` of the remark after Definition 4.3 (p. 33).
`Prf.experiment p b A` is, for the bit `b`:

1. `k ←$ K`;
2. `A` evaluates `F` and queries the challenge oracle `O(m, b)`, which returns `⊥` (`none`) once
   `A` has made `p` challenge queries (a counter in the oracle's state), and otherwise returns, for
   `b = 0`, `F(k, m)`, evaluated by a query to the same random oracle that the adversary queries
   (`realChal`), and for `b = 1`, `G(m)` for a function `G : M → N` lazily sampled in the oracle's
   state, independent of `F` (`idealChal`);
3. the experiment outputs the bit of `A`.

The lazily sampled `G` is distributed as the paper's `G ←$ G(M, N)` and answers repeated inputs
consistently. `Prf.advantage` is `Adv^{prf}_{F,p}(A) = |Pr[⇒ 1 | b = 1] − Pr[⇒ 1 | b = 0]|`, as on
p. 33. The adversary's private randomness is `unifSpec`, which the paper leaves implicit.

## Main statements

* `Prf.advantage_le`: **PRF, classical ROM, sharp**, `Adv ≤ q/|K|`, where `q` bounds the
  adversary's direct evaluations of `F` (`Adversary.bound`); challenge queries are not counted and
  the bound holds for every cap `p`. This is the remark on p. 33: the advantage is driven by the
  adversary's own evaluations of `F`, not by the challenge queries counted by `p`.
* `Prf.advantage_le_of_le`: the bound `q'/|K|` for every `q'` with `q ≤ q'`.

## Proof

The game is VCVio's hidden-seed coupling (`SecretEncoding`) for the encoding `m ↦ (k, m)` of the
secret key `k` (`prfEnc`): `b = 0` is its real game (`real_eq`) and `b = 1` its ideal game
(`ideal_eq`), with the challenge oracle as a counting layer that turns admitted challenges into
derivation queries (`capped`). The two agree until the adversary evaluates `F` at a point `(k, ·)`;
for `k` drawn independently of the ideal game, each of the `q` evaluations has key `k` with
probability `1/|K|` (`HiddenValue.prEvent_realImpl_le_add_and_ge`).

Hypotheses: `[Fintype K]` for `|K|`; `DecidableEq` on `K` and `M` for the lazy tables;
`SampleableType` on `K` and `N` for the uniform draws of the game.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace Prf

open HiddenValue
open HiddenSlice (ROSpec IsROQuery)

variable (K M N : Type)

/-- The challenge oracle `O(m, b)`: `none` is `⊥`. -/
abbrev ChalSpec : OracleSpec M := M →ₒ Option N

/-- A PRF adversary that evaluates `F` at most `q` times and queries `O` freely. -/
structure Adversary (q : ℕ) where
  /-- The distinguisher, with access to `F` and `O`; it outputs the bit `b'`. -/
  run : OracleComp (unifSpec + (ROSpec K M N + ChalSpec M N)) Bool
  /-- The adversary evaluates `F` at most `q` times. -/
  bound : run.IsQueryBoundP (IsROQuery K M) q

variable {K M N} [DecidableEq K] [DecidableEq M] [SampleableType N]

/-- The adversary's oracles: private coins and `F` forwarded, `O` answered by `chal`. -/
def stage {σ : Type}
    (chal : QueryImpl (ChalSpec M N) (StateT σ (OracleComp (unifSpec + ROSpec K M N)))) :
    QueryImpl (unifSpec + (ROSpec K M N + ChalSpec M N))
      (StateT σ (OracleComp (unifSpec + ROSpec K M N)))
  | .inl n => liftM ((unifSpec + ROSpec K M N).query (.inl n))
  | .inr (.inl x) => liftM ((unifSpec + ROSpec K M N).query (.inr x))
  | .inr (.inr m) => chal m

/-- The `b = 0` branch of `O`: after `p` challenge queries return `⊥`, otherwise `F(k, m)`, a
query to the random oracle `F`. The state counts the challenge queries. -/
def realChal (p : ℕ) (k : K) :
    QueryImpl (ChalSpec M N) (StateT ℕ (OracleComp (unifSpec + ROSpec K M N))) :=
  fun m => StateT.mk fun c =>
    if p ≤ c then pure (none, c)
    else (fun y => (some y, c + 1)) <$> (unifSpec + ROSpec K M N).query (.inr (k, m))

/-- The `b = 1` branch of `O`: after `p` challenge queries return `⊥`, otherwise `G(m)`, for `G`
lazily sampled in the oracle's state. -/
def idealChal (p : ℕ) : QueryImpl (ChalSpec M N)
    (StateT (ℕ × (M →ₒ N).QueryCache) (OracleComp (unifSpec + ROSpec K M N))) :=
  fun m => StateT.mk fun s =>
    if p ≤ s.1 then pure (none, s)
    else (fun z => (some z.1, (s.1 + 1, z.2))) <$>
      liftComp (((M →ₒ N).randomOracle m).run s.2) (unifSpec + ROSpec K M N)

section Game

variable [SampleableType K]

/-- **The experiment `PRF_{F,p}(A)`** of Definition 4.3, with `F` a lazily sampled random oracle,
for the bit `b`. -/
def experiment (p : ℕ) (b : Bool) {q : ℕ} (A : Adversary K M N q) : ProbComp Bool := do
  let k ← $ᵗ K
  match b with
  | false =>
    (simulateQ (ROSpec K M N).romImpl
      ((simulateQ (stage (realChal p k)) A.run).run' 0)).run' ∅
  | true =>
    (simulateQ (ROSpec K M N).romImpl
      ((simulateQ (stage (idealChal p)) A.run).run' (0, ∅))).run' ∅

/-- **`Adv^{prf}_{F,p}(A)`** (Definition 4.3). -/
noncomputable def advantage (p : ℕ) {q : ℕ} (A : Adversary K M N q) : ℝ :=
  |(Pr{let b ← experiment p true A}[b = true]).toReal -
    (Pr{let b ← experiment p false A}[b = true]).toReal|

end Game

/-! ## The hidden-seed coupling -/

/-- The secret key as a secret encoding: the derivation of `m` is read at `(k, m)`. -/
def prfEnc : SecretEncoding (ROSpec K M N) K M N where
  enc k m := (k, m)
  range_eq _ _ := rfl
  injective _ _ _ h := congrArg Prod.snd h

/-- The challenge oracle as a counting layer that turns admitted challenges into derivation
queries. -/
def capImpl (p : ℕ) : QueryImpl (unifSpec + (ROSpec K M N + ChalSpec M N))
    (StateT ℕ (OracleComp ((ROSpec K M N).withDerivations M N)))
  | .inl n => liftM (((ROSpec K M N).withDerivations M N).query (.inl (.inl n)))
  | .inr (.inl x) => liftM (((ROSpec K M N).withDerivations M N).query (.inl (.inr x)))
  | .inr (.inr m) => StateT.mk fun c =>
    if p ≤ c then pure (none, c)
    else (fun y => (some y, c + 1)) <$> ((ROSpec K M N).withDerivations M N).query (.inr m)

/-- The adversary with its challenge oracle, as a program of the derivation world. -/
def capped (p : ℕ) {q : ℕ} (A : Adversary K M N q) :
    OracleComp ((ROSpec K M N).withDerivations M N) Bool :=
  (simulateQ (capImpl p) A.run).run' 0

/-- **The `b = 0` branch is the real hidden-seed game.** -/
theorem real_eq (p : ℕ) (k : K) {q : ℕ} (A : Adversary K M N q) :
    (simulateQ (ROSpec K M N).romImpl ((simulateQ (stage (realChal p k)) A.run).run' 0)).run' ∅ =
      (simulateQ (prfEnc.realImpl k) (capped p A)).run' ∅ := by
  have himpl : ((prfEnc (M := M) (N := N)).deriveImpl k).mapStateTBase (capImpl p) =
      stage (realChal (M := M) (N := N) p k) := by
    funext t
    refine StateT.ext fun c => ?_
    rcases t with n | x | m
    · simp [QueryImpl.mapStateTBase, capImpl, stage, SecretEncoding.deriveImpl]
    · simp [QueryImpl.mapStateTBase, capImpl, stage, SecretEncoding.deriveImpl]
    · by_cases h : p ≤ c
      · simp [QueryImpl.mapStateTBase, capImpl, stage, realChal, h]
      · simp [QueryImpl.mapStateTBase, capImpl, stage, realChal, h, SecretEncoding.deriveImpl,
          prfEnc]
  rw [capped, SecretEncoding.realImpl, QueryImpl.simulateQ_compose,
    QueryImpl.simulateQ_mapStateTBase_run' (prfEnc.deriveImpl k) (capImpl p), himpl]

/-- The ideal hidden-seed game with the counting layer, flattened to `(count, (cache, table))`. -/
noncomputable def idealCapFlat (p : ℕ) : QueryImpl (unifSpec + (ROSpec K M N + ChalSpec M N))
    (StateT (ℕ × SecretEncoding.SplitCache (ROSpec K M N) M N) ProbComp) :=
  ((SecretEncoding.idealImpl (ROSpec K M N) M N).mapStateTBase (capImpl p)).flattenStateT

/-- The `b = 1` game, flattened to `((count, G), cache)`. -/
noncomputable def oneFlat (p : ℕ) : QueryImpl (unifSpec + (ROSpec K M N + ChalSpec M N))
    (StateT ((ℕ × (M →ₒ N).QueryCache) × (ROSpec K M N).QueryCache) ProbComp) :=
  ((ROSpec K M N).romImpl.mapStateTBase (stage (idealChal p))).flattenStateT

/-- Reassociating the two states. -/
def proj (s : ℕ × SecretEncoding.SplitCache (ROSpec K M N) M N) :
    (ℕ × (M →ₒ N).QueryCache) × (ROSpec K M N).QueryCache :=
  ((s.1, s.2.2), s.2.1)

theorem proj_step (p : ℕ) (t : (unifSpec + (ROSpec K M N + ChalSpec M N)).Domain)
    (s : ℕ × SecretEncoding.SplitCache (ROSpec K M N) M N) :
    Prod.map id proj <$> (idealCapFlat p t).run s = (oneFlat p t).run (proj s) := by
  obtain ⟨c, C, G⟩ := s
  rcases t with n | x | m
  · simp [idealCapFlat, oneFlat, capImpl, stage, SecretEncoding.idealImpl, proj, unifFwdImpl]
  · simp [idealCapFlat, oneFlat, capImpl, stage, SecretEncoding.idealImpl, proj]
  · by_cases h : p ≤ c
    · simp [idealCapFlat, oneFlat, capImpl, stage, idealChal, proj, h]
    · simp [idealCapFlat, oneFlat, capImpl, stage, idealChal, SecretEncoding.idealImpl, proj, h,
        roSim.run_liftM]

/-- **The `b = 1` branch is the ideal hidden-seed game.** -/
theorem ideal_eq (p : ℕ) {q : ℕ} (A : Adversary K M N q) :
    (simulateQ (ROSpec K M N).romImpl
        ((simulateQ (stage (idealChal p)) A.run).run' (0, ∅))).run' ∅ =
      (simulateQ (SecretEncoding.idealImpl (ROSpec K M N) M N) (capped p A)).run' (∅, ∅) := by
  have hL : (simulateQ (ROSpec K M N).romImpl
        ((simulateQ (stage (idealChal p)) A.run).run' (0, ∅))).run' ∅ =
      (fun z => z.1) <$> (simulateQ (oneFlat p) A.run).run (proj (0, (∅, ∅))) := by
    simp only [StateT.run'_eq, simulateQ_map, StateT.run_map,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map, oneFlat]
    rfl
  have hR : (simulateQ (SecretEncoding.idealImpl (ROSpec K M N) M N) (capped p A)).run' (∅, ∅) =
      (fun z => z.1) <$> (simulateQ (idealCapFlat p) A.run).run (0, (∅, ∅)) := by
    simp only [capped, StateT.run'_eq, simulateQ_map, StateT.run_map,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map, idealCapFlat]
  rw [hL, hR, ← OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ proj (proj_step p),
    Functor.map_map]
  rfl

/-! ## The bound -/

omit [DecidableEq K] [DecidableEq M] [SampleableType N] in
/-- A point of `F` has the hidden key with probability `1/|K|`. -/
theorem prEvent_mem_range_prfEnc_le [Fintype K] [SampleableType K] (x : K × M) :
    Pr{let k ← $ᵗ K}[x ∈ Set.range ((prfEnc (N := N)).enc k)] ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ _ fun k hk => ?_)
    (SampleableType.prEvent_uniformSample_eq_singleton x.1).le
  obtain ⟨m, rfl⟩ := hk
  rfl

omit [DecidableEq K] [DecidableEq M] [SampleableType N] in
/-- The derivation-world program makes at most `q` evaluations of `F`. -/
theorem isQueryBoundP_capped (p : ℕ) {q : ℕ} (A : Adversary K M N q) :
    (capped p A).IsQueryBoundP IsPubQuery q := by
  unfold capped
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_of_step A.bound ?_ ?_ 0
  · rintro (n | x | m) ht c
    · exact absurd ht id
    · simp [capImpl, IsPubQuery]
    · exact absurd ht id
  · rintro (n | x | m) ht c
    · simp [capImpl, IsPubQuery]
    · exact absurd trivial ht
    · simp only [capImpl, StateT.run_mk]
      split_ifs <;> simp [IsPubQuery]

/-- **PRF, classical ROM, sharp row.** A PRF adversary that evaluates `F` at most `q` times has
advantage at most `q/|K|`, for every cap `p` on its challenge queries, which are not counted. -/
theorem advantage_le [Fintype K] [SampleableType K] (p : ℕ) {q : ℕ} (A : Adversary K M N q) :
    advantage p A ≤ (q : ℝ) / Fintype.card K := by
  have h := prEvent_realImpl_le_add_and_ge (prfEnc (M := M) (N := N)) (ms := $ᵗ K)
    prEvent_mem_range_prfEnc_le (isQueryBoundP_capped p A) (· = true)
  rw [← div_eq_mul_inv] at h
  have e0 : Pr{let b ← experiment p false A}[b = true] =
      Pr{let s ← $ᵗ K
         let z ← (simulateQ (prfEnc.realImpl s) (capped p A)).run ∅}[z.1 = true] := by
    simp only [experiment]
    simp only [real_eq]
    simp only [StateT.run'_eq, map_bind, Functor.map_map]
  have e1 : Pr{let b ← experiment p true A}[b = true] =
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl (ROSpec K M N) M N)
        (capped p A)).run (∅, ∅)}[z.1 = true] := by
    simp only [experiment]
    simp only [ideal_eq]
    simp only [StateT.run'_eq, map_bind, Functor.map_map]
    exact OracleComp.prEvent_bind_const _ _
  rw [advantage, e0, e1, ← toReal_natCast_div_card]
  exact abs_toReal_sub_le (prEvent_ne_top _) (prEvent_ne_top _) (natCast_div_card_ne_top K q)
    h.2 h.1

/-- **PRF, classical ROM**: the bound `q'/|K|` for every `q'` with `q ≤ q'`. -/
theorem advantage_le_of_le [Fintype K] [SampleableType K] (p : ℕ) {q q' : ℕ}
    (A : Adversary K M N q) (hq : q ≤ q') :
    advantage p A ≤ (q' : ℝ) / Fintype.card K :=
  (advantage_le p A).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _))

end Prf

end ShrincsSecurity.Notions.Generic.Rows

end
