module

public import ShrincsSecurity.Notions.Generic.Rows.TargetSlice

/-!
# `S-TCR(Prop)` in the classical random-oracle model, sharp row

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Definition 4.8** (`S-TCR(Prop)`,
pp. 36–37) with `Th` a lazily sampled random oracle, and the classical `S-TCR(+C)` row of
**Table 6** (p. 77), `(2q+1)/|N| + 2q/|P|`.

## The game

`CollectionLemma.stcrGame emb prop p A` is the stand-alone bounded `S-TCR(Prop)` experiment in the
random-oracle model (Game 0 of Lemma C.9 for `CollectionLemma.stcrInterface`), with counter bound
`B` (in SHRINCS `B = 2^c`): `Th : P × T × X → N` is one lazy random oracle, message–counter pairs
enter `X` through `emb : M × Fin B → X` (the paper's `m ∥ i`), and

1. `P ←$ P`, `Q = []`;
2. `A₁` evaluates `Th` and queries `O^Prop(T, m)`, which returns `⊥` (`none`) if `|Q| ≥ p` or the
   tweak `T` was already challenged; otherwise it searches `i = 0, 1, …, B − 1` for the least `i`
   with `Prop(Th(P, T, m ∥ i)) = 1`, records `(T, (m, i))` (or `(T, ⊥)` if the search is
   exhausted) and returns `(Th(P, T, m ∥ i), i)` (or `⊥`);
3. `(j, (m*, ctr)) ← A₂(P)`, with access to `Th`;
4. output `1` iff `Q[j] = (T_j, (m_j, i_j))` exists, `m* ≠ m_j` and
   `Th(P, T_j, m_j ∥ i_j) = Th(P, T_j, m* ∥ ctr)`.

This is the repo's bounded `S-TCR(Prop)` discipline (`Notions/STCR.lean`, deviation "searches that
do not terminate"): the paper's search over `ℕ` is capped at `B`, an exhausted search still uses up
its tweak and cannot be named, and the adversary's counter `ctr` ranges over `Fin B`. This is the
game that Lemma 4.1 (`CollectionLemma.prEvent_stcrCollGame_le`) reaches from the collection
experiment.

## Main statements

* `succ_le`: **`S-TCR(Prop)`, classical ROM, sharp**,
  `Pr[S-TCR(Prop) ⇒ 1] ≤ (q₂ + 1)/|N| + q₁/|P|`, for every predicate `Prop`, target cap `p` and
  counter bound `B`, where `q₁` bounds the first stage's and `q₂` the second stage's evaluations of
  `Th`; hypothesis `Function.Injective emb`. The challenger's own search evaluations are not
  counted.
* `succ_le_of_le`, `succ_le_table6`: the single-`q` form `(q + 1)/|N| + q/|P|` and the comparison
  with Table 6's `(2q + 1)/|N| + 2q/|P|`.

## Proof

Lemma C.9 for the first stage (`q₁/|P|`), then the one-target-per-tweak Game 1 argument
(`TargetSlice.prEvent_game1_le`). The target of an entry `(T_j, (m_j, i_j))` is the point
`m_j ∥ i_j` at tweak `T_j`; its solutions are the points `m* ∥ ctr` with `m* ≠ m_j`. In the first
stage of Game 1, the challenger evaluates `g` only at points `m ∥ c` of the challenged message of a
fresh tweak, so every filled point at `T_j` carries the message `m_j`, and (by injectivity of `emb`)
no solution is filled: the state is not bad. The second stage and the final comparison cost
`(q₂ + 1)/|N|` as for SM-TCR.

**The predicate plays no role.** The suggested argument "the challenger's search points
`(m_j, c < i_j)` fail `Prop`, so they differ from the target value" is not needed: every search
point carries the message `m_j` and the winning condition demands `m* ≠ m_j`, so search points are
never solutions, whatever their values. The bound holds for every `Prop`, including the
degenerate `Prop ≡ 1`, where `S-TCR(Prop)` is SM-TCR on `m ∥ 0`. One target per tweak holds because
the challenge oracle refuses a challenged tweak, exhausted searches included.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace STcrProp

open HiddenSlice CollectionLemma TargetSlice

variable {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M]
  [DecidableEq N] [SampleableType N] {B : ℕ}

/-- The target of an entry `(T_j, (m_j, i_j))`: the point `m_j ∥ i_j`, solved by `m* ∥ ctr` with
`m* ≠ m_j`. -/
def target (emb : M × Fin B → X) (t : T) (r : M × Fin B) : Target T X :=
  (t, emb r, fun x => ∃ m c, m ≠ r.1 ∧ x = emb (m, c))

/-- The targets of the challenge history: one per entry with a valid counter. -/
def targets (emb : M × Fin B → X) (Q : STCRHistory T M B) : List (Target T X) :=
  Q.filterMap fun e => e.2.map (target emb e.1)

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem mem_targets {emb : M × Fin B → X} {Q : STCRHistory T M B} {a : Target T X} :
    a ∈ targets emb Q ↔ ∃ t r, (t, some r) ∈ Q ∧ a = target emb t r := by
  simp only [targets, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨t, o⟩, he, r, rfl, rfl⟩
    exact ⟨t, r, he, rfl⟩
  · rintro ⟨t, r, he, rfl⟩
    exact ⟨(t, some r), he, r, rfl, rfl⟩

/-- The invariant of Game 1's first stage: the slice is good for the targets, the challenged tweaks
are distinct, and every filled point lies at a challenged tweak and, for an entry with a valid
counter, carries its message. -/
def Inv (emb : M × Fin B → X)
    (st : (Table P (T × X) N × Slice (T × X) N) × STCRHistory T M B) : Prop :=
  Good (targets emb st.2) st.1.2 ∧ (∀ a ∈ st.2, ∀ b ∈ st.2, a.1 = b.1 → a = b) ∧
    ∀ x, st.1.2 x ≠ none → ∃ e ∈ st.2, x.1 = e.1 ∧ ∀ r, e.2 = some r → ∃ c, x.2 = emb (r.1, c)

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem good_of_distinct {emb : M × Fin B → X} {Q : STCRHistory T M B} {g : Slice (T × X) N}
    (hfill : ∀ t r, (t, some r) ∈ Q → g (t, emb r) ≠ none)
    (hdist : ∀ a ∈ Q, ∀ b ∈ Q, a.1 = b.1 → a = b) :
    Good (targets emb Q) g := by
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨t, r, he, rfl⟩ := mem_targets.1 ha
    exact hfill t r he
  · obtain ⟨t, r, he, rfl⟩ := mem_targets.1 ha
    obtain ⟨t', r', he', rfl⟩ := mem_targets.1 hb
    cases hdist _ he _ he' hab
    rfl

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem not_bad_of_inv {emb : M × Fin B → X} (hemb : Function.Injective emb)
    {st : (Table P (T × X) N × Slice (T × X) N) × STCRHistory T M B} (h : Inv emb st) :
    ¬ Bad (targets emb st.2) st.1.2 := by
  rintro ⟨a, ha, x, hW, hne, -⟩
  obtain ⟨t, r, he, rfl⟩ := mem_targets.1 ha
  obtain ⟨m, c, hm, rfl⟩ := hW
  obtain ⟨e', he', ht, hmsg⟩ := h.2.2 _ hne
  cases h.2.1 _ he _ he' ht
  obtain ⟨c', hc'⟩ := hmsg r rfl
  exact hm (congrArg Prod.fst (hemb hc'))

omit [DecidableEq P] [DecidableEq X] [DecidableEq M] [DecidableEq N] [SampleableType N] in
theorem not_mem_of_not_refused {p : ℕ} {Q : STCRHistory T M B} {d : T × M}
    (h : stcrRefused p Q d = false) : ∀ e ∈ Q, e.1 ≠ d.1 := by
  intro e he hed
  have : (Q.any fun e => decide (e.1 = d.1)) = true := List.any_eq_true.2 ⟨e, he, by simp [hed]⟩
  simp [stcrRefused, this] at h

omit [DecidableEq P] [DecidableEq M] [DecidableEq N] in
/-- **The challenger's search on `g`.** Searching counters `i, i + 1, …` for `(T, m)` on `g` only
adds entries to `g`, all at points `m ∥ c` of the tweak `T`, leaves the `Th` table alone, and a
found counter `ctr` has its value `y` stored at `m ∥ ctr`. -/
theorem mem_support_search (emb : M × Fin B → X) (prop : N → Bool) (t : T) (m : M) :
    ∀ (i rem : ℕ) (h : i + rem = B) (st : Table P (T × X) N × Slice (T × X) N)
      (z : Option (N × Fin B) × (Table P (T × X) N × Slice (T × X) N)),
      z ∈ support ((simulateQ sliceImpl₁ (stcrSearchAux emb prop t m i rem h)).run st) →
      z.2.1 = st.1 ∧ (∀ x, st.2 x ≠ none → z.2.2 x = st.2 x) ∧
        (∀ x, z.2.2 x ≠ none → st.2 x ≠ none ∨ (x.1 = t ∧ ∃ c, x.2 = emb (m, c))) ∧
        ∀ y ctr, z.1 = some (y, ctr) → z.2.2 (t, emb (m, ctr)) = some y
  | _, 0, _, st, z, hz => by
    simp only [stcrSearchAux, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun _ _ => rfl, fun _ hx => .inl hx, fun _ _ h => nomatch h⟩
  | i, rem + 1, h, st, z, hz => by
    rw [stcrSearchAux, simulateQ_bind, StateT.run_bind, run_simulateQ_sliceImpl₁_sliceQuery,
      bind_map_left, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hw1, hw2⟩ := mem_support_lazyStep hw
    set pt : T × X := (t, emb (m, ⟨i, by omega⟩))
    have hext : ∀ x, st.2 x ≠ none → Function.update st.2 pt (some w.1) x = st.2 x := by
      intro x hx
      by_cases hxp : x = pt
      · subst hxp
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
        rw [Function.update_self, hv, hw2 v hv]
      · exact Function.update_of_ne hxp _ _
    have hnew : ∀ x, Function.update st.2 pt (some w.1) x ≠ none →
        st.2 x ≠ none ∨ (x.1 = t ∧ ∃ c, x.2 = emb (m, c)) := by
      intro x hx
      by_cases hxp : x = pt
      · exact .inr ⟨by rw [hxp], ⟨i, by omega⟩, by rw [hxp]⟩
      · rw [Function.update_of_ne hxp] at hx
        exact .inl hx
    dsimp only at hz
    split_ifs at hz with hp
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [hw1]; exact hext
      · rw [hw1]; exact hnew
      · rintro y ctr hyc
        simp only [Option.some.injEq, Prod.mk.injEq] at hyc
        obtain ⟨rfl, rfl⟩ := hyc
        rw [hw1, Function.update_self]
    · obtain ⟨h1, h2, h3, h4⟩ := mem_support_search emb prop t m (i + 1) rem (by omega)
        (st.1, w.2) z hz
      rw [hw1] at h2 h3
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_, h4⟩
      · rw [h2 x (by rw [hext x hx]; exact hx), hext x hx]
      · rcases h3 x hx with hx' | hx'
        · exact hnew x hx'
        · exact .inr hx'

omit [DecidableEq P] in
/-- A first-stage challenge in Game 1: refused, or a search on `g` at a fresh tweak. -/
theorem mem_support_sigmaStep (emb : M × Fin B → X) (prop : N → Bool) (p : ℕ) (d : T × M)
    (st : (Table P (T × X) N × Slice (T × X) N) × STCRHistory T M B)
    {z : Option (Option (N × Fin B)) × ((Table P (T × X) N × Slice (T × X) N) ×
      STCRHistory T M B)}
    (hz : z ∈ support ((sigmaStep (stcrInterface emb prop p) sliceImpl₁ d).run st)) :
    z.2 = st ∨ (stcrRefused p st.2 d = false ∧ ∃ (res : Option (N × Fin B))
      (g' : Slice (T × X) N), z.2 = ((st.1.1, g'), st.2 ++ [(d.1, res.map fun r => (d.2, r.2))]) ∧
        (∀ x, st.1.2 x ≠ none → g' x = st.1.2 x) ∧
        (∀ x, g' x ≠ none → st.1.2 x ≠ none ∨ (x.1 = d.1 ∧ ∃ c, x.2 = emb (d.2, c))) ∧
        ∀ y ctr, res = some (y, ctr) → g' (d.1, emb (d.2, ctr)) = some y) := by
  rw [sigmaStep_run, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  change u ∈ support ((simulateQ sliceImpl₁ ((stcrChal emb prop p d).run st.2)).run st.1) at hu
  rw [stcrChal, StateT.run_mk] at hu
  cases hR : stcrRefused p st.2 d with
  | true =>
    left
    simp only [hR, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hu
    subst hu
    rfl
  | false =>
    right
    refine ⟨rfl, ?_⟩
    simp only [hR, Bool.false_eq_true, ↓reduceIte] at hu
    rw [simulateQ_map, StateT.run_map, support_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨h1, h2, h3, h4⟩ := mem_support_search emb prop d.1 d.2 0 B (Nat.zero_add B) st.1 w hw
    refine ⟨w.1, w.2.2, ?_, h2, h3, h4⟩
    dsimp only
    rw [← h1]

theorem preservesInv (emb : M × Fin B → X) (prop : N → Bool) (p : ℕ) :
    QueryImpl.PreservesInv (phase1₁ (stcrInterface (T := T) (N := N) emb prop p) (P := P))
      (Inv emb) := by
  rintro (n | x | d) st hst z hz
  · rw [mem_support_coinImpl_run hz]; exact hst
  · rw [mem_support_roStep₁ x st hz]; exact hst
  · rcases mem_support_sigmaStep emb prop p d st hz with h | ⟨hR, res, g', h, hext, hnew, hfound⟩
    · rw [h]; exact hst
    rw [h]
    have hfresh := not_mem_of_not_refused hR
    obtain ⟨hgood, hdist, hfill⟩ := hst
    have hdist' := distinct_append (d := (d.1, res.map fun r => (d.2, r.2))) Prod.fst hdist hfresh
    refine ⟨good_of_distinct (fun t r he => ?_) hdist', hdist', fun x hx => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · have hold : st.1.2 (t, emb r) ≠ none := hgood.1 _ (mem_targets.2 ⟨t, r, he, rfl⟩)
        show g' (t, emb r) ≠ none
        rw [hext _ hold]
        exact hold
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, hr⟩ := he
        cases res with
        | none => exact absurd hr (by simp)
        | some yc =>
          obtain ⟨y, ctr⟩ := yc
          simp only [Option.map_some, Option.some.injEq] at hr
          subst hr
          show g' (d.1, emb (d.2, ctr)) ≠ none
          rw [hfound y ctr rfl]
          exact Option.some_ne_none _
    · rcases hnew x hx with hx' | ⟨hxt, c, hxc⟩
      · obtain ⟨e, he, het, hmsg⟩ := hfill x hx'
        exact ⟨e, List.mem_append_left _ he, het, hmsg⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hxt, fun r hr => ?_⟩
        simp only [Option.map_eq_some_iff] at hr
        obtain ⟨_, -, rfl⟩ := hr
        exact ⟨c, hxc⟩

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem inv_init (emb : M × Fin B → X) :
    Inv (P := P) (T := T) (N := N) emb ((fun _ => none, fun _ => none), []) :=
  ⟨⟨by simp [targets], by simp [targets]⟩, by simp, fun _ h => absurd rfl h⟩

omit [DecidableEq P] in
/-- The winning condition of Definition 4.8 from a good state that is not bad succeeds with
probability at most `1/|N|`. -/
theorem prEvent_pred_le [Fintype N] (emb : M × Fin B → X) (Q : STCRHistory T M B)
    (out : ℕ × M × Fin B) (st : Table P (T × X) N × Slice (T × X) N)
    (hst : Good (targets emb Q) st.2) (hb : ¬ Bad (targets emb Q) st.2) :
    Pr{let v ← (simulateQ sliceImpl₁ (stcrPred emb Q out)).run st}[v.1 = true] ≤
      (Fintype.card N : ℝ≥0∞)⁻¹ := by
  unfold stcrPred
  cases hQ : Q[out.1]? with
  | none =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
    · exact zero_le
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
    simp [hv]
  | some e =>
    obtain ⟨tj, _ | ⟨mj, ctrj⟩⟩ := e
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
      · exact zero_le
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
      simp [hv]
    dsimp only
    split_ifs with hm
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
      · exact zero_le
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
      simp [hv]
    · exact prEvent_pairCheck_le (a := target emb tj (mj, ctrj))
        (mem_targets.2 ⟨tj, (mj, ctrj), List.mem_of_getElem? hQ, rfl⟩)
        ⟨out.2.1, out.2.2, hm, rfl⟩ st hst hb

variable [SampleableType P]

/-- **`S-TCR(Prop)`, classical ROM, sharp row.** For the stand-alone bounded `S-TCR(Prop)`
experiment of Definition 4.8 with `Th` a lazily sampled random oracle (`CollectionLemma.stcrGame`),
an adversary whose first stage evaluates `Th` at most `q₁` times and whose second stage evaluates
it at most `q₂` times succeeds with probability at most `(q₂ + 1)/|N| + q₁/|P|`, for every
predicate `Prop`, target cap `p` and counter bound `B`. Challenge queries and the challenger's
search evaluations are not counted. `emb` (the encoding `m ∥ i`) must be injective. -/
theorem succ_le [Fintype N] [Fintype P] {emb : M × Fin B → X} (hemb : Function.Injective emb)
    (prop : N → Bool) (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (STCRSpec T M N B) S (ℕ × M × Fin B) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← stcrGame emb prop p A}[b = true] ≤
      (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P :=
  prEvent_game0_le (stcrInterface emb prop p) (targets emb) (Inv emb) (inv_init emb)
    (preservesInv emb prop p) (fun _ h => ⟨h.1, not_bad_of_inv hemb h⟩)
    (fun Q out st hst hb => prEvent_pred_le emb Q out st hst hb) A h₂

/-- **`S-TCR(Prop)`, classical ROM**, single-`q` form: if each stage evaluates `Th` at most `q`
times, the success probability is at most `(q + 1)/|N| + q/|P|`. -/
theorem succ_le_of_le [Fintype N] [Fintype P] {emb : M × Fin B → X}
    (hemb : Function.Injective emb) (prop : N → Bool) (p : ℕ) {S : Type} {q₁ q₂ q : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (STCRSpec T M N B) S (ℕ × M × Fin B) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂)
    (hq₁ : q₁ ≤ q) (hq₂ : q₂ ≤ q) :
    Pr{let b ← stcrGame emb prop p A}[b = true] ≤
      (q + 1) / Fintype.card N + q / Fintype.card P := by
  refine (succ_le hemb prop p A h₂).trans (add_le_add ?_ ?_)
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega
  · refine ENNReal.div_le_div_right ?_ _; norm_cast

/-- The sharp row is below **Table 6**'s classical `S-TCR(+C)` row `(2q + 1)/|N| + 2q/|P|`. -/
theorem succ_le_table6 [Fintype N] [Fintype P] {emb : M × Fin B → X}
    (hemb : Function.Injective emb) (prop : N → Bool) (p : ℕ) {S : Type} {q₁ q₂ q : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (STCRSpec T M N B) S (ℕ × M × Fin B) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂)
    (hq₁ : q₁ ≤ q) (hq₂ : q₂ ≤ q) :
    Pr{let b ← stcrGame emb prop p A}[b = true] ≤
      (2 * q + 1) / Fintype.card N + 2 * q / Fintype.card P := by
  refine (succ_le_of_le hemb prop p A h₂ hq₁ hq₂).trans (add_le_add ?_ ?_)
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega

end STcrProp

end ShrincsSecurity.Notions.Generic.Rows

end
