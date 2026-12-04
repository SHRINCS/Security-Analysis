module

public import ShrincsSecurity.Notions.Generic.Rows.TargetSlice

/-!
# SM-TCR in the classical random-oracle model, sharp row

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Definition 4.4** (SM-TCR, pp. 33–34) with
`Th` a lazily sampled random oracle, and the classical SM-TCR row of **Table 6** (p. 77),
`(2q+1)/|N| + 2q/|P|`.

## The game

`CollectionLemma.smtcrGame emb p A` is the stand-alone SM-TCR experiment of a member in the random
oracle model (Game 0 of Lemma C.9 for `CollectionLemma.smtcrInterface`): `Th : P × T × X → N` is
one lazy random oracle, the member's messages `M` enter `X` through `emb`, and

1. `P ←$ P`, `Q = []`;
2. `A₁` evaluates `Th` and queries `O(T, m)`, which returns `⊥` (`none`) if `|Q| ≥ p` or some
   `(T, m') ∈ Q`, and otherwise appends `(T, m)` to `Q` and returns `Th(P, T, emb m)`;
3. `(j, m*) ← A₂(P)`, with access to `Th`;
4. output `1` iff `Q[j] = (T_j, m_j)` exists, `m* ≠ m_j` and
   `Th(P, T_j, emb m_j) = Th(P, T_j, emb m*)`.

With `X = M` and `emb = id` this is Definition 4.4 verbatim (indices `j` are `0`-based; an index
outside `Q` loses). This is the game that Lemma 4.1 (`CollectionLemma.prEvent_smtcrCollGame_le`)
reaches from the collection experiment of Definition D.1.

## Main statements

* `succ_le`: **SM-TCR, classical ROM, sharp**,
  `Pr[SM-TCR ⇒ 1] ≤ (q₂ + 1)/|N| + q₁/|P|`, where `q₁` bounds the first stage's and `q₂` the
  second stage's evaluations of `Th`; hypothesis `Function.Injective emb`.
* `succ_le_of_le`: the paper's single-`q` form `(q + 1)/|N| + q/|P|` for `q₁, q₂ ≤ q`, and
  `succ_le_table6`: it is below Table 6's `(2q + 1)/|N| + 2q/|P|`.
* `trivial_refused_iff`, `trivial_win_eq`: Definition 4.7 (SM-TCR-EXCL) with the trivial partition
  `T₂ = T₃ = ∅` (`ExclusiveTweaks.trivial`) refuses exactly as Definition 4.4 and wins exactly as
  Definition 4.4 on `(j, m*)` when `A₂` names `T* = T_j` (and never otherwise). So Theorem E.1
  (`SmTcrExcl.succ_le`) at the trivial partition is the same bound for the SM-TCR game in which
  `A₂` additionally names the tweak (`smTcrExcl_trivial_succ_le`). `Rows/SmTcrE1.lean` closes the
  gap: Definition 4.4 run through Definition 4.7's oracle and winning condition (with `T* := T_j`)
  is the SM-TCR experiment (`SmTcr.prEvent_smtcrGame_eq`), and Theorem E.1's Game 1 lemmas give
  the bound (`SmTcr.succ_le_viaE1`, at `emb = id`). `succ_le` is the general form (any injective
  `emb`, as Lemma 4.1 needs), proved with the same argument through `TargetSlice`.

## Proof

Lemma C.9 for the first stage (`q₁/|P|`), then the one-target-per-tweak Game 1 argument of
Theorem E.1 (`TargetSlice.prEvent_game1_le`): the target of a challenge `(T_j, m_j)` is the point
`emb m_j` at tweak `T_j`, its solutions are the messages `emb m*` with `m* ≠ m_j`. In the first
stage of Game 1, `g` is filled only at challenge points, so no solution takes a target value;
each of the `q₂` second-stage evaluations makes a solution hit the one target value of its tweak
with probability at most `1/|N|`, and the final comparison succeeds from a good state with
probability at most `1/|N|`. Injectivity of `emb` makes the target point of `T_j` not a solution.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace SmTcr

open HiddenSlice CollectionLemma TargetSlice

variable {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M]
  [DecidableEq N] [SampleableType N]

/-- The target of a challenge `(T_j, m_j)`: the point `emb m_j`, solved by `emb m*`, `m* ≠ m_j`. -/
def target (emb : M → X) (e : T × M) : Target T X :=
  (e.1, emb e.2, fun x => ∃ m, m ≠ e.2 ∧ x = emb m)

/-- The targets of the challenge list. -/
def targets (emb : M → X) (Q : List (T × M)) : List (Target T X) := Q.map (target emb)

/-- The invariant of Game 1's first stage: the slice is good for the targets, the challenged
tweaks are distinct, and `g` is filled only at challenge points. -/
def Inv (emb : M → X) (st : (Table P (T × X) N × Slice (T × X) N) × List (T × M)) : Prop :=
  Good (targets emb st.2) st.1.2 ∧ (∀ a ∈ st.2, ∀ b ∈ st.2, a.1 = b.1 → a = b) ∧
    ∀ x, st.1.2 x ≠ none → ∃ e ∈ st.2, x = (e.1, emb e.2)

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem good_of_distinct {emb : M → X} {Q : List (T × M)} {g : Slice (T × X) N}
    (hfill : ∀ e ∈ Q, g (e.1, emb e.2) ≠ none) (hdist : ∀ a ∈ Q, ∀ b ∈ Q, a.1 = b.1 → a = b) :
    Good (targets emb Q) g := by
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    exact hfill e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hb
    rw [hdist e he e' he' hab]

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem not_bad_of_inv {emb : M → X} (hemb : Function.Injective emb)
    {st : (Table P (T × X) N × Slice (T × X) N) × List (T × M)} (h : Inv emb st) :
    ¬ Bad (targets emb st.2) st.1.2 := by
  rintro ⟨a, ha, x, hW, hne, -⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨m, hm, rfl⟩ := hW
  obtain ⟨e', he', hx⟩ := h.2.2 _ hne
  simp only [target, Prod.mk.injEq] at hx
  rw [h.2.1 e he e' he' hx.1] at hm
  exact hm (hemb hx.2)

omit [DecidableEq P] [DecidableEq X] [DecidableEq M] [DecidableEq N] [SampleableType N] in
theorem not_mem_of_not_refused {p : ℕ} {Q : List (T × M)} {d : T × M}
    (h : smtcrRefused p Q d = false) : ∀ e ∈ Q, e.1 ≠ d.1 := by
  intro e he hed
  have : (Q.any fun e => decide (e.1 = d.1)) = true := List.any_eq_true.2 ⟨e, he, by simp [hed]⟩
  simp [smtcrRefused, this] at h

omit [DecidableEq P] in
/-- A first-stage challenge in Game 1: refused, or answered from `g` at `(T, emb m)`. -/
theorem mem_support_sigmaStep (emb : M → X) (p : ℕ) (d : T × M)
    (st : (Table P (T × X) N × Slice (T × X) N) × List (T × M))
    {z : Option N × ((Table P (T × X) N × Slice (T × X) N) × List (T × M))}
    (hz : z ∈ support ((sigmaStep (smtcrInterface emb p) sliceImpl₁ d).run st)) :
    z.2 = st ∨ (smtcrRefused p st.2 d = false ∧ ∃ y, z.2 = ((st.1.1,
      Function.update st.1.2 (d.1, emb d.2) (some y)), st.2 ++ [d]) ∧
        ∀ v, st.1.2 (d.1, emb d.2) = some v → y = v) := by
  rw [sigmaStep_run, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  change u ∈ support ((simulateQ sliceImpl₁ ((smtcrChal emb p d).run st.2)).run st.1) at hu
  rw [smtcrChal, StateT.run_mk] at hu
  cases hR : smtcrRefused p st.2 d with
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
    rw [run_simulateQ_sliceImpl₁_query, support_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨h1, h2⟩ := mem_support_lazyStep hw
    exact ⟨w.1, by dsimp only; rw [h1], h2⟩

theorem preservesInv (emb : M → X) (p : ℕ) :
    QueryImpl.PreservesInv (phase1₁ (smtcrInterface (T := T) (N := N) emb p) (P := P))
      (Inv emb) := by
  rintro (n | x | d) st hst z hz
  · rw [mem_support_coinImpl_run hz]; exact hst
  · rw [mem_support_roStep₁ x st hz]; exact hst
  · rcases mem_support_sigmaStep emb p d st hz with h | ⟨hR, y, h, -⟩
    · rw [h]; exact hst
    rw [h]
    have hfresh := not_mem_of_not_refused hR
    obtain ⟨hgood, hdist, hfill⟩ := hst
    have hne : ∀ e ∈ st.2, (e.1, emb e.2) ≠ (d.1, emb d.2) := fun e he hed =>
      hfresh e he (Prod.mk.inj hed).1
    refine ⟨good_of_distinct (fun e he => ?_) (distinct_append Prod.fst hdist hfresh),
      distinct_append Prod.fst hdist hfresh, fun x hx => ?_⟩ <;> dsimp only at *
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · rw [Function.update_of_ne (hne e he)]
        exact hgood.1 _ (List.mem_map.2 ⟨e, he, rfl⟩)
      · rw [Function.update_self]; exact Option.some_ne_none _
    · by_cases hxd : x = (d.1, emb d.2)
      · exact ⟨d, by simp, hxd⟩
      · rw [Function.update_of_ne hxd] at hx
        obtain ⟨e, he, rfl⟩ := hfill x hx
        exact ⟨e, List.mem_append_left _ he, rfl⟩

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M] [DecidableEq N]
  [SampleableType N] in
theorem inv_init (emb : M → X) :
    Inv (P := P) (T := T) (N := N) emb ((fun _ => none, fun _ => none), []) :=
  ⟨⟨by simp [targets], by simp [targets]⟩, by simp, fun _ h => absurd rfl h⟩

omit [DecidableEq P] in
/-- The winning condition of Definition 4.4 from a good state that is not bad succeeds with
probability at most `1/|N|`. -/
theorem prEvent_pred_le [Fintype N] (emb : M → X) (Q : List (T × M)) (out : ℕ × M)
    (st : Table P (T × X) N × Slice (T × X) N) (hst : Good (targets emb Q) st.2)
    (hb : ¬ Bad (targets emb Q) st.2) :
    Pr{let v ← (simulateQ sliceImpl₁ (smtcrPred emb Q out)).run st}[v.1 = true] ≤
      (Fintype.card N : ℝ≥0∞)⁻¹ := by
  unfold smtcrPred
  cases hQ : Q[out.1]? with
  | none =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
    · exact zero_le
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
    simp [hv]
  | some e =>
    dsimp only
    split_ifs with hm
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
      · exact zero_le
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
      simp [hv]
    · exact prEvent_pairCheck_le (a := target emb e)
        (List.mem_map.2 ⟨e, List.mem_of_getElem? hQ, rfl⟩) ⟨out.2, hm, rfl⟩ st hst hb

variable [SampleableType P]

/-- **SM-TCR, classical ROM, sharp row.** For the stand-alone SM-TCR experiment of Definition 4.4
with `Th` a lazily sampled random oracle (`CollectionLemma.smtcrGame`), an adversary whose first
stage evaluates `Th` at most `q₁` times and whose second stage evaluates it at most `q₂` times
succeeds with probability at most `(q₂ + 1)/|N| + q₁/|P|`, for every target cap `p`. Challenge
queries are not counted. `emb` must be injective (otherwise two distinct messages can share a
point of `Th` and the game is trivially won). -/
theorem succ_le [Fintype N] [Fintype P] {emb : M → X} (hemb : Function.Injective emb) (p : ℕ)
    {S : Type} {q₁ q₂ : ℕ} (A : HiddenSlice.Adversary P (T × X) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← smtcrGame emb p A}[b = true] ≤ (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P :=
  prEvent_game0_le (smtcrInterface emb p) (targets emb) (Inv emb) (inv_init emb)
    (preservesInv emb p) (fun _ h => ⟨h.1, not_bad_of_inv hemb h⟩)
    (fun Q out st hst hb => prEvent_pred_le emb Q out st hst hb) A h₂

/-- **SM-TCR, classical ROM**, single-`q` form: if each stage evaluates `Th` at most `q` times,
the success probability is at most `(q + 1)/|N| + q/|P|`. -/
theorem succ_le_of_le [Fintype N] [Fintype P] {emb : M → X} (hemb : Function.Injective emb)
    (p : ℕ) {S : Type} {q₁ q₂ q : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂)
    (hq₁ : q₁ ≤ q) (hq₂ : q₂ ≤ q) :
    Pr{let b ← smtcrGame emb p A}[b = true] ≤ (q + 1) / Fintype.card N + q / Fintype.card P := by
  refine (succ_le hemb p A h₂).trans (add_le_add ?_ ?_)
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega
  · refine ENNReal.div_le_div_right ?_ _; norm_cast

/-- The sharp row is below **Table 6**'s classical SM-TCR row `(2q + 1)/|N| + 2q/|P|`. -/
theorem succ_le_table6 [Fintype N] [Fintype P] {emb : M → X} (hemb : Function.Injective emb)
    (p : ℕ) {S : Type} {q₁ q₂ q : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂)
    (hq₁ : q₁ ≤ q) (hq₂ : q₂ ≤ q) :
    Pr{let b ← smtcrGame emb p A}[b = true] ≤
      (2 * q + 1) / Fintype.card N + 2 * q / Fintype.card P := by
  refine (succ_le_of_le hemb p A h₂ hq₁ hq₂).trans (add_le_add ?_ ?_)
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega
  · refine ENNReal.div_le_div_right ?_ _; norm_cast; omega

end SmTcr

/-! ## Definition 4.7 at the trivial partition -/

namespace SmTcr

open SmTcrExcl HiddenSlice

variable {P T M N : Type} [DecidableEq T] [DecidableEq M] [DecidableEq N] [SampleableType N]

omit [DecidableEq T] [DecidableEq M] [DecidableEq N] [SampleableType N] in
/-- At the trivial partition `T₂ = T₃ = ∅`, the guards of Definition 4.7 are those of
Definition 4.4: the target cap is reached, or the tweak was already challenged. -/
theorem trivial_refused_iff (p : ℕ) (Q : ChalList T M N) (t : T) :
    Refused (ExclusiveTweaks.trivial T) p Q t ↔ p ≤ Q.length ∨ ∃ e ∈ Q, e.1.1 = t := by
  simp only [Refused, ExclusiveTweaks.Omega, ExclusiveTweaks.trivial, id, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_self]

omit [SampleableType N] in
/-- At the trivial partition, the winning condition of Definition 4.7 on `(j, T*, m*)` is that of
Definition 4.4 on `(j, m*)` when `T* = T_j`, and `0` otherwise. -/
theorem trivial_win_eq (Q : ChalList T M N) (j : ℕ) (t : T) (m : M) :
    win (ExclusiveTweaks.trivial T) Q (j, t, m) =
      match Q[j]? with
      | none => pure false
      | some (tmj, yj) =>
        if t = tmj.1 ∧ m ≠ tmj.2 then
          (fun y => decide (y = yj)) <$>
            (liftM ((unifSpec + SliceSpec (T × M) N).query (.inr (t, m))) :
              OracleComp (unifSpec + SliceSpec (T × M) N) N)
        else pure false := by
  unfold win
  cases Q[j]? with
  | none => rfl
  | some e =>
    obtain ⟨tmj, yj⟩ := e
    simp only [ExclusiveTweaks.Omega, ExclusiveTweaks.trivial, id, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_self]

/-- **Theorem E.1 at the trivial partition**: the SM-TCR game in which `A₂` also names the tweak
`T*` (and must name `T* = T_j`) has the same sharp bound `(q₂ + 1)/|N| + q₁/|P|`. -/
theorem smTcrExcl_trivial_succ_le [DecidableEq P] [SampleableType P] [Fintype N] [Fintype P]
    (p : ℕ) {σ : Type} {q₁ q₂ : ℕ} (A : SmTcrExcl.Adversary P T M N σ q₁ q₂) :
    SmTcrExcl.succ (ExclusiveTweaks.trivial T) p A ≤
      (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P :=
  SmTcrExcl.succ_le _ p A

end SmTcr

end ShrincsSecurity.Notions.Generic.Rows

end
