module

public import ShrincsSecurity.Notions.Generic.CollectionLemma
public import ShrincsSecurity.Notions.Generic.ExclusiveTweaks

/-!
# One target per tweak: the second stage of a target-collision game in the ROM

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), the Game 1 step of the proof of
**Theorem E.1** (classical case, p. 115) abstracted from SM-TCR-EXCL to every game of the
hidden-slice form of **Lemma C.9** whose challenges fix *one target per tweak*: SM-TCR
(Definition 4.4, p. 34) and `S-TCR(Prop)` (Definition 4.8, pp. 36–37).

In Game 1 of Lemma C.9 (`HiddenSlice.game1`) the challenges are answered from an independent lazily
sampled slice `g : T × X → N`, which the second stage sees as `Th(P', ·)`. A *target* is a triple
`(T, x₀, W)`: a tweak `T`, the challenge point `x₀` whose value `g(T, x₀)` the adversary must hit,
and the set `W ⊆ X` of messages that count as a solution (for SM-TCR, `W = {m* : m* ≠ m_j}`). The
targets are read off the challenge state (`tg`). Writing `y = g(T, x₀)`, the state is **bad** when
some `x ∈ W` already has `g(T, x) = y` (`Bad`); it is **good** when every target point is filled and
distinct targets have distinct tweaks (`Good`).

## Main statements

* `prEvent_bad_thPrimeImpl_le`: from a good state that is not bad, one evaluation of `Th'` in the
  second stage makes the state bad with probability at most `1/|N|`: the fresh value can only hit
  the one target value of its tweak.
* `prEvent_pairCheck_le`: the winning check `Th(P', T, x₀) = Th(P', T, x)` with `x ∈ W` succeeds
  from a good state that is not bad with probability at most `1/|N|`.
* `prEvent_game1_le`: if the first stage of Game 1 keeps an invariant that makes the state good and
  not bad, and the winning condition from such a state succeeds with probability at most `1/|N|`,
  then Game 1 reports `1` with probability at most `(q₂ + 1)/|N|`, where `q₂` bounds the second
  stage's evaluations of `Th`.
* `prEvent_game0_le`: with Lemma C.9, Game 0 (the real experiment) reports `1` with probability at
  most `(q₂ + 1)/|N| + q₁/|P|`, where `q₁` bounds the first stage's evaluations of `Th`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace TargetSlice

open HiddenSlice

/-- A target `(T, x₀, W)`: tweak, challenge point, and the messages that count as a solution. -/
abbrev Target (T X : Type) : Type := T × X × (X → Prop)

variable {P T X N : Type}

/-- Every target point is filled in `g`, and distinct targets have distinct tweaks. -/
def Good (tg : List (Target T X)) (g : Slice (T × X) N) : Prop :=
  (∀ a ∈ tg, g (a.1, a.2.1) ≠ none) ∧ ∀ a ∈ tg, ∀ b ∈ tg, a.1 = b.1 → a = b

/-- The bad event: some solution message `x ∈ W` of a target already takes the target value. -/
def Bad (tg : List (Target T X)) (g : Slice (T × X) N) : Prop :=
  ∃ a ∈ tg, ∃ x, a.2.2 x ∧ g (a.1, x) ≠ none ∧ g (a.1, x) = g (a.1, a.2.1)

variable [DecidableEq P] [DecidableEq T] [DecidableEq X] [SampleableType N]

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [SampleableType N] in
/-- Appending an entry whose key is new keeps the keys of a list distinct. -/
theorem distinct_append {α κ : Type} (key : α → κ) {Q : List α} {d : α}
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, key a = key b → a = b) (hd : ∀ e ∈ Q, key e ≠ key d) :
    ∀ a ∈ Q ++ [d], ∀ b ∈ Q ++ [d], key a = key b → a = b := by
  intro a ha b hb hab
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact hQ a ha b hb hab
  · exact absurd hab (hd a ha)
  · exact absurd hab.symm (hd b hb)
  · rfl

omit [DecidableEq P] in
/-- One evaluation of the slice under `sliceImpl₁` is a lazy evaluation of `g`. -/
theorem run_simulateQ_sliceImpl₁_sliceQuery (d : T × X)
    (st : Table P (T × X) N × Slice (T × X) N) :
    (simulateQ sliceImpl₁ (CollectionLemma.sliceQuery d : OracleComp _ N)).run st =
      (fun z => (z.1, (st.1, z.2))) <$> lazyStep ($ᵗ N) st.2 d := by
  have h := run_simulateQ_sliceImpl₁_query (P := P) d id st
  rw [id_map] at h
  exact h

omit [DecidableEq P] [DecidableEq T] [DecidableEq X] [SampleableType N] in
/-- The second stage keeps a good state good: `g` only gains entries. -/
theorem good_of_extends {tg : List (Target T X)} {g g' : Slice (T × X) N} (hg : Good tg g)
    (hext : ∀ x, g x ≠ none → g' x = g x) : Good tg g' :=
  ⟨fun a ha => by rw [hext _ (hg.1 a ha)]; exact hg.1 a ha, hg.2⟩

theorem preservesInv_thPrimeImpl (P' : P) (tg : List (Target T X)) :
    QueryImpl.PreservesInv (thPrimeImpl (D := T × X) (N := N) P')
      (fun st => Good tg st.2) := by
  rintro (n | x) st hst z hz
  · rw [mem_support_coinImpl_run hz]; exact hst
  · rcases SmTcrExcl.mem_support_thPrimeImpl_inr P' x st hz with ⟨-, h, hv⟩ | ⟨-, h⟩
    · rw [h]
      refine good_of_extends hst fun y hy => ?_
      by_cases hyx : y = x.2
      · subst hyx
        obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hy
        rw [Function.update_self, hv', hv v hv']
      · exact Function.update_of_ne hyx _ _
    · rw [h]; exact hst

/-- **The hazard of one fresh value of `g`.** From a good state that is not bad, one evaluation of
`Th'` makes the state bad with probability at most `1/|N|`. -/
theorem prEvent_bad_thPrimeImpl_le [Fintype N] (P' : P) (tg : List (Target T X))
    (x : P × (T × X)) (st : Table P (T × X) N × Slice (T × X) N) (hst : Good tg st.2)
    (hb : ¬ Bad tg st.2) :
    Pr{let z ← (thPrimeImpl P' (.inr x)).run st}[Bad tg z.2.2] ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
  rw [thPrimeImpl_inr_run]
  split_ifs with hx
  · unfold lazyStep
    cases hg : st.2 x.2 with
    | some v =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb]
      exact zero_le
    | none =>
      simp only [Functor.map_map]
      by_cases hex : ∃ a ∈ tg, a.1 = x.2.1
      · obtain ⟨a, ha, hat⟩ := hex
        obtain ⟨ya, hya⟩ := Option.ne_none_iff_exists'.1 (hst.1 a ha)
        refine le_trans (prEvent_mono _ _ _ fun y hy => ?_)
          (SampleableType.prEvent_uniformSample_eq_singleton ya).le
        obtain ⟨b, hb', x', hW, hne, heq⟩ := hy
        have htb : (b.1, b.2.1) ≠ x.2 := fun h => hst.1 b hb' (by rw [h]; exact hg)
        rw [Function.update_of_ne htb] at heq
        by_cases hx' : (b.1, x') = x.2
        · rw [hx', Function.update_self] at heq
          have hba : b = a := hst.2 b hb' a ha (by rw [hat, ← hx'])
          subst hba
          rw [hya] at heq
          exact Option.some_inj.1 heq
        · rw [Function.update_of_ne hx'] at hne heq
          exact absurd ⟨b, hb', x', hW, hne, heq⟩ hb
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy => ?_]
        · exact zero_le
        obtain ⟨b, hb', x', hW, hne, heq⟩ := hy
        have htb : (b.1, b.2.1) ≠ x.2 := fun h => hst.1 b hb' (by rw [h]; exact hg)
        rw [Function.update_of_ne htb] at heq
        by_cases hx' : (b.1, x') = x.2
        · exact hex ⟨b, hb', by rw [← hx']⟩
        · rw [Function.update_of_ne hx'] at hne heq
          exact hb ⟨b, hb', x', hW, hne, heq⟩
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_]
    · exact zero_le
    rw [support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hb

omit [DecidableEq P] in
/-- **The winning check.** From a good state that is not bad, comparing the value at a target point
with the value at a solution message succeeds with probability at most `1/|N|`. -/
theorem prEvent_pairCheck_le [Fintype N] [DecidableEq N] {tg : List (Target T X)} {a : Target T X}
    (ha : a ∈ tg)
    {x : X} (hW : a.2.2 x) (st : Table P (T × X) N × Slice (T × X) N) (hst : Good tg st.2)
    (hb : ¬ Bad tg st.2) :
    Pr{let v ← (simulateQ sliceImpl₁ (CollectionLemma.sliceQuery (N := N) (a.1, a.2.1) >>=
        fun y => (fun y' => decide (y = y')) <$> CollectionLemma.sliceQuery (a.1, x))).run st}[
      v.1 = true] ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
  obtain ⟨ya, hya⟩ := Option.ne_none_iff_exists'.1 (hst.1 a ha)
  rw [simulateQ_bind, StateT.run_bind, run_simulateQ_sliceImpl₁_sliceQuery]
  unfold lazyStep
  rw [hya]
  simp only [map_pure, pure_bind]
  rw [run_simulateQ_sliceImpl₁_query, prEvent_map]
  unfold lazyStep
  cases hg : st.2 (a.1, x) with
  | some v =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v' hv' => ?_]
    · exact zero_le
    simp only [support_pure, Set.mem_singleton_iff] at hv'
    subst hv'
    simp only [decide_eq_true_eq]
    rintro rfl
    exact hb ⟨a, ha, x, hW, by rw [hg]; exact Option.some_ne_none _, by rw [hg, hya]⟩
  | none =>
    simp only [Functor.map_map, decide_eq_true_eq]
    exact le_trans (prEvent_mono _ _ _ fun y hy => hy.symm)
      (SampleableType.prEvent_uniformSample_eq_singleton ya).le

variable [SampleableType P]

/-- **Game 1, one target per tweak.** If the first stage of Game 1 keeps an invariant `Inv` under
which the slice is good and not bad for the targets `tg` of the challenge state, and the winning
condition succeeds from every good, not bad state with probability at most `1/|N|`, then Game 1
reports `1` with probability at most `(q₂ + 1)/|N|`, where `q₂` bounds the second stage's
evaluations of `Th`. -/
theorem prEvent_game1_le [Fintype N] {ιI : Type} {ISpec : OracleSpec ιI} {σ S α : Type}
    (I : Interface (T × X) N ISpec σ α) (tg : σ → List (Target T X))
    (Inv : (Table P (T × X) N × Slice (T × X) N) × σ → Prop)
    (hinit : Inv ((fun _ => none, fun _ => none), I.init))
    (hpres : QueryImpl.PreservesInv (phase1₁ I (P := P)) Inv)
    (hgood : ∀ st, Inv st → Good (tg st.2) st.1.2 ∧ ¬ Bad (tg st.2) st.1.2)
    (hpred : ∀ s a (st : Table P (T × X) N × Slice (T × X) N), Good (tg s) st.2 →
      ¬ Bad (tg s) st.2 →
      Pr{let v ← (simulateQ sliceImpl₁ (I.pred s a)).run st}[v.1 = true] ≤
        (Fintype.card N : ℝ≥0∞)⁻¹)
    {q₁ q₂ : ℕ} (A : HiddenSlice.Adversary P (T × X) N ISpec S α q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← game1 I A}[b = true] ≤ (q₂ + 1) / Fintype.card N := by
  unfold game1
  refine prEvent_bind_le_of_forall_le _ _ _ fun P' => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  have hinv : Inv z.2 := simulateQ_run_preservesInv _ _ hpres A.A1 _ hinit z hz
  obtain ⟨hg, hnb⟩ := hgood z.2 hinv
  obtain ⟨st, ⟨H, g⟩, s⟩ := z
  unfold tail₁
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => Bad (tg s) w.2.2) _
    (ε := (Fintype.card N : ℝ≥0∞)⁻¹) fun w hw hb => ?_).trans ?_
  · rw [bind_pure_comp, prEvent_map]
    have hgw : Good (tg s) w.2.2 :=
      (simulateQ_run_preservesInv _ _ (preservesInv_thPrimeImpl P' (tg s)) (A.A2 st P') (H, g)
        hg w hw)
    exact hpred s w.1 w.2 hgw hb
  · have hhaz := prEvent_simulateQ_run_le_sum_of_isQueryBoundP (thPrimeImpl P')
      (SmTcrExcl.IsRO₂Query P T X) (fun _ => 0) (fun st => Good (tg s) st.2)
      (fun st => Bad (tg s) st.2)
      (fun _ => (Fintype.card N : ℝ≥0∞)⁻¹) (fun _ _ _ => le_rfl)
      (preservesInv_thPrimeImpl P' (tg s))
      (by
        rintro (n | x) s' hn - hs w hw
        · rw [mem_support_coinImpl_run hw]; exact ⟨rfl, hs⟩
        · exact absurd trivial hn)
      (fun _ _ _ _ _ _ _ => Nat.le_succ _)
      (by
        rintro (n | x) s' hc hinv' hs
        · exact absurd hc id
        · exact prEvent_bad_thPrimeImpl_le P' (tg s) x s' hinv' hs)
      (A.A2 st P') (h₂ st P') (H, g) hg hnb
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhaz
    calc _ ≤ (q₂ : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ + (Fintype.card N : ℝ≥0∞)⁻¹ :=
          add_le_add hhaz le_rfl
      _ = (q₂ + 1) / Fintype.card N := by
          rw [ENNReal.div_eq_inv_mul, mul_comm, mul_add, mul_one]

/-- **Game 0, one target per tweak.** Under the hypotheses of `prEvent_game1_le`, Lemma C.9 adds
`q₁/|P|`: the real experiment reports `1` with probability at most `(q₂ + 1)/|N| + q₁/|P|`, where
`q₁` bounds the first stage's and `q₂` the second stage's evaluations of `Th`. -/
theorem prEvent_game0_le [Fintype N] [Fintype P] {ιI : Type} {ISpec : OracleSpec ιI}
    {σ S α : Type} (I : Interface (T × X) N ISpec σ α) (tg : σ → List (Target T X))
    (Inv : (Table P (T × X) N × Slice (T × X) N) × σ → Prop)
    (hinit : Inv ((fun _ => none, fun _ => none), I.init))
    (hpres : QueryImpl.PreservesInv (phase1₁ I (P := P)) Inv)
    (hgood : ∀ st, Inv st → Good (tg st.2) st.1.2 ∧ ¬ Bad (tg st.2) st.1.2)
    (hpred : ∀ s a (st : Table P (T × X) N × Slice (T × X) N), Good (tg s) st.2 →
      ¬ Bad (tg s) st.2 →
      Pr{let v ← (simulateQ sliceImpl₁ (I.pred s a)).run st}[v.1 = true] ≤
        (Fintype.card N : ℝ≥0∞)⁻¹)
    {q₁ q₂ : ℕ} (A : HiddenSlice.Adversary P (T × X) N ISpec S α q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← game0 I A}[b = true] ≤ (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P :=
  (prEvent_game_le I A).1.trans
    (add_le_add (prEvent_game1_le I tg Inv hinit hpres hgood hpred A h₂) le_rfl)

end TargetSlice

end ShrincsSecurity.Notions.Generic.Rows

end
