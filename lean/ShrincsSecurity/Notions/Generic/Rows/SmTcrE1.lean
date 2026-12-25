module

public import ShrincsSecurity.Notions.Generic.Rows.SmTcr

/-!
# SM-TCR from Theorem E.1 at the trivial partition

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`): **Definition 4.4** (SM-TCR, pp. 33–34) is
**Definition 4.7** (SM-TCR-EXCL, p. 36) with `T₂ = T₃ = ∅`, up to one difference: in
Definition 4.7 the second stage names the colliding tweak `T*` (and loses unless `T* = T_j` when
`T_j ∈ T₁`), in Definition 4.4 it outputs `(j, m*)` and the tweak is `T_j`. This file derives the
sharp SM-TCR row from **Theorem E.1** (classical, p. 115) by running Definition 4.7's challenge
oracle and winning condition at the trivial partition (`ExclusiveTweaks.trivial`), with `T* := T_j`
read off `Q`, and proves that the resulting experiment is the SM-TCR experiment.

## Main statements

* `e1Interface`: Definition 4.4 in the random-oracle model through Definition 4.7: the challenge
  oracle is `SmTcrExcl.chalImpl` at the trivial partition (whose guards are those of
  Definition 4.4, `trivial_refused_iff`), and the winning condition on `(j, m*)` is
  `SmTcrExcl.win` on `(j, T_j, m*)`.
* `e1_succ_le`: **Theorem E.1 at the trivial partition**: `≤ (q₂ + 1)/|N| + q₁/|P|`, proved with
  Theorem E.1's own Game 1 lemmas (`SmTcrExcl.preservesInv_phase1Inv`,
  `SmTcrExcl.prEvent_bad_thPrimeImpl_le`, `SmTcrExcl.prEvent_win_le`) and Lemma C.9.
* `prEvent_smtcrGame_eq`: the SM-TCR experiment `CollectionLemma.smtcrGame id p A` (Definition 4.4
  verbatim: `Q` records `(T, m)` and the winning check evaluates `Th(P, T_j, m_j)` and
  `Th(P, T_j, m*)`) succeeds with the same probability as `game0 (e1Interface p) A` (`Q` records
  the answer `Th(P, T_j, m_j)` with the challenge). Hence `succ_le_viaE1`, the sharp row derived
  from Theorem E.1; it is `SmTcr.succ_le` at `emb = id`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

namespace SmTcr

open HiddenSlice CollectionLemma SmTcrExcl

variable {P T M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq M] [DecidableEq N]
  [SampleableType N]

/-- Definition 4.4's winning condition through Definition 4.7's at the trivial partition: the
output `(j, m*)` is judged as `(j, T_j, m*)`. -/
def e1Pred (Q : ChalList T M N) (out : ℕ × M) : OracleComp (unifSpec + SliceSpec (T × M) N) Bool :=
  match Q[out.1]? with
  | none => pure false
  | some e => win (ExclusiveTweaks.trivial T) Q (out.1, e.1.1, out.2)

/-- **Definition 4.4 through Definition 4.7 at the trivial partition**, as an interface of
Lemma C.9. -/
def e1Interface (p : ℕ) :
    Interface (T × M) N (SMTCRSpec T M N) (ChalList T M N) (ℕ × M) where
  init := []
  impl := chalImpl (ExclusiveTweaks.trivial T) p
  pred := e1Pred

omit [DecidableEq P] in
theorem prEvent_e1Pred_le [Fintype N] (Q : ChalList T M N) (out : ℕ × M)
    (st : Table P (T × M) N × Slice (T × M) N)
    (hb : ¬ SmTcrExcl.Bad (ExclusiveTweaks.trivial T) Q st.2) :
    Pr{let v ← (simulateQ sliceImpl₁ (e1Pred Q out)).run st}[v.1 = true] ≤
      (Fintype.card N : ℝ≥0∞)⁻¹ := by
  unfold e1Pred
  cases Q[out.1]? with
  | none =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v hv => ?_]
    · exact zero_le
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
    simp [hv]
  | some e => exact prEvent_win_le _ Q _ st hb

variable [SampleableType P]

/-- **Game 1 of Theorem E.1 at the trivial partition**, for the SM-TCR output `(j, m*)`. -/
theorem e1_game1_le [Fintype N] (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × M) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (IsRO₂Query P T M) q₂) :
    Pr{let b ← game1 (e1Interface p) A}[b = true] ≤ (q₂ + 1) / Fintype.card N := by
  set X := ExclusiveTweaks.trivial T
  unfold game1
  refine prEvent_bind_le_of_forall_le _ _ _ fun P' => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  have hinv : Phase1Inv X z.2 :=
    simulateQ_run_preservesInv _ _ (preservesInv_phase1Inv X p) A.A1 _ (phase1Inv_init X) z hz
  obtain ⟨st, ⟨H, g⟩, Q⟩ := z
  unfold tail₁
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => SmTcrExcl.Bad X Q w.2.2) _
    (ε := (Fintype.card N : ℝ≥0∞)⁻¹) fun w _ hb => ?_).trans ?_
  · rw [bind_pure_comp, prEvent_map]
    exact prEvent_e1Pred_le Q w.1 w.2 hb
  · have hhaz := prEvent_simulateQ_run_le_sum_of_isQueryBoundP (thPrimeImpl P')
      (IsRO₂Query P T M) (fun _ => 0) (fun st => GoodSlice X Q st.2)
      (fun st => SmTcrExcl.Bad X Q st.2)
      (fun _ => (Fintype.card N : ℝ≥0∞)⁻¹) (fun _ _ _ => le_rfl)
      (SmTcrExcl.preservesInv_thPrimeImpl X P' Q)
      (by
        rintro (n | x) s hn - hs w hw
        · rw [mem_support_coinImpl_run hw]; exact ⟨rfl, hs⟩
        · exact absurd trivial hn)
      (fun _ _ _ _ _ _ _ => Nat.le_succ _)
      (by
        rintro (n | x) s hc hinv' hs
        · exact absurd hc id
        · exact SmTcrExcl.prEvent_bad_thPrimeImpl_le X P' Q x s hinv' hs)
      (A.A2 st P') (h₂ st P') (H, g) hinv.1 (not_bad_of_phase1Inv X hinv)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhaz
    calc _ ≤ (q₂ : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ + (Fintype.card N : ℝ≥0∞)⁻¹ :=
          add_le_add hhaz le_rfl
      _ = (q₂ + 1) / Fintype.card N := by
          rw [ENNReal.div_eq_inv_mul, mul_comm, mul_add, mul_one]

/-- **Theorem E.1 at the trivial partition** (classical): Definition 4.4 run through
Definition 4.7's oracle and winning condition succeeds with probability at most
`(q₂ + 1)/|N| + q₁/|P|`. -/
theorem e1_succ_le [Fintype N] [Fintype P] (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × M) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (IsRO₂Query P T M) q₂) :
    Pr{let b ← game0 (e1Interface p) A}[b = true] ≤
      (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P :=
  (prEvent_game_le (e1Interface p) A).1.trans (add_le_add (e1_game1_le p A h₂) le_rfl)

/-! ## The experiment through Definition 4.7 is the SM-TCR experiment -/

omit [DecidableEq P] [DecidableEq M] [DecidableEq N] [SampleableType N] [SampleableType P] in
theorem smtcrRefused_map_iff (p : ℕ) (Q : ChalList T M N) (d : T × M) :
    smtcrRefused p (Q.map Prod.fst) d = true ↔ Refused (ExclusiveTweaks.trivial T) p Q d.1 := by
  rw [trivial_refused_iff]
  simp [smtcrRefused]

/-- Forget the answers recorded with the challenges. -/
def proj (s : Table P (T × M) N × ChalList T M N) : Table P (T × M) N × List (T × M) :=
  (s.1, s.2.map Prod.fst)

omit [SampleableType P] in
/-- Game 0's first stage through Definition 4.7, with the recorded answers forgotten, is Game 0's
first stage of Definition 4.4. -/
theorem map_proj_phase1₀ (p : ℕ) (P' : P) (t : ℕ ⊕ ((P × (T × M)) ⊕ (T × M)))
    (s : Table P (T × M) N × ChalList T M N) :
    Prod.map id proj <$> (phase1₀ (e1Interface p) P' t).run s =
      (phase1₀ (smtcrInterface (id : M → M) p) P' t).run (proj s) := by
  rcases t with n | x | d
  · exact map_coinImpl_run _ n s
  · change Prod.map id proj <$> ((fun z => (z.1, (z.2, s.2))) <$> lazyStep ($ᵗ N) s.1 x) =
      (fun z => (z.1, (z.2, s.2.map Prod.fst))) <$> lazyStep ($ᵗ N) s.1 x
    rw [Functor.map_map]
    rfl
  · change Prod.map id proj <$> ((fun z => (z.1.1, (z.2, z.1.2))) <$>
        (simulateQ (sliceImpl₀ P') ((chalImpl (ExclusiveTweaks.trivial T) p d).run s.2)).run
          s.1) =
      (fun z => (z.1.1, (z.2, z.1.2))) <$>
        (simulateQ (sliceImpl₀ P') ((smtcrChal id p d).run (s.2.map Prod.fst))).run s.1
    rw [smtcrChal, StateT.run_mk]
    by_cases hR : Refused (ExclusiveTweaks.trivial T) p s.2 d.1
    · have hR' := (smtcrRefused_map_iff p s.2 d).2 hR
      change Prod.map id proj <$> ((fun z => (z.1.1, (z.2, z.1.2))) <$>
          (simulateQ (sliceImpl₀ P') (if Refused (ExclusiveTweaks.trivial T) p s.2 d.1 then
            pure (none, s.2) else _)).run s.1) = _
      simp only [hR, hR', ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
      rfl
    · have hR' : smtcrRefused p (s.2.map Prod.fst) d = false := by
        cases h : smtcrRefused p (s.2.map Prod.fst) d
        · rfl
        · exact absurd ((smtcrRefused_map_iff p s.2 d).1 h) hR
      change Prod.map id proj <$> ((fun z => (z.1.1, (z.2, z.1.2))) <$>
          (simulateQ (sliceImpl₀ P') (if Refused (ExclusiveTweaks.trivial T) p s.2 d.1 then
            pure (none, s.2) else _)).run s.1) = _
      simp only [hR, hR', ↓reduceIte, Bool.false_eq_true, simulateQ_map, StateT.run_map,
        Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      simp [proj]

/-- The answers recorded in `Q` are the table's values at the challenge points. -/
def AnsInv (P' : P) (s : Table P (T × M) N × ChalList T M N) : Prop :=
  ∀ e ∈ s.2, s.1 (P', e.1) = some e.2

omit [DecidableEq N] [SampleableType N] [SampleableType P] in
theorem ansInv_update {P' : P} {s : Table P (T × M) N × ChalList T M N} (h : AnsInv P' s)
    {x : P × (T × M)} {v : N} (hv : ∀ v', s.1 x = some v' → v = v') :
    ∀ e ∈ s.2, Function.update s.1 x (some v) (P', e.1) = some e.2 := by
  intro e he
  by_cases hx : (P', e.1) = x
  · rw [hx, Function.update_self, hv e.2 (hx ▸ h e he)]
  · rw [Function.update_of_ne hx]; exact h e he

omit [DecidableEq N] [SampleableType P] in
/-- One evaluation of the hidden slice in Game 0 is a lazy evaluation of the table at `P'`. -/
theorem run_sliceImpl₀_query (P' : P) (d : T × M) (K : Table P (T × M) N) :
    (simulateQ (sliceImpl₀ P') (liftM ((unifSpec + SliceSpec (T × M) N).query (.inr d)) :
        OracleComp (unifSpec + SliceSpec (T × M) N) N)).run K = lazyStep ($ᵗ N) K (P', d) := by
  rw [simulateQ_query]
  change (id <$> (sliceImpl₀ P' (.inr d))).run K = _
  rw [id_map]
  rfl

omit [SampleableType P] in
theorem preservesInv_ansInv (p : ℕ) (P' : P) :
    QueryImpl.PreservesInv (phase1₀ (e1Interface (T := T) (M := M) (N := N) p) P')
      (AnsInv P') := by
  rintro (n | x | d) s hs z hz
  · rw [mem_support_coinImpl_run hz]; exact hs
  · change z ∈ support ((fun z => (z.1, (z.2, s.2))) <$> lazyStep ($ᵗ N) s.1 x) at hz
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := mem_support_lazyStep hw
    intro e he
    simp only [h1]
    exact ansInv_update hs h2 e he
  · change z ∈ support ((sigmaStep (e1Interface p) (sliceImpl₀ P') d).run s) at hz
    rw [sigmaStep_run, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    change u ∈ support ((simulateQ (sliceImpl₀ P')
      ((chalImpl (ExclusiveTweaks.trivial T) p d).run s.2)).run s.1) at hu
    change u ∈ support ((simulateQ (sliceImpl₀ P') (if Refused (ExclusiveTweaks.trivial T) p s.2 d.1
      then pure (none, s.2) else (fun y => (some y, s.2 ++ [(d, y)])) <$>
        (liftM ((unifSpec + SliceSpec (T × M) N).query (.inr d)) :
          OracleComp (unifSpec + SliceSpec (T × M) N) N))).run s.1) at hu
    split_ifs at hu
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
      subst hu
      exact hs
    · rw [simulateQ_map, StateT.run_map, support_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      rw [run_sliceImpl₀_query] at hw
      obtain ⟨h1, h2⟩ := mem_support_lazyStep hw
      intro e he
      dsimp only at he ⊢
      rw [h1]
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ansInv_update hs h2 e he
      · exact Function.update_self ..

omit [DecidableEq N] [SampleableType P] in
theorem preservesInv_ansInv_roImpl₀ (P' : P) (Q : ChalList T M N) :
    QueryImpl.PreservesInv (roImpl₀ (P := P) (D := T × M) (N := N))
      (fun K => AnsInv P' (K, Q)) := by
  rintro (n | x) K hK z hz
  · rw [mem_support_coinImpl_run hz]; exact hK
  · change z ∈ support (lazyStep ($ᵗ N) K x) at hz
    obtain ⟨h1, h2⟩ := mem_support_lazyStep hz
    intro e he
    dsimp only
    rw [h1]
    exact ansInv_update hK h2 e he

omit [SampleableType P] in
/-- With the answers in the table, the two winning checks are the same computation. -/
theorem run_e1Pred_eq (P' : P) (Q : ChalList T M N) (K : Table P (T × M) N)
    (h : AnsInv P' (K, Q)) (out : ℕ × M) :
    Prod.fst <$> (simulateQ (sliceImpl₀ P') (e1Pred Q out)).run K =
      Prod.fst <$> (simulateQ (sliceImpl₀ P') (smtcrPred id (Q.map Prod.fst) out)).run K := by
  unfold e1Pred smtcrPred
  rw [List.getElem?_map]
  cases hQ : Q[out.1]? with
  | none => rfl
  | some e =>
    obtain ⟨⟨tj, mj⟩, yj⟩ := e
    have hK : K (P', (tj, mj)) = some yj := h _ (List.mem_of_getElem? hQ)
    simp only [Option.map_some]
    unfold win
    rw [hQ]
    dsimp only
    by_cases hm : out.2 = mj
    · simp [hm]
    · have hΩ : tj ∈ (ExclusiveTweaks.trivial T).Omega tj := ExclusiveTweaks.self_mem_Omega _ _
      simp only [hΩ, ne_eq, hm, not_false_eq_true, and_self, ↓reduceIte]
      rw [simulateQ_bind, StateT.run_bind, sliceQuery, run_sliceImpl₀_query]
      simp only [id_eq]
      unfold lazyStep
      rw [hK, pure_bind, simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
        run_sliceImpl₀_query, Functor.map_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      exact decide_eq_decide.2 eq_comm

/-- **The experiment through Definition 4.7 is the SM-TCR experiment**: recording the answer with
each challenge and judging `(j, m*)` as `(j, T_j, m*)` changes no probability. -/
theorem prEvent_smtcrGame_eq (p : ℕ) {S : Type} {q₁ : ℕ}
    (A : HiddenSlice.Adversary P (T × M) N (SMTCRSpec T M N) S (ℕ × M) q₁) :
    Pr{let b ← smtcrGame (id : M → M) p A}[b = true] =
      Pr{let b ← game0 (e1Interface p) A}[b = true] := by
  refine (EvalDistEq.prEvent_eq ?_ _).symm
  unfold smtcrGame game0
  refine EvalDistEq.bind_congr_of_support _ fun P' _ => ?_
  have h1 := map_run_simulateQ_eq_of_query_map_eq _ _ proj (map_proj_phase1₀ p P') A.A1
    ((fun _ => none, (e1Interface (T := T) (M := M) (N := N) p).init))
  rw [show (smtcrInterface (T := T) (N := N) (id : M → M) p).init = [] from rfl,
    show (fun _ => none, ([] : List (T × M))) = proj ((fun _ => none,
      (e1Interface (T := T) (M := M) (N := N) p).init)) from rfl, ← h1, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hinv : AnsInv P' z.2 :=
    simulateQ_run_preservesInv _ _ (preservesInv_ansInv p P') A.A1 _
      (fun _ he => absurd he List.not_mem_nil) z hz
  refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
  have hinv' : AnsInv P' (w.2, z.2.2) :=
    simulateQ_run_preservesInv _ _ (preservesInv_ansInv_roImpl₀ P' z.2.2) _ _ hinv w hw
  have h := run_e1Pred_eq P' z.2.2 w.2 hinv' w.1
  simp only [bind_pure_comp]
  change Prod.fst <$> (simulateQ (sliceImpl₀ P') (e1Pred z.2.2 w.1)).run w.2 =ᵈ
    Prod.fst <$> (simulateQ (sliceImpl₀ P') (smtcrPred id (z.2.2.map Prod.fst) w.1)).run w.2
  rw [h]

/-- **The sharp SM-TCR row derived from Theorem E.1**: Definition 4.4 in the random-oracle model
(`smtcrGame id`) succeeds with probability at most `(q₂ + 1)/|N| + q₁/|P|`. -/
theorem succ_le_viaE1 [Fintype N] [Fintype P] (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × M) N (SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (IsRO₂Query P T M) q₂) :
    Pr{let b ← smtcrGame (id : M → M) p A}[b = true] ≤
      (q₂ + 1) / Fintype.card N + q₁ / Fintype.card P := by
  rw [prEvent_smtcrGame_eq]
  exact e1_succ_le p A h₂

end SmTcr

end ShrincsSecurity.Notions.Generic.Rows

end
