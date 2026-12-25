module

public import ShrincsSecurity.Ideal.Forger

/-!
# The stateful collection reductions start from an empty `H_msg^sf` cache

`SHRINCS-Security-Analysis.pdf`, Claim 4.15 (the reductions `B₂⁺ … B₈⁺` of Theorem 4.1). The
first stage of every stateful collection reduction (`Complexity/Stateful.lean`) begins with
`setupHyb`, which runs the forger's structure phase `A₁` against a lazily sampled `H_msg^sf` and
keeps the resulting cache in the `Setup` record handed to the second stage. A forger whose structure
phase makes no `H_msg^sf` query (`q_{h,1} = 0`, as for the lifted ideal forger, whose structure
phase is a plain probabilistic computation) leaves that cache empty, on every oracle answer of the
first stage. This is the side condition `Good st := st.1.1.cache = ∅` of the obliviousness
statements (`Ideal/Oblivious/`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Complexity Fxmss Fxmss.Rom Shrincs

/-! ## The structure phase -/

section Stage1

variable {P : Params} (pr : Primitives P) (M : Type)
  [DecidableEq pr.Y] [SampleableType pr.Y] [DecidableEq pr.PkSeed]
  [SampleableType pr.Digest] [DecidableEq M] [Inhabited pr.Y] [SampleableType pr.PkSeed]

/-- A structure phase without random-oracle queries leaves the `H_msg^sf` cache empty. -/
theorem stage1_cache_eq_empty (slKeygen : pr.PkSeed → ProbComp pr.Y) {qs : ℕ}
    (A : Notions.FxmssAdversary (Fxmss.Rom.scheme pr M slKeygen) qs)
    (hA : A.chooseShape.IsQueryBoundP (IsRoQuery pr M) 0)
    {z : (Structure × A.State) × (roSpec pr M).QueryCache}
    (hz : z ∈ support (stage1 pr M slKeygen A)) : z.2 = ∅ := by
  have hP : A.chooseShape.AllQueriesSatisfy fun t => ¬ IsRoQuery pr M t :=
    (isQueryBoundP_zero_iff _ _).1 (by simpa only [not_not] using hA)
  refine hP.holds_of_mem_support_run_simulateQ (fun c => c = ∅) (fun t ht s hs w hw => ?_) rfl hz
  rcases t with n | x
  · have hrun : ((roSpec pr M).romImpl (.inl n)).run s =
        (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := rfl
    rw [hrun] at hw
    rw [support_map] at hw
    obtain ⟨_, -, rfl⟩ := hw
    exact hs
  · exact absurd trivial ht

/-- **The setup of the block games has an empty cache** for a structure phase without
random-oracle queries. -/
theorem setupHyb_cache_eq_empty (slKeygen : pr.PkSeed → ProbComp pr.Y) {qs : ℕ}
    (A : Notions.FxmssAdversary (Fxmss.Rom.scheme pr M slKeygen) qs)
    (hA : A.chooseShape.IsQueryBoundP (IsRoQuery pr M) 0) {d : Setup pr M A.State}
    (hd : d ∈ support (setupHyb pr M slKeygen A)) : d.cache = ∅ := by
  obtain ⟨z, hz, hd⟩ := (mem_support_bind_iff _ _ _).1 hd
  obtain ⟨_, -, hd⟩ := (mem_support_bind_iff _ _ _).1 hd
  obtain ⟨_, -, hd⟩ := (mem_support_bind_iff _ _ _).1 hd
  obtain rfl : d = _ := by simpa using hd
  exact stage1_cache_eq_empty pr M slKeygen A hA hz

end Stage1

/-! ## The reductions `B₂⁺ … B₈⁺` -/

section Reductions

variable {vp : ValidatedParams} (pr : Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [DecidableEq pr.Digest] [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]

omit [Inhabited pr.Digest] [DecidableEq pr.Digest] [Nontrivial Msg] in
/-- The `Setup` drawn by `liftM setupHyb` in a first stage has an empty cache. -/
theorem liftM_setupHyb_cache_eq_empty {ι : Type} {spec : OracleSpec ι} [unifSpec ⊂ₒ spec]
    [unifSpec ˡ⊂ₒ spec] {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {d : Setup pr (BMsg pr Msg) A.State}
    (hd : d ∈ support (liftM (setupHyb pr (BMsg pr Msg) (slKeygenS pr)
      (AFAdv pr Msg enc A.toShrincsAdversary)) : OracleComp spec _)) : d.cache = ∅ := by
  rw [← liftComp_eq_liftM, support_liftComp] at hd
  exact setupHyb_cache_eq_empty pr (BMsg pr Msg) (slKeygenS pr) _ A.roBound₁ hd

omit [Inhabited pr.Digest] [DecidableEq pr.Digest] [Nontrivial Msg] in
/-- Peel the first bind of a first stage: an output of `liftM setupHyb >>= f` comes from some
`d` in the support of `setupHyb` and an output of `f d`. -/
theorem exists_setup_of_mem_support {ι : Type} {spec : OracleSpec ι} [unifSpec ⊂ₒ spec]
    [unifSpec ˡ⊂ₒ spec] {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L) {β : Type}
    {f : Setup pr (BMsg pr Msg) A.State → OracleComp spec β} {st : β}
    (hst : st ∈ support ((liftM (setupHyb pr (BMsg pr Msg) (slKeygenS pr)
      (AFAdv pr Msg enc A.toShrincsAdversary)) : OracleComp spec _) >>= f)) :
    ∃ d : Setup pr (BMsg pr Msg) A.State, d.cache = ∅ ∧ st ∈ support (f d) := by
  obtain ⟨d, hd, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  exact ⟨d, liftM_setupHyb_cache_eq_empty pr Msg enc A hd, hst⟩

/-- **`B₂⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B2SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B2SPre pr Msg enc A).State} (hst : st ∈ support (B2SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₃,γ⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B3SPre_pick_cache (γ : ℕ) {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B3SPre pr Msg enc γ A).State} (hst : st ∈ support (B3SPre pr Msg enc γ A).pick) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₄⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B4SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B4SPre pr Msg enc A).State} (hst : st ∈ support (B4SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₅⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B5SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B5SPre pr Msg enc A).State} (hst : st ∈ support (B5SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₆⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B6SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B6SPre pr Msg enc A).State} (hst : st ∈ support (B6SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₇⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B7SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B7SPre pr Msg enc A).State} (hst : st ∈ support (B7SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

omit [DecidableEq pr.Digest] in
/-- **`B₈⁺`'s first stage hands an empty cache to its second stage.** -/
theorem B8SPre_choose_cache {qs qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs 0 qh₂ L)
    {st : (B8SPre pr Msg enc A).State} (hst : st ∈ support (B8SPre pr Msg enc A).choose) :
    st.1.1.cache = ∅ := by
  obtain ⟨d, hd, hst⟩ := exists_setup_of_mem_support pr Msg enc A hst
  obtain ⟨⟨_, _⟩, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain ⟨_, -, hst⟩ := (mem_support_bind_iff _ _ _).1 hst
  obtain rfl := eq_of_mem_support_pure (m := OracleComp _) hst
  exact hd

end Reductions

end ShrincsSecurity.Ideal

end
