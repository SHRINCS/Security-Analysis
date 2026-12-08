module

public import ShrincsSecurity.Ideal.PrfAccess.Compare
public import ShrincsSecurity.Ideal.PrfAccess.Logs
public import ShrincsSecurity.Ideal.PrfTable

/-!
# The keyed functions at keys of the forger's choice: `ξ/|K|` each

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, the terms `ξ/|K|` for `PRF` and `PRF_msg` (Table 6,
classical rows; hidden key, Lemma C.9 in spirit). A forger with keyed access (`IdealForgerX`) may
evaluate `PRF` and `PRF_msg` at keys `k'` of its choice, at most `ξ` times each. In the true game
(`trueSucc`) such a query reads the honest table when `k'` is the honest index and an independent
random table otherwise.

**Theorem** (`trueSuccSk_le`, `trueSucc_le`): `trueSuccSk A = trueSucc A ≤
Succ(lift (toIdeal A)) + ξ/|K| + ξ/|K|`, where `trueSuccSk` takes the honest indices from the secret
keys (`SK.seed = (index, table)`, `SK.prf = (index, table)`), `trueSucc` draws them on their own
(`trueSuccSk_eq`: the scheme never reads the index components, `oracles_index`), and
`toIdeal A` answers its keyed queries from its own lazily sampled tables, so every result about
lifted ideal forgers (the 21-term bound `succ_lift_le`, the per-term bounds) applies to it with the
same budgets (`toIdeal` preserves the signing, `H_msg^sf`, `Th_λ` and `H_msg^sl` budgets).

Proof. For fixed honest indices the true and the lifted games agree until the forger queries a
key at an honest index (`exp_true_le`, by the fundamental lemma on the flattened signing phase).
In the lifted game the honest indices are independent of the run, which queries at most `ξ` keys
of each kind (`logs_le_of_mem_expLogs`), so each index is hit with probability at most `ξ/|K|`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

omit [Fintype K] [SampleableType K] [SampleableType Yt] [DecidableEq Dg] in
/-- The success probability under the random-oracle runtime as an event of the stateful run. -/
theorem runtime_evalDist_true (X : OracleComp (Shrincs.spec I Msg) Bool) :
    (Shrincs.runtime I Msg).evalDist X {true} =
      Pr{let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl X).run ∅}[y.1 = true] := by
  rw [ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_singleton, StateT.run'_eq,
    prEvent_map]

/-- A uniform key lies in a list of at most `n` keys with probability at most `n/|K|`. -/
theorem prob_mem_list_le (l : List K) {n : ℕ} (hl : l.length ≤ n) :
    Pr{let i ← ($ᵗ K : ProbComp K)}[i ∈ l] ≤ (n : ℝ≥0∞) / Fintype.card K := by
  let _ : MeasurableSpace K := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine SampleableType.evalDist_uniformSample_le_of_encard_le _ n ?_
  have h : {x | x ∈ l} = ((l.toFinset : Finset K) : Set K) := by ext; simp
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le l).trans hl

/-- The first component of a uniform pair is uniform. -/
theorem fst_uniformSample_prod {A T : Type} [SampleableType A] [SampleableType T] :
    (Prod.fst <$> ($ᵗ (A × T))) =ᵈ ($ᵗ A) := by
  have h : (Prod.fst <$> ($ᵗ (A × T))) = ($ᵗ A >>= fun a => $ᵗ T >>= fun _ => pure a) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp [map_bind]
  rw [h]
  refine (EvalDistEq.bind_right _ fun a => ?_).trans (by rw [bind_pure])
  let : MeasurableSpace A := ⊤
  exact EvalDistEq.of_evalDist_eq (by simp)

/-- Two uniform keys, the first in a list of at most `n` keys or the second in a list of at most
`m` keys: probability at most `n/|K| + m/|K|`. -/
theorem prob_mem_or_mem_le {β : Type} (y : β) (l₁ l₂ : List K) {n m : ℕ} (h₁ : l₁.length ≤ n)
    (h₂ : l₂.length ≤ m) (Q : K × K × β → Prop) (hQ : ∀ a b, Q (a, b, y) → a ∈ l₁ ∨ b ∈ l₂) :
    Pr{let w ← (do
        let iP ← ($ᵗ K : ProbComp K)
        let iM ← ($ᵗ K : ProbComp K)
        pure (iP, iM, y))}[Q w] ≤ (n : ℝ≥0∞) / Fintype.card K + (m : ℝ≥0∞) / Fintype.card K := by
  have hprog : (do
      let iP ← ($ᵗ K : ProbComp K)
      let iM ← ($ᵗ K : ProbComp K)
      pure (iP, iM, y)) = (fun p : K × K => (p.1, p.2, y)) <$> ($ᵗ (K × K)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp
  rw [hprog, prEvent_map]
  refine (prEvent_mono _ _ _ fun w hw => hQ w.1 w.2 hw).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ?_ ?_))
  · rw [show Pr{let w ← ($ᵗ (K × K))}[w.1 ∈ l₁] = Pr{let i ← Prod.fst <$> ($ᵗ (K × K))}[i ∈ l₁]
      from (prEvent_map _ _ _).symm, fst_uniformSample_prod.prEvent_eq]
    exact prob_mem_list_le l₁ h₁
  · rw [show Pr{let w ← ($ᵗ (K × K))}[w.2 ∈ l₂] = Pr{let i ← Prod.snd <$> ($ᵗ (K × K))}[i ∈ l₂]
      from (prEvent_map _ _ _).symm, PrfTable.snd_uniformSample_prod.prEvent_eq]
    exact prob_mem_list_le l₂ h₂

variable {qs qh L ξ : ℕ}

omit [DecidableEq Dg] in
/-- **The bad event of the lifted game**: with independent uniform honest indices, the forger
queries a key at an honest index with probability at most `ξ/|K| + ξ/|K|`. -/
theorem prob_bad_le (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    Pr{let w ← (do
        let iP ← ($ᵗ K : ProbComp K)
        let iM ← ($ᵗ K : ProbComp K)
        (fun y => (iP, iM, y)) <$> (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
          (expLogs enc A fun _ => simX K Yt Dg MB yb Msg)).run ∅)}[
        ∃ ks, w.2.2.1 = some ks ∧ BadK w.1 w.2.1 ks] ≤
      (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K := by
  set G := (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
    (expLogs enc A fun _ => simX K Yt Dg MB yb Msg)).run ∅
  have hswap : (do
      let iP ← ($ᵗ K : ProbComp K)
      let iM ← ($ᵗ K : ProbComp K)
      (fun y => (iP, iM, y)) <$> G) =ᵈ (do
      let y ← G
      let iP ← ($ᵗ K : ProbComp K)
      let iM ← ($ᵗ K : ProbComp K)
      pure (iP, iM, y)) := by
    simp only [map_eq_bind_pure_comp]
    refine (EvalDistEq.bind_right _ fun iP => EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  rcases hy1 : y.1 with _ | ks
  · refine le_trans (le_of_eq ?_) zero_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hQ => ?_
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw
    obtain ⟨ks, hks, -⟩ := hQ
    rw [hy1] at hks
    cases hks
  · have hks := logs_le_of_mem_expLogs enc A
      (hy1 ▸ mem_support_of_mem_support_simulateQ_run _ _ _ hy)
    refine prob_mem_or_mem_le y ks.logP ks.logM hks.1 hks.2 _ fun a b hab => ?_
    obtain ⟨ks', hks', hbad⟩ := hab
    rw [hy1, Option.some.injEq] at hks'
    subst hks'
    exact hbad

omit [Fintype Yt] [DecidableEq Yt] [Inhabited Yt] [Fintype Dg] [DecidableEq Dg] [Inhabited Dg] in
/-- A probabilistic prefix whose result is unused does not change an event. -/
theorem prEvent_bind_const' {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : β → Prop) :
    Pr{let y ← mx >>= fun _ => my}[P y] = Pr{let y ← my}[P y] := by
  let _ : MeasurableSpace β := ⊤
  exact (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const mx my)).prEvent_eq _

/-- **Theorem 4.1, the keyed-function terms**: the true game of a forger with access to `PRF` and
`PRF_msg` at keys of its choice is won at most as often as the lifted game of `toIdeal A`, plus
`ξ/|K|` for `PRF` and `ξ/|K|` for `PRF_msg`. -/
theorem trueSucc_le (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    trueSucc enc A ≤
      Shrincs.succ I Msg enc (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K := by
  rw [trueSucc, runtime_evalDist_true, Shrincs.succ, Notions.ShrincsScheme.succ,
    runtime_evalDist_true, experiment_lift_toIdeal, add_assoc]
  simp only [simulateQ_bind, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left]
  refine le_trans ?_ (add_le_add le_rfl (prob_bad_le enc A))
  set LRun := (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
    (expWith enc A fun _ => simX K Yt Dg MB yb Msg)).run ∅
  set GRun := (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
    (expLogs enc A fun _ => simX K Yt Dg MB yb Msg)).run ∅
  refine (UntilBad.prEvent_bind_le_add ($ᵗ K) (g₂ := fun _ => $ᵗ K >>= fun _ => LRun)
    (e := fun iP => $ᵗ K >>= fun iM => (fun y => (iP, iM, y)) <$> GRun) (fun y => y.1 = true)
    (fun w => ∃ ks, w.2.2.1 = some ks ∧ BadK w.1 w.2.1 ks) fun iP =>
    UntilBad.prEvent_bind_le_add ($ᵗ K) (g₂ := fun _ => LRun)
      (e := fun iM => (fun y => (iP, iM, y)) <$> GRun) _ _ fun iM => ?_).trans ?_
  · rw [prEvent_map]
    exact exp_true_le enc A iP iM ∅
  · rw [prEvent_bind_const', prEvent_bind_const']

/-- **Corollary**: any bound on the lifted game of `toIdeal A` (for instance the 21-term bound
`succ_lift_le` at `A.toIdeal`, whose forger has the budgets `qs, qh, ξ` of `A`) bounds the true
game up to `ξ/|K| + ξ/|K|`. -/
theorem trueSucc_le_of (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) {B : ℝ≥0∞}
    (hB : Shrincs.succ I Msg enc (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary ≤ B) :
    trueSucc enc A ≤ B + (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K :=
  (trueSucc_le enc A).trans (by gcongr)

/-! ## The honest indices are the indices of the secret keys -/

section Index

/-- **The true game with the indices of the secret keys**: the forger's `PRF` (`PRF_msg`) queries
at `SK.seed.1` (`SK.prf.1`) read `SK.seed`'s (`SK.prf`'s) table, all other keys an independent
random table. -/
noncomputable def trueSuccSk (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) : ℝ≥0∞ :=
  (Shrincs.runtime I Msg).evalDist
    (expWith enc A fun sk => simXT K Yt Dg MB yb Msg sk.skSeed.1 sk.skPrf.1 sk.skSeed.2 sk.skPrf.2)
    {true}

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem signSL_index (S : Structure) (i i' j j' : K) (t : PrfTab K Yt) (u : PrfMsgTab K Yt MB)
    (pk : Seed vp.params K Yt Dg MB) (pkSl pkSf : Yt) (m : Msg) :
    signSL I Msg enc ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ m =
      signSL I Msg enc ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ m := by
  have h1 := slSignM_prf I Msg enc (m := OracleComp (Shrincs.spec I Msg))
    ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ m
  have h2 := slSignM_prf I Msg enc (m := OracleComp (Shrincs.spec I Msg))
    ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ m
  have h3 : (fun o => slSign I Msg enc ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ o m) <$>
      (liftM ($ᵗ Yt : ProbComp Yt) : OracleComp (Shrincs.spec I Msg) Yt) =
      (fun o => slSign I Msg enc ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ o m) <$>
      (liftM ($ᵗ Yt : ProbComp Yt) : OracleComp (Shrincs.spec I Msg) Yt) := by
    rw [← h1, ← h2]
  have h4 := congrArg (fun z => Scheme.Shrincs.Signature.stateless <$> z) h3
  simp only [Functor.map_map] at h4
  simpa only [signSL, map_eq_bind_pure_comp, Function.comp_def] using h4

omit [DecidableEq K] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
/-- The scheme's oracles do not read the indices of the secret keys. -/
theorem oracles_index (S : Structure) (i i' j j' : K) (t : PrfTab K Yt) (u : PrfMsgTab K Yt MB)
    (pk : Seed vp.params K Yt Dg MB) (pkSl pkSf : Yt) :
    (scheme I Msg enc).oracles ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ =
      (scheme I Msg enc).oracles ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ := by
  have hSL : (scheme I Msg enc).signSL ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ =
      (scheme I Msg enc).signSL ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ :=
    funext fun m => signSL_index enc S i i' j j' t u pk pkSl pkSf m
  have hSF : (scheme I Msg enc).signSF ⟨S, (i, t), (j, u), pk, pkSl, pkSf⟩ =
      (scheme I Msg enc).signSF ⟨S, (i', t), (j', u), pk, pkSl, pkSf⟩ := rfl
  unfold Notions.ShrincsScheme.oracles Notions.ShrincsScheme.signOracle
  rw [hSL, hSF]

omit [Fintype K] [DecidableEq K] in
/-- A uniform index paired with the table of a uniform pair is a uniform pair. -/
theorem uniform_index_mix {T γ : Type} [SampleableType T] (G : K × T → ProbComp γ) :
    (($ᵗ K : ProbComp K) >>= fun i => ($ᵗ (K × T)) >>= fun s => G (i, s.2)) =ᵈ
      (($ᵗ (K × T)) >>= G) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun i => ?_
  let _ : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)

omit [Fintype K] [DecidableEq K] in
/-- Drawing the indices of the two keys afresh does not change the law of the keys. -/
theorem index_mix {T U P γ : Type} [SampleableType T] [SampleableType U] [SampleableType P]
    (F : K × T → K × U → P → ProbComp γ) :
    (($ᵗ (K × T)) >>= fun s₁ => ($ᵗ (K × U)) >>= fun s₂ => ($ᵗ P) >>= fun pk => F s₁ s₂ pk) =ᵈ
      (($ᵗ K : ProbComp K) >>= fun iP => ($ᵗ K : ProbComp K) >>= fun iM =>
        ($ᵗ (K × T)) >>= fun s₁ => ($ᵗ (K × U)) >>= fun s₂ => ($ᵗ P) >>= fun pk =>
          F (iP, s₁.2) (iM, s₂.2) pk) := by
  refine EvalDistEq.symm ((EvalDistEq.bind_right _ fun iP =>
    EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans ?_)
  refine (uniform_index_mix (fun s₁ => ($ᵗ K : ProbComp K) >>= fun iM =>
    ($ᵗ (K × U)) >>= fun s₂ => ($ᵗ P) >>= fun pk => F s₁ (iM, s₂.2) pk)).trans ?_
  refine EvalDistEq.bind_right _ fun s₁ => ?_
  exact uniform_index_mix (fun s₂ => ($ᵗ P) >>= fun pk => F s₁ s₂ pk)

omit [DecidableEq Dg] in
/-- **The two true games coincide**: drawing the honest indices on their own, or reading them off
the secret keys, gives the same game, because the scheme never reads the indices. -/
theorem trueSuccSk_eq (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    trueSuccSk enc A = trueSucc enc A := by
  rw [trueSuccSk, trueSucc, runtime_evalDist_true, runtime_evalDist_true]
  simp only [simulateQ_bind, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left]
  refine EvalDistEq.prEvent_eq ?_ _
  simp only [expWith, simulateQ_bind, StateT.run_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.symm
    ((EvalDistEq.bind_right _ fun iP =>
      EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
      (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _)))
  refine EvalDistEq.bind_right _ fun x => ?_
  rcases x with ⟨⟨sh, st⟩, c⟩
  dsimp only
  by_cases hv : (scheme I Msg enc).ValidShape sh
  · have hk : (scheme I Msg enc).keygen sh = Shrincs.keygen I Msg sh := rfl
    simp only [hv, not_true_eq_false, ↓reduceIte, hk, Shrincs.keygen, simulateQ_bind,
      StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, simulateQ_pure,
      StateT.run_pure, pure_bind, bind_assoc]
    refine (index_mix _).trans ?_
    refine EvalDistEq.bind_right _ fun iP => EvalDistEq.bind_right _ fun iM =>
      EvalDistEq.bind_right _ fun s₁ => EvalDistEq.bind_right _ fun s₂ =>
        EvalDistEq.bind_right _ fun pk => ?_
    obtain ⟨i', t⟩ := s₁
    obtain ⟨j', u⟩ := s₂
    dsimp only
    rw [show Stateless.root I (iP, t) pk = Stateless.root I (i', t) pk from rfl,
      show Fxmss.prfSecret I pk (iP, t) sh = Fxmss.prfSecret I pk (i', t) sh from rfl,
      oracles_index enc sh iP i' iM j' t u pk _ _]
  · simp only [hv, not_false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
    let _ : MeasurableSpace (Bool × RCache K Yt Dg MB yb Msg) := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    simp

/-- **Theorem 4.1, the keyed-function terms, with the indices of the secret keys**: the true game
in which the forger's `PRF` (`PRF_msg`) queries at `SK.seed.1` (`SK.prf.1`) read the honest table
is won at most as often as the lifted game of `toIdeal A`, plus `ξ/|K| + ξ/|K|`. -/
theorem trueSuccSk_le (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    trueSuccSk enc A ≤
      Shrincs.succ I Msg enc (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K :=
  (trueSuccSk_eq enc A).trans_le (trueSucc_le enc A)

end Index

end ShrincsSecurity.Ideal

end
