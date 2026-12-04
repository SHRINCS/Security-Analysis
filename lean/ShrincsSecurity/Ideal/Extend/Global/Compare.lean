module

public import ShrincsSecurity.Ideal.Extend.Global.Game
public import ShrincsSecurity.Ideal.Extend.Global.Stage1

/-!
# The faithful game against the session-seed game: `q₁/|K|`

`SHRINCS-Security-Analysis.pdf`, Lemma C.9 (hidden slice, classical case) in the form needed by
Theorem 4.1 for an adversary with global oracles: the faithful game of `A : IdealForgerG`
(`trueSuccG`) is won at most as often as the true game of the session-seed forger `A.toXS`
(`trueSuccSk`, the game of `Ideal.theorem_4_1_ideal`), plus `q₁/|K|`:

`trueSuccG A ≤ trueSuccSk (A.toXS) + q₁/|K|` (`trueSuccG_le`).

**Proof.** Both games run the same structure phase on the same lazily sampled global tables and
the same signing phase (`gImpl`, through `A.toXS`). They differ only at key generation:

* the faithful game takes the session's tables from the global slice at `k` when the structure
  phase sampled it, and programs the scheme's random oracle with the structure phase's
  `H_msg^sf` values at `k` (`progC`);
* `A.toXS` draws `PK.seed = (k, s)` uniformly and starts the random oracle empty.

When `k` is not among the seeds the structure phase queried (`log`), the global tables hold no
entry at `k` (`GSt.Fresh`, `stage1_log`), so the slice is a fresh uniform slice and `progC` is
empty: the two games coincide. Otherwise the faithful game succeeds with probability at most `1`.
Since `k` is uniform and drawn after the structure phase, which records at most `q₁` seeds,
`Pr[k ∈ log] ≤ q₁/|K|` (`prob_mem_list_le`). Stage-2 queries at seeds `≠ k` cost nothing: in
both games they read the same global tables.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

/-! ## A common draw with an additive error, on the support -/

section Generic

/-- A pointwise bound with an additive error, on the possible outputs of a common first draw,
passes through the draw; the two sides may return different types. -/
theorem prEvent_bind_le_add_supp {γ β₁ β₂ δ : Type} (mx : ProbComp γ) {g₁ : γ → ProbComp β₁}
    {g₂ : γ → ProbComp β₂} {e : γ → ProbComp δ} (P₁ : β₁ → Prop) (P₂ : β₂ → Prop)
    (Q : δ → Prop)
    (h : ∀ x ∈ support mx,
      Pr{let y ← g₁ x}[P₁ y] ≤ Pr{let y ← g₂ x}[P₂ y] + Pr{let b ← e x}[Q b]) :
    Pr{let y ← mx >>= g₁}[P₁ y] ≤ Pr{let y ← mx >>= g₂}[P₂ y] + Pr{let b ← mx >>= e}[Q b] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [← mul_add]
    exact mul_le_mul_right (h x hx) _
  · rw [prEvent_eq_zero_of_not_mem_support mx hx]
    simp

/-- An event of a computation that returns a projection. -/
theorem prEvent_bind_pure_eq {α β : Type} (mx : ProbComp α) (f : α → β) (P : β → Prop) :
    Pr{let b ← mx >>= fun y => pure (f y)}[P b] = Pr{let y ← mx}[P (f y)] := by
  rw [bind_pure_comp, prEvent_map]

end Generic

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

variable {qs qsl qh L ξ : ℕ}

/-! ## The session-seed game, unfolded -/

omit [DecidableEq Dg] [SampleableType Dg] in
/-- The experiment of Definition 4.15 with the true keyed handler, split after the structure
phase. -/
theorem expWith_eq_tailW (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    expWith enc A (fun sk => simXT K Yt Dg MB yb Msg sk.skSeed.1 sk.skPrf.1 sk.skSeed.2
        sk.skPrf.2) =
      liftComp A.chooseShape (Shrincs.spec I Msg) >>= fun x =>
        have := (scheme I Msg enc).decValidShape
        if ¬ (scheme I Msg enc).ValidShape x.1 then return false
        else (scheme I Msg enc).keygen x.1 >>= tailW enc A x.2 x.1 := rfl

omit [DecidableEq K] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
/-- Key generation (Algorithm 1) as three draws followed by `keyOf`. -/
theorem keygen_eq_keyOf (sh : Structure) :
    (scheme I Msg enc).keygen sh =
      (liftM ($ᵗ (K × PrfTab K Yt)) : OracleComp (Shrincs.spec I Msg) _) >>= fun skSeed =>
      (liftM ($ᵗ (K × PrfMsgTab K Yt MB)) : OracleComp (Shrincs.spec I Msg) _) >>= fun skPrf =>
      (liftM ($ᵗ (Seed vp.params K Yt Dg MB)) : OracleComp (Shrincs.spec I Msg) _) >>= fun pk =>
        pure (keyOf sh skSeed skPrf pk) := rfl

/-! ## The comparison -/

omit [Fintype K] [DecidableEq K] [Inhabited Yt] [SampleableType Dg] [Inhabited Dg] in
/-- The draw of `PK.seed`: its visible part, then its slice. -/
theorem uniformSample_seed :
    ($ᵗ (Seed vp.params K Yt Dg MB) : ProbComp _) =
      (do let k ← $ᵗ K; let s ← $ᵗ (Slice vp.params Yt Dg MB); pure (k, s)) :=
  Repro.uniformSample_prod_eq K (Slice vp.params Yt Dg MB)

/-- The error term: the visible part `k` of `PK.seed`, drawn after the structure phase, lies
among the seeds it queried. -/
noncomputable def badDraw (l : List K) : ProbComp (List K × K) := do
  let k ← $ᵗ K
  pure (l, k)

/-- **The faithful game against the session-seed game.** -/
theorem trueSuccG_le (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccG enc A ≤ trueSuccSk enc (A.toXS K Yt Dg MB yb Msg).toIdealForgerX +
      (A.q₁ : ℝ≥0∞) / Fintype.card K := by
  rw [trueSuccG, trueSuccSk, runtime_evalDist_true, expWith_eq_tailW]
  simp only [simulateQ_bind, StateT.run_bind, OracleComp.liftComp_eq_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  have hc : ∀ {β : Type} (G : Structure × (A.toXS K Yt Dg MB yb Msg).State → ProbComp β),
      (A.toXS K Yt Dg MB yb Msg).chooseShape >>= G =
        A.stage1 K Yt Dg MB yb Msg >>= fun z => G (z.1.1, (z.1.2, z.2)) := fun G => by
    exact bind_map_left (fun z : (Structure × A.State) × GSt (vp := vp) K Yt Dg MB Msg =>
      (z.1.1, (z.1.2, z.2))) _ G
  rw [hc]
  unfold gameG
  refine (prEvent_bind_le_add_supp (A.stage1 K Yt Dg MB yb Msg) (e := fun z => badDraw z.2.log)
    _ _ (fun w : List K × K => w.2 ∈ w.1) fun z hz => ?_).trans (add_le_add le_rfl ?_)
  · dsimp only
    by_cases hv : (scheme I Msg enc).ValidShape z.1.1
    swap
    · simp [hv]
    simp only [hv, not_true_eq_false, ↓reduceIte, keygen_eq_keyOf, simulateQ_bind,
      StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, pure_bind,
      uniformSample_seed, bind_assoc]
    obtain ⟨hlog, hfresh⟩ := A.stage1_log hz
    refine (prEvent_bind_le_add_supp _ (e := fun _ => badDraw z.2.log) _ _
      (fun w : List K × K => w.2 ∈ w.1) fun skSeed _ => ?_).trans
      (add_le_add le_rfl (le_of_eq (prEvent_bind_const' _ _ _)))
    refine (prEvent_bind_le_add_supp _ (e := fun _ => badDraw z.2.log) _ _
      (fun w : List K × K => w.2 ∈ w.1) fun skPrf _ => ?_).trans
      (add_le_add le_rfl (le_of_eq (prEvent_bind_const' _ _ _)))
    refine prEvent_bind_le_add_supp _ (e := fun k => pure (z.2.log, k)) _ _
      (fun w : List K × K => w.2 ∈ w.1) fun k _ => ?_
    by_cases hk : k ∈ z.2.log
    · refine (prEvent_le_one _).trans (le_add_left (le_of_eq ?_))
      simp [hk]
    · obtain ⟨hC, hT⟩ := hfresh k hk
      have hS : sliceAt z.2.C k = $ᵗ (Slice vp.params Yt Dg MB) := by simp [sliceAt, hC]
      have hP : ∀ s : Slice vp.params Yt Dg MB, progC (yb := yb) z.2.T (k, s) = ∅ := fun s => by
        ext y
        simp [progC, hT]
      refine le_add_right (le_of_eq ?_)
      simp only [hS, hP]
      rw [← bind_assoc, prEvent_bind_pure_eq]
      rfl
  · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
    rw [badDraw, prEvent_bind_pure_eq]
    exact prob_mem_list_le _ (A.stage1_log hz).1

/-- **Global oracles in the signing phase cost nothing**: a forger whose structure phase makes no
seed-carrying query (`q₁ = 0`), but whose signing phase queries `Th_λ`, `H_msg^sl`, `H_msg^sf` at
any seeds, wins the faithful game at most as often as the session-seed forger `A.toXS`. -/
theorem trueSuccG_le_of_q₁_eq_zero (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ)
    (h : A.q₁ = 0) :
    trueSuccG enc A ≤ trueSuccSk enc (A.toXS K Yt Dg MB yb Msg).toIdealForgerX := by
  simpa [h] using trueSuccG_le enc A

end ShrincsSecurity.Ideal

end
