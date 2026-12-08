module

public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Identical until bad, followed by a continuation

The fundamental lemma of game playing (VCVio's `QueryImpl.AgreeUntilBad`), in the form used for
the keyed functions of the ideal model (`Ideal/PrfAccess.lean`): if two stateful handlers agree
until `bad` and both preserve `bad`, then running a program under the first and continuing with
any `g` succeeds at most as often as under the second, plus the mass of `bad` in the second run.
The runs agree as measures off `bad`, and on `bad` the continuation succeeds with probability at
most `1`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace ShrincsSecurity.Ideal.UntilBad

variable {ι : Type} {spec : OracleSpec ι} {σ α β : Type}

/-- **Identical until bad, with a continuation.** -/
theorem prEvent_bind_le_add_bad {impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)}
    {bad : σ → Prop} (h : QueryImpl.AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : QueryImpl.PreservesInv impl₁ bad) (h₂ : QueryImpl.PreservesInv impl₂ bad)
    (oa : OracleComp spec α) (s : σ) (g : α × σ → ProbComp β) (P : β → Prop) :
    Pr{let y ← (simulateQ impl₁ oa).run s >>= g}[P y] ≤
      Pr{let y ← (simulateQ impl₂ oa).run s >>= g}[P y] +
        Pr{let z ← (simulateQ impl₂ oa).run s}[bad z.2] := by
  classical
  let _ : MeasurableSpace (α × σ) := ⊤
  set μ₁ := 𝒟[(simulateQ impl₁ oa).run s]
  set μ₂ := 𝒟[(simulateQ impl₂ oa).run s]
  set B : Set (α × σ) := {z | bad z.2}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  let f : α × σ → ℝ≥0∞ := fun z => Pr{let y ← g z}[P y]
  have hf : ∀ z, f z ≤ 1 := fun z => prEvent_le_one _
  have hrestrict : μ₁.restrict Bᶜ = μ₂.restrict Bᶜ := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have e := (h.prEvent_simulateQ_run_and_not_bad_eq h₁ h₂ oa s (· ∈ A))
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete] at e
    exact e
  have hbad : μ₁ B = μ₂ B := by
    have e := h.prEvent_simulateQ_run_bad_eq h₁ h₂ oa s
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete] at e
    exact e
  have hPr₁ : Pr{let y ← (simulateQ impl₁ oa).run s >>= g}[P y] = ∫⁻ z, f z ∂μ₁ :=
    prEvent_bind_eq_lintegral_of_discrete _ _ _
  have hPr₂ : Pr{let y ← (simulateQ impl₂ oa).run s >>= g}[P y] = ∫⁻ z, f z ∂μ₂ :=
    prEvent_bind_eq_lintegral_of_discrete _ _ _
  have hbad₂ : Pr{let z ← (simulateQ impl₂ oa).run s}[bad z.2] = μ₂ B :=
    prEvent_eq_evalDist_of_discrete _ _
  rw [hPr₁, hPr₂, hbad₂, ← lintegral_add_compl f hB]
  have hB₁ : ∫⁻ z in B, f z ∂μ₁ ≤ μ₁ B :=
    calc ∫⁻ z in B, f z ∂μ₁ ≤ ∫⁻ _ in B, 1 ∂μ₁ := lintegral_mono fun z => hf z
      _ = μ₁ B := by rw [setLIntegral_const, one_mul]
  have hBc : ∫⁻ z in Bᶜ, f z ∂μ₁ = ∫⁻ z in Bᶜ, f z ∂μ₂ := by rw [hrestrict]
  calc ∫⁻ z in B, f z ∂μ₁ + ∫⁻ z in Bᶜ, f z ∂μ₁
      ≤ μ₂ B + ∫⁻ z, f z ∂μ₂ :=
        add_le_add (hB₁.trans_eq hbad) (hBc.trans_le (setLIntegral_le_lintegral _ _))
    _ = ∫⁻ z, f z ∂μ₂ + μ₂ B := add_comm _ _

/-- A pointwise bound with an additive error passes through a common first draw. -/
theorem prEvent_bind_le_add {γ δ : Type} (mx : ProbComp γ) {g₁ g₂ : γ → ProbComp β}
    {e : γ → ProbComp δ} (P : β → Prop) (Q : δ → Prop)
    (h : ∀ x, Pr{let y ← g₁ x}[P y] ≤ Pr{let y ← g₂ x}[P y] + Pr{let b ← e x}[Q b]) :
    Pr{let y ← mx >>= g₁}[P y] ≤ Pr{let y ← mx >>= g₂}[P y] + Pr{let b ← mx >>= e}[Q b] := by
  let _ : MeasurableSpace γ := ⊤
  have h₁ := prEvent_bind_eq_lintegral_of_discrete mx g₁ P
  have h₂ := prEvent_bind_eq_lintegral_of_discrete mx g₂ P
  have h₃ := prEvent_bind_eq_lintegral_of_discrete mx e Q
  refine (le_of_eq h₁).trans ?_
  rw [show (fun y => P y) <$> (mx >>= g₂) = P <$> (mx >>= g₂) from rfl, h₂,
    show (fun b => Q b) <$> (mx >>= e) = Q <$> (mx >>= e) from rfl, h₃,
    ← lintegral_add_left' Measurable.of_discrete.aemeasurable]
  exact lintegral_mono h

end ShrincsSecurity.Ideal.UntilBad

end
