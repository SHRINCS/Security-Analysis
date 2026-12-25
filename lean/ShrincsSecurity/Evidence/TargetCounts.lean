module

public import ShrincsSecurity.Slhdsa.PostPrf
public import ShrincsSecurity.Slhdsa.WotsHybrid
public import ShrincsSecurity.Shrincs.VirtualTree

/-!
# Target counts of Theorem 4.3 at the SHRINCS parameters

M p. 49, Theorem 4.3, prints the target counts of the stateless reductions as strict bounds:
`q₂ < 2^{h+1} l`, `q₃ < 2^{h+1} l w`, `q₄ < 2^{h+1} k 2t`, `q₅ < 2^h`, `q₆ < 2^{h+1}`,
`q₈ < 2^h k t` (`h = h_sl = 45`, `l = l_sl = 35`, `k = 10`, `t = 2^13`, `w = 16`).

The reductions of `Slhdsa/PostPrf.lean` and `Slhdsa/WotsHybrid.lean` use the exact structural
counts. They satisfy every printed bound except two, which hold with equality instead:
`q₅ = 2^h` (one `Th_k` root compression per FORS instance) and `q₈ = 2^h k t` (one target per
FORS leaf). The printed `<` should be `≤`. No figure changes: the generic bounds do not depend on
the number of targets.
-/

@[expose] public section

namespace ShrincsSecurity.Evidence.TargetCounts

open Scheme Slhdsa SLHDSA.Security

/-- `W`, the number of WOTS-TW instances of the SHRINCS hypertree. -/
theorem wotsInstanceCount_shrincs :
    wotsInstanceCount shrincsValidated.sl.params = 2^45 + 2^36 + 2^27 + 2^18 + 2^9 := by
  decide +kernel

/-- The exact target counts of the stateless reductions at the SHRINCS parameters. -/
theorem counts_shrincs :
    qWots shrincsValidated = (2^45 + 2^36 + 2^27 + 2^18 + 2^9) * 35 ∧
    qWotsStep shrincsValidated = (2^45 + 2^36 + 2^27 + 2^18 + 2^9) * 35 * 15 ∧
    qXmssH shrincsValidated = 2^45 - 1 ∧
    qForsH shrincsValidated = 2^45 * 10 * (2^13 - 1) ∧
    qForsRoot shrincsValidated = 2^45 ∧
    qWotsPk shrincsValidated = 2^45 + 2^36 + 2^27 + 2^18 + 2^9 ∧
    qForsLeaf shrincsValidated = 2^45 * 10 * 2^13 := by
  simp only [qWots, qWotsStep, qXmssH, qForsH, qForsRoot, qWotsPk, qForsLeaf,
    wotsStepAddresses_length, xmssNodeAddresses_length, forsTreeAddresses_length,
    forsRootAddresses_length, wotsPkAddresses_length, forsLeafAddresses_length]
  decide +kernel

/-- The printed bounds that hold (`q₂, q₃, q₄, q₆`; `q₄` is the XMSS and FORS `H` targets
together), and the two that fail as strict inequalities but hold with equality (`q₅, q₈`). -/
theorem printed_bounds :
    qWots shrincsValidated < 2^46 * 35 ∧
    qWotsStep shrincsValidated < 2^46 * 35 * 16 ∧
    qXmssH shrincsValidated + qForsH shrincsValidated < 2^46 * 10 * (2 * 2^13) ∧
    qWotsPk shrincsValidated < 2^46 ∧
    ¬ qForsRoot shrincsValidated < 2^45 ∧ qForsRoot shrincsValidated ≤ 2^45 ∧
    ¬ qForsLeaf shrincsValidated < 2^45 * 10 * 2^13 ∧
      qForsLeaf shrincsValidated ≤ 2^45 * 10 * 2^13 := by
  obtain ⟨h2, h3, hx, hf, h5, h6, h8⟩ := counts_shrincs
  rw [h2, h3, hx, hf, h5, h6, h8]
  decide +kernel

/-- The stateless collection work: the Stage-1 virtual hypertree evaluates every address of
`slTreeAddresses` once (`Complexity.slVirtualTreeM_totalQueryBound`). That count is below the
paper's budget `Q^sl_Λ = 2^{h+1}(l w + 2) + 2^h (2kt + 1)` (M p. 49). -/
theorem slTreeAddresses_le_QslLambda :
    (Shrincs.slTreeAddresses shrincsValidated).length ≤
      2^46 * (35 * 16 + 2) + 2^45 * (2 * 10 * 2^13 + 1) := by
  obtain ⟨-, h3, hx, hf, h5, h6, h8⟩ := counts_shrincs
  simp only [qWotsStep, qXmssH, qForsH, qForsRoot, qWotsPk, qForsLeaf] at h3 hx hf h5 h6 h8
  simp only [Shrincs.slTreeAddresses, List.length_append, h3, hx, hf, h5, h6, h8]
  decide +kernel

end ShrincsSecurity.Evidence.TargetCounts

end
