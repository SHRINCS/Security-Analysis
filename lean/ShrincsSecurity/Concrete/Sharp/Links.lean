module

public import ShrincsSecurity.Concrete.Sharp.Rows
public import ShrincsSecurity.Notions.Generic.Rows.Collection
public import ShrincsSecurity.Notions.Generic.Rows.Prf
public import ShrincsSecurity.Notions.Generic.Rows.SmUd
public import ShrincsSecurity.Notions.Generic.Rows.SmPre

/-!
# The sharp rows are the proved classical ROM bounds

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Table 6** (classical column, p. 77): the
real-valued sharp rows of `Concrete.Sharp.Rows` are the bounds proved for the random-oracle games of
`Notions.Generic.Rows`, in the style of `Concrete.smTcrExclBound_theoremE1`.

* `smTcrSharp_succ`: SM-TCR (Definition 4.4, `CollectionLemma.smtcrGame`) is bounded by
  `smTcrSharp |N| |P| q₂ q₁` (`Rows.SmTcr.succ_le`).
* `sTcrPropSharp_succ`: bounded `S-TCR(Prop)` (Definition 4.8, `CollectionLemma.stcrGame`) is
  bounded by `sTcrPropSharp |N| |P| q₂ q₁` (`Rows.STcrProp.succ_le`).
* `prfBound_advantage`, `smUdBound_advantage`, `smPreBound_succ`: the classical PRF, SM-UD and
  SM-PRE rows of Table 6 (`prfBound`, `smUdBound`, `smPreBound` of `Concrete.Generic`, unchanged by
  the sharpening) are the bounds of `Rows.Prf.advantage_le`, `Rows.SmUd.advantage_le` and
  `Rows.SmPre.succ_le` (Definitions 4.3, 4.6, 4.5 in the random-oracle model), with `q` the
  adversary's evaluations of `F`, resp. of `Th` over both stages.

For SM-TCR and `S-TCR(Prop)`, `q₂` (the second stage's evaluations of `Th`) enters the `|N|`
summand and `q₁` (the first stage's) the `|P|` summand; Section 6 instantiates both with the total
count `q` (`q₂ ≤ q`), which only enlarges the row.
-/

@[expose] public section

namespace ShrincsSecurity.Concrete.Sharp

open OracleComp ShrincsSecurity.Notions.Generic
open scoped ENNReal

/-- `(a + 1)/n + b/m` in `ℝ≥0∞` is the real expression, for nonempty finite spaces. -/
theorem ennreal_row_eq (a b n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ((a : ℝ≥0∞) + 1) / n + b / m = ENNReal.ofReal (((a : ℝ) + 1) / n + b / m) := by
  have hN : (0 : ℝ) ≤ ((a : ℝ) + 1) / n := by positivity
  have hP : (0 : ℝ) ≤ (b : ℝ) / m := by positivity
  have hNc : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPc : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ENNReal.ofReal_add hN hP, ENNReal.ofReal_div_of_pos hNc, ENNReal.ofReal_div_of_pos hPc,
    ENNReal.ofReal_add (Nat.cast_nonneg a) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The sharp classical SM-TCR row is the bound of `Rows.SmTcr.succ_le` (Definition 4.4 in the
random-oracle model). -/
theorem smTcrSharp_succ {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X]
    [DecidableEq M] [DecidableEq N] [SampleableType P] [SampleableType N] [Fintype N] [Fintype P]
    {emb : M → X} (hemb : Function.Injective emb) (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (CollectionLemma.SMTCRSpec T M N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← CollectionLemma.smtcrGame emb p A}[b = true] ≤
      ENNReal.ofReal (smTcrSharp (Fintype.card N) (Fintype.card P) q₂ q₁) :=
  (Rows.SmTcr.succ_le hemb p A h₂).trans
    (le_of_eq (ennreal_row_eq _ _ _ _ Fintype.card_pos Fintype.card_pos))

/-- The sharp classical `S-TCR(Prop)` row is the bound of `Rows.STcrProp.succ_le` (bounded
Definition 4.8 in the random-oracle model). -/
theorem sTcrPropSharp_succ {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X]
    [DecidableEq M] [DecidableEq N] [SampleableType P] [SampleableType N] [Fintype N] [Fintype P]
    {B : ℕ} {emb : M × Fin B → X} (hemb : Function.Injective emb) (prop : N → Bool) (p : ℕ)
    {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (CollectionLemma.STCRSpec T M N B) S
      (ℕ × M × Fin B) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← CollectionLemma.stcrGame emb prop p A}[b = true] ≤
      ENNReal.ofReal (sTcrPropSharp (Fintype.card N) (Fintype.card P) q₂ q₁) :=
  (Rows.STcrProp.succ_le hemb prop p A h₂).trans
    (le_of_eq (ennreal_row_eq _ _ _ _ Fintype.card_pos Fintype.card_pos))

/-- The classical PRF row of Table 6 is the bound of `Rows.Prf.advantage_le` (Definition 4.3 in
the random-oracle model; `q` counts the adversary's evaluations of `F`). -/
theorem prfBound_advantage {K M N : Type} [DecidableEq K] [DecidableEq M] [SampleableType N]
    [Fintype K] [SampleableType K] (p : ℕ) {q : ℕ} (A : Rows.Prf.Adversary K M N q) :
    Rows.Prf.advantage p A ≤ prfBound (Fintype.card K) q :=
  Rows.Prf.advantage_le p A

/-- The classical SM-UD row of Table 6 is the bound of `Rows.SmUd.advantage_le` (Definition 4.6
in the random-oracle model; `q = q₁ + q₂` counts the evaluations of `Th` of both stages). -/
theorem smUdBound_advantage {P T M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq M]
    [SampleableType M] [SampleableType N] [SampleableType P] [Fintype T] [Fintype M] (p : ℕ)
    {σ : Type} {q₁ q₂ : ℕ} (A : Rows.SmUd.Adversary P T M N σ q₁ q₂) :
    Rows.SmUd.advantage p A ≤ smUdBound (Fintype.card M) (q₁ + q₂ : ℕ) :=
  Rows.SmUd.advantage_le p A

/-- The classical SM-PRE row of Table 6 is the bound of `Rows.SmPre.succ_le` (Definition 4.5 in
the random-oracle model; `q = q₁ + q₂` counts the evaluations of `Th` of both stages, the `+ 1`
is the final check). -/
theorem smPreBound_succ {P T M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq M]
    [DecidableEq N] [SampleableType M] [SampleableType N] [SampleableType P] [Fintype T]
    [Fintype M] [Fintype N] (p : ℕ) {σ : Type} {q₁ q₂ : ℕ}
    (A : Rows.SmPre.Adversary P T M N σ q₁ q₂) :
    Rows.SmPre.succ p A ≤
      ENNReal.ofReal (smPreBound (Fintype.card N) (Fintype.card M) (q₁ + q₂ : ℕ)) := by
  refine (Rows.SmPre.succ_le p A).trans (le_of_eq ?_)
  have h := ennreal_row_eq (q₁ + q₂) (q₁ + q₂ + 1) (Fintype.card N) (Fintype.card M)
    Fintype.card_pos Fintype.card_pos
  push_cast at h
  rw [h, smPreBound]
  push_cast
  rfl

end ShrincsSecurity.Concrete.Sharp

end
