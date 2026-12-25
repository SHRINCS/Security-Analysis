module

public import ShrincsSecurity.Notions.Generic.Rows.SmTcr
public import ShrincsSecurity.Notions.Generic.Rows.STcrProp

/-!
# The sharp SM-TCR and `S-TCR(Prop)` rows for members of the collection

Main paper (`notes/txt/SHRINCS-Security-Analysis.txt`), **Lemma 4.1** (classical part (i), p. 44)
composed with the sharp classical rows of SM-TCR (Definition 4.4 / D.1) and `S-TCR(Prop)`
(Definition 4.8 with the collection oracle of Definition 4.12).

Lemma 4.1 (`CollectionLemma.prEvent_smtcrCollGame_le`, `prEvent_stcrCollGame_le`) turns a
collection adversary `A` into the stand-alone adversary `A' = CollectionLemma.standAlone I R A` at
the cost `2q₁/|P|`. The sharp rows (`SmTcr.succ_le`, `STcrProp.succ_le`) need a bound on the second
stage's evaluations of `Th`; `standAlone_bound₂` shows that `A'`'s second stage makes no more
evaluations than `A`'s (it answers some of them from its own table and forwards the rest).

## Main statements

* `standAlone_bound₂`: the second stage of `standAlone I R A` inherits the bound `q₂` of `A`'s.
* `SmTcr.collSucc_le`: `Pr[SM-TCR collection experiment ⇒ 1] ≤ (q₂ + 1)/|N| + 3q₁/|P|`.
* `STcrProp.collSucc_le`: the same for bounded `S-TCR(Prop)` with the collection oracle.

`q₁` bounds the first stage's evaluations of `Th_λ` (collection queries are not counted; Lemma 4.1
answers them from a simulated table), `q₂` the second stage's.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace ShrincsSecurity.Notions.Generic.Rows

open HiddenSlice CollectionLemma

section standAlone

variable {P T X N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X] [SampleableType N]
  [SampleableType P] {ιc : Type} {cs : OracleSpec ιc} {σ α S : Type}

omit [DecidableEq T] [DecidableEq X] [SampleableType N] [SampleableType P] in
/-- One step of the patched second stage makes at most one evaluation of `Th`, and none on a
private coin. -/
theorem patchImpl_bound (Λ : Slice (T × X) N) (P' : P) (t : ℕ ⊕ (P × (T × X))) :
    (patchImpl Λ P' t).IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X)
      (if SmTcrExcl.IsRO₂Query P T X t then 1 else 0) := by
  rcases t with n | x
  · rw [patchImpl_inl, isQueryBoundP_query_iff]
    simp [SmTcrExcl.IsRO₂Query]
  · rw [patchImpl_inr]
    simp only [SmTcrExcl.IsRO₂Query, ↓reduceIte]
    unfold patchStep
    split_ifs
    · cases Λ x.2 with
      | none =>
        rw [Option.elim_none, isQueryBoundP_query_iff]
        exact fun _ => Nat.one_pos
      | some v => exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_query_iff]
      exact fun _ => Nat.one_pos

omit [SampleableType P] in
/-- **The second stage of the stand-alone adversary** of Lemma 4.1 makes at most as many
evaluations of `Th` as the second stage of the collection adversary. -/
theorem standAlone_bound₂ {q₁ q₂ : ℕ} (I : Interface (T × X) N cs σ α) (R : Reservation cs σ T)
    (A : HiddenSlice.Adversary P (T × X) N (cs + CollSpec T X N) S α q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    ∀ st P', ((standAlone I R A).A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂ := by
  intro st P'
  refine IsQueryBoundP.simulateQ_of_step (h₂ st.1 P') (fun t ht => ?_) (fun t ht => ?_)
  · simpa [ht] using patchImpl_bound st.2 P' t
  · simpa [ht] using patchImpl_bound st.2 P' t

end standAlone

namespace SmTcr

variable {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M]
  [DecidableEq N] [SampleableType N] [SampleableType P]

/-- **SM-TCR of a member of the collection** (Definition D.1), classical ROM: Lemma 4.1 and the
sharp stand-alone row give `(q₂ + 1)/|N| + 3q₁/|P|`. -/
theorem collSucc_le [Fintype N] [Fintype P] {emb : M → X} (hemb : Function.Injective emb)
    (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (SMTCRSpec T M N + CollSpec T X N) S (ℕ × M) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← smtcrCollGame emb p A}[b = true] ≤
      (q₂ + 1) / Fintype.card N + 3 * q₁ / Fintype.card P := by
  refine (prEvent_smtcrCollGame_le emb p A).trans ?_
  refine (add_le_add (succ_le (q₂ := q₂) hemb p _ (standAlone_bound₂ _ _ A h₂)) le_rfl).trans
    (le_of_eq ?_)
  rw [add_assoc, ENNReal.div_add_div_same]
  congr 2
  ring

end SmTcr

namespace STcrProp

variable {P T X M N : Type} [DecidableEq P] [DecidableEq T] [DecidableEq X] [DecidableEq M]
  [DecidableEq N] [SampleableType N] [SampleableType P] {B : ℕ}

/-- **Bounded `S-TCR(Prop)` of a member of the collection**, classical ROM: Lemma 4.1 and the
sharp stand-alone row give `(q₂ + 1)/|N| + 3q₁/|P|`. -/
theorem collSucc_le [Fintype N] [Fintype P] {emb : M × Fin B → X}
    (hemb : Function.Injective emb) (prop : N → Bool) (p : ℕ) {S : Type} {q₁ q₂ : ℕ}
    (A : HiddenSlice.Adversary P (T × X) N (STCRSpec T M N B + CollSpec T X N) S
      (ℕ × M × Fin B) q₁)
    (h₂ : ∀ st P', (A.A2 st P').IsQueryBoundP (SmTcrExcl.IsRO₂Query P T X) q₂) :
    Pr{let b ← stcrCollGame emb prop p A}[b = true] ≤
      (q₂ + 1) / Fintype.card N + 3 * q₁ / Fintype.card P := by
  refine (prEvent_stcrCollGame_le emb prop p A).trans ?_
  refine (add_le_add (succ_le (q₂ := q₂) hemb prop p _ (standAlone_bound₂ _ _ A h₂))
    le_rfl).trans (le_of_eq ?_)
  rw [add_assoc, ENNReal.div_add_div_same]
  congr 2
  ring

end STcrProp

end ShrincsSecurity.Notions.Generic.Rows

end
