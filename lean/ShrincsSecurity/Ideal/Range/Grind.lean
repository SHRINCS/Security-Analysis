module

public import ShrincsSecurity.Ideal.Games.STcr
public import ShrincsSecurity.Ideal.Range.Basic

/-!
# `B₂⁺` challenges only at grinding rows

`SHRINCS-Security-Analysis.pdf`, Claim 4.15 (the S-TCR(Prop) reduction `B₂⁺` of Theorem 4.1). The
ideal-model S-TCR(Prop) bound (`Ideal/Games/STcr.lean`) needs every challenge query of the first
stage to name a grinding row: the encoding of the `SF_WOTS_C_GRIND` address of a leaf identifier
with a one-byte height and an eight-byte index (`Games.ChalGrind`). The first stage of `B₂⁺`
(`Complexity.B2SPre`) asks its challenge oracle only in the counter searches of the anchors of a
valid structure, at `grindAdrs(id)`, and anchors have height `≤ hsf ≤ 255` and index `< 2^64`
(`RangeAux.goodId_of_mem_leafIds`); every other query is a coin or a collection query.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Complexity Fxmss Fxmss.Rom Shrincs RangeAux

/-- The grinding address of a good leaf identifier is a grinding row. -/
theorem isGrindRow_grindAdrs {id : LeafId} (h : GoodId id) :
    IsGrindRow (encA (SfAdrs.grindAdrs id).toAdrs) :=
  ⟨(⟨id.height, h.1⟩, ⟨id.index, h.2⟩), rfl⟩

section Reduction

variable {vp : ValidatedParams} (pr : Primitives vp.params)

/-- The first-stage program of `B₂⁺` challenges only at grinding rows. -/
theorem allQ_prog2Pre_chalGrind [Inhabited pr.Y] [SampleableType pr.PkSeed] [Inhabited pr.Digest]
    (L : ℕ) (S : Structure) (ys : Anchor vp.params S → pr.Digest) (u : SkIdx vp.params S → pr.Y) :
    (prog2Pre pr L S ys u).AllQueriesSatisfy fun t =>
      Games.ChalGrind (M := pr.Digest) (Sum.inr t) := by
  unfold prog2Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id _ hid => allQ_qret _ (isGrindRow_grindAdrs hid)
  · exact fun _ _ _ _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ _ => allQ_qret _ trivial

variable (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [DecidableEq pr.Digest] [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]

/-- **`B₂⁺` (Claim 4.15) challenges only at grinding rows.** -/
theorem B2SPre_choose_chalGrind {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B2SPre pr Msg enc A).choose.AllQueriesSatisfy Games.ChalGrind :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind
      (allQ_recordSTcr _ (allQ_liftComp_inr _ (allQ_prog2Pre_chalGrind pr L _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

end Reduction

end ShrincsSecurity.Ideal

end
