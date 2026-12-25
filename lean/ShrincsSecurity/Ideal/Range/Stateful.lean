module

public import ShrincsSecurity.Ideal.Range.Basic

/-!
# Stateful collection reductions query in-range challenge tweaks

`SHRINCS-Security-Analysis.pdf`, Claim 4.15 (the stateful collection reductions `B₂⁺ … B₈⁺` of
Theorem 4.1). The ideal-model bounds of the collection games (`Ideal/Range.lean`) need every
challenge query of the reduction's first stage to name an in-range tweak. The first stage of
`B2SPre … B8SPre` (`Complexity/Stateful.lean`) is

* `setupHyb` lifted from `ProbComp` (coins only);
* the precomputation of the stateful table through the challenge and collection oracles, whose
  challenge queries are at `grindAdrs`, `chainAdrs`, `pkAdrs` or `treeAdrs` of anchors and internal
  nodes of a valid structure (an invalid structure makes no query). Anchors have height
  `≤ hsf ≤ 255` (`Params.Valid.hsf_le`) and every node of a valid structure has index `< 2^64`
  (`RangeAux.idx_lt_of_mem_nodes`); chain addresses have chain `< lsf` and hash address `< w`;
* fresh coins and `slVirtualTreeM`, which only calls the collection oracle.

The chain-address challenges of `B₃,γ⁺`, `B₄⁺`, `B₅⁺` need `lsf ≤ 2^32` and `w ≤ 2^32` (the
four-byte words of `ADRS`, M §2.2), stated as `SfWordsFit` and proved at the SHRINCS parameters
(`sfWordsFit_shrincs`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Complexity Fxmss Fxmss.Rom Shrincs RangeAux TweakableHash Notions
open SLHDSA (Adrs)

/-- The chain and hash words of the stateful chain addresses fit four bytes: `lsf ≤ 2^32` and
`w ≤ 2^32`. -/
def SfWordsFit (P : Params) : Prop := P.lsf ≤ 2 ^ 32 ∧ P.w ≤ 2 ^ 32

theorem sfWordsFit_shrincs : SfWordsFit shrincs := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## The first-stage table programs -/

section Programs

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]
  [SampleableType pr.PkSeed] [Inhabited pr.Digest]

/-- `B₂⁺` asks the S-TCR(Prop) challenge oracle at `grindAdrs` of anchors. -/
theorem allQ_prog2Pre (L : ℕ) (S : Structure) (ys : Anchor vp.params S → pr.Digest)
    (u : SkIdx vp.params S → pr.Y) :
    (prog2Pre pr L S ys u).AllQueriesSatisfy fun t =>
      ChalInRange₂ (M := pr.Digest) (Sum.inr t) := by
  unfold prog2Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id _ hid => allQ_qret _ (inRange_grindAdrs hid)
  · exact fun _ _ _ _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ _ => allQ_qret _ trivial

/-- `B₄⁺` asks the SM-TCR challenge oracle at the chain addresses of anchors. -/
theorem allQ_prog4Pre (hW : SfWordsFit vp.params) (L : ℕ) (S : Structure)
    (ys : Anchor vp.params S → pr.Digest) (u : SkIdx vp.params S → pr.Y) :
    (prog4Pre pr L S ys u).AllQueriesSatisfy fun t =>
      ChalInRange₂ (M := pr.Y) (Sum.inr t) := by
  unfold prog4Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id md _ => allQ_grindSearchOp pr id md (fun _ => allQ_qret _ trivial) _
  · exact fun _ ch _ _ hid hj => allQ_qret _ (inRange_chainAdrs hid
      (lt_of_lt_of_le ch.isLt hW.1) (by have := hW.2; omega))
  · exact fun _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ _ => allQ_qret _ trivial

/-- `B₆⁺` asks the SM-TCR challenge oracle at `pkAdrs` of anchors. -/
theorem allQ_prog6Pre (L : ℕ) (S : Structure) (ys : Anchor vp.params S → pr.Digest)
    (u : SkIdx vp.params S → pr.Y) :
    (prog6Pre pr L S ys u).AllQueriesSatisfy fun t =>
      ChalInRange₂ (M := Vector pr.Y vp.params.lsf) (Sum.inr t) := by
  unfold prog6Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id md _ => allQ_grindSearchOp pr id md (fun _ => allQ_qret _ trivial) _
  · exact fun _ _ _ _ _ _ => allQ_qret _ trivial
  · exact fun _ _ hid => allQ_qret _ (inRange_pkAdrs hid)
  · exact fun _ _ _ _ => allQ_qret _ trivial

/-- `B₇⁺` asks the SM-TCR challenge oracle at `treeAdrs` of internal nodes. -/
theorem allQ_prog7Pre (S : Structure) (ys : Anchor vp.params S → pr.Digest)
    (u : SkIdx vp.params S → pr.Y) :
    (prog7Pre pr S ys u).AllQueriesSatisfy fun t =>
      ChalInRange₂ (M := pr.Y × pr.Y) (Sum.inr t) := by
  unfold prog7Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id md _ => allQ_grindSearchOp pr id md (fun _ => allQ_qret _ trivial) _
  · exact fun _ _ _ _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ => allQ_qret _ trivial
  · exact fun _ _ _ hid => allQ_qret _ (inRange_treeAdrs hid)

omit [SampleableType pr.PkSeed] in
/-- `B₈⁺` asks the SM-TCR-EXCL challenge oracle at `pkAdrs` of anchors and `treeAdrs` of internal
nodes. -/
theorem allQ_prog8Pre (S : Structure) (ys : Anchor vp.params S → pr.Digest)
    (u : SkIdx vp.params S → pr.Y) :
    (prog8Pre pr S ys u).AllQueriesSatisfy fun t =>
      ChalInRange₂ (M := Msg9 pr) (Sum.inr t) := by
  unfold prog8Pre
  refine allQ_buildSfTable0M pr vp.valid.hsf_le ?_ ?_ ?_ ?_ S _ _
  · exact fun id md _ => allQ_grindSearchOp pr id md (fun _ => allQ_qret _ trivial) _
  · exact fun _ _ _ _ _ _ => allQ_qret _ trivial
  · exact fun _ _ hid => allQ_qret _ (inRange_pkAdrs hid)
  · exact fun _ _ _ hid => allQ_qret _ (inRange_treeAdrs hid)

end Programs

/-! ## The shared first stage of `B₃,γ⁺` and `B₅⁺` -/

section Pick

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]
  [SampleableType pr.PkSeed] [SampleableType pr.Y] [Inhabited pr.Digest]

omit [SampleableType pr.Y] [Inhabited pr.Digest] in
theorem allQ_grindSearch (id : LeafId) (md : pr.Digest) :
    ∀ cs, (Hyb.grindSearch pr id md cs).AllQueriesSatisfy (ChalInRange₁ (ι := _))
  | [] => allQueriesSatisfy_pure _ _
  | c :: cs => by
    unfold Hyb.grindSearch
    refine allQueriesSatisfy_bind (allQ_query trivial) fun _ => ?_
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact allQ_grindSearch id md cs

omit [SampleableType pr.Y] in
theorem allQ_grindAll {S : Structure} (ys : Anchor vp.params S → pr.Digest) :
    ∀ l, (Hyb.grindAll pr ys l).AllQueriesSatisfy (ChalInRange₁ (ι := _))
  | [] => allQueriesSatisfy_pure _ _
  | a :: as => by
    unfold Hyb.grindAll
    exact allQueriesSatisfy_bind (allQ_grindSearch pr _ _ _) fun _ =>
      allQueriesSatisfy_bind (allQ_grindAll ys as) fun _ => allQueriesSatisfy_pure _ _

omit [SampleableType pr.Y] [Inhabited pr.Digest] in
theorem allQ_queryAll {D : Type} [DecidableEq D] :
    ∀ (ts : List (D × Adrs)) (u : D → pr.Y), (∀ x ∈ ts, InRange x.2) →
      (Hyb.queryAll pr ts u).AllQueriesSatisfy (ChalInRange₁ (ι := _))
  | [], _, _ => allQueriesSatisfy_pure _ _
  | (p, t) :: ts, u, h => by
    unfold Hyb.queryAll
    exact allQueriesSatisfy_bind (allQ_query (h (p, t) (by simp))) fun _ =>
      allQ_queryAll ts _ fun x hx => h x (List.mem_cons_of_mem _ hx)

omit [Inhabited pr.Y] [SampleableType pr.PkSeed] [SampleableType pr.Y] [Inhabited pr.Digest] in
/-- The challenge targets of `B₃,γ⁺` and `B₅⁺` are chain addresses of anchors at hash address
`< w`, hence in range. -/
theorem inRange_targetsOf (hW : SfWordsFit vp.params) {sel : ℕ → Option ℕ}
    (hsel : ∀ a < vp.params.w, ∀ j, sel a = some j → j < vp.params.w) {S : Structure}
    (hS : S.TreeValid vp.params.hsf)
    (gf : Anchor vp.params S → Option (pr.Y × Fin (2 ^ vp.params.c))) :
    ∀ x ∈ Hyb.targetsOf pr sel gf, InRange x.2 := by
  intro x hx
  obtain ⟨ac, -, hac⟩ := List.mem_filterMap.1 hx
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hac
  have hd : Hyb.relDigOf pr (gf ac.1) ac.2.val < vp.params.w := by
    unfold Hyb.relDigOf
    split
    · exact WotsC.digit_lt pr _ _
    · exact Params.w_pos
  exact inRange_chainAdrs (goodId_of_mem_leafIds vp.valid.hsf_le hS ac.1.2)
    (lt_of_lt_of_le ac.2.isLt hW.1) (lt_of_lt_of_le (hsel _ hd j hj) hW.2)

omit [Inhabited pr.Digest] in
theorem allQ_buildSfTableHybM {S : Structure} (hS : S.TreeValid vp.params.hsf)
    (startOf : ℕ → ℕ) (gf : Anchor vp.params S → Option (pr.Y × Fin (2 ^ vp.params.c)))
    (u' : SkIdx vp.params S → pr.Y) :
    (buildSfTableHybM pr startOf gf u').AllQueriesSatisfy (ChalInRange₁ (ι := _)) := by
  unfold buildSfTableHybM
  exact allQueriesSatisfy_bind (allQ_treeTableM pr vp.valid.hsf_le hS
    (fun id _ => allQ_leafRecM pr _ _ id (fun _ _ _ _ => allQ_qret _ trivial)
      fun _ => allQ_qret _ trivial)
    (fun _ _ _ _ => allQ_qret _ trivial) _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- **The shared first stage of `B₃,γ⁺` and `B₅⁺`** asks the challenge oracle at in-range
tweaks. -/
theorem allQ_pickProgPre (hW : SfWordsFit vp.params) {sel : ℕ → Option ℕ}
    (hsel : ∀ a < vp.params.w, ∀ j, sel a = some j → j < vp.params.w) (startOf : ℕ → ℕ)
    {S : Structure} (ys : Anchor vp.params S → pr.Digest) (u : SkIdx vp.params S → pr.Y) :
    (pickProgPre pr sel startOf ys u).AllQueriesSatisfy (ChalInRange₁ (ι := _)) := by
  unfold pickProgPre
  split_ifs with hS
  · exact allQueriesSatisfy_bind (allQ_grindAll pr ys _) fun gf =>
      allQueriesSatisfy_bind (allQ_queryAll pr _ _ (inRange_targetsOf pr hW hsel hS gf)) fun _ =>
        allQueriesSatisfy_bind (allQ_buildSfTableHybM pr hS _ _ _) fun _ =>
          allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

end Pick

/-! ## The reductions -/

section Reductions

variable {vp : ValidatedParams} (pr : Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [DecidableEq pr.Digest] [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]

/-- **`B₂⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B2SPre_choose_inRange {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B2SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_recordSTcr _ (allQ_liftComp_inr _ (allQ_prog2Pre pr L _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₃,γ⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B3SPre_pick_inRange (hW : SfWordsFit vp.params) (γ : ℕ) {qs qh₁ qh₂ L : ℕ}
    (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B3SPre pr Msg enc γ A).pick.AllQueriesSatisfy ChalInRange₁ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_pickProgPre pr hW (fun a ha j hj => by
        unfold Hyb.selUD at hj
        split_ifs at hj with h
        · cases hj; omega) _ _ _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₄⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B4SPre_choose_inRange (hW : SfWordsFit vp.params) {qs qh₁ qh₂ L : ℕ}
    (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B4SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind
      (allQ_recordTcr _ (allQ_liftComp_inr _ (allQ_prog4Pre pr hW L _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₅⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B5SPre_choose_inRange (hW : SfWordsFit vp.params) {qs qh₁ qh₂ L : ℕ}
    (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B5SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₁ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_pickProgPre pr hW (fun a ha j hj => by
        unfold Hyb.selPre at hj
        split_ifs at hj with h
        · cases hj; omega) _ _ _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₆⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B6SPre_choose_inRange {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B6SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_recordTcr _ (allQ_liftComp_inr _ (allQ_prog6Pre pr L _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₇⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B7SPre_choose_inRange {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B7SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_recordTcr _ (allQ_liftComp_inr _ (allQ_prog7Pre pr _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq pr.Digest] in
/-- **`B₈⁺` (Claim 4.15) asks only in-range challenge tweaks.** -/
theorem B8SPre_choose_inRange {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B8SPre pr Msg enc A).choose.AllQueriesSatisfy ChalInRange₂ :=
  allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
    allQueriesSatisfy_bind (allQ_recordExcl _ (allQ_liftComp_inr _ (allQ_prog8Pre pr _ _ _)) _)
      fun _ => allQueriesSatisfy_bind (allQ_liftM_prob _ fun _ => trivial) fun _ =>
        allQueriesSatisfy_bind (allQ_slVirtualTreeM pr (fun _ _ _ _ =>
          allQ_qret _ trivial) _) fun _ => allQueriesSatisfy_pure _ _

end Reductions

end ShrincsSecurity.Ideal

end
