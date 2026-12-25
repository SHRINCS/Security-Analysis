module

public import ShrincsSecurity.Complexity.Stateful
public import ShrincsSecurity.Complexity.Slhdsa
public import ShrincsSecurity.Evidence.TargetCounts

/-!
# Stage-1 collection budgets of the stateful reductions (M Theorems 4.1 and 4.2)

M Theorem 4.2 (p. 48) bounds the collection budgets of the stateful reductions by
`q_{λ,0} ≤ L(lsf w + 1) + I + q_kg`, `q_{λ,1} ≤ L(lsf w + 1) + I + q_g + q_kg`,
`q_{λ,2} ≤ L + I + q_g + q_kg`, `q_{λ,3} ≤ L(lsf w + 1) + q_g + q_kg`,
`q_{λ,4} ≤ L lsf w + I + q_g + q_kg`, `q_{λ,5} ≤ L lsf w + q_g + q_kg`, with `q_g ≤ 2^c L`
(Remark 4.4) and `q_kg ≤ 2^19`; M Theorem 4.1 (p. 47) adds `Q^sl_Λ`: `q̃_{λ,i} ≤ q_{λ,i} + Q^sl_Λ`.
The term-to-budget map (p. 47–48): S-TCR(Prop) `q_{λ,0}`, SM-UD and SM-PRE `q_{λ,1}`, SM-TCR of `F`
`q_{λ,2}`, SM-TCR of `H` `q_{λ,3}`, SM-TCR of `Th_lsf` `q_{λ,4}`, sm-tcr-excl `q_{λ,5}`.

This file counts the collection-oracle queries (`IsCollQ`, the `O_coll` summand of
`coins + O_chal + O_coll`) of Stage 1 of the Lean reductions, for every forger whose valid
structures have at most `L` anchors (hence `I = L − 1` internal nodes):

| reduction | proved count (`*_collBound`) | paper budget (`q_g = 2^c L`) |
|---|---|---|
| `B2Pre` | `L(lsf(w − 1) + 1) + (L − 1)` | `q_{λ,0}` − `L lsf` − `q_kg` |
| `B3Pre γ`, `B5Pre` | `2^c L + L(lsf(w − 1) + 1) + (L − 1)` | `q_{λ,1}` − `L lsf` − `q_kg` |
| `B4Pre` | `2^c L + L + (L − 1)` | `q_{λ,2}` − `q_kg` |
| `B6Pre` | `2^c L + L lsf(w − 1) + (L − 1)` | `q_{λ,4}` − `L lsf` − `q_kg` |
| `B7Pre` | `2^c L + L(lsf(w − 1) + 1)` | `q_{λ,3}` − `L lsf` − `q_kg` |
| `B8Pre` | `2^c L + L lsf(w − 1)` | `q_{λ,5}` − `L lsf` − `q_kg` |

(`paper_eq_count`), and `B_iSPre` adds `|slTreeAddresses| ≤ Q^sl_Λ`. No count exceeds the paper:
`theorem_4_2_collBudgets`, `theorem_4_1_collBudgets` (at the SHRINCS parameters). The slack `L lsf`
is the paper charging `w` steps per chain where a chain has `w − 1`; `q_kg` is never spent on
`O_coll` (`qkg_shrincs`); grinding stops at the first counter that meets the target sum, so `2^c L`
is the worst case of the Lean grinding loops, i.e. Remark 4.4's bound. `counts_shrincs` gives the
numbers at BXMSS-20 and UXMSS-256. `sfPrecompM_le_paper` checks the stateful part of the stateless
budget `q_λ ≤ Q^sl_Λ + L(lsf w + 1) + I + q_g` (p. 47) for Claim 4.16's precomputation.

The counts are query bounds on the reductions' Stage-1 programs (`IsQueryBoundP`); VCVio's
collection games themselves impose no cap.
-/

@[expose] public section

open OracleComp OracleSpec TweakableHash

namespace ShrincsSecurity.Evidence.CollectionBudgets

open Scheme Fxmss Fxmss.Rom Complexity Notions
open ShrincsSecurity.Scheme.Structure (leafIds)
open SLHDSA (Adrs)

/-! ## 1. Generic query counts of the Stage-1 table builders -/

section Generic

variable {P : Params} (pr : Primitives P)
  {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]

theorem chainRecM_bound (fOp : Adrs → pr.Y → OracleComp spec pr.Y) {nf : ℕ}
    (hf : ∀ t y, (fOp t y).IsQueryBoundP p nf) (id : LeafId) (ch start : ℕ) (x : pr.Y) :
    ∀ k, (chainRecM pr fOp id ch start x k).IsQueryBoundP p (k * nf)
  | 0 => isQueryBoundP_pure p _ _
  | k + 1 => by
    rw [chainRecM, Nat.succ_mul]
    refine isQueryBoundP_bind (chainRecM_bound fOp hf id ch start x k) fun yt _ => ?_
    rcases yt with ⟨y, tbl⟩
    exact (isQueryBoundP_bind (hf _ _) fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

theorem mapM_bound {α β : Type} (f : α → OracleComp spec β) {n : ℕ}
    (hf : ∀ a, (f a).IsQueryBoundP p n) :
    ∀ l : List α, (l.mapM f).IsQueryBoundP p (l.length * n)
  | [] => isQueryBoundP_pure p _ _
  | a :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact isQueryBoundP_bind (hf a) fun _ _ =>
      (isQueryBoundP_bind (mapM_bound f hf l) fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

variable [Inhabited pr.Y]

/-- One anchor of the table builders: every chain walks at most `w − 1` steps (`fOp`), then one
compression (`cOp`). -/
theorem leafRecM_bound (fOp : Adrs → pr.Y → OracleComp spec pr.Y)
    (cOp : Adrs → Vector pr.Y P.lsf → OracleComp spec pr.Y) {nf nc : ℕ}
    (hf : ∀ t y, (fOp t y).IsQueryBoundP p nf) (hc : ∀ t v, (cOp t v).IsQueryBoundP p nc)
    (startFn : LeafId → Fin P.lsf → ℕ) (xFn : LeafId → Fin P.lsf → pr.Y) (id : LeafId) :
    (leafRecM pr fOp cOp startFn xFn id).IsQueryBoundP p (P.lsf * ((P.w - 1) * nf) + nc) := by
  unfold leafRecM topsRecM
  simp only [bind_assoc, pure_bind]
  have hch : ∀ ch : Fin P.lsf, (chainRecM pr fOp id ch.val (startFn id ch) (xFn id ch)
      (P.w - 1 - startFn id ch)).IsQueryBoundP p ((P.w - 1) * nf) := fun ch =>
    (chainRecM_bound pr fOp hf id _ _ _ _).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hl := mapM_bound _ hch (List.finRange P.lsf)
  rw [List.length_finRange] at hl
  exact isQueryBoundP_bind hl fun _ _ =>
    (isQueryBoundP_bind (hc _ _) fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

/-- Cost of a visiting order: `a` per anchor (`inl`), `b` per internal node (`inr`). -/
def orderCost (a b : ℕ) (l : List (LeafId ⊕ LeafId)) : ℕ :=
  (l.map (Sum.elim (fun _ => a) (fun _ => b))).sum

omit [Inhabited pr.Y] in
/-- `treeTableM` makes at most `a` queries per visited anchor and `b` per visited internal node. -/
theorem treeTableM_bound (S : Structure)
    (leafOp : LeafId → OracleComp spec ((Fin P.lsf → ℕ → pr.Y) × Vector pr.Y P.lsf × pr.Y))
    (nodeOp : LeafId → pr.Y → pr.Y → OracleComp spec pr.Y) {a b : ℕ}
    (hl : ∀ id, (leafOp id).IsQueryBoundP p a) (hn : ∀ id x y, (nodeOp id x y).IsQueryBoundP p b) :
    ∀ z i st, (treeTableM pr S leafOp nodeOp z i st).IsQueryBoundP p
      (orderCost a b (treeOrder P.hsf S z i))
  | 0, i, st => by
    unfold treeTableM treeOrder
    split_ifs
    · exact (isQueryBoundP_bind (hl _) fun _ _ => isQueryBoundP_pure p _ 0).mono
        (by simp [orderCost])
    · exact isQueryBoundP_pure p _ _
  | z + 1, i, st => by
    unfold treeTableM treeOrder
    split_ifs
    · exact (isQueryBoundP_bind (hl _) fun _ _ => isQueryBoundP_pure p _ 0).mono
        (by simp [orderCost])
    · refine (isQueryBoundP_bind (treeTableM_bound S leafOp nodeOp hl hn z (2 * i) st)
        fun lst _ => isQueryBoundP_bind (treeTableM_bound S leafOp nodeOp hl hn z (2 * i + 1) lst.2)
        fun rst _ => isQueryBoundP_bind (n := b) (m := 0) ?_ fun _ _ =>
          isQueryBoundP_pure p _ 0).mono
        (by simp [orderCost, List.map_append, List.sum_append])
      rcases lst with ⟨_ | l, _⟩ <;> rcases rst with ⟨_ | r, _⟩
      all_goals first
        | exact isQueryBoundP_pure p _ _
        | exact (isQueryBoundP_map_iff _ _ _).2 (hn _ _ _)
    · exact isQueryBoundP_pure p _ _

omit [Inhabited pr.Y] in
/-- The WOTS+C counter search makes at most `ng` queries per counter. -/
theorem grindSearchOp_bound (gOp : Adrs → pr.Digest → Fin (2 ^ P.c) → OracleComp spec pr.Y)
    {ng : ℕ} (hg : ∀ t m c, (gOp t m c).IsQueryBoundP p ng) (id : LeafId) (md : pr.Digest) :
    ∀ cs, (grindSearchOp pr gOp id md cs).IsQueryBoundP p (cs.length * ng)
  | [] => isQueryBoundP_pure p _ _
  | c :: cs => by
    rw [grindSearchOp, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine isQueryBoundP_bind (hg _ _ _) fun _ _ => ?_
    split_ifs
    · exact isQueryBoundP_pure p _ _
    · exact grindSearchOp_bound gOp hg id md cs

omit [Inhabited pr.Y] in
theorem grindListM_bound
    (grindOp : LeafId → pr.Digest → OracleComp spec (Option (pr.Y × Fin (2 ^ P.c))))
    {g : ℕ} (hg : ∀ id md, (grindOp id md).IsQueryBoundP p g) (dig : LeafId → pr.Digest) :
    ∀ ids, (grindListM pr grindOp dig ids).IsQueryBoundP p (ids.length * g)
  | [] => isQueryBoundP_pure p _ _
  | id :: ids => by
    rw [grindListM, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact isQueryBoundP_bind (hg _ _) fun _ _ =>
      (isQueryBoundP_bind (grindListM_bound grindOp hg dig ids) fun _ _ =>
        isQueryBoundP_pure p _ 0).mono (by omega)

end Generic

/-! ## 2. Counting anchors and internal nodes of the visiting order -/

section Counting

variable {hsf : ℕ} {S : Structure}

theorem orderCost_eq (a b : ℕ) :
    ∀ l : List (LeafId ⊕ LeafId), orderCost a b l =
      (l.filter Sum.isLeft).length * a + (l.filter Sum.isRight).length * b
  | [] => by simp [orderCost]
  | .inl _ :: l => by
    have ih := orderCost_eq a b l
    simp only [orderCost, List.map_cons, List.sum_cons, Sum.elim_inl, List.filter_cons,
      Sum.isLeft_inl, Sum.isRight_inl, ↓reduceIte, List.length_cons, Bool.false_eq_true] at ih ⊢
    rw [ih]; ring
  | .inr _ :: l => by
    have ih := orderCost_eq a b l
    simp only [orderCost, List.map_cons, List.sum_cons, Sum.elim_inr, List.filter_cons,
      Sum.isLeft_inr, Sum.isRight_inr, ↓reduceIte, List.length_cons, Bool.false_eq_true] at ih ⊢
    rw [ih]; ring

/-- The visited anchors of `treeOrder` are distinct anchors of `S`. -/
theorem length_filter_isLeft_treeOrder (z i : ℕ) :
    ((treeOrder hsf S z i).filter Sum.isLeft).length ≤ S.anchors.card := by
  set l := (treeOrder hsf S z i).filter Sum.isLeft
  have hnd : (l.map posOf).Nodup :=
    (nodup_treeOrder (hsf := hsf) (S := S) z i).sublist (List.filter_sublist.map _)
  have hsub : (l.map posOf).toFinset ⊆ leafIds hsf S := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨he, hl⟩ := List.mem_filter.1 he
    obtain ⟨hv, -, -⟩ := mem_treeOrder (hsf := hsf) (S := S) z i e he
    rcases e with id | id
    · exact Finset.mem_image.2 ⟨Node.ofLeafId hsf id, hv.2, Node.toLeafId_ofLeafId hv.1⟩
    · simp at hl
  calc l.length = (l.map posOf).length := (List.length_map _).symm
    _ = (l.map posOf).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (leafIds hsf S).card := Finset.card_le_card hsub
    _ ≤ S.anchors.card := Finset.card_image_le

/-- The visited internal nodes of `treeOrder` are distinct internal nodes of `S`. -/
theorem length_filter_isRight_treeOrder (z i : ℕ) :
    ((treeOrder hsf S z i).filter Sum.isRight).length ≤ S.internal.card := by
  set l := (treeOrder hsf S z i).filter Sum.isRight
  have hnd : (l.map posOf).Nodup :=
    (nodup_treeOrder (hsf := hsf) (S := S) z i).sublist (List.filter_sublist.map _)
  have hsub : (l.map posOf).toFinset ⊆ S.internal.image (Node.toLeafId hsf) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨he, hl⟩ := List.mem_filter.1 he
    obtain ⟨hv, -, -⟩ := mem_treeOrder (hsf := hsf) (S := S) z i e he
    rcases e with id | id
    · simp at hl
    · exact Finset.mem_image.2 ⟨Node.ofLeafId hsf id, hv.2.2, Node.toLeafId_ofLeafId hv.2.1⟩
  calc l.length = (l.map posOf).length := (List.length_map _).symm
    _ = (l.map posOf).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (S.internal.image (Node.toLeafId hsf)).card := Finset.card_le_card hsub
    _ ≤ S.internal.card := Finset.card_image_le

/-- **The visiting order of a valid structure with at most `L` anchors costs at most
`L · a + (L − 1) · b`** (`I = L − 1`, `TreeValid.card_internal`). -/
theorem orderCost_treeOrder_le (hS : S.TreeValid hsf) {L : ℕ} (hL : S.anchors.card ≤ L)
    (a b : ℕ) : orderCost a b (treeOrder hsf S hsf 0) ≤ L * a + (L - 1) * b := by
  rw [orderCost_eq]
  have h1 := length_filter_isLeft_treeOrder (hsf := hsf) (S := S) hsf 0
  have h2 := length_filter_isRight_treeOrder (hsf := hsf) (S := S) hsf 0
  rw [hS.card_internal] at h2
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (h1.trans hL))
    (Nat.mul_le_mul_right _ (h2.trans (Nat.sub_le_sub_right hL 1)))

theorem length_anchorList_le {P : Params} {L : ℕ} (hL : S.anchors.card ≤ L) :
    (anchorList P S).length ≤ L := by
  rw [anchorList, Finset.length_toList]
  exact Finset.card_image_le.trans hL

end Counting

/-! ## 3. The two Stage-1 table builders -/

section Builders

variable {P : Params} (pr : Primitives P) [Inhabited pr.Y]
  {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]

/-- **`buildSfTable0M`** (Stage 1 of `B2Pre`, `B4Pre`, `B6Pre`, `B7Pre`, `B8Pre`): at most
`L · g` grinding queries, `L · (lsf (w − 1) nf + nc)` chain and compression queries and
`(L − 1) · nh` internal-node queries. -/
theorem buildSfTable0M_bound
    (grindOp : LeafId → pr.Digest → OracleComp spec (Option (pr.Y × Fin (2 ^ P.c))))
    (fOp : Adrs → pr.Y → OracleComp spec pr.Y) (cOp : Adrs → Vector pr.Y P.lsf → OracleComp spec pr.Y)
    (hOp : Adrs → pr.Y → pr.Y → OracleComp spec pr.Y) {g nf nc nh : ℕ}
    (hg : ∀ id md, (grindOp id md).IsQueryBoundP p g) (hf : ∀ t y, (fOp t y).IsQueryBoundP p nf)
    (hc : ∀ t v, (cOp t v).IsQueryBoundP p nc) (hh : ∀ t x y, (hOp t x y).IsQueryBoundP p nh)
    (S : Structure) (dig : LeafId → pr.Digest) (x : LeafId → ℕ → pr.Y) {L : ℕ}
    (hL : S.TreeValid P.hsf → S.anchors.card ≤ L) :
    (buildSfTable0M pr grindOp fOp cOp hOp S dig x).IsQueryBoundP p
      (L * g + (L * (P.lsf * ((P.w - 1) * nf) + nc) + (L - 1) * nh)) := by
  unfold buildSfTable0M
  split_ifs with hS
  · refine (isQueryBoundP_bind (grindListM_bound pr grindOp hg dig (anchorList P S)) fun _ _ =>
      isQueryBoundP_bind (treeTableM_bound pr S _ _ (leafRecM_bound pr fOp cOp hf hc _ _)
        (fun _ _ _ => hh _ _ _) P.hsf 0 default) fun _ _ =>
          isQueryBoundP_pure p _ 0).mono ?_
    have h1 := length_anchorList_le (P := P) (hL hS)
    have h2 := orderCost_treeOrder_le hS (hL hS) (P.lsf * ((P.w - 1) * nf) + nc) nh
    have h3 := Nat.mul_le_mul_right g h1
    omega
  · exact isQueryBoundP_pure p _ _

end Builders

/-! ## 4. The Stage-1 query programs -/

section Programs

variable {P : Params} (pr : Primitives P) [Inhabited pr.Y] [SampleableType pr.PkSeed]
  [Inhabited pr.Digest]

/-- A collection-oracle query of a two-oracle spec `O_chal + O_coll`. -/
def IsColl {α β : Type} (t : α ⊕ β) : Prop := t.isRight = true

instance {α β : Type} : DecidablePred (IsColl (α := α) (β := β)) := fun _ => by
  unfold IsColl; infer_instance

theorem prog2Pre_bound (L : ℕ) (S : Structure) (ys : Anchor P S → pr.Digest)
    (u : SkIdx P S → pr.Y) {L' : ℕ} (hL : S.TreeValid P.hsf → S.anchors.card ≤ L') :
    (prog2Pre pr L S ys u).IsQueryBoundP IsColl
      (L' * (P.lsf * (P.w - 1) + 1) + (L' - 1)) := by
  unfold prog2Pre
  refine (buildSfTable0M_bound pr _ _ _ _ (g := 0) (nf := 1) (nc := 1) (nh := 1) ?_ ?_ ?_ ?_
    S _ _ hL).mono (by simp)
  · intro id md; simp [IsColl]
  · intro t y; simp [IsColl]
  · intro t v; simp [IsColl]
  · intro t x y; simp [IsColl]

theorem prog4Pre_bound (L : ℕ) (S : Structure) (ys : Anchor P S → pr.Digest)
    (u : SkIdx P S → pr.Y) {L' : ℕ} (hL : S.TreeValid P.hsf → S.anchors.card ≤ L') :
    (prog4Pre pr L S ys u).IsQueryBoundP IsColl (L' * 2 ^ P.c + (L' + (L' - 1))) := by
  unfold prog4Pre
  refine (buildSfTable0M_bound pr _ _ _ _ (g := 2 ^ P.c) (nf := 0) (nc := 1) (nh := 1) ?_ ?_ ?_ ?_
    S _ _ hL).mono (by simp)
  · intro id md
    refine (grindSearchOp_bound pr _ (ng := 1) (fun t m c => ?_) id md _).mono (by simp)
    simp [IsColl]
  · intro t y; simp [IsColl]
  · intro t v; simp [IsColl]
  · intro t x y; simp [IsColl]

theorem prog6Pre_bound (L : ℕ) (S : Structure) (ys : Anchor P S → pr.Digest)
    (u : SkIdx P S → pr.Y) {L' : ℕ} (hL : S.TreeValid P.hsf → S.anchors.card ≤ L') :
    (prog6Pre pr L S ys u).IsQueryBoundP IsColl
      (L' * 2 ^ P.c + (L' * (P.lsf * (P.w - 1)) + (L' - 1))) := by
  unfold prog6Pre
  refine (buildSfTable0M_bound pr _ _ _ _ (g := 2 ^ P.c) (nf := 1) (nc := 0) (nh := 1) ?_ ?_ ?_ ?_
    S _ _ hL).mono (by simp)
  · intro id md
    refine (grindSearchOp_bound pr _ (ng := 1) (fun t m c => ?_) id md _).mono (by simp)
    simp [IsColl]
  · intro t y; simp [IsColl]
  · intro t v; simp [IsColl]
  · intro t x y; simp [IsColl]

theorem prog7Pre_bound (S : Structure) (ys : Anchor P S → pr.Digest)
    (u : SkIdx P S → pr.Y) {L' : ℕ} (hL : S.TreeValid P.hsf → S.anchors.card ≤ L') :
    (prog7Pre pr S ys u).IsQueryBoundP IsColl
      (L' * 2 ^ P.c + L' * (P.lsf * (P.w - 1) + 1)) := by
  unfold prog7Pre
  refine (buildSfTable0M_bound pr _ _ _ _ (g := 2 ^ P.c) (nf := 1) (nc := 1) (nh := 0) ?_ ?_ ?_ ?_
    S _ _ hL).mono (by simp)
  · intro id md
    refine (grindSearchOp_bound pr _ (ng := 1) (fun t m c => ?_) id md _).mono (by simp)
    simp [IsColl]
  · intro t y; simp [fOp7, IsColl]
  · intro t v; simp [cOp7, IsColl]
  · intro t x y; simp [hOp7, IsColl]

omit [SampleableType pr.PkSeed] in
theorem prog8Pre_bound (S : Structure) (ys : Anchor P S → pr.Digest)
    (u : SkIdx P S → pr.Y) {L' : ℕ} (hL : S.TreeValid P.hsf → S.anchors.card ≤ L') :
    (prog8Pre pr S ys u).IsQueryBoundP IsColl
      (L' * 2 ^ P.c + L' * (P.lsf * (P.w - 1))) := by
  unfold prog8Pre
  refine (buildSfTable0M_bound pr _ _ _ _ (g := 2 ^ P.c) (nf := 1) (nc := 0) (nh := 0) ?_ ?_ ?_ ?_
    S _ _ hL).mono (by simp)
  · intro id md
    refine (grindSearchOp_bound pr _ (ng := 1) (fun t m c => ?_) id md _).mono (by simp)
    simp [IsColl]
  · intro t y; simp [fOp9, IsColl]
  · intro t v; simp [cOp9, IsColl]
  · intro t x y; simp [hOp9, IsColl]

/-- A collection-oracle query of a three-oracle spec `coins + O_chal + O_coll`. -/
def IsCollQ {α β γ : Type} : α ⊕ (β ⊕ γ) → Prop
  | .inr (.inr _) => True
  | _ => False

instance {α β γ : Type} : DecidablePred (IsCollQ (α := α) (β := β) (γ := γ))
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

variable [SampleableType pr.Y]

omit [Inhabited pr.Digest] [SampleableType pr.Y] in
theorem grindSearch_bound (id : LeafId) (md : pr.Digest) :
    ∀ cs, (Hyb.grindSearch pr id md cs).IsQueryBoundP IsCollQ cs.length
  | [] => isQueryBoundP_pure _ _ _
  | c :: cs => by
    rw [Hyb.grindSearch, List.length_cons, Nat.add_comm]
    refine isQueryBoundP_bind (n := 1) (by simp [Hyb.grindQuery, IsCollQ]) fun _ _ => ?_
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact grindSearch_bound id md cs

omit [SampleableType pr.Y] in
theorem grindAll_bound {S : Structure} (ys : Anchor P S → pr.Digest) :
    ∀ as, (Hyb.grindAll pr ys as).IsQueryBoundP IsCollQ (as.length * 2 ^ P.c)
  | [] => isQueryBoundP_pure _ _ _
  | a :: as => by
    rw [Hyb.grindAll, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine isQueryBoundP_bind ((grindSearch_bound pr _ _ _).mono (by simp)) fun _ _ =>
      (isQueryBoundP_bind (grindAll_bound ys as) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by omega)

omit [Inhabited pr.Digest] [SampleableType pr.Y] in
theorem queryAll_bound {D : Type} [DecidableEq D] :
    ∀ (ts : List (D × Adrs)) (u : D → pr.Y), (Hyb.queryAll pr ts u).IsQueryBoundP IsCollQ 0
  | [], _ => isQueryBoundP_pure _ _ _
  | (_, _) :: ts, u => by
    rw [Hyb.queryAll]
    exact isQueryBoundP_bind (n := 0) (by simp [IsCollQ]) fun _ _ => queryAll_bound ts _

omit [Inhabited pr.Digest] in
theorem buildSfTableHybM_bound (startOf : ℕ → ℕ) {S : Structure}
    (gf : Anchor P S → Option (pr.Y × Fin (2 ^ P.c))) (u' : SkIdx P S → pr.Y)
    (hS : S.TreeValid P.hsf) {L : ℕ} (hL : S.anchors.card ≤ L) :
    (buildSfTableHybM pr startOf gf u').IsQueryBoundP IsCollQ
      (L * (P.lsf * (P.w - 1) + 1) + (L - 1)) := by
  unfold buildSfTableHybM
  refine (isQueryBoundP_bind (treeTableM_bound pr S _ _
    (leafRecM_bound pr _ _ (nf := 1) (nc := 1) (fun _ _ => by simp [IsCollQ])
      (fun _ _ => by simp [IsCollQ]) _ _) (b := 1) (fun _ _ _ => by simp [IsCollQ])
    P.hsf 0 default) fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
  have := orderCost_treeOrder_le hS hL (P.lsf * ((P.w - 1) * 1) + 1) 1
  simpa using this

/-- **`pickProgPre`** (Stage 1 of `B3Pre γ` and `B5Pre`): at most `L · 2^c` grinding queries and
`L · (lsf (w − 1) + 1) + (L − 1)` chain, compression and internal-node queries. -/
theorem pickProgPre_bound (sel : ℕ → Option ℕ) (startOf : ℕ → ℕ) {S : Structure}
    (ys : Anchor P S → pr.Digest) (u : SkIdx P S → pr.Y) {L : ℕ}
    (hL : S.TreeValid P.hsf → S.anchors.card ≤ L) :
    (pickProgPre pr sel startOf ys u).IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1))) := by
  unfold pickProgPre
  split_ifs with hS
  · have hlen : (Hyb.anchorsL (P := P) S).length ≤ L := by
      rw [Hyb.anchorsL, Finset.length_toList, Finset.card_univ, Fintype.card_coe]
      exact Finset.card_image_le.trans (hL hS)
    refine isQueryBoundP_bind (n := L * 2 ^ P.c) (m := L * (P.lsf * (P.w - 1) + 1) + (L - 1))
      ((grindAll_bound pr ys _).mono (Nat.mul_le_mul_right _ hlen)) fun _ _ => ?_
    exact (isQueryBoundP_bind (n := 0) (queryAll_bound pr _ _) fun _ _ =>
      isQueryBoundP_bind (m := 0) (buildSfTableHybM_bound pr startOf _ _ hS (hL hS)) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
  · exact isQueryBoundP_pure _ _ _

end Programs

/-! ## 5. Forwarding recorders and lifted coins -/

section Recorders

variable {ι P' T M N : Type}

theorem recordTcr_step (prob : SM_DT_TCR_Problem ι P' T M N) :
    ∀ t s, ((recordTcrImpl prob t).run s).IsQueryBoundP IsCollQ (if IsCollQ t then 1 else 0)
  | .inl _, _ => by simp [recordTcrImpl, IsCollQ]
  | .inr (.inl _), _ => by simp [recordTcrImpl, IsCollQ]
  | .inr (.inr _), _ => by simp [recordTcrImpl, IsCollQ]

theorem recordSTcr_step (prob : STCRProblem ι P' T M N) :
    ∀ t s, ((recordSTcrImpl prob t).run s).IsQueryBoundP IsCollQ (if IsCollQ t then 1 else 0)
  | .inl _, _ => by simp [recordSTcrImpl, IsCollQ]
  | .inr (.inl _), _ => by simp [recordSTcrImpl, IsCollQ]
  | .inr (.inr _), _ => by simp [recordSTcrImpl, IsCollQ]

theorem recordExcl_step (prob : SMTCRExclProblem ι P' T M N) :
    ∀ t s, ((recordExclImpl prob t).run s).IsQueryBoundP IsCollQ (if IsCollQ t then 1 else 0)
  | .inl _, _ => by simp [recordExclImpl, IsCollQ]
  | .inr (.inl _), _ => by simp [recordExclImpl, IsCollQ]
  | .inr (.inr _), _ => by simp [recordExclImpl, IsCollQ]

end Recorders

/-- Coins lifted into `coins + O_chal + O_coll` make no collection query. -/
theorem liftM_coins_bound {β γ : Type} {spec : OracleSpec (β ⊕ γ)} {δ : Type}
    (oa : ProbComp δ) :
    (liftM oa : OracleComp (unifSpec + spec) δ).IsQueryBoundP (IsCollQ (α := ℕ)) 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with _ | _ | _ <;> simp_all [IsCollQ]

/-! ## 6. Theorem 4.2: Stage 1 of `B2Pre … B8Pre` -/

section Theorem42

variable {P : Params} (pr : Primitives P) (Msg : Type)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]
  (slKeygen : pr.PkSeed → ProbComp pr.Y)

/-- Stage 1 of `B₂` (`S-TCR(Prop)`, `q_{λ,0}`): grinding goes to `O_Prop`, so the collection
oracle sees only the chains, the compressions and the internal nodes. -/
theorem B2Pre_collBound [DecidableEq pr.Digest] {qs qh₁ qh₂ L : ℕ}
    (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B2Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (L * (P.lsf * (P.w - 1) + 1) + (L - 1)) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * (P.lsf * (P.w - 1) + 1) + (L - 1))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind (m := 0) ?_ fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordSTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog2Pre_bound pr L d.S d.ys d.u hL)

/-- Stage 1 of `B₃,γ` (`SM-UD`, `q_{λ,1}`). -/
theorem B3Pre_collBound (γ : ℕ) {qs qh₁ qh₂ L : ℕ}
    (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B3Pre pr Msg slKeygen γ A).pick.IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1))) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1)))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  exact (isQueryBoundP_bind (m := 0) (pickProgPre_bound pr _ _ d.ys d.u hL) fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _).mono (by omega)

/-- Stage 1 of `B₄` (`SM-TCR` of `F`, `q_{λ,2}`): the chain steps go to `O_chal`. -/
theorem B4Pre_collBound {qs qh₁ qh₂ L : ℕ} (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B4Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ (L * 2 ^ P.c + (L + (L - 1))) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + (L + (L - 1)))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind (m := 0) ?_ fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog4Pre_bound pr L d.S d.ys d.u hL)

/-- Stage 1 of `B₅` (`SM-PRE` of `F`, `q_{λ,1}`). -/
theorem B5Pre_collBound {qs qh₁ qh₂ L : ℕ} (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B5Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1))) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1)))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  exact (isQueryBoundP_bind (m := 0) (pickProgPre_bound pr _ _ d.ys d.u hL) fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _).mono (by omega)

/-- Stage 1 of `B₆` (`SM-TCR` of `Th_lsf`, `q_{λ,4}`): the compressions go to `O_chal`. -/
theorem B6Pre_collBound {qs qh₁ qh₂ L : ℕ} (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B6Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + (L * (P.lsf * (P.w - 1)) + (L - 1))) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + (L * (P.lsf * (P.w - 1)) + (L - 1)))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind (m := 0) ?_ fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog6Pre_bound pr L d.S d.ys d.u hL)

/-- Stage 1 of `B₇` (`SM-TCR` of `H`, `q_{λ,3}`): the internal nodes go to `O_chal`. -/
theorem B7Pre_collBound {qs qh₁ qh₂ L : ℕ} (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B7Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + L * (P.lsf * (P.w - 1) + 1)) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + L * (P.lsf * (P.w - 1) + 1))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind (m := 0) ?_ fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog7Pre_bound pr d.S d.ys d.u hL)

/-- Stage 1 of `B₈` (`sm-tcr-excl` of `Th_{2∪lsf}`, `q_{λ,5}`): compressions and internal nodes
go to `O_chal`. -/
theorem B8Pre_collBound {qs qh₁ qh₂ L : ℕ} (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) :
    (B8Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ P.c + L * (P.lsf * (P.w - 1))) := by
  refine (isQueryBoundP_bind (n := 0) (m := L * 2 ^ P.c + L * (P.lsf * (P.w - 1)))
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr Msg slKeygen A
    (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind (m := 0) ?_ fun x _ => by
    rcases x with ⟨_, _⟩; exact isQueryBoundP_pure _ _ _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordExcl_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog8Pre_bound pr d.S d.ys d.u hL)

end Theorem42

/-! ## 7. Theorem 4.1: Stage 1 of `B2SPre … B8SPre` (`q̃_{λ,i}`) -/

section SlTail

open Shrincs

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]

/-- The virtual SLH-DSA hypertree costs at most `|slTreeAddresses|` collection queries when every
callback makes at most one query. -/
theorem slVirtualTreeM_bound {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    (collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → OracleComp spec pr.Y)
    (hcall : ∀ i a msg, IsTotalQueryBound (collCall i a msg) 1) (u : SlSecAdrs vp → pr.Y) :
    (slVirtualTreeM pr collCall u).IsQueryBoundP p (slTreeAddresses vp).length :=
  ((isQueryBoundP_true_iff _ _).2 (slVirtualTreeM_totalQueryBound pr collCall hcall u)).of_imp
    fun _ _ => trivial

/-- The common tail of every `B_iSPre` Stage 1: fresh stateless secrets, then the virtual hypertree
through `collCall`. -/
theorem slTail_bound [SampleableType pr.Y] {β γ : Type} {spec : OracleSpec (β ⊕ γ)}
    (collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → OracleComp (unifSpec + spec) pr.Y)
    (hcall : ∀ i a msg, IsTotalQueryBound (collCall i a msg) 1) {α : Type}
    (k : (SlSecAdrs vp → pr.Y) → pr.Y × (Adrs → Option pr.Y) → α) :
    (do
      let uSl ← (liftM ($ᵗ (SlSecAdrs vp → pr.Y) : ProbComp _) :
        OracleComp (unifSpec + spec) _)
      let vt ← slVirtualTreeM pr collCall uSl
      return k uSl vt).IsQueryBoundP IsCollQ (slTreeAddresses vp).length :=
  (isQueryBoundP_bind (n := 0) (liftM_coins_bound _) fun uSl _ =>
    isQueryBoundP_bind (m := 0) (slVirtualTreeM_bound pr collCall hcall uSl) fun _ _ =>
      isQueryBoundP_pure _ _ _).mono (by omega)

end SlTail

section Theorem41

open Shrincs

variable {vp : ValidatedParams} (pr : Primitives vp.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]

/-- `q̃_{λ,0}` (`B₂⁺`). -/
theorem B2SPre_collBound [DecidableEq pr.Digest] {qs qh₁ qh₂ L : ℕ}
    (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B2SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1) + (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1) + (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind ?_ fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [stcrCollCall])) _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordSTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog2Pre_bound pr L d.S d.ys d.u hL)

/-- `q̃_{λ,1}` (`B₃,γ⁺`). -/
theorem B3SPre_collBound (γ : ℕ) {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B3SPre pr Msg enc γ A).pick.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1)) +
        (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1)) +
      (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  exact isQueryBoundP_bind (pickProgPre_bound pr _ _ d.ys d.u hL) fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [hybCollCall])) _

/-- `q̃_{λ,2}` (`B₄⁺`). -/
theorem B4SPre_collBound {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B4SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + (L + (L - 1)) + (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + (L + (L - 1)) + (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind ?_ fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [tcrCollCall])) _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog4Pre_bound pr L d.S d.ys d.u hL)

/-- `q̃_{λ,1}` (`B₅⁺`). -/
theorem B5SPre_collBound {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B5SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1)) +
        (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1) + 1) + (L - 1)) +
      (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  exact isQueryBoundP_bind (pickProgPre_bound pr _ _ d.ys d.u hL) fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [hybCollCall])) _

/-- `q̃_{λ,4}` (`B₆⁺`). -/
theorem B6SPre_collBound {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B6SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1)) + (L - 1)) +
        (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + (L * (vp.params.lsf * (vp.params.w - 1)) + (L - 1)) +
      (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind ?_ fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [tcrCollCall])) _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog6Pre_bound pr L d.S d.ys d.u hL)

/-- `q̃_{λ,3}` (`B₇⁺`). -/
theorem B7SPre_collBound {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B7SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + L * (vp.params.lsf * (vp.params.w - 1) + 1) +
        (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + L * (vp.params.lsf * (vp.params.w - 1) + 1) +
      (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind ?_ fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [tcrCollCall])) _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordTcr_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog7Pre_bound pr d.S d.ys d.u hL)

/-- `q̃_{λ,5}` (`B₈⁺`). -/
theorem B8SPre_collBound {qs qh₁ qh₂ L : ℕ} (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) :
    (B8SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (L * 2 ^ vp.params.c + L * (vp.params.lsf * (vp.params.w - 1)) +
        (slTreeAddresses vp).length) := by
  refine (isQueryBoundP_bind (n := 0)
    (m := L * 2 ^ vp.params.c + L * (vp.params.lsf * (vp.params.w - 1)) +
      (slTreeAddresses vp).length)
    (liftM_coins_bound _) fun d hd => ?_).mono (by omega)
  have hL := fun hS => anchors_le_of_mem_support_setupHyb pr (BMsg pr Msg) (slKeygenS pr)
    (AF pr Msg enc A) (mem_support_of_mem_support_liftComp _ _ _ hd) hS
  refine isQueryBoundP_bind ?_ fun x _ => by
    rcases x with ⟨_, _⟩
    exact slTail_bound pr _ (fun i a msg => (isQueryBoundP_true_iff _ _).1 (by simp [exclCollCall])) _
  refine IsQueryBoundP.simulateQ_run_StateT_of_step ?_ (recordExcl_step _) []
  exact Shrincs.AFBounds.isQueryBoundP_liftComp (p' := IsColl)
    (fun t ht => by rcases t with _ | _; exacts [ht.elim, rfl]) (prog8Pre_bound pr d.S d.ys d.u hL)

end Theorem41

/-! ## 8. Comparison with the collection budgets of M Theorem 4.2 (p. 48) -/

section Paper

/-- `q_{λ,0} ≤ L(lsf w + 1) + I + q_kg` (M Theorem 4.2, p. 48). -/
def paperQ0 (P : Params) (L I qkg : ℕ) : ℕ := L * (P.lsf * P.w + 1) + I + qkg
/-- `q_{λ,1} ≤ L(lsf w + 1) + I + q_g + q_kg`. -/
def paperQ1 (P : Params) (L I qg qkg : ℕ) : ℕ := L * (P.lsf * P.w + 1) + I + qg + qkg
/-- `q_{λ,2} ≤ L + I + q_g + q_kg`. -/
def paperQ2 (L I qg qkg : ℕ) : ℕ := L + I + qg + qkg
/-- `q_{λ,3} ≤ L(lsf w + 1) + q_g + q_kg`. -/
def paperQ3 (P : Params) (L qg qkg : ℕ) : ℕ := L * (P.lsf * P.w + 1) + qg + qkg
/-- `q_{λ,4} ≤ L lsf w + I + q_g + q_kg`. -/
def paperQ4 (P : Params) (L I qg qkg : ℕ) : ℕ := L * (P.lsf * P.w) + I + qg + qkg
/-- `q_{λ,5} ≤ L lsf w + q_g + q_kg`. -/
def paperQ5 (P : Params) (L qg qkg : ℕ) : ℕ := L * (P.lsf * P.w) + qg + qkg

/-- The grinding budget of Remark 4.4 (M p. 48): `q_g ≤ 2^c L`. -/
def grindBudget (P : Params) (L : ℕ) : ℕ := 2 ^ P.c * L

/-- Lean Stage-1 collection count of `B₂` and `B₂⁺` (stateful part). -/
def countB2 (P : Params) (L : ℕ) : ℕ := L * (P.lsf * (P.w - 1) + 1) + (L - 1)
/-- Lean Stage-1 collection count of `B₃,γ`, `B₅` and `B₃,γ⁺`, `B₅⁺` (stateful part). -/
def countB3 (P : Params) (L : ℕ) : ℕ := L * 2 ^ P.c + (L * (P.lsf * (P.w - 1) + 1) + (L - 1))
/-- Lean Stage-1 collection count of `B₄` and `B₄⁺` (stateful part). -/
def countB4 (P : Params) (L : ℕ) : ℕ := L * 2 ^ P.c + (L + (L - 1))
/-- Lean Stage-1 collection count of `B₆` and `B₆⁺` (stateful part). -/
def countB6 (P : Params) (L : ℕ) : ℕ := L * 2 ^ P.c + (L * (P.lsf * (P.w - 1)) + (L - 1))
/-- Lean Stage-1 collection count of `B₇` and `B₇⁺` (stateful part). -/
def countB7 (P : Params) (L : ℕ) : ℕ := L * 2 ^ P.c + L * (P.lsf * (P.w - 1) + 1)
/-- Lean Stage-1 collection count of `B₈` and `B₈⁺` (stateful part). -/
def countB8 (P : Params) (L : ℕ) : ℕ := L * 2 ^ P.c + L * (P.lsf * (P.w - 1))

theorem lsf_mul_w (P : Params) : P.lsf * P.w = P.lsf * (P.w - 1) + P.lsf := by
  have hw : 1 ≤ P.w := Nat.one_le_two_pow
  conv_lhs => rw [← Nat.sub_add_cancel hw]
  rw [Nat.mul_add, Nat.mul_one]

/-- **Exact slack against M Theorem 4.2** (with `I = L − 1` and `q_g = 2^c L`): every Lean count is
the paper's budget minus `L · lsf` (each chain walks `w − 1` steps, the paper charges `w`) and
minus `q_kg` (the Lean FXMSS games compute `PK.sl` outside the collection oracle); `B₄` is exact up
to `q_kg`. -/
theorem paper_eq_count (P : Params) (L qkg : ℕ) :
    paperQ0 P L (L - 1) qkg = countB2 P L + L * P.lsf + qkg ∧
    paperQ1 P L (L - 1) (grindBudget P L) qkg = countB3 P L + L * P.lsf + qkg ∧
    paperQ2 L (L - 1) (grindBudget P L) qkg = countB4 P L + qkg ∧
    paperQ4 P L (L - 1) (grindBudget P L) qkg = countB6 P L + L * P.lsf + qkg ∧
    paperQ3 P L (grindBudget P L) qkg = countB7 P L + L * P.lsf + qkg ∧
    paperQ5 P L (grindBudget P L) qkg = countB8 P L + L * P.lsf + qkg := by
  simp only [paperQ0, paperQ1, paperQ2, paperQ3, paperQ4, paperQ5, grindBudget, countB2, countB3,
    countB4, countB6, countB7, countB8, lsf_mul_w, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ P.c) L]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem count_le_paper (P : Params) (L qkg : ℕ) :
    countB2 P L ≤ paperQ0 P L (L - 1) qkg ∧
    countB3 P L ≤ paperQ1 P L (L - 1) (grindBudget P L) qkg ∧
    countB4 P L ≤ paperQ2 L (L - 1) (grindBudget P L) qkg ∧
    countB6 P L ≤ paperQ4 P L (L - 1) (grindBudget P L) qkg ∧
    countB7 P L ≤ paperQ3 P L (grindBudget P L) qkg ∧
    countB8 P L ≤ paperQ5 P L (grindBudget P L) qkg := by
  obtain ⟨h0, h1, h2, h4, h3, h5⟩ := paper_eq_count P L qkg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `Q^sl_Λ = 2^{h+1}(l w + 2) + 2^h (2kt + 1)` at the SHRINCS parameters (M p. 49). -/
def QslLambda : ℕ := 2 ^ 46 * (35 * 16 + 2) + 2 ^ 45 * (2 * 10 * 2 ^ 13 + 1)

/-- **The numbers at BXMSS-20 (`L = 2^20`) and UXMSS-256 (`L = 256`)**, SHRINCS parameters
(`lsf = 32`, `w = 16`, `c = 16`): Lean counts, then the paper's budgets at `q_kg = 0`. -/
theorem counts_shrincs :
    (countB2 shrincs (2 ^ 20), countB3 shrincs (2 ^ 20), countB4 shrincs (2 ^ 20),
      countB6 shrincs (2 ^ 20), countB7 shrincs (2 ^ 20), countB8 shrincs (2 ^ 20)) =
      (505413631, 69224890367, 68721573887, 69223841791, 69223841792, 69222793216) ∧
    (paperQ0 shrincs (2 ^ 20) (2 ^ 20 - 1) 0,
      paperQ1 shrincs (2 ^ 20) (2 ^ 20 - 1) (grindBudget shrincs (2 ^ 20)) 0,
      paperQ2 (2 ^ 20) (2 ^ 20 - 1) (grindBudget shrincs (2 ^ 20)) 0,
      paperQ4 shrincs (2 ^ 20) (2 ^ 20 - 1) (grindBudget shrincs (2 ^ 20)) 0,
      paperQ3 shrincs (2 ^ 20) (grindBudget shrincs (2 ^ 20)) 0,
      paperQ5 shrincs (2 ^ 20) (grindBudget shrincs (2 ^ 20)) 0) =
      (538968063, 69258444799, 68721573887, 69257396223, 69257396224, 69256347648) ∧
    (countB2 shrincs 256, countB3 shrincs 256, countB4 shrincs 256,
      countB6 shrincs 256, countB7 shrincs 256, countB8 shrincs 256) =
      (123391, 16900607, 16777727, 16900351, 16900352, 16900096) ∧
    (paperQ0 shrincs 256 255 0, paperQ1 shrincs 256 255 (grindBudget shrincs 256) 0,
      paperQ2 256 255 (grindBudget shrincs 256) 0, paperQ4 shrincs 256 255 (grindBudget shrincs 256) 0,
      paperQ3 shrincs 256 (grindBudget shrincs 256) 0, paperQ5 shrincs 256 (grindBudget shrincs 256) 0) =
      (131583, 16908799, 16777727, 16908543, 16908544, 16908288) ∧
    QslLambda = 5804189941634170880 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- **`q_kg ≤ 2^19`** (M p. 48, the key generation of the stateless path): the top XMSS tree of the
hypertree, `2^{h'}` WOTS-TW public keys of `lsl (w − 1)` chain steps and one compression each plus
`2^{h'} − 1` internal nodes, is `269823 ≈ 2^18.04` tweakable-hash evaluations (`287743 ≈ 2^18.13`
with the `2^{h'} lsl` `PRF` calls). In the Lean games this work is never routed through `O_coll`:
`B2Pre … B8Pre` take `PK.sl` from the abstract `slKeygen` in Stage 2, and `B2SPre … B8SPre`
compute it inside the virtual hypertree, which `Q^sl_Λ` already counts. -/
theorem qkg_shrincs :
    2 ^ shrincs.hp * (shrincs.lsl * (shrincs.w - 1) + 1) + (2 ^ shrincs.hp - 1) = 269823 ∧
    2 ^ shrincs.hp * (shrincs.lsl * (shrincs.w - 1) + 1) + (2 ^ shrincs.hp - 1) +
      2 ^ shrincs.hp * shrincs.lsl = 287743 ∧
    287743 ≤ 2 ^ 19 := by
  obtain ⟨hw, -, -, -, -, hl, -⟩ := shrincs_table1
  rw [hw, hl]
  exact ⟨rfl, rfl, by norm_num⟩

end Paper

/-! ## 9. The reductions against the paper's budgets -/

section PaperTheorem42

variable {P : Params} (pr : Primitives P) (Msg : Type)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]
  (slKeygen : pr.PkSeed → ProbComp pr.Y)

/-- **M Theorem 4.2, collection budgets, for the Lean reductions**: for every forger committing to
valid structures with at most `L` anchors (`I = L − 1`), the Stage-1 collection queries of
`B2Pre … B8Pre` are within `q_{λ,0}, q_{λ,1}, q_{λ,2}, q_{λ,1}, q_{λ,4}, q_{λ,3}, q_{λ,5}` with the
grinding budget `q_g = 2^c L` of Remark 4.4 and any `q_kg`. -/
theorem theorem_4_2_collBudgets [DecidableEq pr.Digest] {qs qh₁ qh₂ L : ℕ}
    (A : Fxmss.Rom.Forger pr Msg slKeygen qs qh₁ qh₂ L) (qkg : ℕ) :
    (B2Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ (paperQ0 P L (L - 1) qkg) ∧
    (∀ γ, (B3Pre pr Msg slKeygen γ A).pick.IsQueryBoundP IsCollQ
      (paperQ1 P L (L - 1) (grindBudget P L) qkg)) ∧
    (B4Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (paperQ2 L (L - 1) (grindBudget P L) qkg) ∧
    (B5Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (paperQ1 P L (L - 1) (grindBudget P L) qkg) ∧
    (B6Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ
      (paperQ4 P L (L - 1) (grindBudget P L) qkg) ∧
    (B7Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ (paperQ3 P L (grindBudget P L) qkg) ∧
    (B8Pre pr Msg slKeygen A).choose.IsQueryBoundP IsCollQ (paperQ5 P L (grindBudget P L) qkg) := by
  obtain ⟨h0, h1, h2, h4, h3, h5⟩ := count_le_paper P L qkg
  exact ⟨(B2Pre_collBound pr Msg slKeygen A).mono h0,
    fun γ => (B3Pre_collBound pr Msg slKeygen γ A).mono h1,
    (B4Pre_collBound pr Msg slKeygen A).mono h2, (B5Pre_collBound pr Msg slKeygen A).mono h1,
    (B6Pre_collBound pr Msg slKeygen A).mono h4, (B7Pre_collBound pr Msg slKeygen A).mono h3,
    (B8Pre_collBound pr Msg slKeygen A).mono h5⟩

end PaperTheorem42

section PaperTheorem41

open Shrincs

variable (pr : Primitives shrincsValidated.params) (Msg : Type) (enc : MsgEnc Msg)
  [DecidableEq pr.Y] [SampleableType pr.Y] [Inhabited pr.Y]
  [DecidableEq pr.PkSeed] [SampleableType pr.PkSeed]
  [SampleableType pr.SkSeed] [SampleableType pr.SkPrf]
  [SampleableType pr.Digest] [Inhabited pr.Digest]
  [DecidableEq Msg] [Nontrivial Msg]

/-- **M Theorem 4.1, `q̃_{λ,i} ≤ q_{λ,i} + Q^sl_Λ`, for the Lean reductions at the SHRINCS
parameters**: Stage 1 of `B2SPre … B8SPre` adds the virtual SLH-DSA hypertree
(`|slTreeAddresses| ≤ Q^sl_Λ`, `Evidence.TargetCounts.slTreeAddresses_le_QslLambda`) to the
stateful counts of `theorem_4_2_collBudgets`. -/
theorem theorem_4_1_collBudgets [DecidableEq pr.Digest] {qs qh₁ qh₂ L : ℕ}
    (A : Shrincs.Forger pr Msg enc qs qh₁ qh₂ L) (qkg : ℕ) :
    (B2SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ0 shrincs L (L - 1) qkg + QslLambda) ∧
    (∀ γ, (B3SPre pr Msg enc γ A).pick.IsQueryBoundP IsCollQ
      (paperQ1 shrincs L (L - 1) (grindBudget shrincs L) qkg + QslLambda)) ∧
    (B4SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ2 L (L - 1) (grindBudget shrincs L) qkg + QslLambda) ∧
    (B5SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ1 shrincs L (L - 1) (grindBudget shrincs L) qkg + QslLambda) ∧
    (B6SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ4 shrincs L (L - 1) (grindBudget shrincs L) qkg + QslLambda) ∧
    (B7SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ3 shrincs L (grindBudget shrincs L) qkg + QslLambda) ∧
    (B8SPre pr Msg enc A).choose.IsQueryBoundP IsCollQ
      (paperQ5 shrincs L (grindBudget shrincs L) qkg + QslLambda) := by
  obtain ⟨h0, h1, h2, h4, h3, h5⟩ := count_le_paper shrincs L qkg
  have hQ : (slTreeAddresses shrincsValidated).length ≤ QslLambda :=
    TargetCounts.slTreeAddresses_le_QslLambda
  exact ⟨(B2SPre_collBound pr Msg enc A).mono (Nat.add_le_add h0 hQ),
    fun γ => (B3SPre_collBound pr Msg enc γ A).mono (Nat.add_le_add h1 hQ),
    (B4SPre_collBound pr Msg enc A).mono (Nat.add_le_add h2 hQ),
    (B5SPre_collBound pr Msg enc A).mono (Nat.add_le_add h1 hQ),
    (B6SPre_collBound pr Msg enc A).mono (Nat.add_le_add h4 hQ),
    (B7SPre_collBound pr Msg enc A).mono (Nat.add_le_add h3 hQ),
    (B8SPre_collBound pr Msg enc A).mono (Nat.add_le_add h5 hQ)⟩

end PaperTheorem41

/-! ## 10. The stateful part of the stateless budget `q_λ` (M Theorem 4.1, p. 47) -/

section StatelessBudget

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]

/-- `subtreeInternalBound` counts the internal nodes of the visiting order. -/
theorem subtreeInternalBound_eq (S : Structure) :
    ∀ z i, subtreeInternalBound (vp := vp) S z i =
      ((treeOrder vp.params.hsf S z i).filter Sum.isRight).length
  | 0, i => by
    unfold subtreeInternalBound treeOrder
    split_ifs <;> rfl
  | z + 1, i => by
    unfold subtreeInternalBound treeOrder
    split_ifs
    · rfl
    · rw [subtreeInternalBound_eq S z (2 * i), subtreeInternalBound_eq S z (2 * i + 1)]
      simp only [List.filter_append, List.length_append, List.filter_cons, Sum.isRight_inr,
        ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
    · rfl

/-- **The Stage-1 stateful precomputation of the stateless reductions** (`sfPrecompM`, Claim 4.16)
is within the stateful part `L(lsf w + 1) + I + q_g` of M's `q_λ ≤ Q^sl_Λ + L(lsf w + 1) + I + q_g`
(with `q_g = 2^c L`). -/
theorem sfPrecompM_le_paper {ι : Type} {spec : OracleSpec ι}
    (collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → OracleComp spec pr.Y)
    (hcall : ∀ i a msg, IsTotalQueryBound (collCall i a msg) 1)
    (S : Structure) (ys : Fxmss.Rom.Anchor vp.params S → pr.Digest)
    (u : Fxmss.Rom.SkIdx vp.params S → pr.Y) [Inhabited pr.Digest]
    (hS : S.TreeValid vp.params.hsf) {L : ℕ} (hL : S.anchors.card ≤ L) :
    IsTotalQueryBound (Slhdsa.sfPrecompM pr collCall S ys u)
      (paperQ1 vp.params L (L - 1) (grindBudget vp.params L) 0) := by
  refine (sfPrecompM_totalQueryBound pr collCall hcall S ys u).mono ?_
  have h1 := length_anchorList_le (P := vp.params) hL
  have h2 := length_filter_isRight_treeOrder (hsf := vp.params.hsf) (S := S) vp.params.hsf 0
  rw [hS.card_internal, ← subtreeInternalBound_eq] at h2
  have h3 := Nat.mul_le_mul_right (2 ^ vp.params.c + vp.params.lsf * (vp.params.w - 1) + 1) h1
  have e1 : L * (2 ^ vp.params.c + vp.params.lsf * (vp.params.w - 1) + 1) =
      L * 2 ^ vp.params.c + L * (vp.params.lsf * (vp.params.w - 1) + 1) := by ring
  rw [(paper_eq_count vp.params L 0).2.1, countB3]
  omega

end StatelessBudget

end ShrincsSecurity.Evidence.CollectionBudgets

end
