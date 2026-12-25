module

public import ShrincsSecurity.Ideal.Range

/-!
# Generic tools for in-range challenge queries

`SHRINCS-Security-Analysis.pdf`, Section 4 (the collection reductions of Theorem 4.1). The
ideal-model bounds of the collection games (`Ideal/Range.lean`) assume that the first stage of a
reduction names only in-range tweaks at its challenge oracle. This file collects the generic facts
used to check this on the concrete first stages: `AllQueriesSatisfy` through maps, query lifts,
`liftComp`, list folds, forwarding recorders; and the address bounds of the stateful tree (every
node of a valid structure has an index below `2^64`, so its stateful addresses are in range).
-/

@[expose] public section

open OracleComp OracleSpec

namespace ShrincsSecurity.Ideal.RangeAux

open Scheme
open SLHDSA (Adrs)

/-! ## `AllQueriesSatisfy` combinators -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} {α β : Type} {P : ι → Prop}

theorem allQ_map {oa : OracleComp spec α} (f : α → β) (h : oa.AllQueriesSatisfy P) :
    (f <$> oa).AllQueriesSatisfy P := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

theorem allQ_query_bind {t : ι} {mx : spec t → OracleComp spec α} (ht : P t)
    (h : ∀ u, (mx u).AllQueriesSatisfy P) :
    (liftM (spec.query t) >>= mx : OracleComp spec α).AllQueriesSatisfy P :=
  (allQueriesSatisfy_query_bind_iff t mx P).2 ⟨ht, h⟩

theorem allQ_query {t : ι} (ht : P t) :
    (liftM (spec.query t) : OracleComp spec (spec t)).AllQueriesSatisfy P :=
  (allQueriesSatisfy_query_iff t P).2 ht

/-- A single query followed by a pure post-processing of its answer. -/
theorem allQ_qret {t : ι} (f : spec t → α) (ht : P t) :
    (do let r ← (liftM (spec.query t) : OracleComp spec (spec t)); pure (f r) :
      OracleComp spec α).AllQueriesSatisfy P :=
  allQ_query_bind ht fun _ => allQueriesSatisfy_pure _ _

theorem allQ_mapM {γ : Type} (f : γ → OracleComp spec α) (l : List γ)
    (h : ∀ x ∈ l, (f x).AllQueriesSatisfy P) : (l.mapM f).AllQueriesSatisfy P := by
  induction l with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h x (by simp)) fun _ =>
      allQueriesSatisfy_bind (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ =>
        allQueriesSatisfy_pure _ _

end Generic

section Lifts

variable {ι : Type} {hs : OracleSpec ι} {α : Type}

/-- A program over `hs` lifted to `unifSpec + hs` makes its queries on the right summand. -/
theorem allQ_liftComp_inr (oa : OracleComp hs α) {P : ℕ ⊕ ι → Prop}
    (h : oa.AllQueriesSatisfy fun t => P (.inr t)) :
    (OracleComp.liftComp oa (unifSpec + hs)).AllQueriesSatisfy P := by
  rw [liftComp_def]
  exact h.simulateQ fun t ht =>
    (allQueriesSatisfy_query_iff (spec := unifSpec + hs) (.inr t) P).2 ht

/-- A probabilistic computation lifted to `unifSpec + hs` only draws coins. -/
theorem allQ_liftM_prob (oa : ProbComp α) {P : ℕ ⊕ ι → Prop} (hP : ∀ n, P (.inl n)) :
    (liftM oa : OracleComp (unifSpec + hs) α).AllQueriesSatisfy P := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    exact allQueriesSatisfy_bind
      ((allQueriesSatisfy_query_iff (spec := unifSpec + hs) (.inl n) P).2 (hP n)) ih

/-- A probabilistic computation lifted to `unifSpec + hs` by `liftComp` only draws coins. -/
theorem allQ_liftComp_prob (oa : ProbComp α) {P : ℕ ⊕ ι → Prop} (hP : ∀ n, P (.inl n)) :
    (OracleComp.liftComp oa (unifSpec + hs)).AllQueriesSatisfy P := by
  rw [liftComp_def]
  exact (allQueriesSatisfy_of_forall (fun _ => trivial) oa).simulateQ fun n _ =>
    (allQueriesSatisfy_query_iff (spec := unifSpec + hs) (.inl n) P).2 (hP n)

end Lifts

/-! ## Stateful addresses of a valid structure -/

section Stateful

theorem sfType_toCode_lt (t : SfType) : t.toCode < 256 := by
  cases t <;> decide

/-- A stateful address with a one-byte height, an eight-byte index and four-byte words is in
range. -/
theorem inRange_toAdrs (a : SfAdrs) (h₁ : a.height < 256) (h₂ : a.index < 2 ^ 64)
    (h₃ : a.word1 < 2 ^ 32) (h₄ : a.chain < 2 ^ 32) (h₅ : a.hash < 2 ^ 32) :
    InRange a.toAdrs :=
  ⟨h₁, h₂, sfType_toCode_lt a.type, h₃, h₄, h₅⟩

/-- A leaf identifier of the stateful tree with a one-byte height and an eight-byte index. -/
def GoodId (id : LeafId) : Prop := id.height < 256 ∧ id.index < 2 ^ 64

theorem inRange_pkAdrs {id : LeafId} (h : GoodId id) : InRange (SfAdrs.pkAdrs id).toAdrs :=
  inRange_toAdrs _ h.1 h.2 (by simp [SfAdrs.pkAdrs]) (by simp [SfAdrs.pkAdrs])
    (by simp [SfAdrs.pkAdrs])

theorem inRange_treeAdrs {id : LeafId} (h : GoodId id) : InRange (SfAdrs.treeAdrs id).toAdrs :=
  inRange_toAdrs _ h.1 h.2 (by simp [SfAdrs.treeAdrs]) (by simp [SfAdrs.treeAdrs])
    (by simp [SfAdrs.treeAdrs])

theorem inRange_grindAdrs {id : LeafId} (h : GoodId id) :
    InRange (SfAdrs.grindAdrs id).toAdrs :=
  inRange_toAdrs _ h.1 h.2 (by simp [SfAdrs.grindAdrs]) (by simp [SfAdrs.grindAdrs])
    (by simp [SfAdrs.grindAdrs])

theorem inRange_chainAdrs {id : LeafId} (h : GoodId id) {ch j : ℕ} (hch : ch < 2 ^ 32)
    (hj : j < 2 ^ 32) : InRange (SfAdrs.chainAdrs id ch j).toAdrs :=
  inRange_toAdrs _ h.1 h.2 (by simp [SfAdrs.chainAdrs]) hch hj

/-- **Every node of a valid structure has an index below `2^64`**: an internal node has an anchor
below it along its leftmost path (the node set is finite), and indices only grow going down. -/
theorem idx_lt_of_mem_nodes {hsf : ℕ} {S : Structure} (hS : S.TreeValid hsf) {v : Node}
    (hv : v ∈ S.nodes) : v.idx < 2 ^ 64 := by
  set D := S.nodes.sup Node.depth
  suffices h : ∀ n, ∀ v ∈ S.nodes, D - v.depth ≤ n → v.idx < 2 ^ 64 from h _ v hv le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv hn
    rcases Structure.mem_nodes.1 hv with hA | hI
    · exact hS.anchor_idx_lt v hA
    · have hc := hS.child_mem v hI false
      have : (v.child false).depth ≤ D := Finset.le_sup hc
      simp only [Node.child] at this
      omega
  | succ n ih =>
    intro v hv hn
    rcases Structure.mem_nodes.1 hv with hA | hI
    · exact hS.anchor_idx_lt v hA
    · have hc := hS.child_mem v hI false
      have hd : (v.child false).depth ≤ D := Finset.le_sup hc
      have := ih _ hc (by simp only [Node.child] at hd ⊢; omega)
      simp only [Node.child, Bool.toNat_false, Nat.add_zero] at this
      omega

end Stateful

/-! ## The stateful table builders -/

section Builders

open Complexity Fxmss

variable {P : Params} (pr : Primitives P) {ι : Type} {spec : OracleSpec ι} {Q : ι → Prop}

theorem allQ_combineM {f : pr.Y → pr.Y → OracleComp spec pr.Y}
    (hf : ∀ a b, (f a b).AllQueriesSatisfy Q) (l r : Option pr.Y) :
    (combineM f l r).AllQueriesSatisfy Q := by
  rcases l with _ | a <;> rcases r with _ | b
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _
  · exact allQ_map _ (hf a b)

/-- **The tree traversal visits good positions only**: every anchor and internal node visited
by `treeTableM` on a valid structure has height `≤ hsf` and index `< 2^64`. -/
theorem allQ_treeTableM [Inhabited pr.Y] (hP : P.hsf ≤ 255) {S : Structure} (hS : S.TreeValid P.hsf)
    {leafOp : LeafId → OracleComp spec ((Fin P.lsf → ℕ → pr.Y) × Vector pr.Y P.lsf × pr.Y)}
    {nodeOp : LeafId → pr.Y → pr.Y → OracleComp spec pr.Y}
    (hl : ∀ id, GoodId id → (leafOp id).AllQueriesSatisfy Q)
    (hn : ∀ id a b, GoodId id → (nodeOp id a b).AllQueriesSatisfy Q) :
    ∀ z i st, (treeTableM pr S leafOp nodeOp z i st).AllQueriesSatisfy Q := by
  intro z
  induction z with
  | zero =>
    intro i st
    unfold treeTableM
    split_ifs with h
    · exact allQueriesSatisfy_bind (hl _ ⟨by simp, hS.anchor_idx_lt _ h⟩) fun _ =>
        allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | succ z ih =>
    intro i st
    unfold treeTableM
    split_ifs with h₁ h₂
    · exact allQueriesSatisfy_bind
        (hl _ ⟨by simp only; omega, hS.anchor_idx_lt _ h₁.2⟩) fun _ => allQueriesSatisfy_pure _ _
    · have hg : GoodId ⟨z + 1, i⟩ :=
        ⟨by simp only; omega, idx_lt_of_mem_nodes hS (Structure.mem_nodes.2 (Or.inr h₂.2))⟩
      exact allQueriesSatisfy_bind (ih _ _) fun _ => allQueriesSatisfy_bind (ih _ _) fun _ =>
        allQueriesSatisfy_bind (allQ_combineM pr (hn _ · · hg) _ _) fun _ =>
          allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

/-- The chain walk of `chainRecM` queries `fOp` at hash addresses `start, …, start + k - 1`. -/
theorem allQ_chainRecM {fOp : Adrs → pr.Y → OracleComp spec pr.Y} (id : LeafId) (ch start : ℕ)
    (x : pr.Y) :
    ∀ k, (∀ j y, start ≤ j → j < start + k →
        (fOp (SfAdrs.chainAdrs id ch j).toAdrs y).AllQueriesSatisfy Q) →
      (chainRecM pr fOp id ch start x k).AllQueriesSatisfy Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | k + 1, h => by
    unfold chainRecM
    exact allQueriesSatisfy_bind
      (allQ_chainRecM id ch start x k fun j y h₁ h₂ => h j y h₁ (by omega)) fun _ =>
        allQueriesSatisfy_bind (h _ _ (by omega) (by omega)) fun _ => allQueriesSatisfy_pure _ _

/-- **One anchor of the stateful tree**: `leafRecM` queries `fOp` at the chain addresses
`chainAdrs(id, ch, j)` with `ch < lsf`, `j < w - 1`, and `cOp` at `pkAdrs(id)`. -/
theorem allQ_leafRecM [Inhabited pr.Y] {fOp : Adrs → pr.Y → OracleComp spec pr.Y}
    {cOp : Adrs → Vector pr.Y P.lsf → OracleComp spec pr.Y}
    (startFn : LeafId → Fin P.lsf → ℕ) (xFn : LeafId → Fin P.lsf → pr.Y) (id : LeafId)
    (hf : ∀ (ch : Fin P.lsf) j y, j < P.w - 1 →
      (fOp (SfAdrs.chainAdrs id ch.val j).toAdrs y).AllQueriesSatisfy Q)
    (hc : ∀ v, (cOp (SfAdrs.pkAdrs id).toAdrs v).AllQueriesSatisfy Q) :
    (leafRecM pr fOp cOp startFn xFn id).AllQueriesSatisfy Q := by
  unfold leafRecM topsRecM
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind (allQ_mapM _ _ fun ch _ => ?_) fun _ =>
    allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_bind (hc _) fun _ =>
      allQueriesSatisfy_pure _ _
  exact allQ_chainRecM pr id ch.val _ _ _ fun j y h₁ h₂ => hf ch j y (by omega)

/-- `grindListM` makes the queries of `grindOp` on the listed anchors. -/
theorem allQ_grindListM {grindOp : LeafId → pr.Digest →
      OracleComp spec (Option (pr.Y × Fin (2 ^ P.c)))} (dig : LeafId → pr.Digest)
    (l : List LeafId) (hg : ∀ id ∈ l, ∀ md, (grindOp id md).AllQueriesSatisfy Q) :
    (grindListM pr grindOp dig l).AllQueriesSatisfy Q := by
  induction l with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons id ids ih =>
    unfold grindListM
    exact allQueriesSatisfy_bind (hg id (by simp) _) fun _ =>
      allQueriesSatisfy_bind (ih fun id' h md => hg id' (List.mem_cons_of_mem _ h) md) fun _ =>
        allQueriesSatisfy_pure _ _

/-- The counter search makes the queries of `gOp` at `grindAdrs(id)`. -/
theorem allQ_grindSearchOp {gOp : Adrs → pr.Digest → Fin (2 ^ P.c) → OracleComp spec pr.Y}
    (id : LeafId) (md : pr.Digest)
    (hg : ∀ c, (gOp (SfAdrs.grindAdrs id).toAdrs md c).AllQueriesSatisfy Q) :
    ∀ cs, (grindSearchOp pr gOp id md cs).AllQueriesSatisfy Q
  | [] => allQueriesSatisfy_pure _ _
  | c :: cs => by
    unfold grindSearchOp
    refine allQueriesSatisfy_bind (hg c) fun _ => ?_
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact allQ_grindSearchOp id md hg cs

/-- Anchors of a valid structure are good leaf identifiers. -/
theorem goodId_of_mem_leafIds (hP : P.hsf ≤ 255) {S : Structure} (hS : S.TreeValid P.hsf)
    {id : LeafId} (h : id ∈ Structure.leafIds P.hsf S) : GoodId id := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
  exact ⟨by simp only [Node.toLeafId]; omega, hS.anchor_idx_lt v hv⟩

/-- **The full-table builder `buildSfTable0M`**: grinding at `grindAdrs` of anchors, chains at
`chainAdrs(id, ch, j)` (`ch < lsf`, `j < w - 1`), compressions at `pkAdrs`, nodes at
`treeAdrs`, all at good leaf identifiers. -/
theorem allQ_buildSfTable0M [Inhabited pr.Y] (hP : P.hsf ≤ 255)
    {grindOp : LeafId → pr.Digest → OracleComp spec (Option (pr.Y × Fin (2 ^ P.c)))}
    {fOp : Adrs → pr.Y → OracleComp spec pr.Y}
    {cOp : Adrs → Vector pr.Y P.lsf → OracleComp spec pr.Y}
    {hOp : Adrs → pr.Y → pr.Y → OracleComp spec pr.Y}
    (hg : ∀ id md, GoodId id → (grindOp id md).AllQueriesSatisfy Q)
    (hf : ∀ id (ch : Fin P.lsf) j y, GoodId id → j < P.w - 1 →
      (fOp (SfAdrs.chainAdrs id ch.val j).toAdrs y).AllQueriesSatisfy Q)
    (hc : ∀ id v, GoodId id → (cOp (SfAdrs.pkAdrs id).toAdrs v).AllQueriesSatisfy Q)
    (hh : ∀ id a b, GoodId id → (hOp (SfAdrs.treeAdrs id).toAdrs a b).AllQueriesSatisfy Q)
    (S : Structure) (dig : LeafId → pr.Digest) (x : LeafId → ℕ → pr.Y) :
    (buildSfTable0M pr grindOp fOp cOp hOp S dig x).AllQueriesSatisfy Q := by
  unfold buildSfTable0M
  split_ifs with hS
  · refine allQueriesSatisfy_bind (allQ_grindListM pr _ _ fun id hid md =>
      hg id md (goodId_of_mem_leafIds hP hS (by simpa [Fxmss.Rom.anchorList] using hid)))
        fun _ => allQueriesSatisfy_bind (allQ_treeTableM pr hP hS (fun id hid =>
          allQ_leafRecM pr _ _ id (fun ch j y hj => hf id ch j y hid hj) (hc id · hid))
          (fun id a b hid => hh id a b hid) _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

end Builders

/-! ## Programs generic in the monad

The stateless builders are monad-generic; their query discipline is stated, in the style of
VCVio's `SLHDSA.chainWith_pred`, for any predicate `G` on programs that holds of `pure` and is
preserved by `bind` (instances: `AllQueriesSatisfy · Q` on `OracleComp`, and its pointwise version
on `StateT σ (OracleComp _)`). -/

section MonadGeneric

variable {m : Type → Type} [Monad m] (G : ∀ {α : Type}, m α → Prop)
  (hpure : ∀ {α : Type} (x : α), G (pure x))
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), G x → (∀ a, G (f a)) → G (x >>= f))

include hpure hbind in
theorem foldlM_pred {α γ : Type} (f : α → γ → m α) (l : List γ)
    (h : ∀ a, ∀ x ∈ l, G (f a x)) : ∀ a, G (l.foldlM f a) := by
  induction l with
  | nil => intro a; exact hpure a
  | cons x xs ih =>
    intro a
    rw [List.foldlM_cons]
    exact hbind _ _ (h a x (by simp)) fun b =>
      ih (fun a y hy => h a y (List.mem_cons_of_mem _ hy)) b

include hpure hbind in
theorem ofFnM_pred [LawfulMonad m] {α : Type} {n : ℕ} (f : Fin n → m α) (h : ∀ i, G (f i)) :
    G (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact hpure _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    exact hbind _ _ (ih (fun i => f i.castSucc) fun i => h i.castSucc) fun _ =>
      hbind _ _ (h (Fin.last n)) fun _ => hpure _

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y]

include hpure in
/-- One node `a` of the virtual hypertree makes at most one call of `collCall`, at `a`. -/
theorem evalNodeM_pred {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → m pr.Y}
    (a : Adrs) (hc : ∀ i msg, G (collCall i a msg)) (u : Shrincs.SlSecAdrs vp → pr.Y)
    (tbl : Adrs → Option pr.Y) : G (Shrincs.evalNodeM pr collCall u tbl a) := by
  unfold Shrincs.evalNodeM
  split <;> (try split_ifs) <;> first | exact hc _ _ | exact hpure _

include hpure hbind in
/-- **`slVirtualTreeM` calls `collCall` only at the addresses of `slTreeAddresses`** (Claim 4.16's
Stage-1 hypertree precomputation). -/
theorem slVirtualTreeM_pred {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i → m pr.Y}
    (hc : ∀ i a msg, a ∈ Shrincs.slTreeAddresses vp → G (collCall i a msg))
    (u : Shrincs.SlSecAdrs vp → pr.Y) : G (Shrincs.slVirtualTreeM pr collCall u) := by
  unfold Shrincs.slVirtualTreeM
  exact hbind _ _ (foldlM_pred G hpure hbind _ _ (fun _ a ha => hbind _ _
    (evalNodeM_pred G hpure pr a (fun i msg => hc i a msg ha) u _) fun _ => hpure _) _) fun _ =>
      hpure _

end MonadGeneric

section Virtual

variable {vp : ValidatedParams} (pr : Primitives vp.params) [Inhabited pr.Y] {ι : Type}
  {spec : OracleSpec ι} {Q : ι → Prop}

/-- `slVirtualTreeM` on `OracleComp`: the queries of `collCall` at the hypertree addresses. -/
theorem allQ_slVirtualTreeM {collCall : (i : Primitives.Member) → Adrs → pr.MemberMsg i →
      OracleComp spec pr.Y}
    (hc : ∀ i a msg, a ∈ Shrincs.slTreeAddresses vp → (collCall i a msg).AllQueriesSatisfy Q)
    (u : Shrincs.SlSecAdrs vp → pr.Y) :
    (Shrincs.slVirtualTreeM pr collCall u).AllQueriesSatisfy Q :=
  slVirtualTreeM_pred (fun {α} (oa : OracleComp spec α) => oa.AllQueriesSatisfy Q)
    (fun _ => allQueriesSatisfy_pure _ _)
    (fun _ _ h₁ h₂ => allQueriesSatisfy_bind h₁ h₂) pr hc u

end Virtual

/-! ## The first-stage recorders forward every query -/

section Recorders

open Fxmss TweakableHash Notions

variable {ι P T M N : Type}

theorem allQ_recordTcr (prob : SM_DT_TCR_Problem ι P T M N) {α : Type}
    {oa : OracleComp (TcrOracleSpec prob) α} {Q : (TcrOracleSpec prob).Domain → Prop}
    (h : oa.AllQueriesSatisfy Q) (s : List (T × M)) :
    ((simulateQ (recordTcrImpl prob) oa).run s).AllQueriesSatisfy Q := by
  refine h.simulateQ_run (fun t ht s => ?_) s
  rcases t with n | tm | q
  · exact allQ_map _ (allQ_query ht)
  · exact allQueriesSatisfy_bind (allQ_query ht) fun _ => allQueriesSatisfy_pure _ _
  · exact allQ_map _ (allQ_query ht)

theorem allQ_recordSTcr (prob : STCRProblem ι P T M N) {α : Type}
    {oa : OracleComp (STcrOracleSpec prob) α} {Q : (STcrOracleSpec prob).Domain → Prop}
    (h : oa.AllQueriesSatisfy Q) (s : List ((T × M) × (N × ℕ))) :
    ((simulateQ (recordSTcrImpl prob) oa).run s).AllQueriesSatisfy Q := by
  refine h.simulateQ_run (fun t ht s => ?_) s
  rcases t with n | tm | q
  · exact allQ_map _ (allQ_query ht)
  · exact allQueriesSatisfy_bind (allQ_query ht) fun _ => allQueriesSatisfy_pure _ _
  · exact allQ_map _ (allQ_query ht)

theorem allQ_recordExcl (prob : SMTCRExclProblem ι P T M N) {α : Type}
    {oa : OracleComp (ExclOracleSpec prob) α} {Q : (ExclOracleSpec prob).Domain → Prop}
    (h : oa.AllQueriesSatisfy Q) (s : List (T × M)) :
    ((simulateQ (recordExclImpl prob) oa).run s).AllQueriesSatisfy Q := by
  refine h.simulateQ_run (fun t ht s => ?_) s
  rcases t with n | tm | q
  · exact allQ_map _ (allQ_query ht)
  · exact allQueriesSatisfy_bind (allQ_query ht) fun _ => allQueriesSatisfy_pure _ _
  · exact allQ_map _ (allQ_query ht)

theorem allQ_recordDspr (prob : SM_DT_DSPR_Problem ι P T M N) {α : Type}
    {oa : OracleComp (Slhdsa.DsprOracleSpec prob) α}
    {Q : (Slhdsa.DsprOracleSpec prob).Domain → Prop}
    (h : oa.AllQueriesSatisfy Q) (s : List (T × M)) :
    ((simulateQ (Slhdsa.recordDsprImpl prob) oa).run s).AllQueriesSatisfy Q := by
  refine h.simulateQ_run (fun t ht s => ?_) s
  rcases t with n | tm | q
  · exact allQ_map _ (allQ_query ht)
  · exact allQueriesSatisfy_bind (allQ_query ht) fun _ => allQueriesSatisfy_pure _ _
  · exact allQ_map _ (allQ_query ht)

end Recorders

end ShrincsSecurity.Ideal.RangeAux

end
