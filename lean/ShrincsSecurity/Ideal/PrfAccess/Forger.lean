module

public import ShrincsSecurity.Ideal.Forger

/-!
# Ideal forgers with access to the keyed functions

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 and Assumption 4.1: in the ideal model the keyed
functions `PRF(PK.seed, SK.seed, ADRS)` and `PRF_msg(SK.prf, ·)` are random function families
indexed by their key, and the adversary may evaluate them at keys of its choice (the paper's
terms `ξ/|K|` for `PRF` and `PRF_msg` are the cost of this capability).

`IdealForgerX` is an ideal forger (`Ideal/Forger.lean`) with two further oracles, at the session
seed: `PRF(k', ADRS)` and `PRF_msg(k', x)` for keys `k' : K` of its choice, each with budget `ξ`.
`toIdeal` turns it into an ideal forger by answering both oracles itself, from lazily sampled
tables indexed by the key and the encoded input (`simX`), drawn with its own coins. The handler
also records the keys queried (`KSt.logP`, `KSt.logM`), which the comparison with the true game
(`Ideal/PrfAccess.lean`) charges.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

section Spec

variable (P : Params) (K Yt Dg : Type) (MB : ℕ)

/-- `PRF(PK.seed, k', ADRS)` at the session seed, for a key `k'` of the forger's choice. -/
abbrev prfXSpec : OracleSpec (K × Adrs) := (K × Adrs) →ₒ Yt

/-- `PRF_msg(k', x)` for a key `k'` of the forger's choice. -/
abbrev prfMsgXSpec : OracleSpec (K × PrfMsgInput (Seed P K Yt Dg MB) Yt) :=
  (K × PrfMsgInput (Seed P K Yt Dg MB) Yt) →ₒ Yt

end Spec

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}

local notation "I" => idealPr vp.params K Yt Dg MB yb

variable (K Yt Dg MB yb Msg) in
/-- The oracles of an ideal forger with access to the keyed functions: those of `ISpec`, and
`PRF`, `PRF_msg` at keys of its choice. -/
abbrev ISpecX :=
  ISpec K Yt Dg MB yb Msg + (prfXSpec K Yt + prfMsgXSpec vp.params K Yt Dg MB)

section Predicates

variable (K Yt Dg MB yb Msg)

/-- A query of `ISpecX` that is a query of `ISpec` satisfying `p`. -/
def OnBase (p : (ISpec K Yt Dg MB yb Msg).Domain → Prop) :
    (ISpecX K Yt Dg MB yb Msg).Domain → Prop
  | .inl t => p t
  | .inr _ => False

/-- A keyed `PRF` query. -/
def IsPrfXQ : (ISpecX K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- A keyed `PRF_msg` query. -/
def IsPrfMsgXQ : (ISpecX K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance (p : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p] :
    DecidablePred (OnBase K Yt Dg MB yb Msg p) := fun x => by
  rcases x with x | x <;> simp only [OnBase] <;> infer_instance
instance : DecidablePred (IsPrfXQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _) <;> simp only [IsPrfXQ] <;> infer_instance
instance : DecidablePred (IsPrfMsgXQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _) <;> simp only [IsPrfMsgXQ] <;> infer_instance

end Predicates

variable (K Yt Dg MB yb Msg) in
/-- **An ideal-model SHRINCS forger with access to the keyed functions**: an ideal forger that
may also query `PRF` and `PRF_msg` at keys of its choice, at most `ξ` times each. -/
structure IdealForgerX (qs qh L ξ : ℕ) where
  /-- State passed from the structure phase to the signing phase. -/
  State : Type
  /-- The structure phase (no oracle). -/
  chooseShape : ProbComp (Structure × State)
  /-- The signing phase on `(k, PK.sl, PK.sf)`, the visible public key. -/
  forge : State → Structure → K × Yt × Yt → OracleComp (ISpecX K Yt Dg MB yb Msg)
    (Msg × Shrincs.Sig I)
  signBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (OnBase K Yt Dg MB yb Msg (IsSignQ K Yt Dg MB yb Msg)) qs
  sroBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (OnBase K Yt Dg MB yb Msg (IsSroQ K Yt Dg MB yb Msg)) qh
  thBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (OnBase K Yt Dg MB yb Msg (IsThQ K Yt Dg MB yb Msg)) ξ
  hslBound : ∀ st S pk,
    (forge st S pk).IsQueryBoundP (OnBase K Yt Dg MB yb Msg (IsHslQ K Yt Dg MB yb Msg)) ξ
  prfBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsPrfXQ K Yt Dg MB yb Msg) ξ
  prfMsgBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsPrfMsgXQ K Yt Dg MB yb Msg) ξ
  anchors_le : ∀ z ∈ support chooseShape, z.1.TreeValid vp.params.hsf → z.1.anchors.card ≤ L
  tag_lt : ∀ z ∈ support chooseShape, z.1.tag < 2 ^ 32

/-! ## The keyed tables, sampled lazily -/

variable (K Yt MB) in
/-- The state of the keyed-function handler: lazily sampled tables of `PRF` (indexed by the key
and the encoded input `(k, encA ADRS)`) and of `PRF_msg` (indexed by the key and `encPrfMsg x`),
and the keys queried so far. -/
structure KSt where
  /-- The `PRF` table. -/
  cacheP : (K × (K × Option AdrsCode) →ₒ Yt).QueryCache
  /-- The `PRF_msg` table. -/
  cacheM : (K × PrfMsgCode K Yt MB →ₒ Yt).QueryCache
  /-- The keys of the `PRF` queries. -/
  logP : List K
  /-- The keys of the `PRF_msg` queries. -/
  logM : List K

variable (K Yt MB) in
/-- The empty state. -/
def KSt.init : KSt K Yt MB := ⟨∅, ∅, [], []⟩

variable (K Yt Dg MB yb Msg) in
/-- The private coins of `ISpec`. -/
def coinLift : QueryImpl unifSpec (OracleComp (ISpec K Yt Dg MB yb Msg)) := fun n =>
  liftM ((ISpec K Yt Dg MB yb Msg).query (.inl (.inl (.inl n))))

variable (K Yt Dg MB yb Msg) in
/-- A uniform value drawn with the private coins of `ISpec`. -/
noncomputable def sampleI (α : Type) [SampleableType α] :
    OracleComp (ISpec K Yt Dg MB yb Msg) α :=
  simulateQ (coinLift K Yt Dg MB yb Msg) ($ᵗ α)

/-- Record a `PRF` query at key `k'`. -/
def KSt.recP (s : KSt K Yt MB) (k' : K) : KSt K Yt MB :=
  ⟨s.cacheP, s.cacheM, s.logP ++ [k'], s.logM⟩

/-- Record a `PRF_msg` query at key `k'`. -/
def KSt.recM (s : KSt K Yt MB) (k' : K) : KSt K Yt MB :=
  ⟨s.cacheP, s.cacheM, s.logP, s.logM ++ [k']⟩

variable [DecidableEq K] [DecidableEq Yt] [Fintype K] [SampleableType Yt]

/-- Store a `PRF` value. -/
def KSt.putP (s : KSt K Yt MB) (x : K × (K × Option AdrsCode)) (v : Yt) : KSt K Yt MB :=
  ⟨s.cacheP.cacheQuery x v, s.cacheM, s.logP, s.logM⟩

/-- Store a `PRF_msg` value. -/
def KSt.putM (s : KSt K Yt MB) (x : K × PrfMsgCode K Yt MB) (v : Yt) : KSt K Yt MB :=
  ⟨s.cacheP, s.cacheM.cacheQuery x v, s.logP, s.logM⟩

variable (K Yt Dg MB yb Msg) in
/-- The lazily sampled `PRF` table at the session seed with visible part `k`: the query `(k', a)`
reads `(k', (k, encA a))` and records `k'`. -/
noncomputable def lazyP (k : K) (x : K × Adrs) :
    StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)) Yt :=
  StateT.mk fun s => match s.cacheP (x.1, (k, encA x.2)) with
    | some v => pure (v, s.recP x.1)
    | none => (fun v => (v, (s.putP (x.1, (k, encA x.2)) v).recP x.1)) <$>
        sampleI K Yt Dg MB yb Msg Yt

variable (K Yt Dg MB yb Msg) in
/-- The lazily sampled `PRF_msg` table: the query `(k', x)` reads `(k', encPrfMsg x)` and records
`k'`. -/
noncomputable def lazyM (x : K × PrfMsgInput (Seed vp.params K Yt Dg MB) Yt) :
    StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)) Yt :=
  StateT.mk fun s => match s.cacheM (x.1, encPrfMsg x.2) with
    | some v => pure (v, s.recM x.1)
    | none => (fun v => (v, (s.putM (x.1, encPrfMsg x.2) v).recM x.1)) <$>
        sampleI K Yt Dg MB yb Msg Yt

variable (K Yt Dg MB yb Msg) in
/-- **The keyed handler of `toIdeal`**: `ISpec` queries forwarded, `PRF` and `PRF_msg` queries
answered from the lazily sampled tables. -/
noncomputable def simX (k : K) : QueryImpl (ISpecX K Yt Dg MB yb Msg)
    (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)))
  | .inl t => StateT.lift (liftM ((ISpec K Yt Dg MB yb Msg).query t))
  | .inr (.inl x) => lazyP K Yt Dg MB yb Msg k x
  | .inr (.inr x) => lazyM K Yt Dg MB yb Msg x

/-! ## Budgets -/

section Budgets

omit [DecidableEq K] [DecidableEq Yt] [Fintype K] [SampleableType Yt] in
theorem sampleI_bound (α : Type) [SampleableType α] (p : (ISpec K Yt Dg MB yb Msg).Domain → Prop)
    [DecidablePred p] (hp : ∀ n, ¬ p (.inl (.inl (.inl n)))) :
    (sampleI K Yt Dg MB yb Msg α).IsQueryBoundP p 0 :=
  isQueryBoundP_simulateQ_of_step (coinLift K Yt Dg MB yb Msg) (fun _ => False) p
    (fun n => by
      simp only [coinLift, ite_false]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h (hp n))
    (by simp)

omit [Fintype K] in
/-- One step of `simX` makes at most one `p`-query, for a `p`-query of `ISpec`, when `p` ignores
the private coins. -/
theorem simX_step (k : K) (p : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl (.inl (.inl n)))) (t : (ISpecX K Yt Dg MB yb Msg).Domain)
    (s : KSt K Yt MB) :
    ((simX K Yt Dg MB yb Msg k t).run s).IsQueryBoundP p
      (if OnBase K Yt Dg MB yb Msg p t then 1 else 0) := by
  rcases t with t | x | x
  · simp only [simX, OnBase, StateT.run_lift]
    by_cases ht : p t
    · simp only [ht, ite_true]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2
        ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [ht, ite_false]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl ht, fun _ => isQueryBoundP_pure _ _ _⟩
  · simp only [simX, OnBase, ite_false, lazyP, StateT.run_mk]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact (isQueryBoundP_map_iff _ _ _).2 (sampleI_bound Yt p hp)
  · simp only [simX, OnBase, ite_false, lazyM, StateT.run_mk]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact (isQueryBoundP_map_iff _ _ _).2 (sampleI_bound Yt p hp)

omit [Fintype K] in
/-- `simX` turns a budget of `ISpec`-queries into the same budget. -/
theorem simX_run'_bound (k : K) (p : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl (.inl (.inl n)))) {α : Type}
    {oa : OracleComp (ISpecX K Yt Dg MB yb Msg) α} {n : ℕ}
    (h : oa.IsQueryBoundP (OnBase K Yt Dg MB yb Msg p) n) (s : KSt K Yt MB) :
    ((simulateQ (simX K Yt Dg MB yb Msg k) oa).run' s).IsQueryBoundP p n := by
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact IsQueryBoundP.simulateQ_run_StateT_of_step h (simX_step k p hp) s

end Budgets

variable (K Yt Dg MB yb Msg) in
/-- **The ideal forger of an ideal forger with keyed access**: it answers its own `PRF` and
`PRF_msg` queries from lazily sampled tables, with its own coins. -/
noncomputable def IdealForgerX.toIdeal {qs qh L ξ : ℕ}
    (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) : IdealForger K Yt Dg MB yb Msg qs qh L ξ where
  State := A.State
  chooseShape := A.chooseShape
  forge st S pk :=
    (simulateQ (simX K Yt Dg MB yb Msg pk.1) (A.forge st S pk)).run' (KSt.init K Yt MB)
  signBound st S pk := simX_run'_bound pk.1 _ (fun _ => id) (A.signBound st S pk) _
  sroBound st S pk := simX_run'_bound pk.1 _ (fun _ => id) (A.sroBound st S pk) _
  thBound st S pk := simX_run'_bound pk.1 _ (fun _ => id) (A.thBound st S pk) _
  hslBound st S pk := simX_run'_bound pk.1 _ (fun _ => id) (A.hslBound st S pk) _
  anchors_le := A.anchors_le
  tag_lt := A.tag_lt

end ShrincsSecurity.Ideal

end
