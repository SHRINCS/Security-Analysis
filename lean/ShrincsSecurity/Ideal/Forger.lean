module

public import ShrincsSecurity.Ideal.Primitives

/-!
# Ideal-model forgers (oracle algorithms)

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 (SHRINCS EU-CMA) read in the classical ideal
model of Assumption 4.1 / Section 6.3: the forger is an oracle algorithm. It never sees the
tables of the public seed; it receives the visible part `k` of `PK.seed`, `PK.sl` and `PK.sf`, and
has oracle access, at the session seed, to

* `H_msg^sf` (inputs `(R, PK.sf, idx, M̃)`; the seed is the session seed),
* the signing oracle,
* every member of `Th_λ` including `H_grind` (`Slhdsa.thSpec`),
* `H_msg^sl(·, PK.seed, ·, ·)`,

with per-function budgets. The structure phase `chooseShape` is a plain probabilistic computation.

## Narrowings of the adversary class (documented)

* Oracles are available at the session seed only. A query at another seed reads an independent
  slice of the random functions (Lemma 4.2), so the forger simulates it with its own coins.
* `chooseShape` makes no oracle query. A structure-phase query needs a guess of `PK.seed`; it
  would cost `q₁/|P|` (hidden slice, Lemma C.9), which this formalisation does not charge.
* `IdealForger` (this file) has no oracle for the keyed functions `PRF` and `PRF_msg`; its secret
  keys are the tables of the two random functions (`Ideal/Primitives.lean`). The final theorem is
  stated for `IdealForgerX` (`Ideal/PrfAccess/Forger.lean`), which adds both oracles on keys of the
  forger's choice (`ξ` queries each), as in the paper (Assumption 4.1, Section 6.3); that access
  costs the paper's `ξ/|K|` for each function (`Ideal/PrfAccess.lean`).

`lift` turns an ideal forger into a `Complexity.BudgetedShrincsForger` of `idealPr`, the class of
`Complexity.theorem_4_1_full_precomp`; every oracle is answered through the session seed.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

/-! ## Query bounds under a simulation that charges at most one query per charged query -/

section SimBound

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A simulation whose step on a `p`-query issues at most one `q`-query, and whose step on any
other query issues none, turns a `p`-budget `n` into a `q`-budget `n`. -/
theorem isQueryBoundP_simulateQ_of_step {α : Type} (impl : QueryImpl spec (OracleComp spec'))
    (p : ι → Prop) [DecidablePred p] (q : ι' → Prop) [DecidablePred q]
    (hstep : ∀ t, (impl t).IsQueryBoundP q (if p t then 1 else 0))
    {oa : OracleComp spec α} {n : ℕ} (hoa : oa.IsQueryBoundP p n) :
    (simulateQ impl oa).IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    obtain ⟨hn, hk⟩ := hoa
    simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self]
    by_cases ht : p t
    · have hpos : 0 < n := hn.resolve_left (not_not.2 ht)
      simp only [ht, ↓reduceIte] at hk hstep
      exact (isQueryBoundP_bind (hstep t) fun u _ => ih u (hk u)).mono (by simp [ht]; omega)
    · simp only [ht, ↓reduceIte] at hk
      have h0 := hstep t
      simp only [ht, ↓reduceIte] at h0
      exact (isQueryBoundP_bind h0 fun u _ => ih u (hk u)).mono (by omega)

end SimBound

/-! ## The oracle interface of an ideal forger -/

section Spec

variable (P : Params) (K Yt Dg : Type) (MB : ℕ) (Msg : Type)

/-- An input of `H_msg^sf` at the session seed: `(R, (PK.sf, idx, M̃))`. -/
abbrev SRoIn : Type := Yt × (Yt × Fxmss.Rom.Idx × (Yt × Msg))

/-- `H_msg^sf` at the session seed. -/
abbrev sroSpec : OracleSpec (SRoIn Yt Msg) := SRoIn Yt Msg →ₒ Dg

/-- `H_msg^sl(·, PK.seed, ·, ·)`: `(R, PK.sl, M)`. -/
abbrev hslOSpec : OracleSpec (Yt × Yt × List Byte) := (Yt × Yt × List Byte) →ₒ Bytes P.slParams.m

end Spec

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}

/-- The ideal bundle at the parameters of this section. -/
local notation "I" => idealPr vp.params K Yt Dg MB yb

variable (K Yt Dg MB yb Msg) in
/-- **The oracles of an ideal forger** in its signing phase: private coins, `H_msg^sf` at the
session seed, the signing oracle; `Th_λ`; `H_msg^sl`. -/
abbrev ISpec :=
  ((unifSpec + sroSpec Yt Dg Msg) + Notions.ShrincsScheme.signSpec Msg (Shrincs.Sig I)) +
    (Slhdsa.thSpec I + hslOSpec vp.params Yt)

section Predicates

variable (K Yt Dg MB yb Msg)

/-- A signing query. -/
def IsSignQ : (ISpec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- An `H_msg^sf` query. -/
def IsSroQ : (ISpec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inl (.inr _)) => True
  | _ => False

/-- A `Th_λ` query (any member, `H_grind` included). -/
def IsThQ : (ISpec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- An `H_msg^sl` query. -/
def IsHslQ : (ISpec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance : DecidablePred (IsSignQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | (_ | _) <;> simp only [IsSignQ] <;> infer_instance
instance : DecidablePred (IsSroQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | (_ | _) <;> simp only [IsSroQ] <;> infer_instance
instance : DecidablePred (IsThQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | (_ | _) <;> simp only [IsThQ] <;> infer_instance
instance : DecidablePred (IsHslQ K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | (_ | _) <;> simp only [IsHslQ] <;> infer_instance

end Predicates

variable (K Yt Dg MB yb Msg) in
/-- **An ideal-model SHRINCS forger** with at most `qs` signing queries, `qh` queries to
`H_msg^sf`, and per-function budget `ξ` for `Th_λ` and `H_msg^sl`, committing to
structures with at most `L` anchors. -/
structure IdealForger (qs qh L ξ : ℕ) where
  /-- State passed from the structure phase to the signing phase. -/
  State : Type
  /-- The structure phase (no oracle). -/
  chooseShape : ProbComp (Structure × State)
  /-- The signing phase on `(k, PK.sl, PK.sf)`, the visible public key. -/
  forge : State → Structure → K × Yt × Yt → OracleComp (ISpec K Yt Dg MB yb Msg)
    (Msg × Shrincs.Sig I)
  signBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsSignQ K Yt Dg MB yb Msg) qs
  sroBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsSroQ K Yt Dg MB yb Msg) qh
  thBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsThQ K Yt Dg MB yb Msg) ξ
  hslBound : ∀ st S pk, (forge st S pk).IsQueryBoundP (IsHslQ K Yt Dg MB yb Msg) ξ
  anchors_le : ∀ z ∈ support chooseShape, z.1.TreeValid vp.params.hsf → z.1.anchors.card ≤ L
  /-- The structure bytes fit the 4-byte payload word of `SF_WOTS_C_PRF` addresses (M §2.2,
  Table 3: `shape ‖ depth ‖ 0²`); `Structure.tag` is an unconstrained `ℕ` in the formalisation. -/
  tag_lt : ∀ z ∈ support chooseShape, z.1.tag < 2 ^ 32

/-- An ideal forger within budgets `(qs, qh, ξ)` is one within any larger budgets. -/
def IdealForger.relax {qs qh L ξ qs' qh' ξ' : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (hs : qs ≤ qs') (hh : qh ≤ qh') (hξ : ξ ≤ ξ') : IdealForger K Yt Dg MB yb Msg qs' qh' L ξ' where
  State := A.State
  chooseShape := A.chooseShape
  forge := A.forge
  signBound st S pk := (A.signBound st S pk).mono hs
  sroBound st S pk := (A.sroBound st S pk).mono hh
  thBound st S pk := (A.thBound st S pk).mono hξ
  hslBound st S pk := (A.hslBound st S pk).mono hξ
  anchors_le := A.anchors_le
  tag_lt := A.tag_lt

/-! ## Answering the oracles through the session seed -/

variable (K Yt Dg MB yb Msg) in
/-- The handler of `lift`: every oracle of the ideal forger answered at the session seed `pk`.
`H_msg^sf` queries become queries of the scheme's random oracle with `PK.seed` inserted; `Th_λ`
queries stay explicit; `H_msg^sl` reads the table of `pk`. -/
noncomputable def liftImpl (pk : Seed vp.params K Yt Dg MB) :
    QueryImpl (ISpec K Yt Dg MB yb Msg)
      (OracleComp (WithThSpec I (Shrincs.advSpec I Msg)))
  | .inl (.inl (.inl n)) =>
    liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query (.inl (.inl (.inl n))))
  | .inl (.inl (.inr x)) =>
    liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query (.inl (.inl (.inr (x.1, (pk, x.2))))))
  | .inl (.inr q) => liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query (.inl (.inr q)))
  | .inr (.inl q) => liftM ((WithThSpec I (Shrincs.advSpec I Msg)).query (.inr q))
  | .inr (.inr x) => pure ((I).HmsgSl x.1 pk x.2.1 x.2.2)

section LiftBounds

variable (K Yt Dg MB yb Msg)

/-- A signing query of `WithThSpec I (advSpec I Msg)`. -/
def IsSignW : (WithThSpec I (Shrincs.advSpec I Msg)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- An `H_msg^sf` query of `WithThSpec I (advSpec I Msg)`. -/
def IsRoW : (WithThSpec I (Shrincs.advSpec I Msg)).Domain → Prop
  | .inl (.inl (.inr _)) => True
  | _ => False

instance : DecidablePred (IsSignW K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | _ <;> simp only [IsSignW] <;> infer_instance
instance : DecidablePred (IsRoW K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | _) | _ <;> simp only [IsRoW] <;> infer_instance

variable {K Yt Dg MB yb Msg}

theorem liftImpl_step_sign (pk : Seed vp.params K Yt Dg MB)
    (t : (ISpec K Yt Dg MB yb Msg).Domain) :
    (liftImpl K Yt Dg MB yb Msg pk t).IsQueryBoundP (IsSignW K Yt Dg MB yb Msg)
      (if IsSignQ K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with ((_ | _) | _) | (_ | _) <;> simp only [liftImpl, IsSignQ, ↓reduceIte] <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff _ _ _).2 (by simp [IsSignW])

theorem liftImpl_step_ro (pk : Seed vp.params K Yt Dg MB)
    (t : (ISpec K Yt Dg MB yb Msg).Domain) :
    (liftImpl K Yt Dg MB yb Msg pk t).IsQueryBoundP (IsRoW K Yt Dg MB yb Msg)
      (if IsSroQ K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with ((_ | _) | _) | (_ | _) <;> simp only [liftImpl, IsSroQ, ↓reduceIte] <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff _ _ _).2 (by simp [IsRoW])

theorem liftImpl_step_th (pk : Seed vp.params K Yt Dg MB)
    (t : (ISpec K Yt Dg MB yb Msg).Domain) :
    (liftImpl K Yt Dg MB yb Msg pk t).IsQueryBoundP (IsRightThQuery I (Shrincs.advSpec I Msg))
      (if IsThQ K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with ((_ | _) | _) | (_ | _) <;> simp only [liftImpl, IsThQ, ↓reduceIte] <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff _ _ _).2 (by simp [IsRightThQuery])

theorem eraseTh_step_sign (pk : Seed vp.params K Yt Dg MB)
    (t : (WithThSpec I (Shrincs.advSpec I Msg)).Domain) :
    (eraseThImpl I (Shrincs.advSpec I Msg) pk t).IsQueryBoundP Notions.IsSignQuery
      (if IsSignW K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with ((_ | _) | _) | _ <;> simp only [eraseThImpl, IsSignW, ↓reduceIte] <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff _ _ _).2 (by simp [Notions.IsSignQuery])

theorem eraseTh_step_ro (pk : Seed vp.params K Yt Dg MB)
    (t : (WithThSpec I (Shrincs.advSpec I Msg)).Domain) :
    (eraseThImpl I (Shrincs.advSpec I Msg) pk t).IsQueryBoundP (Shrincs.IsRoQueryS I Msg)
      (if IsRoW K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with ((_ | _) | _) | _ <;> simp only [eraseThImpl, IsRoW, ↓reduceIte] <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_query_iff _ _ _).2 (by simp [Shrincs.IsRoQueryS])

end LiftBounds

variable (K Yt Dg MB yb Msg) in
/-- The signing phase of the lifted forger, with explicit `Th_λ` queries. -/
noncomputable def liftForgeM {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (st : A.State) (S : Structure) (pk : Shrincs.PK I) :
    OracleComp (WithThSpec I (Shrincs.advSpec I Msg)) (Msg × Shrincs.Sig I) :=
  simulateQ (liftImpl K Yt Dg MB yb Msg pk.1) (A.forge st S (pk.1.k, pk.2.1, pk.2.2))

/-! ## The lifted forger -/

section Lift

variable [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] in
/-- A computation lifted from `ProbComp` makes no `H_msg^sf` query. -/
theorem isQueryBoundP_liftComp_ro {α : Type} (oa : ProbComp α) :
    (liftComp oa (Shrincs.spec I Msg)).IsQueryBoundP (Fxmss.Rom.IsRoQuery I (Shrincs.BMsg I Msg)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
    rw [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((Shrincs.spec I Msg).query (Sum.inl t)) >>=
      fun u ↦ liftComp (mx u) (Shrincs.spec I Msg)) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨by simp [Fxmss.Rom.IsRoQuery], fun u ↦ by simpa [Fxmss.Rom.IsRoQuery] using ih u⟩

/-- **The lifted forger**: an ideal forger as a forger of `idealPr` in the budgeted class of
`Complexity.theorem_4_1_full_precomp`, its oracles answered through the session seed. The
structure phase makes no oracle query (`q_{h,1} = 0`); `q_{h,2} = qh`. -/
noncomputable def lift {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    BudgetedShrincsForger I Msg enc qs 0 qh L ξ where
  State := A.State
  chooseShape := liftComp A.chooseShape (Shrincs.spec I Msg)
  forge st S pk := simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk.1)
    (liftForgeM K Yt Dg MB yb Msg A st S pk)
  signBound st S pk :=
    isQueryBoundP_simulateQ_of_step _ _ _ (eraseTh_step_sign pk.1)
      (isQueryBoundP_simulateQ_of_step _ _ _ (liftImpl_step_sign pk.1) (A.signBound _ _ _))
  roBound₁ := isQueryBoundP_liftComp_ro _
  roBound₂ st S pk :=
    isQueryBoundP_simulateQ_of_step _ _ _ (eraseTh_step_ro pk.1)
      (isQueryBoundP_simulateQ_of_step _ _ _ (liftImpl_step_ro pk.1) (A.sroBound _ _ _))
  anchors_le z hz := A.anchors_le z (by rwa [support_liftComp] at hz)
  forgeM := liftForgeM K Yt Dg MB yb Msg A
  forgeM_eq _ _ _ _ _ := rfl
  thBound st S pk :=
    isQueryBoundP_simulateQ_of_step _ _ _ (liftImpl_step_th pk.1) (A.thBound _ _ _)

end Lift

end ShrincsSecurity.Ideal



end
