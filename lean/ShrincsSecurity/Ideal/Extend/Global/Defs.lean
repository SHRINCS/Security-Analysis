module

public import ShrincsSecurity.Ideal.PrfAccess.Game

/-!
# Global oracles: the oracle interface and the global tables

`SHRINCS-Security-Analysis.pdf`, Assumption 4.1 and Section 6.3 (classical ideal model): every
named function is one uniformly random function. The functions whose input carries `PK.seed`
(`Th_λ`, including `H_grind`, `H_msg^sl` and `H_msg^sf`) are random functions of the seed as well,
and an adversary may evaluate them at any seed, in both stages of Definition 4.15: in the
structure phase (before key generation) and in the signing phase.

In the seed embedding (`Ideal/Primitives.lean`) the public seed is `PK.seed = (k, s)` with `k`
the visible part (the paper's `n`-byte seed) and `s : Slice` the tables of `Th`, `H_grind` and
`H_msg^sl` at that seed. One global random function per name is therefore one uniformly random
map `k ↦ Slice` (the global `Th`, `H_grind`, `H_msg^sl`) together with one uniformly random
`H_msg^sf` on `(k, R, PK.sf, idx, M̃)`; the session's tables are their values at the session's
visible part `k`.

This file fixes

* the forger's oracles at a seed of its choice: `gThSpec` (every member of `Th_λ`, `H_grind`
  included), `gHslSpec` (`H_msg^sl`), `gSroSpec` (`H_msg^sf`), joined as `GQSpec`;
* the oracle sets of the two stages: `G1Spec` (coins and `GQSpec`) and `G2Spec` (coins, signing,
  `PRF` and `PRF_msg` at keys of the forger's choice as in `IdealForgerX`, and `GQSpec`);
* the global tables `GSt`, sampled lazily (`gAns`): the slices `C k'` and the `H_msg^sf` values
  `T (k', x)`, with the list `log` of the seeds queried so far;
* `g1Impl`, the structure phase's oracles: the global tables, sampled lazily;
* `gImpl k`, the signing phase's oracles when the session's visible part is `k`: a query at `k`
  is a query of the session oracles (`ISpecX`), a query at any other seed reads the global
  tables.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

/-! ## Slices -/

section Slice

variable (P : Params) (K Yt Dg : Type) (MB : ℕ)

/-- The tables of `Th`, `H_grind` and `H_msg^sl` at one seed; `Seed = K × Slice`. -/
abbrev Slice : Type := ThTab P Yt × GrTab P Yt Dg × HslTab P Yt MB

variable {P K Yt Dg MB}

set_option synthInstance.maxSize 1024 in
noncomputable instance [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg]
    [DecidableEq Dg] : SampleableType (Slice P Yt Dg MB) := by
  unfold Slice; infer_instance

end Slice

/-! ## The oracle interface -/

section Spec

variable {vp : ValidatedParams} (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
  (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- `Th_λ` (any member, `H_grind` included) at a seed `k'` of the forger's choice. -/
abbrev gThSpec : OracleSpec (K × Slhdsa.ThQuery I) := (K × Slhdsa.ThQuery I) →ₒ Yt

/-- `H_msg^sl(R, k', PK.sl, M)` at a seed `k'` of the forger's choice. -/
abbrev gHslSpec : OracleSpec (K × (Yt × Yt × List Byte)) :=
  (K × (Yt × Yt × List Byte)) →ₒ Bytes vp.params.slParams.m

/-- `H_msg^sf(R, k', PK.sf, idx, M̃)` at a seed `k'` of the forger's choice. -/
abbrev gSroSpec : OracleSpec (K × SRoIn Yt Msg) := (K × SRoIn Yt Msg) →ₒ Dg

/-- The seed-carrying functions at a seed of the forger's choice. -/
abbrev GQSpec := gThSpec K Yt Dg MB yb + (gHslSpec (vp := vp) K Yt + gSroSpec K Yt Dg Msg)

/-- The oracles of the structure phase: private coins and the seed-carrying functions. -/
abbrev G1Spec := unifSpec + GQSpec K Yt Dg MB yb Msg

/-- The oracles of the signing phase: private coins, signing, `PRF` and `PRF_msg` at keys of the
forger's choice (at the session seed, as in `IdealForgerX`), and the seed-carrying functions. -/
abbrev G2Spec :=
  ((unifSpec + Notions.ShrincsScheme.signSpec Msg (Shrincs.Sig I)) +
    (prfXSpec K Yt + prfMsgXSpec vp.params K Yt Dg MB)) + GQSpec K Yt Dg MB yb Msg

end Spec

section Predicates

variable {vp : ValidatedParams} (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
  (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type)

/-- A `Th_λ` query of the structure phase. -/
def IsG1Th : (G1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- An `H_msg^sl` query of the structure phase. -/
def IsG1Hsl : (G1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

/-- An `H_msg^sf` query of the structure phase. -/
def IsG1Sro : (G1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

/-- A signing query of the signing phase. -/
def IsG2Sign : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inl (.inr _)) => True
  | _ => False

/-- A stateless signing query `(M, true)` of the signing phase. -/
def IsG2SlSign : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inl (.inr (_, b))) => b = true
  | _ => False

/-- A keyed `PRF` query of the signing phase. -/
def IsG2Prf : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | _ => False

/-- A keyed `PRF_msg` query of the signing phase. -/
def IsG2PrfMsg : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- A `Th_λ` query (at any seed) of the signing phase. -/
def IsG2Th : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- An `H_msg^sl` query (at any seed) of the signing phase. -/
def IsG2Hsl : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

/-- An `H_msg^sf` query (at any seed) of the signing phase. -/
def IsG2Sro : (G2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

instance : DecidablePred (IsG1Th K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | _ | _ | _ <;> simp only [IsG1Th] <;> infer_instance
instance : DecidablePred (IsG1Hsl K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | _ | _ | _ <;> simp only [IsG1Hsl] <;> infer_instance
instance : DecidablePred (IsG1Sro K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | _ | _ | _ <;> simp only [IsG1Sro] <;> infer_instance
instance : DecidablePred (IsG2Sign K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2Sign] <;> infer_instance
instance : DecidablePred (IsG2SlSign K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | ⟨_, _⟩) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2SlSign] <;>
    infer_instance
instance : DecidablePred (IsG2Prf K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2Prf] <;> infer_instance
instance : DecidablePred (IsG2PrfMsg K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2PrfMsg] <;> infer_instance
instance : DecidablePred (IsG2Th K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2Th] <;> infer_instance
instance : DecidablePred (IsG2Hsl K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2Hsl] <;> infer_instance
instance : DecidablePred (IsG2Sro K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsG2Sro] <;> infer_instance

end Predicates

/-! ## The global tables -/

section Tables

variable {vp : ValidatedParams} (K Yt Dg : Type) (MB : ℕ) (Msg : Type)

/-- **The global tables**, sampled lazily: the slice `C k'` of `Th`, `H_grind`, `H_msg^sl` at
each seed queried so far, the values `T (k', x)` of `H_msg^sf` queried so far, and the list `log`
of the seeds of all queries so far. -/
structure GSt where
  /-- The slices of `Th`, `H_grind` and `H_msg^sl`. -/
  C : K → Option (Slice vp.params Yt Dg MB)
  /-- The values of `H_msg^sf`. -/
  T : K × SRoIn Yt Msg → Option Dg
  /-- The seeds of the queries so far. -/
  log : List K

/-- The empty tables. -/
def GSt.init : GSt (vp := vp) K Yt Dg MB Msg := ⟨fun _ => none, fun _ => none, []⟩

variable {K Yt Dg MB Msg}

/-- Record a query at seed `k'`. -/
def GSt.note (σ : GSt (vp := vp) K Yt Dg MB Msg) (k' : K) : GSt (vp := vp) K Yt Dg MB Msg :=
  ⟨σ.C, σ.T, σ.log ++ [k']⟩

variable [DecidableEq K] [DecidableEq Yt] [DecidableEq Msg]

/-- Store the slice `s` at seed `k'`. -/
def GSt.putC (σ : GSt (vp := vp) K Yt Dg MB Msg) (k' : K) (s : Slice vp.params Yt Dg MB) :
    GSt (vp := vp) K Yt Dg MB Msg :=
  ⟨Function.update σ.C k' (some s), σ.T, σ.log⟩

set_option synthInstance.maxSize 1024 in
/-- Store the `H_msg^sf` value `v` at `(k', x)`. -/
def GSt.putT (σ : GSt (vp := vp) K Yt Dg MB Msg) (y : K × SRoIn Yt Msg) (v : Dg) :
    GSt (vp := vp) K Yt Dg MB Msg :=
  ⟨σ.C, Function.update σ.T y (some v), σ.log⟩

end Tables

section Answers

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}
  [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg]

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The slice at seed `k'`, sampled on first use. -/
noncomputable def getSlice (k' : K) :
    StateT (GSt (vp := vp) K Yt Dg MB Msg) ProbComp (Slice vp.params Yt Dg MB) :=
  StateT.mk fun σ => match σ.C k' with
    | some s => pure (s, σ)
    | none => (fun s => (s, σ.putC k' s)) <$> ($ᵗ (Slice vp.params Yt Dg MB))

variable (K Yt Dg MB yb Msg) in
/-- **The seed-carrying functions at a seed of the forger's choice**, answered from the global
tables: `Th_λ` and `H_msg^sl` at `k'` read the slice at `k'` (with `H_grind` through the patch of
`idealPr`, as at the session seed), `H_msg^sf` reads `T`. Every query records its seed. -/
noncomputable def gAns : (t : (GQSpec K Yt Dg MB yb Msg).Domain) →
    StateT (GSt (vp := vp) K Yt Dg MB Msg) ProbComp ((GQSpec K Yt Dg MB yb Msg).Range t)
  | .inl x => StateT.mk fun σ =>
      (fun z => (Slhdsa.thRealImpl I ((x.1, z.1) : Seed vp.params K Yt Dg MB) x.2,
        z.2.note x.1)) <$> (getSlice x.1).run σ
  | .inr (.inl x) => StateT.mk fun σ =>
      (fun z => ((I).HmsgSl x.2.1 ((x.1, z.1) : Seed vp.params K Yt Dg MB) x.2.2.1 x.2.2.2,
        z.2.note x.1)) <$> (getSlice x.1).run σ
  | .inr (.inr x) => StateT.mk fun σ => match σ.T x with
    | some v => pure (v, σ.note x.1)
    | none => (fun v => (v, (σ.putT x v).note x.1)) <$> ($ᵗ Dg)

variable (K Yt Dg MB yb Msg) in
/-- **The oracles of the structure phase**: private coins, and the seed-carrying functions from
the global tables (`gAns`). -/
noncomputable def g1Impl :
    QueryImpl (G1Spec K Yt Dg MB yb Msg) (StateT (GSt (vp := vp) K Yt Dg MB Msg) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr t => gAns K Yt Dg MB yb Msg t

variable (K Yt Dg MB yb Msg) in
/-- The private coins of `ISpecX`. -/
def coinLiftX : QueryImpl unifSpec (OracleComp (ISpecX K Yt Dg MB yb Msg)) := fun n =>
  liftM ((ISpecX K Yt Dg MB yb Msg).query (.inl (.inl (.inl (.inl n)))))

variable (K Yt Dg MB yb Msg) in
/-- Forward a query to the session oracles `ISpecX`, keeping the global tables. -/
def fwdX {σ : Type} (t : (ISpecX K Yt Dg MB yb Msg).Domain) :
    StateT σ (OracleComp (ISpecX K Yt Dg MB yb Msg)) ((ISpecX K Yt Dg MB yb Msg).Range t) :=
  StateT.lift (liftM ((ISpecX K Yt Dg MB yb Msg).query t))

variable (K Yt Dg MB yb Msg) in
/-- A seed-carrying query answered from the global tables with the coins of `ISpecX`. -/
noncomputable def offX (t : (GQSpec K Yt Dg MB yb Msg).Domain) :
    StateT (GSt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpecX K Yt Dg MB yb Msg))
      ((GQSpec K Yt Dg MB yb Msg).Range t) :=
  StateT.mk fun σ => simulateQ (coinLiftX K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg t).run σ)

variable (K Yt Dg MB yb Msg) in
/-- **The oracles of the signing phase** when the session's visible seed is `k`. Coins, signing,
`PRF` and `PRF_msg` are the session's oracles (`ISpecX`). A seed-carrying query at `k` is a query
of the session oracle of that function (`Th_λ`, `H_msg^sl` at `PK.seed`; `H_msg^sf` at
`PK.seed`, i.e. the scheme's random oracle); at any other seed it reads the global tables
(`gAns`). -/
noncomputable def gImpl (k : K) :
    QueryImpl (G2Spec K Yt Dg MB yb Msg)
      (StateT (GSt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpecX K Yt Dg MB yb Msg)))
  | .inl (.inl (.inl n)) => fwdX K Yt Dg MB yb Msg (.inl (.inl (.inl (.inl n))))
  | .inl (.inl (.inr q)) => fwdX K Yt Dg MB yb Msg (.inl (.inl (.inr q)))
  | .inl (.inr (.inl x)) => fwdX K Yt Dg MB yb Msg (.inr (.inl x))
  | .inl (.inr (.inr x)) => fwdX K Yt Dg MB yb Msg (.inr (.inr x))
  | .inr (.inl x) =>
    if x.1 = k then fwdX K Yt Dg MB yb Msg (.inl (.inr (.inl x.2)))
    else offX K Yt Dg MB yb Msg (.inl x)
  | .inr (.inr (.inl x)) =>
    if x.1 = k then fwdX K Yt Dg MB yb Msg (.inl (.inr (.inr x.2)))
    else offX K Yt Dg MB yb Msg (.inr (.inl x))
  | .inr (.inr (.inr x)) =>
    if x.1 = k then fwdX K Yt Dg MB yb Msg (.inl (.inl (.inl (.inr x.2))))
    else offX K Yt Dg MB yb Msg (.inr (.inr x))

end Answers

end ShrincsSecurity.Ideal

end
