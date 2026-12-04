module

public import ShrincsSecurity.Ideal.Extend.Global.Defs

/-!
# Global oracles for every function: the oracle interface and the handlers

`SHRINCS-Security-Analysis.pdf`, Assumption 4.1 and Section 6.3: every named function is one
uniformly random function, and the adversary may evaluate each of them, in both stages of
Definition 4.15, at inputs of its choice. Beyond `Ideal/Extend/Global/` this covers the keyed
functions:

* `PRF(PK.seed, SK.seed, ADRS)`: a random family indexed by the key; the forger names the key
  index `k'`, the seed `k''` and the address (`prfGSpec`);
* `PRF_msg(SK.prf, x)`: a random family indexed by the key; the forger names the key index and
  the input (whose stateful branch carries a seed of its choice) (`prfMsgXSpec`).

Both may be queried in the structure phase (before the secret keys exist) and in the signing
phase. The keyed families are sampled lazily in a `KSt` (`kAns`: the table `cacheP` is indexed by
`(key, (seed, ADRS))`, `cacheM` by `(key, input)`), with the list of keys queried. In the
signing phase of the faithful game a query at the honest key index reads the secret key's table
(`kAnsH`); the session-seed forger answers every keyed query from its own lazy tables (`kAns`).

* `A1Spec`, `A2Spec`: the oracles of the two stages.
* `a1Impl`: the structure phase on the global tables `GSt × KSt`.
* `a2Impl k kh`: the signing phase with session visible seed `k` and keyed handler `kh`; a
  seed-carrying query at `k` is a query of the session oracles (`ISpec`), at any other seed it
  reads the global tables.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

section Spec

variable {vp : ValidatedParams} (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
  (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type)

/-- `PRF(k'', k', ADRS)` for a key `k'`, a seed `k''` and an address of the forger's choice;
the query is `(k', k'', ADRS)`. -/
abbrev prfGSpec : OracleSpec (K × K × Adrs) := (K × K × Adrs) →ₒ Yt

/-- The keyed functions at keys (and, for `PRF`, seeds) of the forger's choice. -/
abbrev KQSpec := prfGSpec K Yt + prfMsgXSpec vp.params K Yt Dg MB

/-- The oracles of the structure phase: coins, the seed-carrying functions and the keyed
functions. -/
abbrev A1Spec := unifSpec + (GQSpec K Yt Dg MB yb Msg + KQSpec (vp := vp) K Yt Dg MB)

/-- The oracles of the signing phase: coins, signing, the keyed functions and the seed-carrying
functions. -/
abbrev A2Spec :=
  ((unifSpec + Notions.ShrincsScheme.signSpec Msg (Shrincs.Sig (idealPr vp.params K Yt Dg MB yb))) +
    KQSpec (vp := vp) K Yt Dg MB) + GQSpec K Yt Dg MB yb Msg

end Spec

section Predicates

variable {vp : ValidatedParams} (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
  (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type)

/-- A `Th_λ` query of the structure phase. -/
def IsA1Th : (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl (.inl _)) => True
  | _ => False

/-- An `H_msg^sl` query of the structure phase. -/
def IsA1Hsl : (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl (.inr (.inl _))) => True
  | _ => False

/-- An `H_msg^sf` query of the structure phase. -/
def IsA1Sro : (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl (.inr (.inr _))) => True
  | _ => False

/-- A `PRF` query of the structure phase. -/
def IsA1Prf : (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

/-- A `PRF_msg` query of the structure phase. -/
def IsA1PrfMsg : (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

/-- A signing query of the signing phase. -/
def IsA2Sign : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inl (.inr _)) => True
  | _ => False

/-- A stateless signing query `(M, true)` of the signing phase. -/
def IsA2SlSign : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inl (.inr (_, b))) => b = true
  | _ => False

/-- A `PRF` query (any key, any seed) of the signing phase. -/
def IsA2Prf : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | _ => False

/-- A `PRF_msg` query (any key) of the signing phase. -/
def IsA2PrfMsg : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- A `Th_λ` query (any seed) of the signing phase. -/
def IsA2Th : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- An `H_msg^sl` query (any seed) of the signing phase. -/
def IsA2Hsl : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

/-- An `H_msg^sf` query (any seed) of the signing phase. -/
def IsA2Sro : (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

instance : DecidablePred (IsA1Th K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _ | _) | (_ | _) <;> simp only [IsA1Th] <;> infer_instance
instance : DecidablePred (IsA1Hsl K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _ | _) | (_ | _) <;> simp only [IsA1Hsl] <;> infer_instance
instance : DecidablePred (IsA1Sro K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _ | _) | (_ | _) <;> simp only [IsA1Sro] <;> infer_instance
instance : DecidablePred (IsA1Prf K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _ | _) | (_ | _) <;> simp only [IsA1Prf] <;> infer_instance
instance : DecidablePred (IsA1PrfMsg K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | (_ | _ | _) | (_ | _) <;> simp only [IsA1PrfMsg] <;> infer_instance
instance : DecidablePred (IsA2Sign K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2Sign] <;> infer_instance
instance : DecidablePred (IsA2SlSign K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | ⟨_, _⟩) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2SlSign] <;>
    infer_instance
instance : DecidablePred (IsA2Prf K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2Prf] <;> infer_instance
instance : DecidablePred (IsA2PrfMsg K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2PrfMsg] <;> infer_instance
instance : DecidablePred (IsA2Th K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2Th] <;> infer_instance
instance : DecidablePred (IsA2Hsl K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2Hsl] <;> infer_instance
instance : DecidablePred (IsA2Sro K Yt Dg MB yb Msg) := fun x => by
  rcases x with ((_ | _) | (_ | _)) | (_ | _ | _) <;> simp only [IsA2Sro] <;> infer_instance

end Predicates

section Handlers

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type}
  [DecidableEq K] [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg]

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The global tables of all functions: the seed-carrying ones (`GSt`) and the keyed ones
(`KSt`). -/
abbrev ASt (K Yt Dg : Type) (MB : ℕ) (Msg : Type) :=
  GSt (vp := vp) K Yt Dg MB Msg × KSt K Yt MB

variable (K Yt Dg MB) in
/-- **The keyed families, sampled lazily**: `PRF` at `(k', k'', ADRS)` reads `cacheP` at
`(k', (k'', encA ADRS))`, `PRF_msg` at `(k', x)` reads `cacheM` at `(k', encPrfMsg x)`; every query
records its key. -/
noncomputable def kAns : (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
    StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t)
  | .inl x => StateT.mk fun s => match s.cacheP (x.1, (x.2.1, encA x.2.2)) with
    | some v => pure (v, s.recP x.1)
    | none => (fun v => (v, (s.putP (x.1, (x.2.1, encA x.2.2)) v).recP x.1)) <$> ($ᵗ Yt)
  | .inr x => StateT.mk fun s => match s.cacheM (x.1, encPrfMsg x.2) with
    | some v => pure (v, s.recM x.1)
    | none => (fun v => (v, (s.putM (x.1, encPrfMsg x.2) v).recM x.1)) <$> ($ᵗ Yt)

variable (K Yt Dg MB) in
/-- **The keyed families with the honest keys**: a query at the honest index `iP` (`iM`) reads the
secret key's table `tP` (`tM`); any other query is `kAns`. -/
noncomputable def kAnsH (iP iM : K) (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) :
    (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
      StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t)
  | .inl x => if x.1 = iP then StateT.mk fun s => pure (tP (x.2.1, encA x.2.2), s.recP x.1)
    else kAns K Yt Dg MB (.inl x)
  | .inr x => if x.1 = iM then StateT.mk fun s => pure (tM (encPrfMsg x.2), s.recM x.1)
    else kAns K Yt Dg MB (.inr x)

variable (K Yt Dg MB yb Msg) in
/-- **The oracles of the structure phase**: coins, and every function from the global tables. -/
noncomputable def a1Impl :
    QueryImpl (A1Spec K Yt Dg MB yb Msg) (StateT (ASt (vp := vp) K Yt Dg MB Msg) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl t) => StateT.mk fun σ =>
      (fun z => (z.1, (z.2, σ.2))) <$> (gAns K Yt Dg MB yb Msg t).run σ.1
  | .inr (.inr t) => StateT.mk fun σ =>
      (fun z => (z.1, (σ.1, z.2))) <$> (kAns K Yt Dg MB t).run σ.2

variable (K Yt Dg MB yb Msg) in
/-- Forward a query to the session oracles `ISpec`, keeping the tables. -/
def fwdI {σ : Type} (t : (ISpec K Yt Dg MB yb Msg).Domain) :
    StateT σ (OracleComp (ISpec K Yt Dg MB yb Msg)) ((ISpec K Yt Dg MB yb Msg).Range t) :=
  StateT.lift (liftM ((ISpec K Yt Dg MB yb Msg).query t))

variable (K Yt Dg MB yb Msg) in
/-- **The oracles of the signing phase** with session visible seed `k` and keyed handler `kh`:
coins and signing are the session's oracles; keyed queries are answered by `kh` (with the coins of
`ISpec`); a seed-carrying query at `k` is a query of the session oracle, at any other seed it
reads the global tables. -/
noncomputable def a2Impl (k : K)
    (kh : (t : (KQSpec (vp := vp) K Yt Dg MB).Domain) →
      StateT (KSt K Yt MB) ProbComp ((KQSpec (vp := vp) K Yt Dg MB).Range t)) :
    QueryImpl (A2Spec K Yt Dg MB yb Msg)
      (StateT (ASt (vp := vp) K Yt Dg MB Msg) (OracleComp (ISpec K Yt Dg MB yb Msg)))
  | .inl (.inl (.inl n)) => fwdI K Yt Dg MB yb Msg (.inl (.inl (.inl n)))
  | .inl (.inl (.inr q)) => fwdI K Yt Dg MB yb Msg (.inl (.inr q))
  | .inl (.inr t) => StateT.mk fun σ =>
      (fun z => (z.1, (σ.1, z.2))) <$>
        simulateQ (coinLift K Yt Dg MB yb Msg) ((kh t).run σ.2)
  | .inr (.inl x) =>
    if x.1 = k then fwdI K Yt Dg MB yb Msg (.inr (.inl x.2))
    else StateT.mk fun σ => (fun z => (z.1, (z.2, σ.2))) <$>
      simulateQ (coinLift K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg (.inl x)).run σ.1)
  | .inr (.inr (.inl x)) =>
    if x.1 = k then fwdI K Yt Dg MB yb Msg (.inr (.inr x.2))
    else StateT.mk fun σ => (fun z => (z.1, (z.2, σ.2))) <$>
      simulateQ (coinLift K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg (.inr (.inl x))).run σ.1)
  | .inr (.inr (.inr x)) =>
    if x.1 = k then fwdI K Yt Dg MB yb Msg (.inl (.inl (.inr x.2)))
    else StateT.mk fun σ => (fun z => (z.1, (z.2, σ.2))) <$>
      simulateQ (coinLift K Yt Dg MB yb Msg) ((gAns K Yt Dg MB yb Msg (.inr (.inr x))).run σ.1)

end Handlers

end ShrincsSecurity.Ideal

end
