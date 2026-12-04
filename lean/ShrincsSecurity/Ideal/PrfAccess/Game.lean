module

public import ShrincsSecurity.Ideal.PrfAccess.Forger

/-!
# The true ideal game of a forger with keyed access

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 (SHRINCS EU-CMA) in the classical ideal model of
Assumption 4.1, for a forger that may evaluate `PRF` and `PRF_msg` at keys of its choice
(`IdealForgerX`). In the true game the keyed functions are random function families whose row at
the honest key is the honest table: a query `PRF(k', ADRS)` reads `SK.seed`'s table if `k'` is the
honest index and an independent lazily sampled table otherwise; likewise for `PRF_msg` and
`SK.prf`.

* `simXT iP iM tP tM`: the keyed handler of the true game with honest indices `iP, iM` and honest
  tables `tP, tM`. Off the honest indices it is the handler `simX` of `toIdeal`.
* `expWith A H`: the experiment of Definition 4.15 (`Notions.ShrincsScheme.experiment` for
  `Shrincs.scheme`, copied verbatim) with the forger's keyed queries answered by `H sk` (the
  handler may read the secret key). `expWith A (fun _ => simX)` *is* the experiment of
  `lift enc A.toIdeal` (`expWith_simX`).
* `trueSucc A`: the true game, with the honest indices drawn uniformly and independently of
  everything else. `trueSuccSk` (`Ideal/PrfAccess.lean`) takes them from the keys
  (`SK.seed = (index, table)`); the two games coincide (`trueSuccSk_eq`) because the scheme never
  reads the index components.
* `expLogs A H`: the same experiment returning the keys queried by the forger, for the bad event.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The handler families of the forger's oracles: `ISpecX` in terms of `ISpec`, on the keyed
state, given the visible part `k` of the session seed. -/
abbrev KHandler (K Yt Dg : Type) (MB : ℕ) [Inhabited Yt] [Inhabited Dg]
    (yb : Yt → Bytes vp.params.slParams.n) (Msg : Type) : Type :=
  K → QueryImpl (ISpecX K Yt Dg MB yb Msg)
    (StateT (KSt K Yt MB) (OracleComp (ISpec K Yt Dg MB yb Msg)))

variable (K Yt Dg MB yb Msg) in
/-- **The keyed handler of the true game**: a query at the honest index reads the honest table,
any other query the lazily sampled table of `simX`. Every query records its key. -/
noncomputable def simXT (iP iM : K) (tP : PrfTab K Yt) (tM : PrfMsgTab K Yt MB) :
    KHandler K Yt Dg MB yb Msg := fun k t => match t with
  | .inl t => simX K Yt Dg MB yb Msg k (.inl t)
  | .inr (.inl x) =>
    if x.1 = iP then StateT.mk fun s => pure (tP (k, encA x.2), s.recP x.1)
    else simX K Yt Dg MB yb Msg k (.inr (.inl x))
  | .inr (.inr x) =>
    if x.1 = iM then StateT.mk fun s => pure (tM (encPrfMsg x.2), s.recM x.1)
    else simX K Yt Dg MB yb Msg k (.inr (.inr x))

variable {qs qh L ξ : ℕ}

/-- The signing phase of a forger with keyed access, its keyed queries answered by `h`, run
from the empty keyed state; the final keyed state is returned. -/
noncomputable def forgeSt (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (h : KHandler K Yt Dg MB yb Msg) (st : A.State) (S : Structure) (pk : Shrincs.PK I) :
    OracleComp (Shrincs.advSpec I Msg) ((Msg × Shrincs.Sig I) × KSt K Yt MB) :=
  simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk.1)
    (simulateQ (liftImpl K Yt Dg MB yb Msg pk.1)
      ((simulateQ (h pk.1.k) (A.forge st S (pk.1.k, pk.2.1, pk.2.2))).run (KSt.init K Yt MB)))

/-- The signing phase of a forger with keyed access, its keyed queries answered by `h`. -/
noncomputable def forgeWith (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (h : KHandler K Yt Dg MB yb Msg) (st : A.State) (S : Structure) (pk : Shrincs.PK I) :
    OracleComp (Shrincs.advSpec I Msg) (Msg × Shrincs.Sig I) :=
  simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk.1)
    (simulateQ (liftImpl K Yt Dg MB yb Msg pk.1)
      ((simulateQ (h pk.1.k) (A.forge st S (pk.1.k, pk.2.1, pk.2.2))).run' (KSt.init K Yt MB)))

/-- **The experiment of Definition 4.15** for a forger with keyed access, its keyed queries
answered by `H sk` (`Notions.ShrincsScheme.experiment` for `Shrincs.scheme`, verbatim). -/
noncomputable def expWith (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (H : Shrincs.SK I → KHandler K Yt Dg MB yb Msg) : OracleComp (Shrincs.spec I Msg) Bool := do
  let (sh, st) ← liftComp A.chooseShape (Shrincs.spec I Msg)
  have := (scheme I Msg enc).decValidShape
  if ¬ (scheme I Msg enc).ValidShape sh then return false
  else
    let (pk, sk, s₀) ← (scheme I Msg enc).keygen sh
    let ((m, σ), (_, log)) ←
      (simulateQ ((scheme I Msg enc).oracles sk) (forgeWith A (H sk) st sh pk)).run (s₀, [])
    let ok ← (scheme I Msg enc).verify pk m σ
    return (ok && !(decide (m ∈ log)))

/-- The experiment returning the keyed state of the signing phase (`none` for an invalid
structure), with the secret key. -/
noncomputable def expLogs (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (H : Shrincs.SK I → KHandler K Yt Dg MB yb Msg) :
    OracleComp (Shrincs.spec I Msg) (Option (KSt K Yt MB)) := do
  let (sh, st) ← liftComp A.chooseShape (Shrincs.spec I Msg)
  have := (scheme I Msg enc).decValidShape
  if ¬ (scheme I Msg enc).ValidShape sh then return none
  else
    let (pk, sk, s₀) ← (scheme I Msg enc).keygen sh
    let ((_, ks), _) ←
      (simulateQ ((scheme I Msg enc).oracles sk) (forgeSt A (H sk) st sh pk)).run (s₀, [])
    return some ks

/-- The experiment of the lifted `toIdeal A` is `expWith A` with the handler `simX`. -/
theorem experiment_lift_toIdeal (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.ShrincsScheme.experiment (scheme I Msg enc)
        (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary =
      expWith enc A (fun _ => simX K Yt Dg MB yb Msg) := rfl

/-- **The true ideal game** of a forger with keyed access: `Succ` in the experiment of
Definition 4.15 where the forger's `PRF` (`PRF_msg`) queries at the honest index read `SK.seed`'s
(`SK.prf`'s) table and at every other key an independent random table; the honest indices are
uniform and independent of everything else. -/
noncomputable def trueSucc (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) : ℝ≥0∞ :=
  (Shrincs.runtime I Msg).evalDist
    (do
      let iP ← (liftM ($ᵗ K : ProbComp K) : OracleComp (Shrincs.spec I Msg) K)
      let iM ← (liftM ($ᵗ K : ProbComp K) : OracleComp (Shrincs.spec I Msg) K)
      expWith enc A fun sk => simXT K Yt Dg MB yb Msg iP iM sk.skSeed.2 sk.skPrf.2) {true}

end ShrincsSecurity.Ideal

end
