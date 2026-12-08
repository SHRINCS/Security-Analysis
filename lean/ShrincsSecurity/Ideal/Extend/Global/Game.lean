module

public import ShrincsSecurity.Ideal.Extend.Global.Forger

/-!
# The faithful game of a forger with global oracles

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 (SHRINCS EU-CMA) in the classical ideal model of
Assumption 4.1 (Section 6.3), for a forger with global oracles (`IdealForgerG`): one global
random function per name, the session's tables being its values at the session's visible seed
`k`, which key generation samples uniformly after the structure phase.

The global functions are sampled lazily, which is their law as uniformly random functions:

* `Th`, `H_grind`, `H_msg^sl`: the global map `k' ↦ Slice`, held in `GSt.C`. The structure
  phase reads it through `g1Impl`. Key generation draws `k` uniformly and takes the session's
  tables `s` to be the global slice at `k` (`C k` if the structure phase sampled it, a fresh
  uniform slice otherwise): `PK.seed = (k, s)`.
* `H_msg^sf`: the global function on `(k', R, PK.sf, idx, M̃)`. Its values at seeds `k' ≠ k` are
  held in `GSt.T`; its values at the session seed are the scheme's random oracle (the
  `H_msg^sf` of `idealPr`, keyed by `PK.seed`), whose cache starts with the structure phase's
  values at `k` (`progC`), so that both phases see one function.
* The signing phase reads the session oracles at `k` and the global tables elsewhere (`gImpl`,
  the handler of `IdealForgerG.toXS`). The scheme's own evaluations (signing, verification) read
  the session tables and the scheme's random oracle, i.e. the global functions at `k`.
* `PRF`, `PRF_msg` at keys of the forger's choice are as in `trueSuccSk` (`simXT` with the honest
  indices and tables of the secret keys).

`trueSuccG A` is the success probability. The rest of the experiment (structure validity,
`SK.seed`, `SK.prf`, `PK.sl`, `PK.sf`, the signing oracle with its message log, verification and
freshness) is that of Definition 4.15 (`Notions.ShrincsScheme.experiment` for `Shrincs.scheme`),
written as in `expWith`.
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

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

/-- The scheme's random-oracle cache at the session seed `pk`, programmed with the values `T` of
the global `H_msg^sf` at the visible part of `pk`. -/
def progC (T : K × SRoIn Yt Msg → Option Dg) (pk : Seed vp.params K Yt Dg MB) :
    RCache K Yt Dg MB yb Msg :=
  .ofFn fun y : Fxmss.Rom.RoIn I (BMsg I Msg) =>
    if y.2.1 = pk then T (pk.k, (y.1, y.2.2)) else none

/-- The keys of Algorithm 1 for `SK.seed`, `SK.prf` and `PK.seed` (`Shrincs.keygen` after its
three draws). -/
noncomputable def keyOf (sh : Structure) (skSeed : K × PrfTab K Yt) (skPrf : K × PrfMsgTab K Yt MB)
    (pk : Seed vp.params K Yt Dg MB) : Shrincs.PK I × Shrincs.SK I × ℕ :=
  ((pk, Stateless.root I skSeed pk,
      Fxmss.Rom.pkSfOf I sh pk (Scheme.Fxmss.prfSecret I pk skSeed sh)),
    ⟨sh, skSeed, skPrf, pk, Stateless.root I skSeed pk,
      Fxmss.Rom.pkSfOf I sh pk (Scheme.Fxmss.prfSecret I pk skSeed sh)⟩, 0)

/-- The keyed handler of the true game: honest indices and tables of the secret keys. -/
noncomputable abbrev hSk (sk : Shrincs.SK I) : KHandler K Yt Dg MB yb Msg :=
  simXT K Yt Dg MB yb Msg sk.skSeed.1 sk.skPrf.1 sk.skSeed.2 sk.skPrf.2

/-- The experiment of Definition 4.15 after key generation, for a signing phase `F` over the
session oracles `ISpecX` on the visible public key `(k, PK.sl, PK.sf)`: the forger's keyed
queries through the true keyed handler, its other queries at `PK.seed` (`liftImpl`,
`eraseThImpl`), the scheme's signing oracles, verification and freshness (as in `expWith`). -/
noncomputable def tailP (F : K × Yt × Yt → OracleComp (ISpecX K Yt Dg MB yb Msg)
      (Msg × Shrincs.Sig I)) (key : Shrincs.PK I × Shrincs.SK I × ℕ) :
    OracleComp (Shrincs.spec I Msg) Bool := do
  let ((m, σ), (_, log)) ←
    (simulateQ ((scheme I Msg enc).oracles key.2.1)
      (simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) key.1.1)
        (simulateQ (liftImpl K Yt Dg MB yb Msg key.1.1)
          ((simulateQ (hSk key.2.1 key.1.1.k) (F (key.1.1.k, key.1.2.1, key.1.2.2))).run'
            (KSt.init K Yt MB))))).run (key.2.2, [])
  let ok ← (scheme I Msg enc).verify key.1 m σ
  return (ok && !(decide (m ∈ log)))

/-- The experiment of Definition 4.15 after key generation for a session-seed forger (`expWith`
from its signing phase on). -/
noncomputable def tailW {qs qh L ξ : ℕ} (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (st : A.State) (sh : Structure) (key : Shrincs.PK I × Shrincs.SK I × ℕ) :
    OracleComp (Shrincs.spec I Msg) Bool :=
  tailP enc (A.forge st sh) key

/-- The session's slice at `k`: the global slice if the structure phase sampled it, a fresh
uniform slice otherwise. -/
noncomputable def sliceAt (C : K → Option (Slice vp.params Yt Dg MB)) (k : K) :
    ProbComp (Slice vp.params Yt Dg MB) :=
  match C k with
  | some s => pure s
  | none => $ᵗ (Slice vp.params Yt Dg MB)

variable {qs qsl qh L ξ : ℕ}

/-- **The faithful game** of a forger with global oracles (see the module docstring); it returns
the experiment's bit. -/
noncomputable def gameG (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) : ProbComp Bool := do
  let z ← A.stage1 K Yt Dg MB yb Msg
  have := (scheme I Msg enc).decValidShape
  if ¬ (scheme I Msg enc).ValidShape z.1.1 then return false
  else
    let skSeed ← $ᵗ (K × PrfTab K Yt)
    let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
    let k ← $ᵗ K
    let s ← sliceAt z.2.C k
    let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      (tailP enc (fun pkv => (simulateQ (gImpl K Yt Dg MB yb Msg pkv.1)
          (A.forge z.1.2 z.1.1 pkv)).run' z.2)
        (keyOf z.1.1 skSeed skPrf (k, s)))).run (progC z.2.T (k, s))
    return y.1

/-- **`Succ` of a forger with global oracles** in the faithful game. -/
noncomputable def trueSuccG (A : IdealForgerG K Yt Dg MB yb Msg qs qsl qh L ξ) : ℝ≥0∞ :=
  Pr{let b ← gameG enc A}[b = true]

end ShrincsSecurity.Ideal

end
