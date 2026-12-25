module

public import ShrincsSecurity.Ideal.Extend.All.Forger
public import ShrincsSecurity.Ideal.Extend.Global.Game

/-!
# The faithful game of a forger with global oracles for every function

`SHRINCS-Security-Analysis.pdf`, Definition 4.15 in the classical ideal model of Assumption 4.1
(Section 6.3), for `A : IdealForgerA`: one global random function per name, sampled lazily.

* The seed-carrying functions are as in `Ideal/Extend/Global/Game.lean`: the global slices `C`,
  the `H_msg^sf` values `T` off the session seed, the session's tables the slice at the uniform
  `k` drawn at key generation (`sliceAt`), the scheme's random oracle programmed with the structure
  phase's `H_msg^sf` values at `k` (`progC`).
* The keyed families `PRF`, `PRF_msg`: lazily sampled tables indexed by the key (`KSt`). Key
  generation draws `SK.seed = (iP, tP)` and `SK.prf = (iM, tM)` uniformly after the structure
  phase; the honest rows are the families' rows at `iP`, `iM`: the structure phase's values there
  where it queried them, `tP`, `tM` elsewhere (`patchP`, `patchM`). In the signing phase a keyed
  query at the honest index reads the honest row (at any seed for `PRF`), any other keyed query the
  lazily sampled tables (`kAnsH`). The scheme's own evaluations read the same honest rows (they
  are the secret keys).

`trueSuccA A` is the success probability; the rest of the experiment is that of Definition 4.15
(`Notions.ShrincsScheme.experiment` for `Shrincs.scheme`), written as in `expWith`.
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
noncomputable local instance (priority := high) instDecEqRoInAllGame :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

/-- The honest row of the `PRF` family at index `i`: the values in `s` at `i`, `t` elsewhere. -/
def patchP (s : KSt K Yt MB) (i : K) (t : PrfTab K Yt) : PrfTab K Yt :=
  fun x => (s.cacheP (i, x)).getD (t x)

/-- The honest row of the `PRF_msg` family at index `i`: the values in `s` at `i`, `t`
elsewhere. -/
def patchM (s : KSt K Yt MB) (i : K) (t : PrfMsgTab K Yt MB) : PrfMsgTab K Yt MB :=
  fun x => (s.cacheM (i, x)).getD (t x)

/-- The experiment of Definition 4.15 after key generation, for a signing phase `F` over the
session oracles `ISpec` on the visible public key `(k, PK.sl, PK.sf)`: the queries at
`PK.seed` (`liftImpl`, `eraseThImpl`), the scheme's signing oracles, verification and freshness
(the experiment of `lift`). -/
noncomputable def tailA (F : K × Yt × Yt → OracleComp (ISpec K Yt Dg MB yb Msg)
      (Msg × Shrincs.Sig I)) (key : Shrincs.PK I × Shrincs.SK I × ℕ) :
    OracleComp (Shrincs.spec I Msg) Bool := do
  let ((m, σ), (_, log)) ←
    (simulateQ ((scheme I Msg enc).oracles key.2.1)
      (simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) key.1.1)
        (simulateQ (liftImpl K Yt Dg MB yb Msg key.1.1)
          (F (key.1.1.k, key.1.2.1, key.1.2.2))))).run (key.2.2, [])
  let ok ← (scheme I Msg enc).verify key.1 m σ
  return (ok && !(decide (m ∈ log)))

/-- The public seed with visible part `k` and tables `s`. -/
def mkSeed (k : K) (s : Slice vp.params Yt Dg MB) : Seed vp.params K Yt Dg MB := (k, s)

variable {qs qsl qh L ξ : ℕ}

/-- **The faithful game** of a forger with global oracles for every function (see the module
docstring); it returns the experiment's bit. -/
noncomputable def gameA (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) : ProbComp Bool := do
  let z ← A.stage1 K Yt Dg MB yb Msg
  have := (scheme I Msg enc).decValidShape
  if ¬ (scheme I Msg enc).ValidShape z.1.1 then return false
  else
    let skSeed ← $ᵗ (K × PrfTab K Yt)
    let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
    let k ← $ᵗ K
    let s ← sliceAt z.2.1.C k
    let skS := (skSeed.1, patchP z.2.2 skSeed.1 skSeed.2)
    let skM := (skPrf.1, patchM z.2.2 skPrf.1 skPrf.2)
    let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      (tailA enc (fun pkv => (simulateQ (a2Impl K Yt Dg MB yb Msg pkv.1
          (kAnsH K Yt Dg MB skS.1 skM.1 skS.2 skM.2)) (A.forge z.1.2 z.1.1 pkv)).run' z.2)
        (keyOf z.1.1 skS skM (mkSeed k s)))).run (progC z.2.1.T (mkSeed k s))
    return y.1

/-- **`Succ` of a forger with global oracles for every function** in the faithful game. -/
noncomputable def trueSuccA (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) : ℝ≥0∞ :=
  Pr{let b ← gameA enc A}[b = true]

/-- The experiment of Definition 4.15 for a lifted ideal forger, split after the structure
phase. -/
theorem experiment_lift_eq [Fintype Msg] [Nontrivial Msg]
    (B : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.ShrincsScheme.experiment (scheme I Msg enc) (lift enc B).toShrincsAdversary =
      liftComp B.chooseShape (Shrincs.spec I Msg) >>= fun x =>
        have := (scheme I Msg enc).decValidShape
        if ¬ (scheme I Msg enc).ValidShape x.1 then return false
        else (scheme I Msg enc).keygen x.1 >>= tailA enc (B.forge x.2 x.1) := rfl

end ShrincsSecurity.Ideal

end
