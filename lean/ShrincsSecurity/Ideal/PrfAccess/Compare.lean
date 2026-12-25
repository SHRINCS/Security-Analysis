module

public import ShrincsSecurity.Ideal.PrfAccess.Flat

/-!
# The true game against the lifted game, for fixed honest indices

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, the terms `ξ/|K|` of `PRF` and `PRF_msg`, first
step: for fixed honest indices `iP, iM`, the experiment with the true keyed handler (`simXT`)
succeeds at most as often as the experiment with the lazy keyed handler (`simX`, the lifted game
of `toIdeal`), plus the probability that the lazy game queries a key at an honest index
(`exp_true_le`). The signing phases are compared by the fundamental lemma on their flattened
handlers (`Flat.lean`); the structure phase, key generation and verification are common.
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

variable {qs qh L ξ : ℕ}

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
theorem forgeWith_eq (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (h : KHandler K Yt Dg MB yb Msg) (st : A.State) (S : Structure) (pk : Shrincs.PK I) :
    forgeWith A h st S pk = Prod.fst <$> forgeSt A h st S pk := by
  simp only [forgeWith, forgeSt, StateT.run'_eq, simulateQ_map]

omit [DecidableEq Dg] in
/-- The signing phase with its keyed state, under the runtime, is a run of `big`. -/
theorem run_forgeSt (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (h : KHandler K Yt Dg MB yb Msg) (st : A.State) (S : Structure) (pk : Shrincs.PK I)
    (sk : Shrincs.SK I) (t : ℕ × List Msg) (c : RCache K Yt Dg MB yb Msg) :
    (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      ((simulateQ ((scheme I Msg enc).oracles sk) (forgeSt A h st S pk)).run t)).run c =
      (fun z : (Msg × Shrincs.Sig I) × BigSt K Yt Dg MB yb Msg =>
          (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$>
        (simulateQ (big enc sk pk.1 (h pk.1.k)) (A.forge st S (pk.1.k, pk.2.1, pk.2.2))).run
          (KSt.init K Yt MB, (t, c)) := by
  rw [forgeSt, run_big]

omit [DecidableEq Dg] in
/-- The signing phase, under the runtime, is a run of `big`. -/
theorem run_forgeWith (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    (h : KHandler K Yt Dg MB yb Msg) (st : A.State) (S : Structure) (pk : Shrincs.PK I)
    (sk : Shrincs.SK I) (t : ℕ × List Msg) (c : RCache K Yt Dg MB yb Msg) :
    (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
      ((simulateQ ((scheme I Msg enc).oracles sk) (forgeWith A h st S pk)).run t)).run c =
      (fun z : (Msg × Shrincs.Sig I) × BigSt K Yt Dg MB yb Msg =>
          ((z.1, z.2.2.1), z.2.2.2)) <$>
        (simulateQ (big enc sk pk.1 (h pk.1.k)) (A.forge st S (pk.1.k, pk.2.1, pk.2.2))).run
          (KSt.init K Yt MB, (t, c)) := by
  rw [forgeWith_eq, simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
    run_forgeSt, Functor.map_map]

omit [DecidableEq Dg] in
/-- **The true game against the lifted game, for fixed honest indices.** -/
theorem exp_true_le (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ) (iP iM : K)
    (c : RCache K Yt Dg MB yb Msg) :
    Pr{let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
        (expWith enc A fun sk => simXT K Yt Dg MB yb Msg iP iM sk.skSeed.2 sk.skPrf.2)).run c}[
        y.1 = true] ≤
      Pr{let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
        (expWith enc A fun _ => simX K Yt Dg MB yb Msg)).run c}[y.1 = true] +
      Pr{let y ← (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
        (expLogs enc A fun _ => simX K Yt Dg MB yb Msg)).run c}[
        ∃ ks, y.1 = some ks ∧ BadK iP iM ks] := by
  simp only [expWith, expLogs, simulateQ_bind, StateT.run_bind]
  refine UntilBad.prEvent_bind_le_add _ _ _ fun x => ?_
  rcases x with ⟨⟨sh, st⟩, c₁⟩
  dsimp only
  by_cases hv : sh.Valid vp.params.hsf
  · have hv' : (scheme I Msg enc).ValidShape sh := hv
    simp only [hv', not_true_eq_false, ↓reduceIte, simulateQ_bind, StateT.run_bind]
    refine UntilBad.prEvent_bind_le_add _ _ _ fun p => ?_
    rw [run_forgeWith, run_forgeWith, run_forgeSt, bind_map_left, bind_map_left, bind_map_left]
    refine (UntilBad.prEvent_bind_le_add_bad
      (agreeUntilBad_big enc p.1.2.1 p.1.1.1 iP iM p.1.2.1.skSeed.2 p.1.2.1.skPrf.2)
      (preservesInv_big_simXT enc p.1.2.1 p.1.1.1 iP iM p.1.2.1.skSeed.2 p.1.2.1.skPrf.2)
      (preservesInv_big_simX enc p.1.2.1 p.1.1.1 iP iM) _ _ _ _).trans (le_of_eq ?_)
    congr 1
    simp
  · have hv' : ¬ (scheme I Msg enc).ValidShape sh := hv
    simp [hv']

end ShrincsSecurity.Ideal

end
