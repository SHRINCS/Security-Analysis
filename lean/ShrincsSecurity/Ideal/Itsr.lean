module

public import ShrincsSecurity.Ideal.ItsrSim
public import ShrincsSecurity.Ideal.ItsrLazy
public import ShrincsSecurity.Ideal.ItsrMap
public import ShrincsSecurity.Concrete.Conventions

/-!
# The ITSR term in the classical ideal model

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1 (the term `Succ^{itsr}_{H_msg^sl, q_s}(B_itsr)`),
Section 6.3 (the classical ideal model) and Table 6 (the itsr row, Theorem F.1 with Remark F.1);
`ITSR-Classical.pdf`, Theorem 2.

At the ideal bundle the function `H_msg^sl` is the table `pk.hsl` of the public seed, which
`Slhdsa.B_itsr` samples itself. We build an ITSR adversary `itsrAdv A` against the random-oracle
game of `ShrincsSecurity.ITSR.Game` (keys `R`, messages `(PK.sl, M)` encoded as in the table,
digests `Digest = (BottomPosition, Fin k → Fin 2^a)`) that runs the simulated forger `advO`
(`Ideal/ItsrSim.lean`) and answers

* the forger's `H_msg^sl` query `x` by a direct query of `G = MAP ∘ H` and the slack bits
  `F x` of its own uniform table (`slMapEquiv`, Remark F.1: `Bytes m ≃ Digest × Fin 2^s`);
* a stateless signing query on `M` like the post-PRF signing oracle (`optRand` cache), with the
  randomizer and digest of a fresh pair drawn by the ITSR challenge oracle on `(PK.sl, M)`.

It makes at most `ξ` direct queries and at most `q_s` challenge queries. The success of `B_itsr`
is at most that of `itsrAdv A` (`itsrSucc_le_advantage`): the uniform table `pk.hsl` splits into
the uniform digest table `G` and the uniform slack table `F`, the seed elsewhere is only read
through its other tables (`advRun_eq`), and the lazy random oracle of the game is the eager table
`G` (`advantage_eq_eager`). Theorem 2 then bounds the term (`itsr_lift_le`).

**Message lengths.** The table reads messages through the injective encoding `encL MB` of lists of
at most `MB` bytes. The bound assumes that every stateless message `M' = slMsg PK.sf M` has at most
`MB` bytes (`hMB`); otherwise two long messages would share one table entry, and the ITSR
freshness condition `(R*, M*) ∉ Q` would not transfer.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity Slhdsa
open SLHDSA (Bytes Byte)
open SLHDSA.Security (BottomPosition)
open Fxmss.Rom (Setup)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The ITSR digest space of SHRINCS-sl. -/
local notation "Dgt" =>
  ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a)

/-! ## The experiment of `B_itsr` -/

section Unfold

variable {vp' : ValidatedParams} (pr : Primitives vp'.params)

/-- The ITSR output of `B_itsr` on the forger's output. -/
def itsrPoint [Inhabited pr.Y] (pk : pr.PkSeed) (pkSl : pr.Y) :
    Option (List Byte × Stateless.Sig pr) → pr.Y × (pr.PkSeed × pr.Y × List Byte)
  | none => (default, (pk, pkSl, []))
  | some (msg, sig) => (sig.randomness, (pk, pkSl, msg))

/-- **The ITSR experiment of `B_itsr`, unfolded** (the first step of `Slhdsa.pr_EvItsr_le`): the
challenge oracle is the post-PRF signing oracle `slSignImpl`, whose fresh randomizers are the
challenge keys. -/
theorem itsrExperiment_B_itsr_eq [h₁ : DecidableEq pr.Y] [h₂ : SampleableType pr.Y]
    [h₃ : Inhabited pr.Y] [h₄ : DecidableEq pr.PkSeed] [h₅ : SampleableType pr.PkSeed] {D E : Type} {qs : ℕ}
    (sfStage : SfStage1 pr D E) (adv : PostPrfAdv pr D E qs) :
    Notions.itsrExperiment (slHmsg pr) (slMap vp') (B_itsr pr sfStage adv) =
      (do
        let pk ← $ᵗ pr.PkSeed
        let d ← sfStage.g₁
        let u ← $ᵗ (SlSecAdrs vp' → pr.Y)
        let r ← runPostPrf pr adv d (sfStage.sfDet d pk) pk (slRootDet pr pk u)
          (slSignDet pr pk (slRootDet pr pk u) u)
        return decide (Notions.ITSRWins (slHmsg pr) (slMap vp') r.2.itLog
          (itsrPoint pr pk (slRootDet pr pk u) r.1))) := by
  unfold Notions.itsrExperiment
  simp only [B_itsr]
  rw [show Notions.itsrOracles (slHmsg pr) (slMap vp') =
      Fxmss.unifFwd _ + Notions.itsrOracle (slHmsg pr) (slMap vp') from rfl]
  rw [Fxmss.simulateQ_add_liftM_bind_run, bind_assoc]
  refine bind_congr fun pk => ?_
  rw [Fxmss.simulateQ_add_liftM_bind_run, bind_assoc]
  refine bind_congr fun d => ?_
  rw [Fxmss.simulateQ_add_liftM_bind_run, bind_assoc]
  refine bind_congr fun u => ?_
  rw [← show Notions.itsrOracles (slHmsg pr) (slMap vp') =
      Fxmss.unifFwd _ + Notions.itsrOracle (slHmsg pr) (slMap vp') from rfl]
  have hsim := simulateQ_itsrOracles_slToItsr pr pk (slRootDet pr pk u)
    (slSignDet pr pk (slRootDet pr pk u) u) (adv.run d (sfStage.sfDet d pk) pk (slRootDet pr pk u))
    (SlSignSt.init pr)
  simp only [SlSignSt.init] at hsim
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine Eq.trans (b := ((fun r => (r.1.1, r.2)) <$>
      (simulateQ (Notions.itsrOracles (slHmsg pr) (slMap vp'))
        ((simulateQ (slToItsrImpl pr pk (slRootDet pr pk u)
          (slSignDet pr pk (slRootDet pr pk u) u))
          (adv.run d (sfStage.sfDet d pk) pk (slRootDet pr pk u))).run ∅)).run []) >>= fun y =>
      pure (decide (Notions.ITSRWins (slHmsg pr) (slMap vp') y.2
        (itsrPoint pr pk (slRootDet pr pk u) y.1)))) ?_ ?_
  · simp only [bind_map_left]
    refine bind_congr fun z => ?_
    rcases z with ⟨⟨_ | ⟨msg, sig⟩, c⟩, Q⟩ <;> simp only [itsrPoint, simulateQ_pure,
      StateT.run_pure, pure_bind] <;> exact congrArg pure (decide_eq_decide.mpr Iff.rfl)
  · rw [hsim]
    simp only [runPostPrf, SlSignSt.init, bind_map_left]

/-- `slSignImpl` on a coin query (as `Slhdsa.PostPrf`, where the equation is private). -/
theorem itsr_slSignImpl_run_inl [hY : DecidableEq pr.Y] [hS : SampleableType pr.Y] (pk : pr.PkSeed)
    (pkSl : pr.Y) (signFn : List Byte → pr.Y → Stateless.Sig pr) (n : ℕ) (s : SlSignSt pr) :
    (slSignImpl pr pk pkSl signFn (.inl n)).run s =
      (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  change (StateT.lift (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n))).run s = _
  rw [StateT.run_lift]
  rfl

/-- `slSignImpl` on a signing query (as `Slhdsa.PostPrf`, where the equation is private). -/
theorem itsr_slSignImpl_run_inr [hY : DecidableEq pr.Y] [hS : SampleableType pr.Y] (pk : pr.PkSeed)
    (pkSl : pr.Y) (signFn : List Byte → pr.Y → Stateless.Sig pr) (m : List Byte)
    (s : SlSignSt pr) :
    (slSignImpl pr pk pkSl signFn (.inr m)).run s = (do
      let optRand ← $ᵗ pr.Y
      match s.rnd (optRand, m) with
      | some R => pure (signFn m R, { s with log := s.log ++ [m] })
      | none =>
          let R ← $ᵗ pr.Y
          pure (signFn m R, {
            log := s.log ++ [m]
            rnd := s.rnd.cacheQuery (optRand, m) R
            itLog := s.itLog ++ [(R, (pk, pkSl, m))]
          })) := by
  change (StateT.lift ($ᵗ pr.Y) >>= fun optRand =>
    get >>= fun s' =>
      (match s'.rnd (optRand, m) with
       | some R => set { s' with log := s'.log ++ [m] } >>= fun _ => pure (signFn m R)
       | none => StateT.lift ($ᵗ pr.Y) >>= fun R =>
           set ({ log := s'.log ++ [m], rnd := s'.rnd.cacheQuery (optRand, m) R,
                  itLog := s'.itLog ++ [(R, (pk, pkSl, m))] } : SlSignSt pr) >>= fun _ =>
             pure (signFn m R))).run s = _
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, bind_assoc, pure_bind]
  refine bind_congr fun optRand => ?_
  cases s.rnd (optRand, m) with
  | some R => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | none => simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind]

end Unfold

/-- The ITSR messages: `(PK.sl, M)` with `M` encoded as in the `H_msg^sl` table. -/
abbrev ItsrMsg (Yt : Type) (MB : ℕ) : Type := Yt × ListCode Byte MB

/-- The oracles of the ITSR adversary. -/
local notation "ASpec" => ITSR.AdvSpec Yt (ItsrMsg Yt MB) Dgt

/-- The randomizer cache of the ITSR adversary: `(opt_rand, M') ↦ (R, G(R, M'))`. -/
abbrev BCache (Yt D : Type) : Type := Yt × List Byte → Option (Yt × D)

/-- The digest bytes of `H_msg^sl` rebuilt from the digest `G(x)` and the slack bits `F(x)`. -/
noncomputable def bytesOf (G : Yt × ItsrMsg Yt MB → Dgt)
    (F : Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) (x : Yt × ItsrMsg Yt MB) :
    Bytes vp.params.slParams.m :=
  (slMapEquiv vp).symm (G x, F x)

/-- **The handler of the ITSR adversary** for the oracles of `advO`. -/
noncomputable def bImpl (pk₀ : Seed vp.params K Yt Dg MB) (pkSl : Yt) (u : SlSecAdrs vp → Yt)
    (pkSf : Yt) (F : Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) :
    QueryImpl (OSpec K Yt Dg MB yb Msg) (StateT (BCache Yt Dgt) (OracleComp ASpec))
  | .inl n => liftM ((ASpec).query (.inl n))
  | .inr (.inl m) => StateT.mk fun c => do
      let optRand ← (liftM ($ᵗ Yt : ProbComp Yt) : OracleComp ASpec Yt)
      match c (optRand, slMsg I Msg enc pkSf m) with
      | some rd => pure (signAt pk₀ pkSl u (slMsg I Msg enc pkSf m) rd.1
          ((slMapEquiv vp).symm (rd.2, F (rd.1, (pkSl, encL MB (slMsg I Msg enc pkSf m))))), c)
      | none => do
          let rd ← (liftM ((ASpec).query (.inr (.inr (pkSl, encL MB (slMsg I Msg enc pkSf m))))) :
            OracleComp ASpec (Yt × Dgt))
          pure (signAt pk₀ pkSl u (slMsg I Msg enc pkSf m) rd.1
              ((slMapEquiv vp).symm (rd.2, F (rd.1, (pkSl, encL MB (slMsg I Msg enc pkSf m))))),
            Function.update c (optRand, slMsg I Msg enc pkSf m) (some rd))
  | .inr (.inr x) => StateT.mk fun c => do
      let dg ← (liftM ((ASpec).query (.inr (.inl (x.1, (x.2.1, encL MB x.2.2))))) :
        OracleComp ASpec Dgt)
      pure ((slMapEquiv vp).symm (dg, F (x.1, (x.2.1, encL MB x.2.2))), c)

/-- The ITSR output of the adversary. -/
def outKey (pkSl : Yt) : Option (List Byte × Stateless.Sig I) → Yt × ItsrMsg Yt MB
  | none => (default, (pkSl, encL MB []))
  | some (msg, sig) => (sig.randomness, (pkSl, encL MB msg))

/-! ## Query counts -/

section Bounds

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt]
  [Inhabited Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] in
theorem liftM_aspec_bound (p : (ASpec).Domain → Prop) [DecidablePred p]
    (hcoin : ∀ n, ¬ p (.inl n)) {α β : Type} (oa : ProbComp α) {k : α → OracleComp ASpec β}
    {n : ℕ} (hk : ∀ x, (k x).IsQueryBoundP p n) :
    ((liftM oa : OracleComp ASpec α) >>= k).IsQueryBoundP p n :=
  (isQueryBoundP_bind (n := 0) (m := n)
    ((isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
      rcases t with m | _
      · exact absurd ht (hcoin m)
      · rfl)
    fun x _ => hk x).mono (by omega)

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [Fintype Msg] [Nontrivial Msg] in
theorem bImpl_step (pk₀ : Seed vp.params K Yt Dg MB) (pkSl : Yt) (u : SlSecAdrs vp → Yt)
    (pkSf : Yt) (F : Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp))
    (p : (ASpec).Domain → Prop) [DecidablePred p]
    (pO : (OSpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred pO]
    (hcoin : ∀ n, ¬ p (.inl n))
    (hchal : ∀ y, p (.inr (.inr y)) → ∀ m, pO (.inr (.inl m)))
    (hhash : ∀ y, p (.inr (.inl y)) → ∀ x, pO (.inr (.inr x)))
    (t : (OSpec K Yt Dg MB yb Msg).Domain) (c : BCache Yt Dgt) :
    ((bImpl enc pk₀ pkSl u pkSf F t).run c).IsQueryBoundP p (if pO t then 1 else 0) := by
  have hq : ∀ (y : (ASpec).Domain) (k : ℕ), (¬ p y ∨ 0 < k) →
      (liftM ((ASpec).query y) : OracleComp ASpec _).IsQueryBoundP p k := fun y k h =>
    (isQueryBoundP_query_iff _ _ _).2 (by
      rcases h with h | h <;> [exact fun h' => absurd h' h; exact fun _ => h])
  rcases t with n | m | x
  · simp only [bImpl, StateT.run_monadLift]
    exact (hq _ _ (Or.inl (hcoin n))).mono (Nat.zero_le _)
  · simp only [bImpl, StateT.run_mk]
    refine liftM_aspec_bound p hcoin _ fun optRand => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · by_cases hs : p (.inr (.inr (pkSl, encL MB (slMsg I Msg enc pkSf m))))
      · simp only [hchal _ hs m, ↓reduceIte]
        exact (isQueryBoundP_bind (n := 1) (m := 0) (hq _ _ (Or.inr one_pos))
          fun _ _ => isQueryBoundP_pure _ _ _)
      · exact (isQueryBoundP_bind (n := 0) (m := 0) (hq _ _ (Or.inl hs))
          fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · simp only [bImpl, StateT.run_mk]
    by_cases hs : p (.inr (.inl (x.1, (x.2.1, encL MB x.2.2))))
    · simp only [hhash _ hs x, ↓reduceIte]
      exact (isQueryBoundP_bind (n := 1) (m := 0) (hq _ _ (Or.inr one_pos))
        fun _ _ => isQueryBoundP_pure _ _ _)
    · exact (isQueryBoundP_bind (n := 0) (m := 0) (hq _ _ (Or.inl hs))
        fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

end Bounds

/-! ## The ITSR adversary -/

/-- The ITSR adversary before its query bounds: the seed tables other than `H_msg^sl`, the slack
table `F`, the stateful setup and the stateless secrets, then `advO` under `bImpl`. -/
noncomputable def itsrRun {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    OracleComp ASpec (Yt × ItsrMsg Yt MB) := do
  let k ← (liftM ($ᵗ K : ProbComp K) : OracleComp ASpec K)
  let th ← (liftM ($ᵗ (ThTab vp.params Yt) : ProbComp _) : OracleComp ASpec (ThTab vp.params Yt))
  let gr ← (liftM ($ᵗ (GrTab vp.params Yt Dg) : ProbComp _) :
    OracleComp ASpec (GrTab vp.params Yt Dg))
  let F ← (liftM ($ᵗ (Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) : ProbComp _) :
    OracleComp ASpec (Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)))
  let d ← (liftM (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary).g₁ :
    OracleComp ASpec (Setup I (BMsg I Msg) A.State))
  let u ← (liftM ($ᵗ (SlSecAdrs vp → Yt) : ProbComp _) : OracleComp ASpec (SlSecAdrs vp → Yt))
  let pk₀ : Seed vp.params K Yt Dg MB := (k, th, gr, fun _ => default)
  let sf := Slhdsa.sfPrecompDet I pk₀ d.S d.ys d.u
  let pkSl := slRootDet I pk₀ u
  let z ← (simulateQ (bImpl enc pk₀ pkSl u sf.pkSf F) (advO enc A d sf pk₀ pkSl)).run
    (fun _ => none)
  return outKey pkSl z.1

/-! ## One query of the two simulations -/

section Compare

variable (Gd : Yt × ItsrMsg Yt MB →
    ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a)) (Fs : Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp))
  (k : K) (th : ThTab vp.params Yt) (gr : GrTab vp.params Yt Dg) (pkSl : Yt)
  (u : SlSecAdrs vp → Yt) (pkSf : Yt)

/-- The seed of the real experiment: the `H_msg^sl` table split as `(Gd, Fs)`. -/
noncomputable def seedOf : Seed vp.params K Yt Dg MB := (k, th, gr, bytesOf Gd Fs)

/-- The seed known to the ITSR adversary: a constant `H_msg^sl` table. -/
def seed₀ : Seed vp.params K Yt Dg MB := (k, th, gr, fun _ => default)

/-- The post-PRF signing oracle composed with `toSl`. -/
noncomputable def lhsImpl : QueryImpl (OSpec K Yt Dg MB yb Msg) (StateT (SlSignSt I) ProbComp) :=
  slSignImpl I (seedOf Gd Fs k th gr) pkSl (slSignDet I (seedOf Gd Fs k th gr) pkSl u) ∘ₛ
    toSl enc pkSf (bytesOf Gd Fs)

/-- The ITSR adversary's handler composed with the eager ITSR oracles. -/
noncomputable def rhsImpl : QueryImpl (OSpec K Yt Dg MB yb Msg)
    (StateT (BCache Yt Dgt × EState Yt (ItsrMsg Yt MB) Dgt) ProbComp) :=
  fun q => StateT.mk fun cs => (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ eagerImpl ((bImpl enc (seed₀ k th gr) pkSl u pkSf Fs q).run cs.1)).run cs.2

/-- The randomizer cache seen through `Gd`. -/
def cacheG (rnd : SlRndCache I) : BCache Yt Dgt :=
  fun key => (rnd key).map fun R => (R, Gd (R, (pkSl, encL MB key.2)))

/-- The challenge record seen through `Gd`. -/
def chG (L : List (Yt × (Seed vp.params K Yt Dg MB × Yt × List Byte))) :
    List ((Yt × ItsrMsg Yt MB) × Dgt) :=
  L.map fun e => ((e.1, (e.2.2.1, encL MB e.2.2.2)), Gd (e.1, (e.2.2.1, encL MB e.2.2.2)))

/-- The projection of the post-PRF signing state to the state of the eager ITSR simulation. -/
def projG (s : SlSignSt I) : BCache Yt Dgt × EState Yt (ItsrMsg Yt MB) Dgt :=
  (cacheG Gd pkSl s.rnd, (Gd, chG Gd s.itLog))

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] in
theorem cacheG_cacheQuery [hD : DecidableEq (Yt × List Byte)] (rnd : SlRndCache I) (key : Yt × List Byte) (R : Yt) :
    cacheG Gd pkSl (rnd.cacheQuery key R) =
      Function.update (cacheG Gd pkSl rnd) key (some (R, Gd (R, (pkSl, encL MB key.2)))) := by
  funext y
  by_cases hy : y = key
  · subst hy; simp [cacheG]
  · simp [cacheG, hy]

/-- **One query**: the post-PRF signing oracle at the seed `(k, th, gr, bytesOf G F)` and the
ITSR adversary's handler under the eager ITSR oracles with table `G` agree through `projG`. -/
theorem lhs_rhs_step (q : (OSpec K Yt Dg MB yb Msg).Domain) (s : SlSignSt I) :
    Prod.map id (projG Gd pkSl) <$> (lhsImpl enc Gd Fs k th gr pkSl u pkSf q).run s =
      (rhsImpl enc Fs k th gr pkSl u pkSf q).run (projG Gd pkSl s) := by
  rcases q with n | m | x
  · simp only [lhsImpl, toSl, QueryImpl.apply_compose, simulateQ_spec_query]
    rw [itsr_slSignImpl_run_inl (hY := _) (hS := _)]
    simp [rhsImpl, bImpl, eagerImpl]
  · simp only [lhsImpl, toSl, QueryImpl.apply_compose, simulateQ_spec_query]
    rw [itsr_slSignImpl_run_inr (hY := _) (hS := _)]
    simp only [rhsImpl, bImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind]
    rw [show (eagerImpl : QueryImpl ASpec _) = Fxmss.unifFwd _ + _ from rfl,
      Fxmss.simulateQ_add_liftM_run]
    simp only [map_bind, bind_map_left]
    refine bind_congr fun optRand => ?_
    have hc : (projG Gd pkSl s).1 (optRand, slMsg I Msg enc pkSf m) =
        (s.rnd (optRand, slMsg I Msg enc pkSf m)).map
          (fun R => (R, Gd (R, (pkSl, encL MB (slMsg I Msg enc pkSf m))))) := rfl
    rw [hc]
    cases s.rnd (optRand, slMsg I Msg enc pkSf m) with
    | some R =>
      simp only [Option.map_some, simulateQ_pure, StateT.run_pure, map_pure, Prod.map]
      rfl
    | none =>
      simp only [Option.map_none, simulateQ_bind, StateT.run_bind, map_bind, simulateQ_spec_query,
        simulateQ_pure, StateT.run_pure, QueryImpl.add_apply_inr, StateT.run_mk, bind_assoc,
        pure_bind, map_pure]
      refine bind_congr fun R => ?_
      simp only [Prod.map, id, projG, chG, List.map_append, List.map_cons, List.map_nil]
      rw [cacheG_cacheQuery (hD := _)]
      rfl
  · simp [lhsImpl, rhsImpl, toSl, bImpl, eagerImpl]
    rfl

/-- **The whole run**: the post-PRF experiment, projected, is the eager ITSR simulation. -/
theorem lhs_rhs_run {α : Type} (oa : OracleComp (OSpec K Yt Dg MB yb Msg) α) (s : SlSignSt I) :
    Prod.map id (projG Gd pkSl) <$> (simulateQ (lhsImpl enc Gd Fs k th gr pkSl u pkSf) oa).run s =
      (simulateQ (rhsImpl enc Fs k th gr pkSl u pkSf) oa).run (projG Gd pkSl s) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (fun t s => lhs_rhs_step enc Gd Fs k th gr pkSl u pkSf t s) oa s

/-- The ITSR adversary's handler under the eager oracles is `rhsImpl`. -/
theorem rhs_flat {α : Type} (oa : OracleComp (OSpec K Yt Dg MB yb Msg) α) (c : BCache Yt Dgt)
    (e : EState Yt (ItsrMsg Yt MB) Dgt) :
    (simulateQ eagerImpl ((simulateQ (bImpl enc (seed₀ k th gr) pkSl u pkSf Fs) oa).run c)).run e =
      (fun r => ((r.1, r.2.1), r.2.2)) <$>
        (simulateQ (rhsImpl enc Fs k th gr pkSl u pkSf) oa).run (c, e) :=
  simulateQ_StateT_StateT_compose _ _ _ (fun q s c => by
    change _ = _ <$> (rhsImpl enc Fs k th gr pkSl u pkSf q).run (s, c)
    simp only [rhsImpl, StateT.run_mk, Functor.map_map]
    exact (id_map _).symm) oa c e

/-- The invariant of the post-PRF signing state: every challenge was made at the seed, at
`PK.sl`, on a message of at most `MB` bytes. -/
def SignInv (s : SlSignSt I) : Prop :=
  ∀ e ∈ s.itLog, e.2.1 = seedOf Gd Fs k th gr ∧ e.2.2.1 = pkSl ∧ e.2.2.2.length ≤ MB

theorem signInv_step (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB)
    (t : (OSpec K Yt Dg MB yb Msg).Domain) (s : SlSignSt I) (hs : SignInv Gd Fs k th gr pkSl s) :
    ∀ y ∈ support ((lhsImpl enc Gd Fs k th gr pkSl u pkSf t).run s),
      SignInv Gd Fs k th gr pkSl y.2 := by
  rcases t with n | m | x
  · simp only [lhsImpl, toSl, QueryImpl.apply_compose, simulateQ_spec_query]
    rw [itsr_slSignImpl_run_inl (hY := _) (hS := _)]
    simp only [support_map, Set.mem_image]
    rintro _ ⟨_, -, rfl⟩
    exact hs
  · simp only [lhsImpl, toSl, QueryImpl.apply_compose, simulateQ_spec_query]
    rw [itsr_slSignImpl_run_inr (hY := _) (hS := _)]
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨optRand, -, hy⟩ := hy
    split at hy
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hs
    · rw [mem_support_bind_iff] at hy
      obtain ⟨R, -, hy⟩ := hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hs e he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨rfl, rfl, hMB _ _⟩
  · simp only [lhsImpl, toSl, QueryImpl.apply_compose, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff]
    rintro _ rfl
    exact hs

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] in
theorem itsrG_seedOf (R : Yt) (m : List Byte) :
    Notions.itsrG (slHmsg I) (slMap vp) (R, (seedOf Gd Fs k th gr, pkSl, m)) =
      Gd (R, (pkSl, encL MB m)) :=
  slMap_slMapEquiv_symm vp _ _

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt] [Fintype Dg]
  [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg] [Inhabited Yt] [DecidableEq Yt] in
theorem length_le_of_encL_eq {l₁ l₂ : List Byte} (h₁ : l₁.length ≤ MB)
    (h : encL MB l₁ = encL MB l₂) : l₂.length ≤ MB := by
  by_contra h₂
  simp [encL, h₁, h₂] at h

/-- **The winning condition transfers**: a win of `B_itsr` is a win of the ITSR adversary in the
eager game with table `G`. -/
theorem eagerWins_of_itsrWins (s : SlSignSt I) (hs : SignInv Gd Fs k th gr pkSl s)
    (R : Yt) (m : List Byte)
    (hw : Notions.ITSRWins (slHmsg I) (slMap vp) s.itLog (R, (seedOf Gd Fs k th gr, pkSl, m))) :
    eagerWins (((R, (pkSl, encL MB m)), Gd (R, (pkSl, encL MB m))), (Gd, chG Gd s.itLog)) =
      true := by
  obtain ⟨hfresh, hcov⟩ := hw
  simp only [eagerWins, decide_eq_true_eq]
  refine ⟨fun hmem => hfresh ?_, ?_⟩
  · simp only [chG, List.map_map, List.mem_map, Function.comp_apply] at hmem
    obtain ⟨e, he, hee⟩ := hmem
    obtain ⟨h1, h2, h3⟩ := hs e he
    simp only [Prod.mk.injEq] at hee
    obtain ⟨hR, -, hm⟩ := hee
    have hm' := encL_inj h3 (length_le_of_encL_eq h3 hm) hm
    rcases e with ⟨R', pk', pkSl', m'⟩
    simp only at h1 h2 hR hm'
    subst h1 h2 hR hm'
    exact he
  · rw [← Notions.digestSet_subset_iff_covered, ← itsrG_seedOf Gd Fs k th gr pkSl]
    refine hcov.trans fun z hz => ?_
    simp only [Finset.mem_biUnion, List.mem_toFinset] at hz ⊢
    obtain ⟨e, he, hz⟩ := hz
    obtain ⟨h1, h2, -⟩ := hs e he
    refine ⟨Gd (e.1, (e.2.2.1, encL MB e.2.2.2)), ?_, ?_⟩
    · simp only [chG, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨e, he, rfl⟩
    · rcases e with ⟨R', pk', pkSl', m'⟩
      simp only at h1 h2
      subst h1 h2
      rwa [← itsrG_seedOf Gd Fs k th gr]

end Compare

/-- **The ITSR adversary** `itsrAdv A`: at most `ξ` direct queries (the forger's `H_msg^sl`
queries) and at most `q_s` challenge queries (fresh stateless signing randomizers). -/
noncomputable def itsrAdv {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    ITSR.Adversary Yt (ItsrMsg Yt MB) Dgt ξ qs where
  run := itsrRun enc A
  hashBound := by
    unfold itsrRun
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine isQueryBoundP_bind (n := ξ) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (advO_hslBound enc A _ _ _ _)
      (bImpl_step enc _ _ _ _ _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ _ _ => trivial)) _
  chalBound := by
    unfold itsrRun
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine liftM_aspec_bound _ (fun _ h => h) _ fun _ => ?_
    refine isQueryBoundP_bind (n := qs) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (advO_signBound enc A _ _ _ _)
      (bImpl_step enc _ _ _ _ _ _ _ (fun _ h => h) (fun _ _ _ => trivial) (fun _ h => h.elim)) _

/-! ## The comparison at fixed tables -/

/-- **At fixed `(G, F, k, Th, H_grind)`, setup and secrets**: `B_itsr`'s success is at most the
eager ITSR experiment of the adversary's run. -/
theorem inner_le (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (Gd : Yt × ItsrMsg Yt MB → Dgt) (Fs : Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp))
    (k : K) (th : ThTab vp.params Yt) (gr : GrTab vp.params Yt Dg)
    (d : Setup I (BMsg I Msg) A.State) (hd : d.cache = ∅) (u : SlSecAdrs vp → Yt)
    [hdec : ∀ L x, Decidable (Notions.ITSRWins (slHmsg I) (slMap vp) L x)] :
    𝒟[runPostPrf I (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary) d
        (sfPrecompDet I (seedOf Gd Fs k th gr) d.S d.ys d.u) (seedOf Gd Fs k th gr)
        (slRootDet I (seedOf Gd Fs k th gr) u)
        (slSignDet I (seedOf Gd Fs k th gr) (slRootDet I (seedOf Gd Fs k th gr) u) u) >>= fun r =>
      pure (decide (Notions.ITSRWins (slHmsg I) (slMap vp) r.2.itLog
        (itsrPoint I (seedOf Gd Fs k th gr) (slRootDet I (seedOf Gd Fs k th gr) u) r.1)))] {true} ≤
    𝒟[(simulateQ eagerImpl (withVerifyQ (do
          let z ← (simulateQ (bImpl enc (seed₀ k th gr) (slRootDet I (seed₀ k th gr) u) u
            (sfPrecompDet I (seed₀ k th gr) d.S d.ys d.u).pkSf Fs)
            (advO enc A d (sfPrecompDet I (seed₀ k th gr) d.S d.ys d.u) (seed₀ k th gr)
              (slRootDet I (seed₀ k th gr) u))).run (fun _ => none)
          return outKey (slRootDet I (seed₀ k th gr) u) z.1))).run (Gd, []) >>= fun z =>
      pure (eagerWins z)] {true} := by
  have hsf : sfPrecompDet I (seedOf Gd Fs k th gr) d.S d.ys d.u =
      sfPrecompDet I (seed₀ k th gr) d.S d.ys d.u :=
    (sfPrecompDet_withHsl (seedOf Gd Fs k th gr) (fun _ => default) d.S d.ys d.u).symm
  rw [hsf]
  unfold runPostPrf
  rw [advRun_eq enc A d hd _ _ _ (fun _ => default), ← QueryImpl.simulateQ_compose]
  set pkSl := slRootDet I (seed₀ k th gr) u with hpkSl
  set sf := sfPrecompDet I (seed₀ k th gr) d.S d.ys d.u with hsf'
  change 𝒟[(simulateQ (lhsImpl enc Gd Fs k th gr pkSl u sf.pkSf)
      (advO enc A d sf (seed₀ k th gr) pkSl)).run (SlSignSt.init I) >>= fun r =>
      pure (decide (Notions.ITSRWins (slHmsg I) (slMap vp) r.2.itLog
        (itsrPoint I (seedOf Gd Fs k th gr) pkSl r.1)))] {true} ≤ _
  simp only [withVerifyQ, simulateQ_bind, StateT.run_bind, bind_assoc]
  rw [rhs_flat]
  have hinit : ((fun _ => none : BCache Yt Dgt), ((Gd, []) : EState Yt (ItsrMsg Yt MB) Dgt)) =
      projG Gd pkSl (SlSignSt.init I) := rfl
  rw [hinit, ← lhs_rhs_run, bind_map_left, bind_map_left]
  have hinv := OracleComp.simulateQ_run_preserves_inv_of_query
    (lhsImpl enc Gd Fs k th gr pkSl u sf.pkSf) (SignInv Gd Fs k th gr pkSl)
    (fun t s hs => signInv_step enc Gd Fs k th gr pkSl u sf.pkSf hMB t s hs)
    (advO enc A d sf (seed₀ k th gr) pkSl) (SlSignSt.init I) (fun _ h => by simp [SlSignSt.init] at h)
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun r hr => ?_
  have hrinv := hinv r hr
  simp only [Prod.map, id, simulateQ_pure, StateT.run_pure, pure_bind, projG]
  simp only [eagerImpl, simulateQ_spec_query, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_mk, pure_bind]
  by_cases hw : Notions.ITSRWins (slHmsg I) (slMap vp) r.2.itLog
      (itsrPoint I (seedOf Gd Fs k th gr) pkSl r.1)
  · have hwin : eagerWins ((outKey pkSl r.1, Gd (outKey pkSl r.1)), (Gd, chG Gd r.2.itLog)) =
        true := by
      rcases r with ⟨_ | ⟨msg, sig⟩, st⟩
      · exact eagerWins_of_itsrWins Gd Fs k th gr pkSl st hrinv _ _ hw
      · exact eagerWins_of_itsrWins Gd Fs k th gr pkSl st hrinv _ _ hw
    rw [hwin]
    exact le_of_eq (by rw [decide_eq_true hw])
  · rw [decide_eq_false hw]
    simp

/-! ## The uniform table splits (Remark F.1) -/

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg] in
/-- **A uniform `H_msg^sl` table is a uniform digest table and an independent uniform slack
table** (`slMapEquiv`). -/
theorem hslTab_split {β : Type} (f : HslTab vp.params Yt MB → ProbComp β) :
    (($ᵗ (HslTab vp.params Yt MB) : ProbComp _) >>= f) =ᵈ
      (($ᵗ (Yt × ItsrMsg Yt MB → Dgt) : ProbComp _) >>= fun Gd =>
        ($ᵗ (Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) : ProbComp _) >>= fun Fs =>
          f (bytesOf Gd Fs)) := by
  let Φ : (Yt × ItsrMsg Yt MB → Dgt) × (Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) ≃
      HslTab vp.params Yt MB :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) (slMapEquiv vp).symm)
  have hΦ : ∀ p, Φ p = bytesOf p.1 p.2 := fun _ => rfl
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective Φ.bijective
  refine (EvalDistEq.bind_left h.symm f).trans ?_
  rw [Repro.uniformSample_prod_eq, bind_map_left]
  simp only [bind_assoc, pure_bind, hΦ]
  exact EvalDistEq.refl _

/-- **The seed splits**: a uniform public seed is a uniform digest table `G` drawn first, then
`k`, the `Th` and `H_grind` tables and the slack table `F`. -/
theorem seed_rearrange {β : Type} (Φ : Seed vp.params K Yt Dg MB → ProbComp β) :
    (($ᵗ (Seed vp.params K Yt Dg MB) : ProbComp _) >>= Φ) =ᵈ
      (($ᵗ (Yt × ItsrMsg Yt MB → Dgt) : ProbComp _) >>= fun Gd =>
        ($ᵗ K : ProbComp K) >>= fun k =>
        ($ᵗ (ThTab vp.params Yt) : ProbComp _) >>= fun th =>
        ($ᵗ (GrTab vp.params Yt Dg) : ProbComp _) >>= fun gr =>
        ($ᵗ (Yt × ItsrMsg Yt MB → Fin (2 ^ slSlack vp)) : ProbComp _) >>= fun Fs =>
          Φ (seedOf Gd Fs k th gr)) := by
  have hseed : (($ᵗ (Seed vp.params K Yt Dg MB) : ProbComp _) >>= Φ) =
      (($ᵗ K : ProbComp K) >>= fun k =>
        ($ᵗ (ThTab vp.params Yt) : ProbComp _) >>= fun th =>
        ($ᵗ (GrTab vp.params Yt Dg) : ProbComp _) >>= fun gr =>
        ($ᵗ (HslTab vp.params Yt MB) : ProbComp _) >>= fun T => Φ (k, th, gr, T)) := by
    obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : K × ThTab vp.params Yt × GrTab vp.params Yt Dg ×
        HslTab vp.params Yt MB → ProbComp β, Φ' = Φ := ⟨Φ, rfl⟩
    subst hΦ'
    change (($ᵗ (K × ThTab vp.params Yt × GrTab vp.params Yt Dg × HslTab vp.params Yt MB) :
      ProbComp _) >>= Φ') = (($ᵗ K : ProbComp K) >>= fun k =>
        ($ᵗ (ThTab vp.params Yt) : ProbComp _) >>= fun th =>
        ($ᵗ (GrTab vp.params Yt Dg) : ProbComp _) >>= fun gr =>
        ($ᵗ (HslTab vp.params Yt MB) : ProbComp _) >>= fun T => Φ' (k, th, gr, T))
    simp only [Repro.uniformSample_prod_eq, bind_assoc, pure_bind]
  rw [hseed]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun th =>
    EvalDistEq.bind_right _ fun gr => hslTab_split fun T => Φ (k, th, gr, T)) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun th =>
    EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun k => EvalDistEq.bind_bind_swap _ _ _) ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-! ## The ITSR term -/

/-- **`B_itsr` is no more successful than the ITSR adversary** in the random-oracle game. -/
theorem itsrSucc_le_advantage (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.itsrSucc (slHmsg I) (slMap vp)
        (B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ITSR.advantage (itsrAdv enc A) := by
  unfold Notions.itsrSucc
  erw [itsrExperiment_B_itsr_eq]
  rw [advantage_eq_eager, (seed_rearrange _).evalDist_eq]
  have hR : Pr{let b ← eagerExperiment (itsrAdv enc A).run}[b = true] =
      𝒟[eagerExperiment (itsrAdv enc A).run] {true} :=
    prEvent_eq_evalDist_singleton _ true
  rw [hR]
  simp only [eagerExperiment, itsrAdv, itsrRun, withVerifyQ, bind_assoc, simulateQ_bind,
    StateT.run_bind]
  rw [show (eagerImpl : QueryImpl (ITSR.AdvSpec Yt (ItsrMsg Yt MB) Dgt) _) =
    Fxmss.unifFwd _ + _ from rfl]
  simp only [Fxmss.simulateQ_add_liftM_run, bind_map_left]
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun Gd _ => ?_
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun k _ => ?_
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun th _ => ?_
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun gr _ => ?_
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun Fs _ => ?_
  erw [Fxmss.simulateQ_add_liftM_run]
  erw [bind_map_left]
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun d hd => ?_
  refine evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _ (measurableSet_singleton true)
    fun u _ => ?_
  refine le_trans (inner_le enc hMB A Gd Fs k th gr d (setupHybS_cache_eq enc A d hd) u)
    (le_of_eq ?_)
  simp only [withVerifyQ, simulateQ_bind, StateT.run_bind, bind_assoc]
  rfl

/-- **The ITSR term at the ideal bundle** (Theorem 4.1, `Succ^{itsr}_{H_msg^sl, q_s}(B_itsr)`;
Table 6 itsr row = `ITSR-Classical.pdf` Theorem 2 at `θ = 2^{-h}`, `t = 2^a`, `k` trees,
`p = q_s` challenges, `q = ξ` direct queries and `|K| = |Y|`), assuming every stateless message
`slMsg PK.sf M` has at most `MB` bytes. -/
theorem itsr_lift_le (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.itsrSucc (slHmsg I) (slMap vp)
        (B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a) qs
        (Fintype.card Yt) ξ) := by
  refine (itsrSucc_le_advantage enc hMB A).trans ?_
  have h := ITSR.advantage_le_mainBound (itsrAdv enc A)
  rw [theta_bottomPosition] at h
  exact h

/-- **The ITSR term at the SHRINCS-sl parameters of Section 6.3** (`h = 45`, `k = 10`, `a = 13`,
`q_s = 2^40`, `|Y| = 2^128`): `≤ Concrete.itsrSl ξ`. -/
theorem itsr_lift_le_itsrSl (hMB : ∀ pkSf m, (slMsg I Msg enc pkSf m).length ≤ MB)
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)
    (hY : Fintype.card Yt = 2 ^ 128) {qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg (2 ^ 40) qh L ξ) :
    Notions.itsrSucc (slHmsg I) (slMap vp)
        (B_itsr I (sfStageShrincs I Msg enc (lift enc A).toShrincsAdversary)
          (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary)) ≤
      ENNReal.ofReal (Concrete.itsrSl ξ) := by
  refine (itsr_lift_le enc hMB A).trans (le_of_eq ?_)
  have e : Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a) (2 ^ 40)
      (Fintype.card Yt) ξ = Concrete.itsrSl ξ := by
    rw [Concrete.itsrSl, hh, hk, ha, hY]
  rw [e]

end ShrincsSecurity.Ideal

end
