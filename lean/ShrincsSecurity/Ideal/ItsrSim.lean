module

public import ShrincsSecurity.Ideal.Forger

/-!
# The ITSR reduction reads the `H_msg^sl` table only through queries

`SHRINCS-Security-Analysis.pdf`, Theorem 4.3 / Claim 4.16 in the ideal model of Section 6.3.
`Slhdsa.B_itsr` samples the whole public seed `pk`, whose `H_msg^sl` table `T = pk.hsl` is the
random function of the ITSR game. Besides the explicit reads of `T` (the forger's `H_msg^sl`
queries, the digests of the signatures, the winning check), the seed enters the simulated
forger's `H_msg^sf` cache as a key component and the stateless signing code as an argument.

This file removes the second kind of dependence. `advO` is the simulated forger of
`Shrincs.shrincsSlAdv` with
* the seed stripped from the `H_msg^sf` cache keys (`FwdSt`, `stripSt`): the lifted forger only
  ever queries at the session seed, so the stripped cache is the restriction of the original one;
* the `H_msg^sl` queries forwarded to an explicit oracle instead of read from `pk`;
* the stateless signing queries forwarded at the level of messages `M` (`slMsg` is applied by the
  answering handler).

`advRun_eq` shows that the post-PRF adversary is `advO` answered by `toSl` (signing through
`slMsg`, `H_msg^sl` from `T`), with every other use of the seed at `withHsl pk T₀` for an arbitrary
table `T₀`. Neither `slRootDet` nor the deterministic signer `slSignDet` reads the `H_msg^sl` table
except at the signed digest (`slRootDet_withHsl`, `slSignDet_eq_signAt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity Slhdsa
open SLHDSA (Bytes Byte)
open Fxmss.Rom (roIn Setup digOf)
open ShrincsSecurity.Scheme.Structure (leafIds)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-! ## Replacing the `H_msg^sl` table of a seed -/

/-- The seed `pk` with its `H_msg^sl` table replaced by `T`. -/
def withHsl (pk : Seed vp.params K Yt Dg MB) (T : HslTab vp.params Yt MB) :
    Seed vp.params K Yt Dg MB :=
  (pk.1, pk.2.1, pk.2.2.1, T)

/-- `PK.sl` does not read the `H_msg^sl` table. -/
theorem slRootDet_withHsl (pk : Seed vp.params K Yt Dg MB) (T : HslTab vp.params Yt MB)
    (u : SlSecAdrs vp → Yt) : slRootDet I (withHsl pk T) u = slRootDet I pk u := rfl

/-- The stateless signature on `M` at randomizer `R` once the digest bytes `b` are given. -/
noncomputable def signAt (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) (u : SlSecAdrs vp → Yt) (m : List Byte)
    (R : Yt) (b : Bytes vp.params.slParams.m) : Stateless.Sig I :=
  slSignDet I (withHsl pk fun _ => b) pkSl u m R

/-- The deterministic stateless signer reads the `H_msg^sl` table only at the signed point. -/
theorem slSignDet_eq_signAt (pk : Seed vp.params K Yt Dg MB) (T₀ : HslTab vp.params Yt MB)
    (pkSl : Yt) (u : SlSecAdrs vp → Yt) (m : List Byte) (R : Yt) :
    slSignDet I pk pkSl u m R = signAt (withHsl pk T₀) pkSl u m R (pk.hsl (R, pkSl, encL MB m)) :=
  rfl

/-- The stateful precomputation does not read the `H_msg^sl` table. -/
theorem sfPrecompDet_withHsl (pk : Seed vp.params K Yt Dg MB) (T : HslTab vp.params Yt MB)
    (S : Structure) (ys : Fxmss.Rom.Anchor vp.params S → Dg)
    (u : Fxmss.Rom.SkIdx vp.params S → Yt) :
    sfPrecompDet I (withHsl pk T) S ys u = sfPrecompDet I pk S ys u := by
  have h : sfDetCall I (withHsl pk T) = sfDetCall I pk := by
    funext i a msg; cases i <;> rfl
  unfold sfPrecompDet; rw [h]

/-! ## Lifted coins through a forwarding handler -/

/-- A handler that forwards coins maps a lifted `ProbComp` to the same lifted `ProbComp`. -/
theorem simulateQ_liftM_probComp {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (h : QueryImpl (unifSpec + spec) (OracleComp (unifSpec + spec')))
    (hh : ∀ n, h (.inl n) = liftM ((unifSpec + spec').query (.inl n))) {α : Type}
    (p : ProbComp α) :
    simulateQ h (liftM p : OracleComp (unifSpec + spec) α) =
      (liftM p : OracleComp (unifSpec + spec') α) := by
  rw [← OracleComp.liftComp_eq_liftM, ← OracleComp.liftComp_eq_liftM]
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [OracleComp.liftComp_bind, simulateQ_bind, ih]
    congr 1
    rw [OracleComp.liftComp_query, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query, simulateQ_spec_query,
      hh]
    rfl

/-! ## The simulated forger with explicit `H_msg^sl` queries -/

section Fwd

variable (K Yt Dg MB yb) (Msg : Type)

/-- The oracles of `advO`: coins, stateless signing on messages of `M`, `H_msg^sl`. -/
abbrev OSpec :=
  unifSpec + ((Msg →ₒ Stateless.Sig (idealPr vp.params K Yt Dg MB yb)) + hslOSpec vp.params Yt)

/-- The state of `advO`: the simulator state of `shrincsSlAdv` with the seed stripped from the
`H_msg^sf` cache keys. -/
structure FwdSt where
  roCache : (sroSpec Yt Dg Msg).QueryCache
  used : List LeafId
  ctr : ℕ
  log : List Msg

variable {K Yt Dg MB yb Msg}

/-- The key of `H_msg^sf` at the session seed `pk`. -/
def seedKey (pk : Seed vp.params K Yt Dg MB) (x : SRoIn Yt Msg) : Fxmss.Rom.RoIn I (BMsg I Msg) :=
  (x.1, (pk, x.2))

/-- Strip the session seed from the cache of `shrincsSlAdv`'s simulator. -/
def stripSt (pk : Seed vp.params K Yt Dg MB) (s : SlSimSt I Msg) : FwdSt Yt Dg Msg :=
  ⟨.ofFn fun x => s.roCache (seedKey pk x), s.used, s.ctr, s.log⟩

theorem seedKey_injective (pk : Seed vp.params K Yt Dg MB) :
    Function.Injective (seedKey (yb := yb) (Msg := Msg) pk) := by
  rintro ⟨a, b⟩ ⟨c, e⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Prod.mk.inj h2).2

theorem stripCache_cacheQuery [hR : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg))]
    [hS : DecidableEq (SRoIn Yt Msg)] (pk : Seed vp.params K Yt Dg MB)
    (c : (Fxmss.Rom.roSpec I (BMsg I Msg)).QueryCache) (x : SRoIn Yt Msg) (dig : Dg) :
    (QueryCache.ofFn fun y => (c.cacheQuery (seedKey (yb := yb) pk x) dig).toFn (seedKey pk y) :
      (sroSpec Yt Dg Msg).QueryCache) =
      (QueryCache.ofFn fun y => c.toFn (seedKey pk y) : (sroSpec Yt Dg Msg).QueryCache).cacheQuery
        x dig := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = x
  · subst hy; simp [QueryCache.ofFn]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    simp [QueryCache.ofFn, QueryCache.cacheQuery_of_ne _ _
      (fun h => hy (seedKey_injective (yb := yb) pk h))]

theorem stripSt_cacheQuery [hR : DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg))]
    [hS : DecidableEq (SRoIn Yt Msg)] (pk : Seed vp.params K Yt Dg MB)
    (s : SlSimSt I Msg) (x : SRoIn Yt Msg) (dig : Dg) :
    stripSt pk { s with roCache := s.roCache.cacheQuery (seedKey (yb := yb) pk x) dig } =
      { stripSt pk s with roCache := (stripSt pk s).roCache.cacheQuery x dig } := by
  simp only [stripSt, FwdSt.mk.injEq, and_true]
  exact stripCache_cacheQuery pk s.roCache x dig

variable [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg]

/-- **The forwarding simulator**: `shrincsSlAdv`'s `slSimImpl` composed with `liftImpl`, with the
seed stripped from the `H_msg^sf` keys, the `H_msg^sl` queries forwarded and the stateless signing
queries forwarded as messages. -/
noncomputable def fwdImpl {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) :
    QueryImpl (ISpec K Yt Dg MB yb Msg) (StateT (FwdSt Yt Dg Msg) (OracleComp (OSpec K Yt Dg MB yb Msg)))
  | .inl (.inl (.inl n)) => liftM ((OSpec K Yt Dg MB yb Msg).query (.inl n))
  | .inl (.inl (.inr x)) => StateT.mk fun s =>
      match s.roCache x with
      | some dig => pure (dig, s)
      | none => (fun dig => (dig, { s with roCache := s.roCache.cacheQuery x dig })) <$>
          (liftM ($ᵗ Dg : ProbComp Dg) : OracleComp (OSpec K Yt Dg MB yb Msg) Dg)
  | .inl (.inr q) => do
      let s ← get
      if q.2 then
        let σ ← (liftM ((OSpec K Yt Dg MB yb Msg).query (.inr (.inl q.1))) :
          StateT (FwdSt Yt Dg Msg) (OracleComp (OSpec K Yt Dg MB yb Msg)) (Stateless.Sig I))
        set { s with log := s.log ++ [q.1] }
        return some (.stateless σ)
      else
        match d.S.leafSelect s.ctr with
        | none =>
          set { s with log := s.log ++ [q.1] }
          return none
        | some v =>
          let id := v.toLeafId vp.params.hsf
          if id ∈ leafIds vp.params.hsf d.S ∧ id ∉ s.used then
            let R ← (liftM (liftM ($ᵗ Yt : ProbComp Yt) :
              OracleComp (OSpec K Yt Dg MB yb Msg) Yt) :
              StateT (FwdSt Yt Dg Msg) (OracleComp (OSpec K Yt Dg MB yb Msg)) Yt)
            let md := digOf I d.ys id
            let x : SRoIn Yt Msg := (R, (sf.pkSf, Fxmss.Rom.toIdx id, (pkSl, q.1)))
            set { s with
              roCache := s.roCache.cacheQuery x md
              used := s.used ++ [id]
              ctr := s.ctr + 1
              log := s.log ++ [q.1] }
            return (sf.sig id).map (Scheme.Shrincs.Signature.stateful id.height id.index R)
          else
            set { s with ctr := s.ctr + 1, log := s.log ++ [q.1] }
            return none
  | .inr (.inl q) => pure (Slhdsa.thRealImpl I pk q)
  | .inr (.inr x) => liftM ((OSpec K Yt Dg MB yb Msg).query (.inr (.inr x)))

end Fwd

section Run

variable [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

/-- Answer the oracles of `advO`: coins; signing on `slMsg PK.sf M`; `H_msg^sl` from `T`. -/
noncomputable def toSl (pkSf : Yt) (T : HslTab vp.params Yt MB) :
    QueryImpl (OSpec K Yt Dg MB yb Msg) (OracleComp (SlAdvSpec I))
  | .inl n => liftM ((SlAdvSpec I).query (.inl n))
  | .inr (.inl m) => liftM ((SlAdvSpec I).query (.inr (slMsg I Msg enc pkSf m)))
  | .inr (.inr x) => pure (T (x.1, x.2.1, encL MB x.2.2))

/-- The output of `shrincsSlAdv`: a fresh stateless forgery on a valid structure. -/
noncomputable def fwdPost {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (o : (Msg × Shrincs.Sig I) × FwdSt Yt Dg Msg) : Option (List Byte × Stateless.Sig I) :=
  if d.S.Valid vp.params.hsf ∧ o.1.1 ∉ o.2.log then
    match o.1.2 with
    | .stateless σ => some (slMsg I Msg enc sf.pkSf o.1.1, σ)
    | .stateful _ _ _ _ => none
  else none

/-- **The simulated forger with explicit `H_msg^sl` queries.** -/
noncomputable def advO {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) A.State) (sf : SfPrecomp I) (pk : Seed vp.params K Yt Dg MB)
    (pkSl : Yt) : OracleComp (OSpec K Yt Dg MB yb Msg) (Option (List Byte × Stateless.Sig I)) :=
  if ¬ d.S.TreeValid vp.params.hsf then pure none else
    fwdPost enc d sf <$> (simulateQ (fwdImpl d sf pk pkSl)
      (A.forge d.st d.S (pk.k, pkSl, sf.pkSf))).run ⟨∅, [], 0, []⟩

/-- The simulator of `shrincsSlAdv` composed with the lifted forger's handlers. -/
noncomputable def origImpl {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) :
    QueryImpl (ISpec K Yt Dg MB yb Msg) (StateT (SlSimSt I Msg) (OracleComp (SlAdvSpec I))) :=
  slSimImpl I Msg enc d sf pk pkSl ∘ₛ
    (eraseThImpl I (Shrincs.advSpec I Msg) pk ∘ₛ liftImpl K Yt Dg MB yb Msg pk)

/-- **One step**: the composed simulator, with the seed stripped from its state, is the forwarding
simulator answered by `toSl`. -/
theorem origImpl_step {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) (T₀ : HslTab vp.params Yt MB)
    (t : (ISpec K Yt Dg MB yb Msg).Domain) (s : SlSimSt I Msg) :
    Prod.map id (stripSt pk) <$> (origImpl enc d sf pk pkSl t).run s =
      simulateQ (toSl enc sf.pkSf pk.hsl) ((fwdImpl d sf (withHsl pk T₀) pkSl t).run (stripSt pk s)) := by
  rcases t with ((n | x) | q) | (q | x)
  · simp [origImpl, fwdImpl, toSl, liftImpl, eraseThImpl, slSimImpl]
  · simp only [origImpl, fwdImpl, liftImpl, eraseThImpl, slSimImpl, QueryImpl.apply_compose,
      simulateQ_spec_query, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, StateT.run_mk]
    have hc : (stripSt pk s).roCache.toFn x = s.roCache.toFn (x.1, pk, x.2) := rfl
    rw [hc]
    rcases s.roCache.toFn (x.1, pk, x.2) with _ | dig
    · rw [simulateQ_map, simulateQ_liftM_probComp _ (fun _ => rfl), Functor.map_map]
      refine congrArg (· <$> _) (funext fun dig => ?_)
      exact congrArg (dig, ·) (stripSt_cacheQuery (hR := _) (hS := _) pk s x dig)
    · simp
  · rcases q with ⟨m, b⟩
    simp only [origImpl, fwdImpl, liftImpl, eraseThImpl, slSimImpl, QueryImpl.apply_compose,
      simulateQ_spec_query, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsel : (stripSt pk s).ctr = s.ctr := rfl
      rw [hsel]
      rcases d.S.leafSelect s.ctr with _ | v
      · simp [stripSt]
      · dsimp only
        have hused : (stripSt pk s).used = s.used := rfl
        rw [hused]
        split_ifs with hid
        · simp [stripSt]
          rw [simulateQ_liftM_probComp _ (fun _ => rfl)]
          refine congrArg (· <$> _) (funext fun a => ?_)
          rw [← stripCache_cacheQuery (hR := _) (hS := _)]
          rfl
        · simp [stripSt]
    · simp [stripSt, toSl]
  · rcases q with ⟨i, a, m⟩
    cases i <;> rfl
  · simp [origImpl, fwdImpl, toSl, liftImpl, slSimImpl]

/-- The forwarding simulator answered by `toSl`, as one handler. -/
noncomputable def fwdGame {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) (T : HslTab vp.params Yt MB) :
    QueryImpl (ISpec K Yt Dg MB yb Msg) (StateT (FwdSt Yt Dg Msg) (OracleComp (SlAdvSpec I))) :=
  fun q => StateT.mk fun s => simulateQ (toSl enc sf.pkSf T) ((fwdImpl d sf pk pkSl q).run s)

/-- **The whole run**: the composed simulator with the seed stripped is the forwarding simulator
answered by `toSl`. -/
theorem origImpl_run {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) (T₀ : HslTab vp.params Yt MB) {α : Type}
    (oa : OracleComp (ISpec K Yt Dg MB yb Msg) α) (s : SlSimSt I Msg) :
    Prod.map id (stripSt pk) <$> (simulateQ (origImpl enc d sf pk pkSl) oa).run s =
      simulateQ (toSl enc sf.pkSf pk.hsl)
        ((simulateQ (fwdImpl d sf (withHsl pk T₀) pkSl) oa).run (stripSt pk s)) := by
  rw [OracleComp.map_run_simulateQ_eq_of_query_map_eq (origImpl enc d sf pk pkSl)
    (fwdGame enc d sf (withHsl pk T₀) pkSl pk.hsl) (stripSt pk)
    (fun t s => origImpl_step enc d sf pk pkSl T₀ t s) oa s]
  exact (simulateQ_StateT_compose (fwdImpl d sf (withHsl pk T₀) pkSl) (toSl enc sf.pkSf pk.hsl)
    (fwdGame enc d sf (withHsl pk T₀) pkSl pk.hsl) (fun _ _ => rfl) oa _).symm

/-- **The post-PRF adversary of a lifted forger is `advO` answered by `toSl`**, whenever the
structure phase left the `H_msg^sf` cache empty. -/
theorem advRun_eq {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) A.State) (hd : d.cache = ∅) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt) (T₀ : HslTab vp.params Yt MB) :
    (shrincsSlAdv I Msg enc (lift enc A).toShrincsAdversary).run d sf pk pkSl =
      simulateQ (toSl enc sf.pkSf pk.hsl) (advO enc A d sf (withHsl pk T₀) pkSl) := by
  unfold shrincsSlAdv advO
  dsimp only
  split_ifs with h
  swap
  · simp
  · have hforge : (lift enc A).toShrincsAdversary.forge d.st d.S (pk, pkSl, sf.pkSf) =
        simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk)
          (simulateQ (liftImpl K Yt Dg MB yb Msg pk) (A.forge d.st d.S (pk.k, pkSl, sf.pkSf))) :=
      rfl
    have hs0 : stripSt pk (⟨d.cache, [], 0, []⟩ : SlSimSt I Msg) = ⟨∅, [], 0, []⟩ := by
      rw [hd]; rfl
    have hcomp : simulateQ (origImpl enc d sf pk pkSl) (A.forge d.st d.S (pk.k, pkSl, sf.pkSf)) =
        simulateQ (slSimImpl I Msg enc d sf pk pkSl)
          (simulateQ (eraseThImpl I (Shrincs.advSpec I Msg) pk)
            (simulateQ (liftImpl K Yt Dg MB yb Msg pk) (A.forge d.st d.S (pk.k, pkSl, sf.pkSf)))) := by
      simp only [origImpl, QueryImpl.simulateQ_compose]
    rw [hforge]
    erw [← hcomp]
    rw [simulateQ_map, ← hs0, ← origImpl_run enc d sf pk pkSl T₀, Functor.map_map, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun o => ?_)
    simp only [fwdPost, Prod.map, stripSt, id]
    by_cases hc : d.S.Valid vp.params.hsf ∧ o.1.1 ∉ o.2.log
    · simp only [hc, and_self, not_false_eq_true, ↓reduceIte]
      rcases o with ⟨⟨m, sig⟩, st⟩
      cases sig <;> rfl
    · simp only [hc, ↓reduceIte]

/-- A lifted coin computation leaves the random-oracle cache unchanged. -/
theorem cache_of_mem_support_liftComp {ι : Type} {hs : OracleSpec ι} [hι : DecidableEq ι]
    [hS : ∀ t, SampleableType (hs.Range t)] {α : Type} (oa : ProbComp α) (z : α × hs.QueryCache)
    (hz : z ∈ support ((simulateQ hs.romImpl (OracleComp.liftComp oa (unifSpec + hs))).run ∅)) :
    z.2 = ∅ := by
  rw [OracleComp.liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run, support_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

/-- **The structure phase of a lifted forger leaves the `H_msg^sf` cache empty** (it makes no
oracle query). -/
theorem setupHybS_cache_eq {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) (lift enc A).toShrincsAdversary.State)
    (hd : d ∈ support (setupHybS I Msg enc (lift enc A).toShrincsAdversary)) : d.cache = ∅ := by
  unfold setupHybS at hd
  rw [mem_support_bind_iff] at hd
  obtain ⟨z, hz, hd⟩ := hd
  rw [mem_support_bind_iff] at hd
  obtain ⟨ys, -, hd⟩ := hd
  rw [mem_support_bind_iff] at hd
  obtain ⟨u, -, hd⟩ := hd
  rw [support_pure, Set.mem_singleton_iff] at hd
  rw [hd]
  exact cache_of_mem_support_liftComp (hι := _) (hS := _) _ _ hz

/-! ## Query counts of `advO` -/

section Bounds

variable (K Yt Dg MB yb Msg)

/-- A signing query of `advO`. -/
def IsOSign : (OSpec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- An `H_msg^sl` query of `advO`. -/
def IsOHsl : (OSpec K Yt Dg MB yb Msg).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance : DecidablePred (IsOSign K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | _ | _ <;> simp only [IsOSign] <;> infer_instance
instance : DecidablePred (IsOHsl K Yt Dg MB yb Msg) := fun x => by
  rcases x with _ | _ | _ <;> simp only [IsOHsl] <;> infer_instance

variable {K Yt Dg MB yb Msg}

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [Fintype Dg] [Fintype Msg]
  [Nontrivial Msg] in
theorem liftM_prob_bound (p : (OSpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl n)) {α : Type} (oa : ProbComp α) :
    (liftM oa : OracleComp (OSpec K Yt Dg MB yb Msg) α).IsQueryBoundP p 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with n | _
    · exact absurd ht (hp n)
    · rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [Fintype Dg] [Fintype Msg]
  [Nontrivial Msg] in
theorem fwdImpl_step {State : Type} (d : Setup I (BMsg I Msg) State) (sf : SfPrecomp I)
    (pk : Seed vp.params K Yt Dg MB) (pkSl : Yt)
    (p : (OSpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (pI : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred pI]
    (hcoin : ∀ n, ¬ p (.inl n))
    (hsign : ∀ m, p (.inr (.inl m)) → pI (.inl (.inr (m, true))))
    (hhsl : ∀ x, p (.inr (.inr x)) → pI (.inr (.inr x)))
    (t : (ISpec K Yt Dg MB yb Msg).Domain) (s : FwdSt Yt Dg Msg) :
    ((fwdImpl d sf pk pkSl t).run s).IsQueryBoundP p (if pI t then 1 else 0) := by
  have hq : ∀ (u : (OSpec K Yt Dg MB yb Msg).Domain) (k : ℕ), (¬ p u ∨ 0 < k) →
      (liftM ((OSpec K Yt Dg MB yb Msg).query u) :
        OracleComp (OSpec K Yt Dg MB yb Msg) _).IsQueryBoundP p k := fun u k h =>
    (isQueryBoundP_query_iff _ _ _).2 (by rcases h with h | h <;> [exact fun h' => absurd h' h; exact fun _ => h])
  rcases t with ((n | x) | ⟨m, b⟩) | (q | x)
  · simp only [fwdImpl, StateT.run_monadLift]
    exact hq _ _ (Or.inl (hcoin n))
  · simp only [fwdImpl, StateT.run_mk]
    rcases s.roCache.toFn x with _ | dig
    · rw [isQueryBoundP_map_iff]
      exact (liftM_prob_bound p hcoin _).mono (Nat.zero_le _)
    · exact isQueryBoundP_pure _ _ _
  · cases b
    · suffices h0 : ((fwdImpl d sf pk pkSl (.inl (.inr (m, false)))).run s).IsQueryBoundP p 0 from
        h0.mono (Nat.zero_le _)
      simp only [fwdImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind]
      rcases d.S.leafSelect s.ctr with _ | v
      · simp
      · dsimp only
        split_ifs
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          exact isQueryBoundP_bind (n := 0) (m := 0) (liftM_prob_bound p hcoin _)
            fun _ _ => by simp
        · simp
    · by_cases hs : p (.inr (.inl m))
      · simp only [fwdImpl, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
          StateT.run_monadLift, StateT.run_set, StateT.run_pure, bind_assoc,
          hsign m hs]
        exact (isQueryBoundP_bind (n := 1) (m := 0) (hq _ _ (Or.inr one_pos))
          fun _ _ => by simp).mono le_rfl
      · simp only [fwdImpl, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
          StateT.run_monadLift, StateT.run_set, StateT.run_pure, bind_assoc]
        exact (isQueryBoundP_bind (n := 0) (m := 0) (hq _ _ (Or.inl hs))
          fun _ _ => by simp).mono (Nat.zero_le _)
  · exact isQueryBoundP_pure _ _ _
  · by_cases hs : p (.inr (.inr x))
    · simp only [fwdImpl, StateT.run_monadLift, hhsl x hs,
        ↓reduceIte]
      exact hq _ _ (Or.inr one_pos)
    · simp only [fwdImpl, StateT.run_monadLift]
      exact hq _ _ (Or.inl hs)

theorem advO_bound {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) A.State) (sf : SfPrecomp I) (pk : Seed vp.params K Yt Dg MB)
    (pkSl : Yt) (p : (OSpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred p]
    (pI : (ISpec K Yt Dg MB yb Msg).Domain → Prop) [DecidablePred pI]
    (hcoin : ∀ n, ¬ p (.inl n))
    (hsign : ∀ m, p (.inr (.inl m)) → pI (.inl (.inr (m, true))))
    (hhsl : ∀ x, p (.inr (.inr x)) → pI (.inr (.inr x))) {n : ℕ}
    (hA : ∀ st S pk', (A.forge st S pk').IsQueryBoundP pI n) :
    (advO enc A d sf pk pkSl).IsQueryBoundP p n := by
  unfold advO
  split_ifs
  swap
  · exact isQueryBoundP_pure (p := p) _ _
  · rw [isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (hA _ _ _)
      (fwdImpl_step d sf pk pkSl p pI hcoin hsign hhsl) _

/-- `advO` makes at most `q_s` signing queries. -/
theorem advO_signBound {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) A.State) (sf : SfPrecomp I) (pk : Seed vp.params K Yt Dg MB)
    (pkSl : Yt) : (advO enc A d sf pk pkSl).IsQueryBoundP (IsOSign K Yt Dg MB yb Msg) qs :=
  advO_bound enc A d sf pk pkSl _ (IsSignQ K Yt Dg MB yb Msg) (fun _ h => h)
    (fun _ _ => trivial) (fun _ h => h.elim) A.signBound

/-- `advO` makes at most `ξ` `H_msg^sl` queries. -/
theorem advO_hslBound {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ)
    (d : Setup I (BMsg I Msg) A.State) (sf : SfPrecomp I) (pk : Seed vp.params K Yt Dg MB)
    (pkSl : Yt) : (advO enc A d sf pk pkSl).IsQueryBoundP (IsOHsl K Yt Dg MB yb Msg) ξ :=
  advO_bound enc A d sf pk pkSl _ (IsHslQ K Yt Dg MB yb Msg) (fun _ h => h)
    (fun _ h => h.elim) (fun _ _ => trivial) A.hslBound

end Bounds

end Run

end ShrincsSecurity.Ideal

end
