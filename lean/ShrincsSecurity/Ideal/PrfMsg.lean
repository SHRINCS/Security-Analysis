module

public import ShrincsSecurity.Ideal.Forger
public import ShrincsSecurity.Ideal.PrfTable
public import ShrincsSecurity.Shrincs.PrfMsgBound
public import ShrincsSecurity.Shrincs.PrfBound

/-!
# The `PRF_msg` term in the ideal model

`SHRINCS-Security-Analysis.pdf`, Claim 4.12 (the hop `GAME.1 → GAME.2`, reduction `B₂`) read in
the classical ideal model of Assumption 4.1. In the ideal bundle the key `SK.prf` is a uniformly
random table and `PRF_msg(SK.prf, x) = SK.prf (encPrfMsg x)` (`Ideal/Primitives.lean`), so the real
oracle of `B_prfmsg` is a uniformly random function of the encoded input and its ideal oracle a
lazily sampled random function of the input. The reduction `B_prfmsg` (`Shrincs/Games.lean`)
queries `PRF_msg` only

* on the stateless path at `(opt_rand, M')`, `M'` the FIPS 205 encoded message, and
* on the stateful path at `(PK.seed, idx, M̃)`, with the one `PK.seed` it sampled, `idx` the
  identifier of an anchor of the valid committed structure (one-byte height, eight-byte index),
  and `M̃` the bound message.

The encoding `encPrfMsg` is injective on these inputs provided the encoded messages have at most
`MB` bytes (`MsgFits`). Hence the two worlds agree and the advantage is `0`
(`prfAdv_prfMsg_eq_zero`). The paper's term `ξ/|K|` for `PRF_msg` is the price of a forger oracle
for `PRF_msg` at keys of its choice; `IdealForgerX` has that oracle and the final theorem pays the
term (`Ideal/PrfAccess.lean`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Byte Bytes)
open Fxmss.Rom (Keys skOf pkSfOf)
open PrfTable (FunQ)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type} (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

variable (K Yt Dg MB yb Msg) in
/-- **The encoded messages fit**: the FIPS 205 encoded message `M'` of the stateless path and the
bound message `M̃` of the stateful path have at most `MB` bytes, for every message and key. -/
def MsgFits : Prop :=
  ∀ (pkSl pkSf : Yt) (m : Msg),
    (slMsg I Msg enc pkSf m).length ≤ MB ∧ (bmBytes I Msg enc pkSl m).length ≤ MB

/-- The inputs of `PRF_msg` queried by `B_prfmsg` at `PK.seed = pk`: messages of at most `MB`
bytes, and on the stateful path the seed `pk` and an in-range leaf identifier. -/
def MsgGood (pk : Seed vp.params K Yt Dg MB) : PrfMsgInput (Seed vp.params K Yt Dg MB) Yt → Prop
  | .sl _ m => m.length ≤ MB
  | .sf pk' id m => pk' = pk ∧ id.height < 256 ∧ id.index < 2 ^ 64 ∧ m.length ≤ MB

theorem encIdx_inj {a b : LeafId} (ha : a.height < 256 ∧ a.index < 2 ^ 64)
    (hb : b.height < 256 ∧ b.index < 2 ^ 64) (h : encIdx a = encIdx b) : a = b := by
  simp only [encIdx, ha, hb, and_self, dite_true] at h
  have h' := Prod.mk.inj (Option.some.inj h)
  exact LeafId.ext (Fin.mk.inj_iff.1 h'.1) (Fin.mk.inj_iff.1 h'.2)

omit [Inhabited Dg] in
/-- `encPrfMsg` is injective on the inputs queried at one seed. -/
theorem encPrfMsg_injOn (pk : Seed vp.params K Yt Dg MB) :
    Set.InjOn (encPrfMsg (P := vp.params) (K := K) (Yt := Yt) (Dg := Dg) (MB := MB))
      {x | MsgGood pk x} := by
  rintro (⟨r, m⟩ | ⟨pk₁, id₁, m₁⟩) hx (⟨r', m'⟩ | ⟨pk₂, id₂, m₂⟩) hy h
  · have h' := Prod.mk.inj (Sum.inl.inj h)
    rw [h'.1, encL_inj hx hy h'.2]
  · simp [encPrfMsg] at h
  · simp [encPrfMsg] at h
  · obtain ⟨rfl, h₁, h₁', hm₁⟩ := hx
    obtain ⟨rfl, h₂, h₂', hm₂⟩ := hy
    have h' := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2
    rw [encIdx_inj ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ h'.1, encL_inj hm₁ hm₂ h'.2]

/-! ## The queries of `B_prfmsg` -/

section Queries

open PrfMsgBound

variable {G : PrfMsgInput (Seed vp.params K Yt Dg MB) Yt → Prop}

theorem run_liftM_cst {α : Type} (X : PrfMsgBound.MB I α) (s : CSt I Msg) :
    (liftM X : StateT (CSt I Msg) (PrfMsgBound.MB I) α).run s = (fun a => (a, s)) <$> X := by
  simp [StateT.run_monadLift]

/-- A computation without `PRF_msg` queries satisfies every query predicate. -/
theorem allQ_of_bound0 {α : Type} {oa : OracleComp (PrfMsgSpec I) α}
    (h : oa.IsQueryBoundP Notions.IsPRFQuery 0) : oa.AllQueriesSatisfy (FunQ G) := by
  rw [← isQueryBoundP_zero_iff]
  exact h.of_imp fun t ht => by
    rcases t with n | x
    · exact absurd trivial ht
    · trivial

variable [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg]

omit [Fintype K] [SampleableType K] [DecidableEq Dg] [SampleableType Dg] in
theorem allQ_slSignM (hfit : MsgFits K Yt Dg MB yb Msg enc) (pk : Seed vp.params K Yt Dg MB)
    (pkSl pkSf : Yt) (msg : Msg) (c : SecCache I) :
    ((slSignM I Msg enc (secB I) (rndB I) pk pkSl pkSf msg).run c).AllQueriesSatisfy
      (FunQ (MsgGood pk)) := by
  unfold slSignM
  simp only [tail_eq, StateT.run_bind]
  refine allQueriesSatisfy_bind (allQ_of_bound0 (liftP_run_bound I _ c)) fun p =>
    allQueriesSatisfy_bind ?_ fun p' => allQ_of_bound0 (Φ_bound I _ _)
  simp only [rndB, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (hfit pkSl pkSf msg).1)
    fun _ => allQueriesSatisfy_pure _ _

variable [DecidableEq Msg]

omit [Fintype K] [SampleableType K] [DecidableEq Dg] in
/-- One step of `B_prfmsg`'s signing phase queries only inputs of `MsgGood`. -/
theorem allQ_step (hfit : MsgFits K Yt Dg MB yb Msg enc) (Kk : Keys I)
    (hS : Kk.S.Valid vp.params.hsf) (sk : LeafId → ℕ → Yt) (t : (advSpec I Msg).Domain)
    (s : CSt I Msg) (c : SecCache I) :
    ((((implC I Msg enc (secB I) (rndB I) Kk sk) t).run s).run c).AllQueriesSatisfy
      (FunQ (MsgGood Kk.pk)) := by
  rcases t with (n | x) | q
  · simp only [implC, QueryImpl.add_apply_inl]
    rw [QueryImpl.liftTarget_apply, run_liftP2]
    exact PrfTable.allQ_map _ (allQ_of_bound0 (liftM_bound I _))
  · simp only [implC, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    exact allQ_of_bound0 (roStepC_bound I Msg x s c)
  · simp only [implC, QueryImpl.add_apply_inr]
    unfold signStepC
    split
    · simp only [StateT.run_bind]
      rw [run_liftM_cst]
      simp only [StateT.run_map, bind_map_left]
      exact allQueriesSatisfy_bind (allQ_slSignM enc hfit _ _ _ _ c)
        fun a => by simp [StateT.run_modify]
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split
      · simp [StateT.run_modify]
      · rename_i v hv
        simp only [StateT.run_bind]
        rw [run_liftM_cst]
        simp only [StateT.run_map, bind_map_left, rndB, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        have hA := hS.leafSelect_mem _ _ hv
        refine (allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨?_, fun u => ?_⟩
        · refine ⟨rfl, ?_, hS.anchor_idx_lt v hA, (hfit Kk.pkSl Kk.pkSf q.1).2⟩
          have := vp.valid.hsf_le
          simp only [Node.toLeafId]
          omega
        · exact allQueriesSatisfy_bind (allQ_of_bound0 (roStepC_bound I Msg _ s c))
            fun a => by simp [StateT.run_modify]

omit [DecidableEq Dg] in
/-- The signing phase of `B_prfmsg` queries only inputs of `MsgGood`. -/
theorem allQ_phase2C (hfit : MsgFits K Yt Dg MB yb Msg enc) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme I Msg enc) qs) (st : A.State) (Kk : Keys I)
    (hS : Kk.S.Valid vp.params.hsf) (sk : LeafId → ℕ → Yt) (s : CSt I Msg) (c : SecCache I) :
    (((phase2C I Msg enc A st Kk (secB I) (rndB I) sk).run s).run c).AllQueriesSatisfy
      (FunQ (MsgGood Kk.pk)) := by
  unfold phase2C
  simp only [StateT.run_bind]
  have hsim := OracleComp.simulateQ_flattenStateT_run
    (implC I Msg enc (secB I) (rndB I) Kk sk) (A.forge st Kk.S Kk.toPK) s c
  have hsim' : ((simulateQ (implC I Msg enc (secB I) (rndB I) Kk sk)
      (A.forge st Kk.S Kk.toPK)).run s).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implC I Msg enc (secB I) (rndB I) Kk sk).flattenStateT
          (A.forge st Kk.S Kk.toPK)).run (s, c) := by
    rw [hsim]; simp
  rw [hsim', bind_map_left]
  refine allQueriesSatisfy_bind ?_ fun z => ?_
  · refine aqs_simulateQ_run _ (fun t s' => ?_) _ (s, c)
    simp only [QueryImpl.flattenStateT, StateT.run_mk]
    exact PrfTable.allQ_map _ (allQ_step enc hfit Kk hS sk t s'.1 s'.2)
  · exact allQueriesSatisfy_bind (allQ_of_bound0 (verifyC_bound I Msg enc Kk _ _ _ _))
      fun a => by simp

end Queries

variable [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg]

omit [DecidableEq Dg] in
/-- The real and ideal worlds of `B_prfmsg` agree in distribution. -/
theorem idealEq_Bprfmsg (hfit : MsgFits K Yt Dg MB yb Msg enc) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme I Msg enc) qs) :
    PrfTable.IdealEq (C := PrfMsgCode K Yt MB)
      (encPrfMsg (P := vp.params) (K := K) (Yt := Yt) (Dg := Dg) (MB := MB))
      (Bprfmsg I Msg enc A) := by
  unfold Bprfmsg
  refine PrfTable.idealEq_liftM_bind _ _ fun z _ => ?_
  split
  · exact PrfTable.idealEq_pure _ _
  rename_i hv
  refine PrfTable.idealEq_liftM_bind _ _ fun pk _ => ?_
  refine PrfTable.idealEq_liftM_bind _ _ fun f _ => ?_
  refine PrfTable.idealEq_of_allQ _ (MsgGood pk) (encPrfMsg_injOn pk) ?_
  simp only [StateT.run'_eq, StateT.run_bind]
  refine PrfTable.allQ_map _ (allQueriesSatisfy_bind
    (allQ_of_bound0 (PrfMsgBound.slRootM_bound I _ _)) fun r => ?_)
  simp only [StateT.run_map]
  exact PrfTable.allQ_map _ (allQ_phase2C enc hfit A _ ⟨z.1.1, pk, r.1, _⟩ (not_not.1 hv) _ _ _)

/-- **The `PRF_msg` term vanishes in the ideal model**: `SK.prf` is a uniform table and
`B_prfmsg` queries `PRF_msg` only at inputs that `encPrfMsg` separates, so the real and the ideal
world of Definition 4.3 have the same distribution. -/
theorem prfAdv_prfMsg_eq_zero (hfit : MsgFits K Yt Dg MB yb Msg enc) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme I Msg enc) qs) :
    Notions.prfAdv (Notions.KeyedHash.toPRF (prfMsgF I)) (BprfmsgAdv I Msg enc A) = 0 :=
  PrfTable.prfAdvantage_eq_zero (C := PrfMsgCode K Yt MB) (R := Yt) encPrfMsg
    (Notions.KeyedHash.toPRF (prfMsgF I)) Prod.snd PrfTable.snd_uniformSample_prod
    (fun _ _ => rfl) (idealEq_Bprfmsg enc hfit A)

/-- **The `PRF_msg` term of Theorem 4.1 for a lifted ideal forger is `0`.** -/
theorem prfAdv_prfMsg_lift_eq_zero [Fintype Msg] [Nontrivial Msg]
    (hfit : MsgFits K Yt Dg MB yb Msg enc) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.prfAdv (Notions.KeyedHash.toPRF (prfMsgF I))
      (BprfmsgAdv I Msg enc (lift enc A).toShrincsAdversary) = 0 :=
  prfAdv_prfMsg_eq_zero enc hfit _

end ShrincsSecurity.Ideal

end
