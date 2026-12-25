module

public import ShrincsSecurity.Ideal.Forger
public import ShrincsSecurity.Ideal.PrfTable
public import ShrincsSecurity.Shrincs.PrfBound

/-!
# The `PRF` term in the ideal model

`SHRINCS-Security-Analysis.pdf`, Claim 4.11 (the hop `GAME.0 → GAME.1`, reduction `B₁`) read in
the classical ideal model of Assumption 4.1. In the ideal bundle the key `SK.seed` is a uniformly
random table and `PRF(PK.seed, SK.seed, ADRS) = SK.seed (k, encA ADRS)`, `k` the visible part of
`PK.seed` (`Ideal/Primitives.lean`). The reduction `B_prf` (`Shrincs/Games.lean`) samples `PK.seed`
itself and queries its `PRF` oracle only at the points `(PK.seed, ADRS)` of `prfInputs`
(`Shrincs/PrfBound.lean`): the `SF_WOTS_C_PRF` addresses of the committed structure and the
secret-key addresses of the hypertree. On one seed, `(PK.seed, ADRS) ↦ (k, encA ADRS)` is injective
on in-range addresses, so the real oracle (a uniform function of the encoded input) and the ideal
oracle (a lazily sampled function of the input) agree, and the advantage is `0`
(`prfAdv_prf_eq_zero`).

## The address ranges

`encA` separates addresses whose fields fit the byte widths of the compressed `ADRS` (M §2.2).

* `SF_WOTS_C_PRF` addresses: one-byte heights and eight-byte indices hold for every valid
  structure (`hsf ≤ 255`, anchor indices `< 2^64`); the chain index needs `lsf ≤ 2^32`; the
  payload word `shape ‖ depth ‖ 0²` (`Structure.tag`, an unconstrained natural number in the
  formalisation) needs `tag < 2^32`, a hypothesis on the forger's structures (`TagsFit`).
* Hypertree secret-key addresses (`slSecretList`): layer `< d`, tree `< 2^((d−1)h')`, key pair
  `< 2^h'`, chain `< len`, FORS leaf `< k · 2^a`; `SlWordsFit` states that these fit, and holds at
  the SHRINCS parameters (`slWordsFit_shrincs`).

For the lifted forger of `IdealForger` the advantage is `0`. The paper's term `ξ/|K|` for `PRF` is
the price of a forger oracle for `PRF` at keys of its choice; `IdealForgerX` has that oracle and the
final theorem pays the term (`Ideal/PrfAccess.lean`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Bytes wotsSkAdrs forsSkAdrs)
open SLHDSA.Security
open Fxmss.Rom (Keys SkIdx)
open PrfTable (FunQ)

/-! ## Address ranges -/

/-- **The hypertree addresses fit the compressed `ADRS`**: at most `256` layers, trees of a layer
indexed by eight bytes, key pairs, chains and FORS leaves by four bytes. -/
def SlWordsFit (p : SLHDSA.Params) : Prop :=
  p.d ≤ 256 ∧ (p.d - 1) * p.hp ≤ 64 ∧ p.hp ≤ 32 ∧ p.len ≤ 2 ^ 32 ∧ p.k * p.t ≤ 2 ^ 32

theorem slWordsFit_shrincs : SlWordsFit shrincs.slParams := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem addrType_toCode_lt (t : SLHDSA.AddrType) : t.toCode < 256 := by
  cases t <;> decide

/-- Every secret-key address of the hypertree is in range. -/
theorem inRange_of_mem_slSecretList {vp : SLHDSA.ValidatedParams} (hW : SlWordsFit vp.params)
    {a : Adrs} (ha : a ∈ slSecretList vp) : InRange a := by
  obtain ⟨hd, hh, hp, hlen, hkt⟩ := hW
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨⟨pos, i⟩, -, rfl⟩ := List.mem_map.1 ha
    have htree : pos.tree.val < 2 ^ 64 := lt_of_lt_of_le pos.tree.isLt
      (Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.mul_le_mul_right _ (by omega)) hh))
    have hleaf : pos.leaf.val < 2 ^ 32 :=
      lt_of_lt_of_le pos.leaf.isLt (Nat.pow_le_pow_right (by norm_num) hp)
    simp only [InRange, wotsSkAdrs, wotsInstanceAdrs, SLHDSA.wotsLeafAdrs,
      SLHDSA.LayerPosition.toAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
      Adrs.setChainAddress, Adrs.getKeyPairAddress, Adrs.setLayerAddress, Adrs.setTreeAddress]
    exact ⟨by omega, htree, addrType_toCode_lt _, hleaf, by omega, by norm_num⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [forsLeafAddresses] at hb
    obtain ⟨⟨⟨pos, j⟩, l⟩, -, rfl⟩ := List.mem_map.1 hb
    have htree : pos.tree.val < 2 ^ 64 := lt_of_lt_of_le pos.tree.isLt
      (Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.mul_le_mul_right _ (by omega)) hh))
    have hleaf : pos.leaf.val < 2 ^ 32 :=
      lt_of_lt_of_le pos.leaf.isLt (Nat.pow_le_pow_right (by norm_num) hp)
    have hidx : j.val * vp.params.t + l.val < 2 ^ 32 := by
      refine lt_of_lt_of_le (Nat.add_lt_add_left l.isLt _) (le_trans ?_ hkt)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ j.isLt
    simp only [InRange, forsSkAdrs, SLHDSA.forsNodeAdrs, BottomPosition.forsAdrs,
      BottomPosition.toLayerPosition, SLHDSA.LayerPosition.toAdrs, Adrs.setTypeAndClear,
      Adrs.setKeyPairAddress, Adrs.setTreeHeight, Adrs.setTreeIndex, Adrs.getKeyPairAddress,
      Adrs.setLayerAddress, Adrs.setTreeAddress]
    exact ⟨by omega, htree, addrType_toCode_lt _, hleaf, by norm_num, hidx⟩

/-- Every `SF_WOTS_C_PRF` address of a valid structure with a four-byte tag is in range. -/
theorem inRange_sfPrfAdrs {vp : ValidatedParams} (hlsf : vp.params.lsf ≤ 2 ^ 32) {S : Structure}
    (hS : S.TreeValid vp.params.hsf) (htag : S.tag < 2 ^ 32) (i : SkIdx vp.params S) :
    InRange (sfPrfAdrs i) := by
  obtain ⟨⟨id, hid⟩, ch⟩ := i
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hid
  have := vp.valid.hsf_le
  have := ch.isLt
  simp only [InRange, sfPrfAdrs, SfAdrs.prfAdrs, SfAdrs.toAdrs, Node.toLeafId]
  exact ⟨by omega, hS.anchor_idx_lt v hv, by decide, htag, by omega, by norm_num⟩

/-! ## The encoding of `PRF` inputs -/

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}

/-- The encoded input of `PRF(PK.seed, ·, ADRS)`: the visible part of the seed and `encA ADRS`. -/
def encPrf (x : Seed vp.params K Yt Dg MB × Adrs) : K × Option AdrsCode := (x.1.k, encA x.2)

/-- The inputs queried by `B_prf` at `PK.seed = pk`: the seed `pk` and an in-range address. -/
def PrfGood (pk : Seed vp.params K Yt Dg MB) (x : Seed vp.params K Yt Dg MB × Adrs) : Prop :=
  x.1 = pk ∧ InRange x.2

theorem encPrf_injOn (pk : Seed vp.params K Yt Dg MB) : Set.InjOn encPrf {x | PrfGood pk x} := by
  rintro ⟨p₁, a₁⟩ ⟨hp₁, h₁⟩ ⟨p₂, a₂⟩ ⟨hp₂, h₂⟩ h
  dsimp only at hp₁ hp₂ h₁ h₂
  subst hp₁ hp₂
  rw [encA_inj h₁ h₂ (Prod.mk.inj h).2]

/-! ## The reduction `B_prf` -/

variable [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n} {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The committed structures carry a four-byte tag (the payload word `shape ‖ depth ‖ 0²` of
`SF_WOTS_C_PRF`, Table 3). -/
def TagsFit {α : Type} {ι : Type} {spec : OracleSpec ι} (oa : OracleComp spec (Structure × α)) :
    Prop :=
  ∀ z ∈ support oa, z.1.tag < 2 ^ 32

omit [DecidableEq Dg] in
/-- The real and ideal worlds of `B_prf` agree in distribution. -/
theorem idealEq_Bprf (hW : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32) {qs : ℕ}
    (A : Notions.ShrincsAdversary (scheme I Msg enc) qs) (htag : TagsFit A.chooseShape) :
    PrfTable.IdealEq (C := K × Option AdrsCode) encPrf (Bprf I Msg enc A) := by
  unfold Bprf
  refine PrfTable.idealEq_liftM_bind _ _ fun z hz => ?_
  have hz' : z.1 ∈ support A.chooseShape := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  split
  · exact PrfTable.idealEq_pure _ _
  rename_i hv
  have hS : z.1.1.TreeValid vp.params.hsf := (not_not.1 hv).toTreeValid
  refine PrfTable.idealEq_liftM_bind _ _ fun pk _ => ?_
  refine PrfTable.idealEq_liftM_bind _ _ fun skPrf _ => ?_
  refine PrfTable.idealEq_of_allQ _ (PrfGood pk) (encPrf_injOn pk) ?_
  refine AllQueriesSatisfy.mono (P := CachedPRF.InSet (prfInputs I z.1.1 pk)) ?_ ?_
  · refine allQueriesSatisfy_bind (aqs_tableList I _ (fun i => ?_) _) fun f =>
      allQueriesSatisfy_bind (aqs_slRootM I z.1.1 pk) fun pkSl =>
        aqs_map _ (aqs_phase2C I Msg enc A _ skPrf _ _ _)
    rw [PRFScheme.functionQuery, allQueriesSatisfy_query_iff]
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · rintro (n | x) hx
    · trivial
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨rfl, inRange_sfPrfAdrs hlsf hS (htag z.1 hz') i⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨rfl, inRange_of_mem_slSecretList hW (List.mem_toFinset.1 ha)⟩

omit [DecidableEq Dg] in
/-- **The `PRF` term vanishes in the ideal model**: `SK.seed` is a uniform table and `B_prf`
queries `PRF` only at inputs that `encPrf` separates, so the real and the ideal world of
Definition 4.3 have the same distribution. -/
theorem prfAdv_prf_eq_zero (hW : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    {qs qh₁ qh₂ L : ℕ} (A : Forger I Msg enc qs qh₁ qh₂ L) (htag : TagsFit A.chooseShape) :
    Notions.prfAdv (Notions.KeyedHash.toPRF (prfF I)) (BprfAdv I Msg enc A) = 0 := by
  refine (prfAdv_BprfAdv I Msg enc A).trans ?_
  exact PrfTable.prfAdvantage_eq_zero (C := K × Option AdrsCode) (R := Yt) encPrf
    (Notions.KeyedHash.toPRF (prfF I)) Prod.snd PrfTable.snd_uniformSample_prod
    (fun _ _ => rfl) (idealEq_Bprf enc hW hlsf A.toShrincsAdversary htag)

/-- **The `PRF` term of Theorem 4.1 for a lifted ideal forger is `0`** (its structures carry
four-byte tags, `IdealForger.tag_lt`). -/
theorem prfAdv_prf_lift_eq_zero [Fintype Msg] [Nontrivial Msg]
    (hW : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32) {qs qh L ξ : ℕ}
    (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) :
    Notions.prfAdv (Notions.KeyedHash.toPRF (prfF I))
      (BprfAdv I Msg enc (lift enc A).toForger) = 0 :=
  prfAdv_prf_eq_zero enc hW hlsf _ fun z hz => A.tag_lt z (by
    change z ∈ support (liftComp A.chooseShape _) at hz
    rwa [support_liftComp] at hz)

end ShrincsSecurity.Ideal

end
