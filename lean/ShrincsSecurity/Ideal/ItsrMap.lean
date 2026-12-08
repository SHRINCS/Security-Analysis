module

public import ShrincsSecurity.Slhdsa.PostPrf
public import HashSig.SLHDSA.Security.DigestTransport

/-!
# `MAP` has equal fibres (Remark F.1)

`SHRINCS-Security-Analysis.pdf`, Remark F.1 (Appendix F): the classical ITSR bound is proved for a
random oracle with values in the digest space, and transfers to `G = MAP ∘ H` for a random oracle
`H` with byte values because `MAP` maps the uniform distribution to the uniform distribution.

For the SLH-DSA map `Slhdsa.slMap` (split the `m`-byte digest into the FORS message, the tree and
the leaf index; read the `k` FORS indices) we prove the stronger statement the transfer needs:
every fibre has the same size `2^s`, `s` the number of slack bits of the three byte slices. VCVio
proves the fibre count for its packed decoding `coveringDigest`; `slMap` is that decoding
followed by the injective unpacking `(tree, leaf) ↦ tree · 2^{h'} + leaf`.

Consequently the bytes split as `Bytes m ≃ Digest × Fin (2^s)` with first component `slMap`
(`slMapEquiv`): a uniform byte table is a uniform digest table and an independent uniform table
of slack values.
-/

@[expose] public section

namespace ShrincsSecurity.Ideal

open SLHDSA (Bytes layerTreeHeight)
open SLHDSA.Security (BottomPosition)
open SLHDSA.DigestTransport (coveringDigest card_fiber_coveringDigest mdSlack treeSlack leafSlack)

/-! ## A map with equal fibres splits its domain -/

section FibreSplit

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- **Splitting along equal fibres.** A map whose fibres all have `N` elements is the first
component of an equivalence `A ≃ B × Fin N`. -/
noncomputable def fibreEquiv (f : A → B) (N : ℕ)
    (hf : ∀ b, (Finset.univ.filter fun a => f a = b).card = N) : A ≃ B × Fin N :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype]; exact hf b)).trans (Equiv.sigmaEquivProd B (Fin N)))

omit [Fintype B] in
theorem fibreEquiv_fst (f : A → B) (N : ℕ)
    (hf : ∀ b, (Finset.univ.filter fun a => f a = b).card = N) (a : A) :
    (fibreEquiv f N hf a).1 = f a := rfl

end FibreSplit

/-! ## The fibres of `slMap` -/

section SlMap

variable (vp : Scheme.ValidatedParams)

theorem layerTreeHeight_add :
    layerTreeHeight vp.sl 0 + vp.sl.params.hp = vp.sl.params.h := by
  have hh : vp.params.slParams.h = vp.params.slParams.d * vp.params.slParams.hp :=
    vp.sl.valid.h_eq_layers
  have hd : 0 < vp.params.slParams.d := vp.sl.valid.d_pos
  have hle : vp.params.slParams.hp ≤ vp.params.slParams.d * vp.params.slParams.hp :=
    Nat.le_mul_of_pos_left _ hd
  simp only [layerTreeHeight, zero_add, Nat.sub_mul, one_mul]
  omega

/-- The packed form `(tree · 2^{h'} + leaf, J)` of an ITSR digest, the digest type of VCVio's
`coveringDigest`. -/
def packDigest (z : ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a)) :
    KeyedHash.Covering.Digest vp.sl.params.h vp.sl.params.a vp.sl.params.k :=
  (⟨z.1.tree.val * 2 ^ vp.sl.params.hp + z.1.leaf.val, by
    have h1 := z.1.tree.isLt
    have h2 := z.1.leaf.isLt
    calc z.1.tree.val * 2 ^ vp.sl.params.hp + z.1.leaf.val
        < z.1.tree.val * 2 ^ vp.sl.params.hp + 2 ^ vp.sl.params.hp := by omega
      _ = (z.1.tree.val + 1) * 2 ^ vp.sl.params.hp := by ring
      _ ≤ 2 ^ layerTreeHeight vp.sl 0 * 2 ^ vp.sl.params.hp := Nat.mul_le_mul_right _ h1
      _ = 2 ^ vp.sl.params.h := by rw [← pow_add, layerTreeHeight_add vp]⟩, z.2)

theorem packDigest_injective : Function.Injective (packDigest vp) := by
  rintro ⟨⟨t₁, l₁⟩, J₁⟩ ⟨⟨t₂, l₂⟩, J₂⟩ h
  simp only [packDigest, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hl₁ := l₁.isLt
  have hl₂ := l₂.isLt
  have hm := congrArg (· % 2 ^ vp.sl.params.hp) h1
  have hd := congrArg (· / 2 ^ vp.sl.params.hp) h1
  simp only [Nat.mul_add_mod_of_lt hl₁, Nat.mul_add_mod_of_lt hl₂] at hm
  simp only [mul_comm _ (2 ^ vp.sl.params.hp), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hl₁, Nat.div_eq_of_lt hl₂, add_zero] at hd
  have ht : t₁ = t₂ := Fin.ext hd
  have hl : l₁ = l₂ := Fin.ext hm
  subst ht; subst hl; rfl

theorem ofDigestParts_val (parts : SLHDSA.DigestParts vp.sl.params) :
    (BottomPosition.ofDigestParts vp.sl parts).tree.val = parts.idxTree.val ∧
      (BottomPosition.ofDigestParts vp.sl parts).leaf.val = parts.idxLeaf.val := by
  have h := BottomPosition.forsAdrs_ofDigestParts vp.sl parts
  exact ⟨(congrArg SLHDSA.Adrs.tree h).trans (by rfl),
    (congrArg SLHDSA.Adrs.getKeyPairAddress h).trans (by rfl)⟩

theorem packDigest_slMap (b : Bytes vp.sl.params.m) :
    packDigest vp (Slhdsa.slMap vp b) = coveringDigest vp.sl b := by
  have hv := ofDigestParts_val vp (SLHDSA.splitDigest vp.sl.params b)
  refine Prod.ext (Fin.ext ?_) (funext fun i => Fin.ext ?_)
  · rw [SLHDSA.DigestTransport.coveringDigest_fst_val]
    change (BottomPosition.ofDigestParts vp.sl _).tree.val * _ +
      (BottomPosition.ofDigestParts vp.sl _).leaf.val = _
    rw [hv.1, hv.2]
  · rw [SLHDSA.DigestTransport.coveringDigest_snd_val]
    rfl

/-- The number of slack bits of an `H_msg^sl` digest. -/
def slSlack : ℕ :=
  mdSlack vp.sl.params + treeSlack vp.sl.params + leafSlack vp.sl.params

/-- **Remark F.1, fibre form**: every fibre of `slMap` has `2^s` elements. -/
theorem card_fiber_slMap
    (z : ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a)) :
    (Finset.univ.filter fun b : Bytes vp.sl.params.m => Slhdsa.slMap vp b = z).card =
      2 ^ slSlack vp := by
  have h : (Finset.univ.filter fun b : Bytes vp.sl.params.m => Slhdsa.slMap vp b = z) =
      Finset.univ.filter fun b => coveringDigest vp.sl b = packDigest vp z := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← packDigest_slMap]
    exact (packDigest_injective vp).eq_iff.symm
  rw [h, card_fiber_coveringDigest]
  rfl

/-- **The split of the digest bytes**: `Bytes m ≃ Digest × Fin (2^s)` with first component
`slMap`. -/
noncomputable def slMapEquiv :
    Bytes vp.sl.params.m ≃
      ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a) × Fin (2 ^ slSlack vp) :=
  fibreEquiv (Slhdsa.slMap vp) _ (card_fiber_slMap vp)

theorem slMapEquiv_fst (b : Bytes vp.sl.params.m) : (slMapEquiv vp b).1 = Slhdsa.slMap vp b :=
  rfl

theorem slMap_slMapEquiv_symm
    (z : ITSR.Digest (BottomPosition vp.sl) vp.sl.params.k (2 ^ vp.sl.params.a))
    (c : Fin (2 ^ slSlack vp)) : Slhdsa.slMap vp ((slMapEquiv vp).symm (z, c)) = z := by
  rw [← slMapEquiv_fst, Equiv.apply_symm_apply]

/-! ## The instance space -/

/-- Bottom positions are pairs (tree, leaf). -/
def bottomEquiv :
    BottomPosition vp.sl ≃ Fin (2 ^ layerTreeHeight vp.sl 0) × Fin (2 ^ vp.sl.params.hp) where
  toFun p := (p.tree, p.leaf)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : SampleableType (BottomPosition vp.sl) :=
  SampleableType.ofEquiv (bottomEquiv vp).symm

/-- There are `2^h` bottom positions. -/
theorem card_bottomPosition : Fintype.card (BottomPosition vp.sl) = 2 ^ vp.sl.params.h := by
  rw [Fintype.card_congr (bottomEquiv vp), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← pow_add]
  rw [layerTreeHeight_add]

/-- The instance probability is `θ = 2^{-h}`. -/
theorem theta_bottomPosition : ITSR.theta (BottomPosition vp.sl) = 1 / 2 ^ vp.sl.params.h := by
  rw [ITSR.theta, card_bottomPosition]
  push_cast; rfl

end SlMap

end ShrincsSecurity.Ideal

end
