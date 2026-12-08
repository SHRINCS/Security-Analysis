module

public import ShrincsSecurity.Complexity.Stateful
public import ShrincsSecurity.Scheme.Grinding

/-!
# The ideal primitive bundle (seed embedding)

`SHRINCS-Security-Analysis.pdf`, Assumption 4.1 (every named function is an independent uniformly
random function) and Section 6.3 (the classical ideal model behind the figures).

## Why the randomness lives in the public seed

The proved hop chain (`Complexity.theorem_4_1_full_precomp`) holds for one fixed bundle
`pr : Scheme.Primitives P`. Every type of the reductions (signatures, tables, game states) is an
inductive family indexed by the *whole* bundle `pr`, so two bundles that differ only in a function
field give non-defeq types, and no Lean statement can compare a reduction across them. We therefore
use one fixed bundle `idealPr` whose public seed carries the random functions read with it:

`PK.seed = (k, Th-table, H_grind-table, H_msg^sl-table)`.

Sampling `PK.seed` uniformly (the scheme's key generation does so) samples `k` and the three
tables independently and uniformly; `Th(PK.seed, ADRS, M)` reads the `Th` table at the encoded
`(ADRS, M)`, and so on. The forger receives only `k` and oracle access to the tables
(`Ideal/Forger.lean`). The keyed functions take their tables from the secret keys: `SK.seed = (k*, s)`
with `s` the table of `PRF(·, SK.seed, ·)`, and `SK.prf = (k*', t)` with `t` the table of
`PRF_msg(SK.prf, ·)` (a uniform key is then a uniform function). The indices `k*`, `k*'` are the
keys' names in a global keyed family: a forger evaluating the family on keys of its choice
(`Ideal/PrfAccess.lean`) meets the honest slice only by guessing an index.

## Finite domains

The ideal functions are sampled on finite domains. Addresses are encoded into the paper's 22-byte
compressed `ADRS` (M §2.2: 1-byte layer, 8-byte tree, 1-byte type, three 4-byte words), injective
on in-range addresses (`encA_inj`); every out-of-range address is sent to one extra point `none`.
`Th` messages are lists of at most `thLen` values, byte messages of at most `MB` bytes
(`encL`, injective on short lists).

## Grinding

`GrindComplete idealPr` (Conjecture 3.1) quantifies over every public seed, hence over every
`H_grind` table, and fails for some tables. The ideal `H_grind` is therefore the *patched* table
`patchG`: a grinding row (an in-range `SF_WOTS_C_GRIND` address and a digest) on which no counter
meets the target sum is replaced by the constant row `y₀` (a value meeting the target sum). This
makes `GrindComplete idealPr` a theorem (`grindComplete_idealPr`); the patch changes the uniform
table with probability at most `ε_gc` (Lemma 3.2), which is where `ε_gc` enters the final bound.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal


namespace ShrincsSecurity.Ideal

open Scheme
open SLHDSA (Adrs Byte Bytes)

/-! ## Address and message encodings -/

/-- The paper's 22-byte compressed address `ADRSc` (M §2.2): layer (1 byte), tree (8 bytes),
type (1 byte), and three 4-byte words. -/
abbrev AdrsCode : Type :=
  Fin 256 × Fin (2 ^ 64) × Fin 256 × Fin (2 ^ 32) × Fin (2 ^ 32) × Fin (2 ^ 32)

instance : DecidableEq AdrsCode := fun a b => decEq a b

/-- An address fits the byte widths of `ADRSc`. -/
def InRange (a : Adrs) : Prop :=
  a.layer < 256 ∧ a.tree < 2 ^ 64 ∧ a.type < 256 ∧ a.word1 < 2 ^ 32 ∧ a.word2 < 2 ^ 32 ∧
    a.word3 < 2 ^ 32

instance : DecidablePred InRange := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The encoding of an address; `none` for every out-of-range address. -/
def encA (a : Adrs) : Option AdrsCode :=
  if h : InRange a then
    some (⟨a.layer, h.1⟩, ⟨a.tree, h.2.1⟩, ⟨a.type, h.2.2.1⟩, ⟨a.word1, h.2.2.2.1⟩,
      ⟨a.word2, h.2.2.2.2.1⟩, ⟨a.word3, h.2.2.2.2.2⟩)
  else none

theorem encA_of_inRange {a : Adrs} (h : InRange a) : (encA a).isSome := by
  simp [encA, h]

theorem encA_inj {a b : Adrs} (ha : InRange a) (hb : InRange b) (h : encA a = encA b) :
    a = b := by
  simp only [encA, ha, hb, dite_true, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Adrs.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem encA_ne_of_inRange {a b : Adrs} (ha : InRange a) (hne : a ≠ b) : encA a ≠ encA b := by
  intro h
  by_cases hb : InRange b
  · exact hne (encA_inj ha hb h)
  · simp [encA, ha, hb] at h

/-- Lists of at most `n` elements, as a length and a padded vector. -/
abbrev ListCode (α : Type) (n : ℕ) : Type := Option (Fin (n + 1) × (Fin n → α))

/-- The encoding of a list of at most `n` elements (`none` for longer lists). -/
def encL {α : Type} [Inhabited α] (n : ℕ) (l : List α) : ListCode α n :=
  if h : l.length ≤ n then some (⟨l.length, Nat.lt_succ_of_le h⟩, fun i => l.getD i.val default)
  else none

theorem encL_inj {α : Type} [Inhabited α] {n : ℕ} {l₁ l₂ : List α} (h₁ : l₁.length ≤ n)
    (h₂ : l₂.length ≤ n) (h : encL n l₁ = encL n l₂) : l₁ = l₂ := by
  simp only [encL, h₁, h₂, dite_true, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hlen, hv⟩ := h
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have := congrFun hv ⟨i, lt_of_lt_of_le hi₁ h₁⟩
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using this

/-- The bound on `Th` message lengths: every member message (`1, 2, k, lsl, lsf` values) fits. -/
def thLen (P : Params) : ℕ := P.lsl + P.lsf + P.k + 2

/-! ## The tables -/

section Tables

variable (P : Params) (K Yt Dg : Type) (MB : ℕ)

/-- The `Th` table at a public seed: `Th(PK.seed, ·, ·)` on encoded addresses and messages. -/
def ThTab : Type := Option AdrsCode × ListCode Yt (thLen P) → Yt

/-- The `H_grind` table at a public seed, row `(ADRS, md)`, column `ctr`. -/
def GrTab : Type := Option AdrsCode × Dg → Fin (2 ^ P.c) → Yt

/-- The `H_msg^sl` table at a public seed: `(R, PK.sl, M) ↦ H_msg^sl(R, PK.seed, PK.sl, M)`. -/
def HslTab : Type := Yt × Yt × ListCode Byte MB → Bytes P.slParams.m

/-- The ideal `SK.seed`: the table of `PRF(·, SK.seed, ·)` on the visible part of the public seed
and the encoded address. -/
def PrfTab : Type := K × Option AdrsCode → Yt

/-- The ideal public seed: the visible part `k` and the three tables. -/
def Seed : Type := K × ThTab P Yt × GrTab P Yt Dg × HslTab P Yt MB

/-- The encoded input of `PRF_msg`. -/
def PrfMsgCode : Type :=
  (Yt × ListCode Byte MB) ⊕ (K × Option (Fin 256 × Fin (2 ^ 64)) × ListCode Byte MB)

/-- The ideal `SK.prf`: the table of `PRF_msg(SK.prf, ·)`. -/
def PrfMsgTab : Type := PrfMsgCode K Yt MB → Yt

end Tables

variable {P : Params} {K Yt Dg : Type} {MB : ℕ}

section Instances

instance {α : Type} [DecidableEq α] {n : ℕ} : DecidableEq (ListCode α n) := by
  unfold ListCode; infer_instance

instance {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} : Fintype (ListCode α n) := by
  unfold ListCode; infer_instance

instance : Fintype UInt8 := FinEnum.instFintype

variable [Fintype K] [DecidableEq K]
  [Fintype Yt] [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg]

instance : DecidableEq (ThTab P Yt) := by unfold ThTab; infer_instance
instance : Fintype (ThTab P Yt) := by unfold ThTab; infer_instance
instance : DecidableEq (GrTab P Yt Dg) := by unfold GrTab; infer_instance
instance : Fintype (GrTab P Yt Dg) := by unfold GrTab; infer_instance
instance : DecidableEq (HslTab P Yt MB) := by unfold HslTab; infer_instance
instance : Fintype (HslTab P Yt MB) := by unfold HslTab; infer_instance
instance : DecidableEq (PrfTab K Yt) := by unfold PrfTab; infer_instance
instance : Fintype (PrfTab K Yt) := by unfold PrfTab; infer_instance

set_option synthInstance.maxSize 1024 in
instance : DecidableEq (Seed P K Yt Dg MB) := by unfold Seed; infer_instance

set_option synthInstance.maxSize 1024 in
instance : Fintype (Seed P K Yt Dg MB) := by unfold Seed; infer_instance

noncomputable instance [SampleableType Yt] : SampleableType (ThTab P Yt) := by
  unfold ThTab; infer_instance
noncomputable instance [SampleableType Yt] : SampleableType (GrTab P Yt Dg) := by
  unfold GrTab; infer_instance
noncomputable instance : SampleableType (HslTab P Yt MB) := by
  unfold HslTab; infer_instance
noncomputable instance [SampleableType Yt] : SampleableType (PrfTab K Yt) := by
  unfold PrfTab; infer_instance

set_option synthInstance.maxSize 1024 in
noncomputable instance [SampleableType K] [SampleableType Yt] :
    SampleableType (Seed P K Yt Dg MB) := by
  unfold Seed; infer_instance

set_option synthInstance.maxSize 1024 in
instance : Fintype (PrfMsgCode K Yt MB) := by unfold PrfMsgCode; infer_instance
set_option synthInstance.maxSize 1024 in
instance : DecidableEq (PrfMsgCode K Yt MB) := by unfold PrfMsgCode; infer_instance

instance : Fintype (PrfMsgTab K Yt MB) := by unfold PrfMsgTab; infer_instance

noncomputable instance [SampleableType Yt] : SampleableType (PrfMsgTab K Yt MB) := by
  unfold PrfMsgTab; infer_instance

end Instances

namespace Seed

/-- The visible part of the public seed. -/
abbrev k (s : Seed P K Yt Dg MB) : K := s.1
/-- The `Th` table. -/
abbrev th (s : Seed P K Yt Dg MB) : ThTab P Yt := s.2.1
/-- The (unpatched) `H_grind` table. -/
abbrev gr (s : Seed P K Yt Dg MB) : GrTab P Yt Dg := s.2.2.1
/-- The `H_msg^sl` table. -/
abbrev hsl (s : Seed P K Yt Dg MB) : HslTab P Yt MB := s.2.2.2

end Seed

/-- The encoding of a leaf identifier `idx = toByte(z,1) ‖ toByte(i,8)` (`none` off range). -/
def encIdx (id : LeafId) : Option (Fin 256 × Fin (2 ^ 64)) :=
  if h : id.height < 256 ∧ id.index < 2 ^ 64 then some (⟨id.height, h.1⟩, ⟨id.index, h.2⟩)
  else none

/-- The encoding of an input of `PRF_msg`; the public seed enters through its visible part. -/
def encPrfMsg [Inhabited Yt] (x : PrfMsgInput (Seed P K Yt Dg MB) Yt) :
    PrfMsgCode K Yt MB :=
  match x with
  | .sl r m => .inl (r, encL MB m)
  | .sf pk id m => .inr (pk.k, encIdx id, encL MB m)

/-! ## The bundle -/

section Bundle

variable (P) (K Yt Dg MB)
variable [Inhabited Yt] [Inhabited Dg] (yb : Yt → Bytes P.slParams.n)

/-- The ideal bundle before patching `H_grind` (it reads the raw table). -/
@[reducible] def rawPr : Primitives P where
  PkSeed := Seed P K Yt Dg MB
  SkSeed := K × PrfTab K Yt
  SkPrf := K × PrfMsgTab K Yt MB
  Y := Yt
  Digest := Dg
  Th pk a m := pk.th (encA a, encL (thLen P) m)
  Hgrind pk a md ctr := pk.gr (encA a, md) ctr
  PRF pk s a := s.2 (pk.k, encA a)
  PRFmsg t x := t.2 (encPrfMsg x)
  HmsgSl r pk pkSl m := pk.hsl (r, pkSl, encL MB m)
  HmsgSf := fun _ _ _ _ _ => default
  yToBytes := yb

/-- The grinding rows: encoded `SF_WOTS_C_GRIND` addresses of in-range leaves. -/
def IsGrindRow (x : Option AdrsCode) : Prop :=
  ∃ T : Grinding.GrindTweak, x = encA (SfAdrs.grindAdrs T.leafId).toAdrs

open scoped Classical in
/-- The value substituted on a patched row: a value meeting the target sum, if there is one. -/
noncomputable def y₀ : Yt :=
  if h : ∃ y : Yt, WotsC.TargetSum (rawPr P K Yt Dg MB yb) y then h.choose else default

open scoped Classical in
/-- **The patch of `H_grind`**: a grinding row on which no counter meets the target sum is replaced
by the constant row `y₀`. -/
noncomputable def patchG (G : GrTab P Yt Dg) : GrTab P Yt Dg := fun x =>
  if IsGrindRow x.1 ∧ ∀ c, ¬ WotsC.TargetSum (rawPr P K Yt Dg MB yb) (G x c) then
    fun _ => y₀ P K Yt Dg MB yb
  else G x

/-- **The ideal bundle** `idealPr`: `Th`, `H_grind` (through the patch) and `H_msg^sl` read their
tables from the public seed, `PRF` and `PRF_msg` from the secret keys. -/
@[reducible] noncomputable def idealPr : Primitives P :=
  { rawPr P K Yt Dg MB yb with
    Hgrind := fun pk a md ctr => patchG P K Yt Dg MB yb pk.gr (encA a, md) ctr }

theorem targetSum_idealPr_iff (y : Yt) :
    WotsC.TargetSum (idealPr P K Yt Dg MB yb) y ↔
      WotsC.TargetSum (rawPr P K Yt Dg MB yb) y := Iff.rfl

open scoped Classical in
/-- **Conjecture 3.1 holds for the patched bundle**, given one value meeting the target sum. -/
theorem grindComplete_idealPr (hy : ∃ y : Yt, WotsC.TargetSum (rawPr P K Yt Dg MB yb) y) :
    Grinding.GrindComplete (idealPr P K Yt Dg MB yb) := by
  intro pk T md
  have hrow : IsGrindRow (encA (SfAdrs.grindAdrs T.leafId).toAdrs) := ⟨T, rfl⟩
  have key : ∀ c, WotsC.encode (idealPr P K Yt Dg MB yb) pk T.leafId md c =
      patchG P K Yt Dg MB yb pk.gr (encA (SfAdrs.grindAdrs T.leafId).toAdrs, md) c :=
    fun _ => rfl
  simp only [key, targetSum_idealPr_iff]
  by_cases hbad : ∀ c, ¬ WotsC.TargetSum (rawPr P K Yt Dg MB yb)
      (pk.gr (encA (SfAdrs.grindAdrs T.leafId).toAdrs, md) c)
  · refine ⟨0, ?_⟩
    unfold patchG y₀
    split_ifs with h
    · exact hy.choose_spec
    · exact absurd ⟨hrow, hbad⟩ h
  · simp only [not_forall, not_not] at hbad
    obtain ⟨c, hc⟩ := hbad
    refine ⟨c, ?_⟩
    unfold patchG
    split_ifs with h
    · exact absurd hc (h.2 c)
    · exact hc

end Bundle

end ShrincsSecurity.Ideal

end
