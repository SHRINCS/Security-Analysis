module

public import ShrincsSecurity.Ideal.Games.Tcr

/-!
# S-TCR(Prop) of `H_grind` in the ideal model

`SHRINCS-Security-Analysis.pdf`, **Definition 4.8** (`S-TCR(Prop)`, `Prop` the WOTS+C target
sum) with the collection of **Definition 4.12**, **Claim 4.3**, **Lemma 4.1** (classical part)
and the classical `S-TCR(+C)` row of **Table 6** in its sharp form `(q₂ + 1)/|N|`, for the ideal
bundle `idealPr` (Assumption 4.1), where `H_grind` reads the patched table `patchG` (Lemma 3.2).

## Statement

`stcr_succ_le`: for every reduction `B` against `Fxmss.Rom.probGrind idealPr p` whose second stage
makes at most `q₂` queries to `Th_λ` and reads the hidden tables only through them
(`ThObliviousOn`), and whose first stage challenges only at grinding rows (`ChalGrind`: the
encoded tweak is that of an in-range `SF_WOTS_C_GRIND` address, as for `B₂`),

`STCR_Succ B ≤ (q₂ + 1)/|Y| + Pr[G ←$ GrTab : patchG G ≠ G]`,

provided one value meets the target sum (as in `grindComplete_idealPr`). The last term is bounded
by `ε_gc` in `Ideal/Grind.lean`.

## Proof

1. Split the seed with the `H_grind` table `G` innermost (`prEvent_seed_le_gr`) and replace the
   second stage by its program at a seed with a constant `H_grind` table (`forge_evalDistEq`).
2. Where `patchG G = G`, every grinding row has a valid counter, so every challenge search
   succeeds; the S-TCR(Prop) experiment of `Notions/STCR.lean` (whose failed searches neither
   answer nor reserve) then agrees step by step with the bounded experiment of
   `CollectionLemma.stcrCollGame` (counters in `Fin 2^c`, read modulo `2^c`) on the eager table
   `G` (`exp_eq_eagerGame_stcr`). The draws with `patchG G ≠ G` cost their probability
   (`prEvent_bind_le_add_bad`).
3. Lazy sampling (`game0_evalDistEq`, after uncurrying the table), then Lemma 4.1 with the sharp
   row (`Rows.STcrProp.collSucc_le`) at `P = Unit`, `q₁ = 0`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.Games

open Scheme Complexity Notions.Generic HiddenSlice CollectionLemma
open SLHDSA (Adrs Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- A query of a first stage whose challenge oracle takes `(tweak, digest)` names a grinding row
(the encoding of an in-range `SF_WOTS_C_GRIND` address) if it is a challenge query. -/
def ChalGrind {M ι : Type} : ℕ ⊕ ((Adrs × M) ⊕ ι) → Prop
  | .inr (.inl tm) => IsGrindRow (encA tm.1)
  | _ => True

/-- The domain of the uncurried `H_grind` table: encoded address, digest and counter. -/
abbrev GrDom (P : Params) (Dg : Type) : Type := Option AdrsCode × (Dg × Fin (2 ^ P.c))

/-- The `H_grind` table as a function of its uncurried domain. -/
def uncG (G : GrTab vp.params Yt Dg) : GrDom vp.params Dg → Yt := fun x => G (x.1, x.2.1) x.2.2

/-- Uncurrying the `H_grind` table. -/
def grEquiv : GrTab vp.params Yt Dg ≃ (GrDom vp.params Dg → Yt) where
  toFun := uncG
  invFun f := fun x c => f (x.1, (x.2, c))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A counter read modulo `2^c`. -/
def finMod (i : ℕ) : Fin (2 ^ vp.params.c) := ⟨i % 2 ^ vp.params.c, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The counter `0`. -/
def ctr₀ : Fin (2 ^ vp.params.c) := ⟨0, Nat.two_pow_pos _⟩

/-- The oracles of a first stage of the generic collection games with the hidden `H_grind`
table, on encoded tweaks, digests and counters `Fin 2^c`. -/
abbrev GrSpec {ιc : Type} (P : Params) (Yt Dg : Type) (cs : OracleSpec ιc) :=
  CSpec Unit (Option AdrsCode) (Dg × Fin (2 ^ P.c)) Yt cs

/-- The generic challenge oracle of bounded S-TCR(Prop) on encoded tweaks, `B = 2^c`. -/
abbrev STSpec (P : Params) (Yt Dg : Type) :=
  STCRSpec (Option AdrsCode) Dg Yt (2 ^ P.c)

/-- One query of the generic collection oracle at an encoded grinding input. -/
def collQueryG {ιc : Type} {cs : OracleSpec ιc} (x : GrDom vp.params Dg) :
    OracleComp (GrSpec vp.params Yt Dg cs) (Option Yt) :=
  liftM ((GrSpec vp.params Yt Dg cs).query (.inr (.inr (.inr x))))

/-- Challenge queries `(T, md)` become generic challenges at `(encA T, md)`; a found counter is
returned as a natural number, a failed search as `none`. -/
def chalSTcr : QueryImpl (Notions.STCR_challengeSpec Adrs Dg Yt)
    (OracleComp (GrSpec vp.params Yt Dg (STSpec vp.params Yt Dg))) := fun tm =>
  (fun r => r.bind (Option.map fun yc => (yc.1, yc.2.val))) <$>
    (liftM ((GrSpec vp.params Yt Dg (STSpec vp.params Yt Dg)).query
      (.inr (.inr (.inl (encA tm.1, tm.2))))) :
        OracleComp (GrSpec vp.params Yt Dg (STSpec vp.params Yt Dg))
          (Option (Option (Yt × Fin (2 ^ vp.params.c)))))

/-- **Collection queries against the hidden `H_grind` table**: a query to `H_grind` (the
attacked member, counters in `ℕ` read modulo `2^c`, or the member, counters in `Fin 2^c`) becomes
one query of the generic collection oracle; a `Th`-member query reserves its tweak through a
dummy collection query and is answered from the fixed table `th`. -/
noncomputable def collQGr (th : ThTab vp.params Yt) {ιc : Type} (cs : OracleSpec ιc) :
    QueryImpl (collectionSpec (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection))
      (OracleComp (GrSpec vp.params Yt Dg cs))
  | ⟨none, a, x⟩ => collQueryG (encA a, (x.1, finMod x.2))
  | ⟨some .grind, a, x⟩ => collQueryG (encA a, x)
  | ⟨some i, a, x⟩ => Option.map (fun _ => th (encA a, encL (thLen vp.params) (thList i x))) <$>
      collQueryG (encA a, (default, ctr₀))

/-- The first stage against the hidden `H_grind` table. -/
noncomputable def stage1Gr (th : ThTab vp.params Yt) :
    QueryImpl (unifSpec + (Notions.STCR_challengeSpec Adrs Dg Yt +
      collectionSpec (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection)))
      (OracleComp (GrSpec vp.params Yt Dg (STSpec vp.params Yt Dg)))
  | .inl n => liftM ((GrSpec vp.params Yt Dg (STSpec vp.params Yt Dg)).query (.inl n))
  | .inr (.inl d) => chalSTcr d
  | .inr (.inr q) => collQGr th _ q

/-- Stage-2 queries against the hidden `H_grind` table: `H_grind` queries are evaluations of the
hashed function, `Th`-member queries are answered from the fixed table `th`. -/
noncomputable def stage2Gr (th : ThTab vp.params Yt) :
    QueryImpl (Stage2ThSpec I) (OracleComp (unifSpec + ROSpec Unit (GrDom vp.params Dg) Yt))
  | .inl n => liftM ((unifSpec + ROSpec Unit (GrDom vp.params Dg) Yt).query (.inl n))
  | .inr ⟨.grind, a, x⟩ => liftM ((unifSpec + ROSpec Unit (GrDom vp.params Dg) Yt).query
      (.inr ((), (encA a, x))))
  | .inr ⟨i, a, x⟩ => pure (th (encA a, encL (thLen vp.params) (thList i x)))

/-- The seed at which the translated second stage runs its program: a constant `H_grind`
table. -/
def seedG₀ (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB) :
    Seed vp.params K Yt Dg MB :=
  (k, th, fun _ _ => default, hsl)

/-- **The translated S-TCR(Prop) adversary** of the generic bounded collection experiment. -/
noncomputable def advSTcr {p : ℕ} {B : Notions.STCRAdversary (Fxmss.Rom.probGrind I p)}
    {q₂ : ℕ} (hb : Stage2ThBound I B.forge q₂) (k : K) (th : ThTab vp.params Yt)
    (hsl : HslTab vp.params Yt MB) :
    HiddenSlice.Adversary Unit (GrDom vp.params Dg) Yt
      (STSpec vp.params Yt Dg + CollSpec (Option AdrsCode) (Dg × Fin (2 ^ vp.params.c)) Yt)
      B.State (ℕ × Dg × Fin (2 ^ vp.params.c)) 0 where
  A1 := simulateQ (stage1Gr th) B.choose
  A2 st _ := (fun out => (out.1, out.2.1, finMod out.2.2)) <$>
    simulateQ (stage2Gr th) (hb.progM st (seedG₀ k th hsl))
  queryBound := by
    refine isQueryBoundP_simulateQ_zero (fun t => ?_) B.choose
    rcases t with n | d | ⟨_ | i, a, x⟩
    · simp [stage1Gr, isQueryBoundP_query_iff, IsROQuery]
    · simp [stage1Gr, chalSTcr, isQueryBoundP_query_iff, IsROQuery, isQueryBoundP_map_iff]
    · simp [stage1Gr, collQGr, collQueryG, isQueryBoundP_query_iff, IsROQuery]
    · cases i <;> simp [stage1Gr, collQGr, collQueryG, isQueryBoundP_query_iff, IsROQuery,
        isQueryBoundP_map_iff]

/-! ### Grinding rows of an unpatched table -/

omit [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [DecidableEq Yt]
  [SampleableType Yt] [Fintype Dg] [DecidableEq Dg] in
/-- Where the patch changes nothing, every grinding row has a counter meeting the target sum. -/
theorem exists_targetSum_of_patch
    (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    {x : Option AdrsCode × Dg} (hx : IsGrindRow x.1) :
    ∃ c, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) (G x c) := by
  by_contra hno
  push Not at hno
  have hrow := congrFun hG x
  unfold patchG at hrow
  split_ifs at hrow with h
  · have h0 := hno ctr₀
    rw [← hrow] at h0
    apply h0
    unfold y₀
    split_ifs
    exact hy.choose_spec
  · exact h ⟨hx, hno⟩

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- On a grinding row with a valid counter, the least counter of `H_grind` (over `ℕ`, read
modulo `2^c`) is the least valid counter in `Fin 2^c`. -/
theorem leastCounter_grind {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB) (t : Adrs) (md : Dg)
    (hex : ∃ c, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) (G (encA t, md) c)) :
    ∃ ctr : Fin (2 ^ vp.params.c),
      Notions.leastCounter (Fxmss.Rom.thGrind I) (Fxmss.Rom.targetSumProp I)
          ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) t md = some ctr.val ∧
        Fxmss.Rom.targetSumProp I (G (encA t, md) ctr) = true ∧
        ∀ c' : Fin (2 ^ vp.params.c), c'.val < ctr.val →
          Fxmss.Rom.targetSumProp I (G (encA t, md) c') = false := by
  classical
  have heval : ∀ i, (Fxmss.Rom.thGrind I).eval ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) t
      (md, i) = G (encA t, md) (finMod i) := by
    intro i
    change patchG vp.params K Yt Dg MB yb G (encA t, md) (finMod i) = _
    rw [hG]
  obtain ⟨c, hc⟩ := hex
  have hP : ∃ i, Fxmss.Rom.targetSumProp I
      ((Fxmss.Rom.thGrind I).eval ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) t (md, i)) =
        true := ⟨c.val, by
    rw [heval]
    have : finMod (vp := vp) c.val = c := Fin.ext (Nat.mod_eq_of_lt c.2)
    rw [this]
    simpa [Fxmss.Rom.targetSumProp, targetSum_idealPr_iff] using hc⟩
  have hle : Nat.find hP ≤ c.val := Nat.find_min' hP (by
    rw [heval]
    have : finMod (vp := vp) c.val = c := Fin.ext (Nat.mod_eq_of_lt c.2)
    rw [this]
    simpa [Fxmss.Rom.targetSumProp, targetSum_idealPr_iff] using hc)
  have hlt : Nat.find hP < 2 ^ vp.params.c := lt_of_le_of_lt hle c.2
  have hfm : ∀ i (h : i < 2 ^ vp.params.c), finMod (vp := vp) i = ⟨i, h⟩ :=
    fun i h => Fin.ext (Nat.mod_eq_of_lt h)
  refine ⟨⟨Nat.find hP, hlt⟩, ?_, ?_, ?_⟩
  · unfold Notions.leastCounter
    simp only [hP, ↓reduceDIte]
  · have := Nat.find_spec hP
    rwa [heval, hfm _ hlt] at this
  · intro c' hc'
    have := Nat.find_min hP hc'
    rw [heval, hfm _ c'.2] at this
    simpa using this

/-- A grinding row is the encoding of an in-range address. -/
theorem inRange_of_isGrindRow {a : Adrs} (h : IsGrindRow (encA a)) : InRange a := by
  obtain ⟨T, hT⟩ := h
  by_contra hna
  have h1 : encA a = none := by simp [encA, hna]
  have h2 : InRange (SfAdrs.grindAdrs T.leafId).toAdrs := by
    simp only [InRange, SfAdrs.grindAdrs, SfAdrs.toAdrs, Grinding.GrindTweak.leafId]
    refine ⟨T.1.2, T.2.2, ?_, by norm_num, by norm_num, by norm_num⟩
    decide
  have h3 := encA_of_inRange h2
  rw [← hT, h1] at h3
  exact absurd h3 (by simp)

/-! ### The first stage -/

section Stage1

variable (p : ℕ)

/-- The state of the S-TCR(Prop) game seen by the generic bounded experiment: tweaks encoded,
counters read modulo `2^c`, the collection tweaks in reverse order. -/
def projS (s : Notions.STCRState Adrs Dg Yt) :
    STCRHistory (Option AdrsCode) Dg (2 ^ vp.params.c) × List (Option AdrsCode) :=
  (s.1.map fun e => (encA e.1.1, some (e.1.2, finMod e.2.2)), (s.2.map encA).reverse)

/-- Every challenge tweak recorded so far is in range. -/
def InvS (s : Notions.STCRState Adrs Dg Yt) : Prop := ∀ e ∈ s.1, InRange e.1.1

omit [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt] [Fintype Dg] [DecidableEq Dg]
  [Inhabited Dg] in
theorem reservedS_iff {s : Notions.STCRState Adrs Dg Yt} (hs : InvS s) (a : Adrs) :
    TweakReserved (fun e : (Adrs × Dg) × (Yt × ℕ) => e.1.1) s.1 a ↔
      (stcrReservation (T := Option AdrsCode) (M := Dg) (N := Yt) (B := 2 ^ vp.params.c) p).res
        (projS (vp := vp) s).1 (encA a) = true := by
  simp only [TweakReserved, stcrReservation, projS, List.any_map, List.any_eq_true,
    Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, by_contra fun hne => encA_ne_of_inRange (hs e he) hne h⟩

/-- The generic bounded S-TCR(Prop) collection experiment on encoded tweaks. -/
noncomputable abbrev ifaceS : Interface (GrDom vp.params Dg) Yt
    (STSpec vp.params Yt Dg + CollSpec (Option AdrsCode) (Dg × Fin (2 ^ vp.params.c)) Yt)
    (STCRHistory (Option AdrsCode) Dg (2 ^ vp.params.c) × List (Option AdrsCode))
    (ℕ × Dg × Fin (2 ^ vp.params.c)) :=
  collInterface (stcrInterface (B := 2 ^ vp.params.c) id (Fxmss.Rom.targetSumProp I) p)
    (stcrReservation p)

omit [Fintype K] [DecidableEq K] in
/-- A translated collection query on the generic bounded experiment with the eager table. -/
theorem collQGr_run {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB)
    (q : (collectionSpec (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection)).Domain)
    (st : STCRHistory (Option AdrsCode) Dg (2 ^ vp.params.c) × List (Option AdrsCode)) :
    (simulateQ (phase1E (ifaceS (K := K) (MB := MB) (yb := yb) p) (uncG G))
        (collQGr th _ q)).run st =
      if (stcrReservation (T := Option AdrsCode) (M := Dg) (N := Yt) (B := 2 ^ vp.params.c) p).res
          st.1 (encA q.2.1) then pure (none, st) else
        pure (some ((TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection).eval q.1
          ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) q.2.1 q.2.2),
          (st.1, encA q.2.1 :: st.2)) := by
  rcases q with ⟨_ | i, a, x⟩
  · simp only [collQGr, collQueryG, phase1E, collInterface, collEval, fixedSliceImpl]
    simp
    change _ = ite _ _ (pure (some (patchG vp.params K Yt Dg MB yb G (encA a, x.1) (finMod x.2)), _))
    rw [hG]
    rfl
  · cases i
    case grind =>
      simp only [collQGr, collQueryG, phase1E, collInterface, collEval, fixedSliceImpl]
      simp
      change _ = ite _ _ (pure (some (patchG vp.params K Yt Dg MB yb G (encA a, x.1) x.2), _))
      rw [hG]
      rfl
    all_goals simp [collQGr, collQueryG, phase1E, collInterface, collEval, fixedSliceImpl]
    all_goals split_ifs <;> rfl

omit [Fintype K] [DecidableEq K] in
/-- **The first stage, translated**, where the patch changes nothing: one query of the
S-TCR(Prop) game with challenges at grinding rows is one query of the generic bounded
experiment with the eager table. -/
theorem step_stcr (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB)
    (t : (unifSpec + (Notions.STCR_challengeSpec Adrs Dg Yt + collectionSpec
      (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection))).Domain)
    (ht : ChalGrind t) (s : Notions.STCRState Adrs Dg Yt) (hs : InvS s) :
    Prod.map id projS <$>
        (Notions.STCR_oracles (Fxmss.Rom.probGrind I p)
          ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) t).run s =
      (QueryImpl.compose (phase1E (ifaceS (K := K) (MB := MB) (yb := yb) p) (uncG G)) (stage1Gr th) t).run
        (projS s) := by
  rcases t with n | ⟨a, md⟩ | q
  · simp [Notions.STCR_oracles, stage1Gr, phase1E, coinImpl_run, QueryImpl.liftTarget]
  · simp [Notions.STCR_oracles, stage1Gr, chalSTcr, phase1E, Notions.STCR_challengeOracle,
      collInterface, collChal, stcrInterface, stcrChal]
    have hgr : IsGrindRow (encA a) := ht
    have ha : InRange a := inRange_of_isGrindRow hgr
    obtain ⟨ctr, hlc, htrue, hmin⟩ :=
      leastCounter_grind hG k th hsl a md (exists_targetSum_of_patch hy hG (x := (encA a, md)) hgr)
    have hsearch : simulateQ (fixedSliceImpl (uncG G))
        (stcrSearch id (Fxmss.Rom.targetSumProp I) (encA a) md) =
          pure (some (G (encA a, md) ctr, ctr)) :=
      (simulateQ_stcrSearchAux_fixedSlice id (Fxmss.Rom.targetSumProp I) (uncG G) (encA a) md 0
        _ (Nat.zero_add _)).1 ctr (Nat.zero_le _) htrue (fun c' _ h => hmin c' h)
    have heval : (Fxmss.Rom.thGrind I).eval ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) a
        (md, ctr.val) = G (encA a, md) ctr := by
      change patchG vp.params K Yt Dg MB yb G (encA a, md) (finMod ctr.val) = _
      rw [hG]
      exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt ctr.2))
    have hfm : finMod (vp := vp) ctr.val = ctr := Fin.ext (Nat.mod_eq_of_lt ctr.2)
    rw [hlc, hsearch]
    simp only [heval]
    have hA : (∃ x ∈ (projS (vp := vp) s).2, (stcrReservation (N := Yt) (B := 2 ^ vp.params.c) p).chalRes
        (encA a, md) x = true) ↔ a ∈ s.2 := by
      simp only [projS, List.mem_reverse, List.mem_map, stcrReservation, decide_eq_true_eq]
      constructor
      · rintro ⟨x, ⟨l, hl, rfl⟩, h⟩
        rwa [(encA_eq_iff ha).1 h.symm] at hl
      · intro h
        exact ⟨encA a, ⟨a, h, rfl⟩, rfl⟩
    have hB : stcrRefused p (projS (vp := vp) s).1 (encA a, md) = true ↔
        p ≤ s.1.length ∨ TweakReserved (fun e : (Adrs × Dg) × (Yt × ℕ) => e.1.1) s.1 a := by
      rw [reservedS_iff (vp := vp) p hs a]
      simp [stcrRefused, stcrReservation, projS]
    simp only [hA, hB, TweakFresh, not_and, not_not]
    by_cases h1 : a ∈ s.2
    · simp [h1]
      rfl
    · by_cases h2 : p ≤ s.1.length ∨ TweakReserved (fun e : (Adrs × Dg) × (Yt × ℕ) => e.1.1) s.1 a
      · rcases h2 with h2 | h2 <;> simp [h1, h2]
      · rw [not_or] at h2
        simp [h1, h2, projS, hfm]
  · change _ = (simulateQ (phase1E (ifaceS (K := K) (MB := MB) (yb := yb) p) (uncG G))
      (collQGr th _ q)).run (projS s)
    rw [collQGr_run p hG k th hsl]
    have hR := reservedS_iff (vp := vp) p hs q.2.1
    by_cases h : TweakReserved (fun e : (Adrs × Dg) × (Yt × ℕ) => e.1.1) s.1 q.2.1
    · simp [Notions.STCR_oracles, collectionOracle, h, hR.1 h]
    · have h' : (stcrReservation (T := Option AdrsCode) (M := Dg) (N := Yt)
          (B := 2 ^ vp.params.c) p).res (projS (vp := vp) s).1 (encA q.2.1) = false := by
        simpa [hR] using h
      rw [h']
      simp [Notions.STCR_oracles, collectionOracle, h, projS]

omit [Fintype K] [DecidableEq K] [DecidableEq Dg] in
/-- Accepted queries keep the challenge tweaks in range. -/
theorem inv_stcr (pk : Seed vp.params K Yt Dg MB)
    (t : (unifSpec + (Notions.STCR_challengeSpec Adrs Dg Yt + collectionSpec
      (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection))).Domain)
    (ht : ChalGrind t) (s : Notions.STCRState Adrs Dg Yt) (hs : InvS s)
    (y : _) (hy : y ∈ support ((Notions.STCR_oracles (Fxmss.Rom.probGrind I p) pk t).run s)) :
    InvS y.2 := by
  rcases t with n | ⟨a, md⟩ | q
  · simp [Notions.STCR_oracles, QueryImpl.liftTarget] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hs
  · have ha : InRange a := inRange_of_isGrindRow ht
    rcases Notions.STCR_challengeOracle_mem_support_record hy with h | ⟨i, -, h⟩
    · rw [h]; exact hs
    · rw [h]
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hs e he
      · exact ha
  · simp [Notions.STCR_oracles, collectionOracle] at hy
    split_ifs at hy with h
    · simp at hy; rw [hy]; exact hs
    · simp at hy; rw [hy]; exact hs

omit [Fintype K] [DecidableEq K] in
/-- **The first stage, translated**, where the patch changes nothing. -/
theorem stage1_stcr (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB) {β : Type}
    (oa : OracleComp (unifSpec + (Notions.STCR_challengeSpec Adrs Dg Yt + collectionSpec
      (TweakableHashCollection.cons (Fxmss.Rom.thGrind I) (I).collection))) β)
    (hoa : oa.AllQueriesSatisfy ChalGrind) :
    Prod.map id projS <$>
        (simulateQ (Notions.STCR_oracles (Fxmss.Rom.probGrind I p)
          ((k, th, G, hsl) : Seed vp.params K Yt Dg MB)) oa).run ([], []) =
      (simulateQ (phase1E (ifaceS (K := K) (MB := MB) (yb := yb) p) (uncG G))
        (simulateQ (stage1Gr th) oa)).run ([], []) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_inv _ _ projS ChalGrind InvS
    (step_stcr p hy hG k th hsl) (inv_stcr p _) oa hoa ([], []) (by simp [InvS])

omit [Fintype K] [DecidableEq K] in
/-- The winning condition of the generic experiment on the eager table is that of S-TCR(Prop),
where the patch changes nothing. -/
theorem pred_stcr {G : GrTab vp.params Yt Dg} (hG : patchG vp.params K Yt Dg MB yb G = G)
    (k : K) (th : ThTab vp.params Yt) (hsl : HslTab vp.params Yt MB)
    (Q : List ((Adrs × Dg) × (Yt × ℕ))) (out : ℕ × Dg × ℕ) :
    simulateQ (fixedSliceImpl (uncG G)) (stcrPred id (projS (vp := vp) (Q, [])).1
        (out.1, out.2.1, finMod out.2.2)) =
      pure (Notions.STCR_IsCollision (Fxmss.Rom.probGrind I p)
        ((k, th, G, hsl) : Seed vp.params K Yt Dg MB) Q out) := by
  obtain ⟨j, m, c⟩ := out
  have heval : ∀ t md i, (Fxmss.Rom.thGrind I).eval ((k, th, G, hsl) : Seed vp.params K Yt Dg MB)
      t (md, i) = G (encA t, md) (finMod i) := by
    intro t md i
    change patchG vp.params K Yt Dg MB yb G (encA t, md) (finMod i) = _
    rw [hG]
  simp only [stcrPred, projS, List.getElem?_map, Notions.STCR_IsCollision]
  cases h : Q[j]? with
  | none => simp
  | some e =>
    obtain ⟨⟨t, mj⟩, y, ij⟩ := e
    by_cases hm : m = mj
    · simp [hm]
    · simp [hm, fixedSliceImpl, heval, uncG]

end Stage1

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Fintype Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
/-- Answering the translated second stage from the table `G` is answering the original second
stage at the seed `(k, th, G, hsl)`, where the patch changes nothing. -/
theorem simulateQ_roE_stage2Gr {α : Type} {G : GrTab vp.params Yt Dg}
    (hG : patchG vp.params K Yt Dg MB yb G = G) (k : K) (th : ThTab vp.params Yt)
    (hsl : HslTab vp.params Yt MB) (oa : OracleComp (Stage2ThSpec I) α) :
    simulateQ (roE (uncG G)) (simulateQ (stage2Gr th) oa) =
      simulateQ (stage2ThImpl I ((k, th, G, hsl) : Seed vp.params K Yt Dg MB)) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | ⟨i, a, x⟩
  · simp [stage2Gr, roE, stage2ThImpl]
  · cases i
    case grind =>
      simp [stage2Gr, roE, stage2ThImpl, Slhdsa.thRealImpl, uncG]
      change _ = patchG vp.params K Yt Dg MB yb G (encA a, x.1) x.2
      rw [hG]
    all_goals simp [stage2Gr, roE, stage2ThImpl, Slhdsa.thRealImpl, thList]
    all_goals rfl

omit [Fintype K] [DecidableEq K] [SampleableType K] [SampleableType Yt] [Fintype Yt]
  [DecidableEq Yt] [Fintype Dg] [DecidableEq Dg] in
theorem isQueryBoundP_stage2Gr {α : Type} (th : ThTab vp.params Yt)
    {oa : OracleComp (Stage2ThSpec I) α} {q : ℕ} (h : oa.IsQueryBoundP (IsThQuery I) q) :
    (simulateQ (stage2Gr th) oa).IsQueryBoundP
      (Notions.Generic.SmTcrExcl.IsRO₂Query Unit (Option AdrsCode) (Dg × Fin (2 ^ vp.params.c)))
        q := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | ⟨i, a, x⟩
    · exact absurd ht (by simp [IsThQuery])
    · cases i <;> simp [stage2Gr, isQueryBoundP_query_iff]
  · rcases t with n | q'
    · simp [stage2Gr, isQueryBoundP_query_iff, Notions.Generic.SmTcrExcl.IsRO₂Query]
    · exact absurd trivial ht


/-! ### The bound -/

omit [Fintype K] [DecidableEq K] in
/-- **S-TCR(Prop) of `H_grind` in the ideal model** (Definition 4.8 with the collection of
Definition 4.12, Claim 4.3, Lemma 4.1 and the sharp classical row, `q₁ = 0`): if the reduction's
second stage makes at most `q₂` `Th_λ` queries and reads the hidden tables only through them, and
its first stage challenges only at grinding rows, then
`STCR_Succ B ≤ (q₂ + 1)/|Y| + Pr[G ←$ GrTab : patchG G ≠ G]`. -/
theorem stcr_succ_le (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {p : ℕ} (B : Notions.STCRAdversary (Fxmss.Rom.probGrind I p)) {q₂ : ℕ}
    (hb : Stage2ThBound I B.forge q₂) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalGrind) :
    Notions.STCR_Succ B ≤ (q₂ + 1) / Fintype.card Yt +
      Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] := by
  unfold Notions.STCR_Succ
  rw [← prEvent_eq_evalDist_singleton]
  change Pr{let b ← ($ᵗ (Seed vp.params K Yt Dg MB) >>= fun pk =>
    (simulateQ (Notions.STCR_oracles (Fxmss.Rom.probGrind I p) pk) B.choose).run ([], []) >>=
      fun z => B.forge z.1 pk >>= fun out =>
        pure (Notions.STCR_IsCollision (Fxmss.Rom.probGrind I p) pk z.2.1 out))}[b = true] ≤ _
  refine prEvent_seed_le_gr _ fun k th hsl => ?_
  let F' : GrTab vp.params Yt Dg → ProbComp Bool := fun G =>
    (simulateQ (Notions.STCR_oracles (Fxmss.Rom.probGrind I p)
      ((k, th, G, hsl) : Seed vp.params K Yt Dg MB)) B.choose).run ([], []) >>= fun z =>
        simulateQ (stage2ThImpl I ((k, th, G, hsl) : Seed vp.params K Yt Dg MB))
          (hb.progM z.1 (seedG₀ k th hsl)) >>= fun out =>
            pure (Notions.STCR_IsCollision (Fxmss.Rom.probGrind I p) (k, th, G, hsl) z.2.1 out)
  have h1 : ($ᵗ (GrTab vp.params Yt Dg) >>= fun G =>
      (simulateQ (Notions.STCR_oracles (Fxmss.Rom.probGrind I p)
        ((k, th, G, hsl) : Seed vp.params K Yt Dg MB)) B.choose).run ([], []) >>= fun z =>
          B.forge z.1 (k, th, G, hsl) >>= fun out =>
            pure (Notions.STCR_IsCollision (Fxmss.Rom.probGrind I p) (k, th, G, hsl) z.2.1 out)) =ᵈ
      ($ᵗ (GrTab vp.params Yt Dg) >>= F') := by
    refine EvalDistEq.bind_right _ fun G => ?_
    let pk : Seed vp.params K Yt Dg MB := (k, th, G, hsl)
    refine EvalDistEq.bind_congr_of_support _ fun z hz =>
      EvalDistEq.bind_left (forge_evalDistEq hb hob (hgood z.1 ?_)
        (pk := pk) (pk' := seedG₀ k th hsl) ⟨rfl, rfl⟩) _
    exact support_simulateQ_run'_subset
      (Notions.STCR_oracles (Fxmss.Rom.probGrind I p) pk) B.choose ([], [])
      (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
  rw [h1.prEvent_eq]
  refine (prEvent_bind_le_add_bad _ F'
    (fun G => eagerGame (ifaceS (K := K) (MB := MB) (yb := yb) p) (advSTcr hb k th hsl) (uncG G))
    (fun G => patchG vp.params K Yt Dg MB yb G ≠ G) (fun G hG => ?_)).trans
      (add_le_add ?_ le_rfl)
  · have hG' : patchG vp.params K Yt Dg MB yb G = G := not_not.1 hG
    have hs1 := stage1_stcr p hy hG' k th hsl B.choose hr
    change _ = (do
      let z ← (simulateQ (phase1E (ifaceS (K := K) (MB := MB) (yb := yb) p) (uncG G))
        (simulateQ (stage1Gr th) B.choose)).run ([], [])
      let w ← simulateQ (roE (uncG G)) ((fun out : ℕ × Dg × ℕ => (out.1, out.2.1, finMod out.2.2)) <$>
        simulateQ (stage2Gr th) (hb.progM z.1 (seedG₀ k th hsl)))
      simulateQ (fixedSliceImpl (uncG G)) (stcrPred id z.2.1 w))
    rw [← hs1, bind_map_left]
    refine bind_congr fun z => ?_
    rw [simulateQ_map, simulateQ_roE_stage2Gr hG' k th hsl, bind_map_left]
    refine bind_congr fun out => ?_
    exact (pred_stcr p hG' k th hsl z.2.1 out).symm
  · have h2 : ($ᵗ (GrTab vp.params Yt Dg) >>= fun G =>
        eagerGame (ifaceS (K := K) (MB := MB) (yb := yb) p) (advSTcr hb k th hsl) (uncG G)) =ᵈ
        game0 (ifaceS (K := K) (MB := MB) (yb := yb) p) (advSTcr hb k th hsl) := by
      have e : ($ᵗ (GrTab vp.params Yt Dg) >>= fun G =>
          eagerGame (ifaceS (K := K) (MB := MB) (yb := yb) p) (advSTcr hb k th hsl) (uncG G)) =
          (((grEquiv : GrTab vp.params Yt Dg ≃ _) <$> ($ᵗ (GrTab vp.params Yt Dg))) >>=
            eagerGame (ifaceS (K := K) (MB := MB) (yb := yb) p) (advSTcr hb k th hsl)) := by
        rw [bind_map_left]
        rfl
      rw [e]
      exact (EvalDistEq.bind_left (uniform_map_equiv grEquiv) _).trans
        (game0_evalDistEq _ _).symm
    rw [h2.prEvent_eq]
    have h := Rows.STcrProp.collSucc_le (P := Unit) (B := 2 ^ vp.params.c) (q₂ := q₂)
      (emb := (id : Dg × Fin (2 ^ vp.params.c) → _)) Function.injective_id
      (Fxmss.Rom.targetSumProp I) p (advSTcr hb k th hsl)
      (fun st _ => by
        simp only [advSTcr]
        rw [isQueryBoundP_map_iff]
        exact isQueryBoundP_stage2Gr th (hb.queryBound st _))
    simpa using h

/-! ## Instantiation at the term of `Ideal.succ_lift_le` -/

section Instances

open scoped Classical
open Shrincs

variable [SampleableType Dg] {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg]
  (enc : MsgEnc Msg)

omit [Fintype Msg] in
/-- The bound applies to the term of `B2SPre` (Claim 4.3) of `Ideal.succ_lift_le`. -/
theorem stcr_B2SPre_le (hy : ∃ y : Yt, WotsC.TargetSum (rawPr vp.params K Yt Dg MB yb) y)
    {qs qh L ξ : ℕ} (A : IdealForger K Yt Dg MB yb Msg qs qh L ξ) {q₂ : ℕ}
    (hb : Stage2ThBound I (B2SPre I Msg enc (lift enc A).toForger).forge q₂)
    {Good : (B2SPre I Msg enc (lift enc A).toForger).State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support (B2SPre I Msg enc (lift enc A).toForger).choose, Good st)
    (hr : (B2SPre I Msg enc (lift enc A).toForger).choose.AllQueriesSatisfy ChalGrind) :
    Notions.STCR_Succ (B2SPre I Msg enc (lift enc A).toForger) ≤ (q₂ + 1) / Fintype.card Yt +
      Pr{let G ← $ᵗ (GrTab vp.params Yt Dg)}[patchG vp.params K Yt Dg MB yb G ≠ G] :=
  stcr_succ_le hy _ hb hob hgood hr

end Instances

end ShrincsSecurity.Ideal.Games

end
