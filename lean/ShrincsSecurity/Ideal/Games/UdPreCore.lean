module

public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue
public import ShrincsSecurity.Notions.Generic.CollectionLemma
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Hidden inputs of a uniform table: the coupling behind SM-UD and SM-PRE

`SHRINCS-Security-Analysis.pdf`, Definitions 4.5 (SM-PRE) and 4.6 (SM-UD), the collection
experiments of Definition 4.12, Lemma 4.1 with `q₁ = 0`, and the classical rows of Table 6
(`q/|M|` for SM-UD, `(q+1)/|N| + (q+1)/|M|` for SM-PRE), in the ideal model of Section 6.3.

## Setting

An abstract *frame*: a uniform table `th : Rw × Cl → Y` (rows are encoded tweaks, columns
encoded messages), a challenge oracle that, at an accepted tweak `t` (good, i.e. in range), draws
a hidden input `x` and answers `th (row t, col x)`, and a collection oracle that reads the table
only on the row of its tweak (or not at all). The two oracles enforce the reservation rule of
Definition 4.12: a challenge tweak is never a collection tweak and vice versa, so in the first
stage the table is read at a challenge row only at the hidden point.

## The coupling (`core`)

The hidden inputs are presampled as one `u : Rw → Y` (`presample`), and for each `u`:

* the *real* first stage (answers read from the table at the hidden points) followed by an
  arbitrary use of the table, and
* the *simulated* first stage (answers fresh uniform values, the table untouched), followed by
  the same use of a table whose challenge rows are replaced by a fresh uniform table `R`
  patched with the answers at the hidden points (`mixT true`),

have the same distribution. With `b = false` the same holds for the simulated stage itself and the
unpatched rows (`mixT false`). The two final tables differ only at the hidden points, which the
second stage finds with probability at most `1/|Y|` per query, since `u` is independent of
everything it sees (`Frame.stage2_le`, `Frame.ud_le`). For SM-PRE the unpatched challenge rows
are a fresh uniform table, in which a second stage hits a given value with probability at most
`1/|Y|` per query (`Frame.preimage_le`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal.UdPre

/-- An abstract frame: tweaks `Tw`, table rows `Rw`, table columns `Cl`, values `Y`, collection
queries `Qc`. -/
structure Frame (Tw Rw Cl Y Qc : Type) where
  /-- The row of a tweak. -/
  row : Tw → Rw
  /-- The admissible challenge tweaks (in range). -/
  good : Tw → Prop
  /-- Distinct tweaks have distinct rows when one of them is admissible. -/
  row_ne : ∀ {t t' : Tw}, good t → t ≠ t' → row t ≠ row t'
  /-- The column of a hidden input. -/
  col : Y → Cl
  /-- The tweak of a collection query. -/
  qtw : Qc → Tw
  /-- The column a collection query reads on the row of its tweak (`none`: it does not read the
  table). -/
  rd : Qc → Option Cl
  /-- The answer of a collection query that does not read the table. -/
  gv : Qc → Y

/-- The tables. -/
abbrev Tab (Rw Cl Y : Type) : Type := Rw × Cl → Y

/-- The first-stage oracles: coins, the challenge oracle, the collection oracle. -/
abbrev Spec1 (Tw Y Qc : Type) := unifSpec + ((Tw →ₒ Option Y) + (Qc →ₒ Option Y))

/-- The first-stage state: challenge records `(t, x, y)` (tweak, hidden input, answer) and the
collection tweaks. -/
abbrev St (Tw Y : Type) : Type := List (Tw × Y × Y) × List Tw

variable {Tw Rw Cl Y Qc : Type}

/-- Only admissible challenge tweaks are queried. -/
def ChalGood (F : Frame Tw Rw Cl Y Qc) : (Spec1 Tw Y Qc).Domain → Prop
  | .inr (.inl t) => F.good t
  | _ => True

namespace Frame

variable (F : Frame Tw Rw Cl Y Qc)

/-- The answer of an accepted collection query at table `T`. -/
def ev (T : Tab Rw Cl Y) (q : Qc) : Y :=
  match F.rd q with
  | some l => T (F.row (F.qtw q), l)
  | none => F.gv q

variable [DecidableEq Tw] [DecidableEq Rw] [DecidableEq Cl]

/-- A challenge query is refused: target cap reached, or tweak not fresh for both histories. -/
def Refused (p : ℕ) (s : St Tw Y) (t : Tw) : Prop :=
  p ≤ s.1.length ∨ t ∈ s.1.map Prod.fst ∨ t ∈ s.2

instance (p : ℕ) (s : St Tw Y) (t : Tw) : Decidable (Refused p s t) := by
  unfold Refused; infer_instance

/-- The coins. -/
def coinImpl : QueryImpl unifSpec (StateT (St Tw Y) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (St Tw Y) ProbComp)

/-- The challenge oracle with answer generator `gen` (hidden input, answer). -/
def chalImpl (p : ℕ) (gen : Tw → ProbComp (Y × Y)) :
    QueryImpl (Tw →ₒ Option Y) (StateT (St Tw Y) ProbComp) := fun t => StateT.mk fun s =>
  if Refused p s t then pure (none, s)
  else (fun xy => (some xy.2, (s.1 ++ [(t, xy.1, xy.2)], s.2))) <$> gen t

/-- The collection oracle at table `T`. -/
def collImpl (T : Tab Rw Cl Y) : QueryImpl (Qc →ₒ Option Y) (StateT (St Tw Y) ProbComp) :=
  fun q => StateT.mk fun s =>
    if F.qtw q ∈ s.1.map Prod.fst then pure (none, s)
    else pure (some (F.ev T q), (s.1, s.2 ++ [F.qtw q]))

/-- The first-stage oracles. -/
def impl (p : ℕ) (gen : Tw → ProbComp (Y × Y)) (T : Tab Rw Cl Y) :
    QueryImpl (Spec1 Tw Y Qc) (StateT (St Tw Y) ProbComp) :=
  (coinImpl (Tw := Tw) (Y := Y)) + (chalImpl p gen + F.collImpl T)

variable [SampleableType Y]

/-- Real answers with a fresh hidden input. -/
noncomputable def freshGen (T : Tab Rw Cl Y) (t : Tw) : ProbComp (Y × Y) := do
  let x ← $ᵗ Y
  pure (x, T (F.row t, F.col x))

/-- Real answers with the presampled hidden input `u (row t)` at admissible tweaks. -/
noncomputable def realGen [DecidablePred F.good] (u : Rw → Y) (T : Tab Rw Cl Y) (t : Tw) :
    ProbComp (Y × Y) :=
  if F.good t then pure (u (F.row t), T (F.row t, F.col (u (F.row t)))) else F.freshGen T t

/-- Simulated answers: a fresh uniform value; the hidden input `u (row t)` is only recorded. -/
noncomputable def simGen (u : Rw → Y) (t : Tw) : ProbComp (Y × Y) := do
  let y ← $ᵗ Y
  pure (u (F.row t), y)

/-- The final table: on a challenge row, the fresh table `R`, patched (if `b`) with the answer at
the hidden point; elsewhere `th` overlaid with `U`. -/
def mixT (b : Bool) (u : Rw → Y) (Q : List (Tw × Y × Y)) (U : Rw × Cl → Option Y)
    (th R : Tab Rw Cl Y) : Tab Rw Cl Y := fun d =>
  match Q.find? (fun e => decide (F.row e.1 = d.1)) with
  | some e => if b = true ∧ d.2 = F.col (u d.1) then e.2.2 else R d
  | none => (U d).getD (th d)

end Frame

/-- The table `th` overlaid with the fixed values `U`. -/
def ovl (U : Rw × Cl → Option Y) (th : Tab Rw Cl Y) : Tab Rw Cl Y := fun d => (U d).getD (th d)

/-- Row `c` of `b`, the other rows of `a`. -/
def swapRow [DecidableEq Rw] (c : Rw) (a b : Tab Rw Cl Y) : Tab Rw Cl Y :=
  fun d => if d.1 = c then b d else a d

namespace Frame

variable (F : Frame Tw Rw Cl Y Qc) [DecidableEq Rw] [DecidableEq Cl]

/-- The real (`b = true`) or simulated (`b = false`) answer generator at table `T`. -/
noncomputable def lgen [DecidableEq Tw] [SampleableType Y] [DecidablePred F.good] (b : Bool)
    (u : Rw → Y) (T : Tab Rw Cl Y) : Tw → ProbComp (Y × Y) :=
  if b then F.realGen u T else F.simGen u

/-- The invariant of the coupling: accepted challenge tweaks are good (in range) and are not
collection tweaks, and every fixed value of `U` sits on the row of a collection tweak. -/
structure Inv (Q : List (Tw × Y × Y)) (C : List Tw) (U : Rw × Cl → Option Y) : Prop where
  good : ∀ e ∈ Q, F.good e.1
  disj : ∀ e ∈ Q, e.1 ∉ C
  urow : ∀ d, (U d).isSome → ∃ t ∈ C, F.row t = d.1

omit [DecidableEq Cl] in
theorem find?_eq_none_of_row {Q : List (Tw × Y × Y)} {r : Rw} (h : ∀ e ∈ Q, F.row e.1 ≠ r) :
    Q.find? (fun e => decide (F.row e.1 = r)) = none := by
  rw [List.find?_eq_none]
  intro e he
  simpa using h e he

theorem mixT_of_row_notMem {b : Bool} {u : Rw → Y} {Q : List (Tw × Y × Y)}
    {U : Rw × Cl → Option Y} {th R : Tab Rw Cl Y} {d : Rw × Cl}
    (h : ∀ e ∈ Q, F.row e.1 ≠ d.1) : F.mixT b u Q U th R d = ovl U th d := by
  simp only [mixT, F.find?_eq_none_of_row h, ovl]

/-- Swapping row `c` between `th` and `R` moves the row to the fresh-table side. -/
theorem mixT_swapRow {b : Bool} {u : Rw → Y} {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y}
    {c : Rw} (hQ : ∀ e ∈ Q, F.row e.1 ≠ c) (hU : ∀ l, U (c, l) = none) (th R : Tab Rw Cl Y) :
    F.mixT b u Q U (swapRow c th R) (swapRow c R th) =
      fun d => if d.1 = c then R d else F.mixT b u Q U th R d := by
  funext d
  by_cases hd : d.1 = c
  · have hd' : ∀ e ∈ Q, F.row e.1 ≠ d.1 := hd ▸ hQ
    obtain ⟨d1, d2⟩ := d
    simp only at hd
    subst hd
    simp [mixT, F.find?_eq_none_of_row hd', hU, swapRow]
  · simp only [hd, ite_false]
    unfold mixT
    split
    · split_ifs <;> simp [swapRow, hd]
    · simp [swapRow, hd]

/-- Appending a record at a fresh row puts that row on the fresh-table side, patched at the
hidden point if `b`. -/
theorem mixT_append {b : Bool} {u : Rw → Y} {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y}
    {t : Tw} {x y : Y} (hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row t) (th R : Tab Rw Cl Y) :
    F.mixT b u (Q ++ [(t, x, y)]) U th R = fun d =>
      if d.1 = F.row t then (if b = true ∧ d.2 = F.col (u d.1) then y else R d)
      else F.mixT b u Q U th R d := by
  funext d
  by_cases hd : d.1 = F.row t
  · simp [mixT, List.find?_append, hd, F.find?_eq_none_of_row hQ]
  · simp only [hd, ite_false, mixT, List.find?_append]
    cases Q.find? (fun e => decide (F.row e.1 = d.1)) with
    | some e => rfl
    | none => simp [Ne.symm hd]

/-- Fixing the value of `th` at a point outside the challenge rows. -/
theorem mixT_update {b : Bool} {u : Rw → Y} {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y}
    {d : Rw × Cl} (hU : U d = none) (th R : Tab Rw Cl Y) (a : Y) :
    F.mixT b u Q U (Function.update th d a) R =
      F.mixT b u Q (Function.update U d (some a)) th R := by
  funext d'
  unfold mixT
  split
  · rfl
  · by_cases h : d' = d
    · subst h; simp [hU]
    · simp [Function.update_of_ne h]

theorem ovl_update {U : Rw × Cl → Option Y} {d : Rw × Cl} (hU : U d = none)
    (th : Tab Rw Cl Y) (a : Y) :
    ovl U (Function.update th d a) = ovl (Function.update U d (some a)) th := by
  funext d'
  by_cases h : d' = d
  · subst h; simp [ovl, hU]
  · simp [ovl, Function.update_of_ne h]

/-- A collection query reads the same value from the final table as from `th` overlaid. -/
theorem ev_mixT {b : Bool} {u : Rw → Y} {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y}
    {th R : Tab Rw Cl Y} {q : Qc} (hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row (F.qtw q)) :
    F.ev (F.mixT b u Q U th R) q = F.ev (ovl U th) q := by
  unfold ev
  split
  · exact F.mixT_of_row_notMem hQ
  · rfl

end Frame

/-! ## Distribution lemmas for uniform tables -/

theorem evalDistEq_of_eq {β : Type} {mx my : ProbComp β} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

theorem allQueriesSatisfy_true {ι : Type} {spec : OracleSpec ι} {β : Type}
    (oa : OracleComp spec β) : oa.AllQueriesSatisfy (fun _ => True) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure x _
  | query_bind t k ih => exact (allQueriesSatisfy_query_bind_iff t k _).2 ⟨trivial, ih⟩

section Dist

variable [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y]
  [SampleableType Y] [SampleableType (Tab Rw Cl Y)]

omit [DecidableEq Cl] [SampleableType Y] in
/-- Exchanging one row between two independent uniform tables. -/
theorem swap_eq (c : Rw) {β : Type} (f : Tab Rw Cl Y → Tab Rw Cl Y → ProbComp β) :
    (do let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y); f th R) =ᵈ
      (do let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y)
          f (swapRow c th R) (swapRow c R th)) := by
  have hinv : ∀ a b : Tab Rw Cl Y, swapRow c (swapRow c a b) (swapRow c b a) = a := by
    intro a b; funext d; by_cases h : d.1 = c <;> simp [swapRow, h]
  let e : Tab Rw Cl Y × Tab Rw Cl Y ≃ Tab Rw Cl Y × Tab Rw Cl Y :=
    { toFun := fun p => (swapRow c p.1 p.2, swapRow c p.2 p.1)
      invFun := fun p => (swapRow c p.1 p.2, swapRow c p.2 p.1)
      left_inv := fun p => by simp [hinv]
      right_inv := fun p => by simp [hinv] }
  have key : ($ᵗ (Tab Rw Cl Y × Tab Rw Cl Y) >>= fun p => f p.1 p.2) =ᵈ
      ($ᵗ (Tab Rw Cl Y × Tab Rw Cl Y) >>= fun p => f (e p).1 (e p).2) := by
    let _ : MeasurableSpace (Tab Rw Cl Y × Tab Rw Cl Y) := ⊤
    let _ : MeasurableSpace β := ⊤
    exact EvalDistEq.of_evalDist_eq
      (evalDist_bind_uniform_equiv _ SampleableType.evalDist_uniformSample e _)
  simpa [SampleableType.uniformSample_prod_eq_bind, bind_assoc, e] using key

/-- Extracting one cell of a uniform table as an independent uniform value. -/
theorem cell_eq (d : Rw × Cl) {β : Type} (f : Tab Rw Cl Y → Y → ProbComp β) :
    (do let g ← $ᵗ (Tab Rw Cl Y); f g (g d)) =ᵈ
      (do let y ← $ᵗ Y; let g ← $ᵗ (Tab Rw Cl Y); f (Function.update g d y) y) := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_cell_extract ($ᵗ Y) ($ᵗ (Tab Rw Cl Y))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d f)

end Dist

namespace Frame

variable (F : Frame Tw Rw Cl Y Qc) [DecidableEq Rw] [DecidableEq Cl]
  [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y] [SampleableType (Tab Rw Cl Y)]

/-- The challenge step of the coupling, real side: reading the table at the hidden point of a
fresh row is the same as a fresh uniform answer recorded in the patched fresh row. -/
theorem chal_true (u : Rw → Y) {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y} {t : Tw}
    (hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row t) (hU : ∀ l, U (F.row t, l) = none) {β : Type}
    (G : Tab Rw Cl Y → Y → ProbComp β) :
    (do let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y)
        G (F.mixT true u Q U th R) (F.mixT true u Q U th R (F.row t, F.col (u (F.row t))))) =ᵈ
      (do let y ← $ᵗ Y; let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y)
          G (F.mixT true u (Q ++ [(t, u (F.row t), y)]) U th R) y) := by
  set pt : Rw × Cl := (F.row t, F.col (u (F.row t)))
  have hpt : ∀ th R, F.mixT true u Q U th R pt = th pt := fun th R => by
    rw [F.mixT_of_row_notMem hQ]; simp [ovl, pt, hU]
  simp only [hpt]
  refine (swap_eq (F.row t) _).trans ?_
  simp only [F.mixT_swapRow hQ hU]
  have hsw : ∀ th R : Tab Rw Cl Y, swapRow (F.row t) th R pt = R pt := fun _ _ => by
    simp [swapRow, pt]
  simp only [hsw]
  refine (EvalDistEq.bind_right _ fun th => cell_eq pt
    (fun R y => G (fun d => if d.1 = F.row t then R d else F.mixT true u Q U th R d) y)).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun y =>
    EvalDistEq.bind_right _ fun th => EvalDistEq.bind_right _ fun R => ?_)
  rw [F.mixT_append hQ]
  convert EvalDistEq.rfl using 2
  funext d
  by_cases hd : d.1 = F.row t
  · obtain ⟨d1, d2⟩ := d
    simp only at hd
    subst hd
    by_cases h2 : d2 = F.col (u (F.row t))
    · subst h2; simp [pt]
    · have : (F.row t, d2) ≠ pt := by simp [pt, h2]
      simp [Function.update_of_ne this, h2]
  · have : d ≠ pt := fun h => hd (by rw [h])
    simp only [hd, ite_false]
    unfold mixT
    split
    · split_ifs <;> simp [Function.update_of_ne this]
    · rfl

/-- The challenge step of the coupling, simulated side: a fresh row of `th` is exchanged for the
same row of the fresh table. -/
theorem chal_false (u : Rw → Y) {Q : List (Tw × Y × Y)} {U : Rw × Cl → Option Y} {t : Tw}
    (hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row t) (hU : ∀ l, U (F.row t, l) = none) {β : Type}
    (G : Tab Rw Cl Y → Y → ProbComp β) :
    (do let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y); let y ← $ᵗ Y
        G (F.mixT false u Q U th R) y) =ᵈ
      (do let y ← $ᵗ Y; let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y)
          G (F.mixT false u (Q ++ [(t, u (F.row t), y)]) U th R) y) := by
  refine (swap_eq (F.row t) _).trans ?_
  simp only [F.mixT_swapRow hQ hU, F.mixT_append hQ, Bool.false_eq_true, false_and, ite_false]
  refine (EvalDistEq.bind_right _ fun th => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _


variable [DecidableEq Tw]

omit [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] in
theorem impl_inl (p : ℕ) (gen : Tw → ProbComp (Y × Y)) (T : Tab Rw Cl Y) (n : ℕ)
    (s : St Tw Y) :
    (F.impl p gen T (.inl n)).run s =
      (fun r => (r, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp [impl, coinImpl]

omit [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] in
theorem impl_chal (p : ℕ) (gen : Tw → ProbComp (Y × Y)) (T : Tab Rw Cl Y) (t : Tw)
    (s : St Tw Y) :
    (F.impl p gen T (.inr (.inl t))).run s =
      if Refused p s t then pure (none, s)
      else (fun xy => (some xy.2, (s.1 ++ [(t, xy.1, xy.2)], s.2))) <$> gen t := rfl

omit [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] in
theorem impl_coll (p : ℕ) (gen : Tw → ProbComp (Y × Y)) (T : Tab Rw Cl Y) (q : Qc)
    (s : St Tw Y) :
    (F.impl p gen T (.inr (.inr q))).run s =
      if F.qtw q ∈ s.1.map Prod.fst then pure (none, s)
      else pure (some (F.ev T q), (s.1, s.2 ++ [F.qtw q])) := rfl

variable [DecidablePred F.good]

/-- **The coupling.** From a state satisfying `Inv`, the real (`b`) or simulated (`¬b`) first
stage at the final table `mixT b u Q U th R` is distributed as the simulated first stage at
`th` overlaid with `U`, followed by drawing the fresh table `R` for the final table at the final
challenge records. -/
theorem core (p : ℕ) (b : Bool) (u : Rw → Y) {α : Type} (oa : OracleComp (Spec1 Tw Y Qc) α)
    (hoa : oa.AllQueriesSatisfy (ChalGood F)) (Q : List (Tw × Y × Y)) (C : List Tw)
    (U : Rw × Cl → Option Y) (hI : F.Inv Q C U) :
    (do let th ← $ᵗ (Tab Rw Cl Y); let R ← $ᵗ (Tab Rw Cl Y)
        (fun z => (F.mixT b u Q U th R, z)) <$>
          (simulateQ (F.impl p (F.lgen b u (F.mixT b u Q U th R)) (F.mixT b u Q U th R)) oa).run
            (Q, C)) =ᵈ
      (do let th ← $ᵗ (Tab Rw Cl Y)
          let z ← (simulateQ (F.impl p (F.simGen u) (ovl U th)) oa).run (Q, C)
          let R ← $ᵗ (Tab Rw Cl Y)
          pure (F.mixT b u z.2.1 U th R, z)) := by
  induction oa using OracleComp.inductionOn generalizing Q C U with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    obtain ⟨hi, hk⟩ := hoa
    simp only [run_simulateQ_query_bind]
    rcases i with n | t | q
    · -- coins
      simp only [impl_inl, bind_map_left, map_bind, bind_assoc]
      refine (EvalDistEq.bind_right _ fun th => EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
      exact EvalDistEq.bind_right _ fun r => ih r (hk r) Q C U hI
    · -- challenge
      simp only [impl_chal]
      by_cases hr : Refused p (Q, C) t
      · simp only [hr, ite_true, pure_bind]
        exact ih none (hk none) Q C U hI
      simp only [hr, ite_false]
      have hg : F.good t := hi
      simp only [Refused, not_or] at hr
      obtain ⟨-, htQ, htC⟩ := hr
      have hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row t := fun e he h =>
        F.row_ne hg (fun het => htQ (List.mem_map.2 ⟨e, he, het.symm⟩)) h.symm
      have hU : ∀ l, U (F.row t, l) = none := by
        intro l
        by_contra hne
        obtain ⟨t', ht', hrow⟩ := hI.urow (F.row t, l) (Option.ne_none_iff_isSome.1 hne)
        exact F.row_ne hg (fun h => htC (h ▸ ht')) hrow.symm
      have hI' : ∀ y, F.Inv (Q ++ [(t, u (F.row t), y)]) C U := fun y =>
        { good := by
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hI.good e he
            · simp only [List.mem_singleton] at he; subst he; exact hg
          disj := by
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hI.disj e he
            · simp only [List.mem_singleton] at he; subst he; exact htC
          urow := hI.urow }
      cases b
      · refine (evalDistEq_of_eq ?_).trans ((F.chal_false u hQ hU (fun T y => (fun z => (T, z)) <$>
          (simulateQ (F.impl p (F.lgen false u T) T) (k (some y))).run
            (Q ++ [(t, u (F.row t), y)], C))).trans ((EvalDistEq.bind_right _ fun y =>
              ih (some y) (hk _) _ C U (hI' y)).trans
                ((EvalDistEq.bind_bind_swap _ _ _).trans (evalDistEq_of_eq ?_))))
        · simp [lgen, simGen, map_bind]
        · simp [simGen]
      · refine (evalDistEq_of_eq ?_).trans ((F.chal_true u hQ hU (fun T y => (fun z => (T, z)) <$>
          (simulateQ (F.impl p (F.lgen true u T) T) (k (some y))).run
            (Q ++ [(t, u (F.row t), y)], C))).trans ((EvalDistEq.bind_right _ fun y =>
              ih (some y) (hk _) _ C U (hI' y)).trans
                ((EvalDistEq.bind_bind_swap _ _ _).trans (evalDistEq_of_eq ?_))))
        · simp [lgen, realGen, hg]
        · simp [simGen]
    · -- collection
      simp only [impl_coll]
      by_cases hres : F.qtw q ∈ Q.map Prod.fst
      · simp only [hres, ite_true, pure_bind]
        exact ih none (hk none) Q C U hI
      simp only [hres, ite_false, pure_bind]
      have hQ : ∀ e ∈ Q, F.row e.1 ≠ F.row (F.qtw q) := fun e he h =>
        F.row_ne (hI.good e he) (fun het => hres (List.mem_map.2 ⟨e, he, het⟩)) h
      simp only [F.ev_mixT hQ]
      have hIC : F.Inv Q (C ++ [F.qtw q]) U :=
        { good := hI.good
          disj := fun e he h => by
            rcases List.mem_append.1 h with h | h
            · exact hI.disj e he h
            · simp only [List.mem_singleton] at h
              exact hres (List.mem_map.2 ⟨e, he, h⟩)
          urow := fun d hd => by
            obtain ⟨t', ht', h⟩ := hI.urow d hd
            exact ⟨t', List.mem_append_left _ ht', h⟩ }
      cases hrd : F.rd q with
      | none =>
        simp only [ev, hrd]
        exact ih _ (hk _) Q _ U hIC
      | some l =>
        cases hUd : U (F.row (F.qtw q), l) with
        | some a =>
          simp only [ev, hrd, ovl, hUd, Option.getD_some]
          exact ih _ (hk _) Q _ U hIC
        | none =>
          simp only [ev, hrd, ovl, hUd, Option.getD_none]
          set d : Rw × Cl := (F.row (F.qtw q), l) with hd
          have hIU : ∀ a, F.Inv Q (C ++ [F.qtw q]) (Function.update U d (some a)) := fun a =>
            { good := hI.good
              disj := hIC.disj
              urow := fun d' hd' => by
                by_cases h : d' = d
                · exact ⟨F.qtw q, by simp, by rw [h]⟩
                · rw [Function.update_of_ne h] at hd'
                  exact hIC.urow d' hd' }
          refine (cell_eq d (fun g a => $ᵗ (Tab Rw Cl Y) >>= fun R =>
            (fun z => (F.mixT b u Q U g R, z)) <$>
              (simulateQ (F.impl p (F.lgen b u (F.mixT b u Q U g R)) (F.mixT b u Q U g R))
                (k (some a))).run (Q, C ++ [F.qtw q]))).trans ?_
          refine EvalDistEq.trans ?_ (cell_eq d (fun g a =>
            (simulateQ (F.impl p (F.simGen u) (ovl U g)) (k (some a))).run
              (Q, C ++ [F.qtw q]) >>= fun z => $ᵗ (Tab Rw Cl Y) >>= fun R =>
                pure (F.mixT b u z.2.1 U g R, z))).symm
          refine EvalDistEq.bind_right _ fun a => (evalDistEq_of_eq ?_).trans
            ((ih (some a) (hk _) Q _ _ (hIU a)).trans (evalDistEq_of_eq ?_))
          · simp only [F.mixT_update hUd]
          · have hov : ∀ g : Tab Rw Cl Y,
                ovl U (Function.update g d a) = ovl (Function.update U d (some a)) g :=
              fun g => ovl_update hUd g a
            simp only [hov, F.mixT_update hUd]

/-! ## Presampling the hidden inputs -/

/-- The rows of the admissible challenge records. -/
def used (s : St Tw Y) : Finset Rw :=
  ((s.1.filter (fun e => decide (F.good e.1))).map (fun e => F.row e.1)).toFinset

omit [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType (Tab Rw Cl Y)] in
theorem presampleStep (p : ℕ) (T : Tab Rw Cl Y) (i : (Spec1 Tw Y Qc).Domain) (s : St Tw Y) :
    Notions.Generic.Rows.HiddenValue.PresampleStep (fun u => F.impl p (F.realGen u T) T)
      (F.impl p (F.freshGen T) T) F.used i s := by
  rcases i with n | t | q
  · refine .inr ⟨fun _ => rfl, fun z hz => ?_⟩
    rw [impl_inl, support_map] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rfl
  · by_cases hr : Refused p s t
    · refine .inr ⟨fun _ => by rw [impl_chal, impl_chal, ite_eq_left hr, ite_eq_left hr],
        fun z hz => ?_⟩
      rw [impl_chal, ite_eq_left hr, mem_support_pure_iff] at hz
      rw [hz]
    by_cases hg : F.good t
    · have hr0 := hr
      simp only [Refused, not_or] at hr
      obtain ⟨-, htQ, -⟩ := hr
      refine .inl ⟨F.row t, ?_, fun m => pure (some (T (F.row t, F.col m)),
        (s.1 ++ [(t, m, T (F.row t, F.col m))], s.2)), fun w => ?_, ?_, fun m z hz => ?_⟩
      · simp only [used, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
          not_exists, not_and, and_imp]
        intro e he hge hrow
        exact F.row_ne hg (fun h => htQ (List.mem_map.2 ⟨e, he, h.symm⟩)) hrow.symm
      · rw [impl_chal, ite_eq_right hr0]
        simp [realGen, hg]
      · rw [impl_chal, ite_eq_right hr0]
        simp [freshGen]
      · rw [mem_support_pure_iff] at hz
        subst hz
        ext r
        simp [used, List.filter_append, hg]
    · refine .inr ⟨fun w => ?_, fun z hz => ?_⟩
      · rw [impl_chal, impl_chal]
        simp [realGen, hg]
      · rw [impl_chal, ite_eq_right hr, support_map] at hz
        obtain ⟨xy, -, rfl⟩ := hz
        simp [used, List.filter_append, hg]
  · refine .inr ⟨fun _ => rfl, fun z hz => ?_⟩
    rw [impl_coll] at hz
    split_ifs at hz with h
    · rw [mem_support_pure_iff] at hz; rw [hz]
    · rw [mem_support_pure_iff] at hz; rw [hz]; rfl

omit [DecidableEq Cl] [Fintype Cl] [Fintype Y] [SampleableType (Tab Rw Cl Y)] in
/-- **Presampling**: the hidden inputs drawn fresh at each accepted challenge are distributed as
the values `u (row t)` of one uniform `u`. -/
theorem presample (p : ℕ) (T : Tab Rw Cl Y) {α : Type} (oa : OracleComp (Spec1 Tw Y Qc) α) :
    (do let u ← $ᵗ (Rw → Y); (simulateQ (F.impl p (F.realGen u T) T) oa).run ([], [])) =ᵈ
      (simulateQ (F.impl p (F.freshGen T) T) oa).run ([], []) := by
  let _ : MeasurableSpace (α × St Tw Y) := ⊤
  exact EvalDistEq.of_evalDist_eq
    (Notions.Generic.Rows.HiddenValue.evalDist_presample_of_used_eq_empty _ _ F.used
      (F.presampleStep p T) oa _ (by simp [used]))

/-- The records with the hidden input reset to `u₀ (row t)`. -/
def resetX (u₀ : Rw → Y) (s : St Tw Y) : St Tw Y :=
  (s.1.map (fun e => (e.1, u₀ (F.row e.1), e.2.2)), s.2)

omit [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y]
  [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
/-- The simulated first stage depends on `u` only through the recorded hidden inputs. -/
theorem sim_resetX (p : ℕ) (u u₀ : Rw → Y) (T : Tab Rw Cl Y) {α : Type}
    (oa : OracleComp (Spec1 Tw Y Qc) α) (s : St Tw Y) :
    Prod.map id (F.resetX u₀) <$> (simulateQ (F.impl p (F.simGen u) T) oa).run s =
      (simulateQ (F.impl p (F.simGen u₀) T) oa).run (F.resetX u₀ s) := by
  refine Notions.Generic.CollectionLemma.map_run_simulateQ_eq_of_allQueriesSatisfy _ _ _
    (fun _ => True) (fun i _ s => ?_) oa (allQueriesSatisfy_true oa) s
  rcases i with n | t | q
  · rw [impl_inl, impl_inl, Functor.map_map]
    rfl
  · simp only [impl_chal]
    have hr : Refused p (F.resetX u₀ s) t ↔ Refused p s t := by
      simp [Refused, resetX, Function.comp_def]
    by_cases h : Refused p s t
    · rw [ite_eq_left h, ite_eq_left (hr.2 h)]
      simp
    · rw [ite_eq_right h, ite_eq_right (mt hr.1 h)]
      simp [simGen, resetX]
  · simp only [impl_coll]
    have hr : F.qtw q ∈ (F.resetX u₀ s).1.map Prod.fst ↔ F.qtw q ∈ s.1.map Prod.fst := by
      simp [resetX, Function.comp_def]
    by_cases h : F.qtw q ∈ s.1.map Prod.fst
    · rw [ite_eq_left h, ite_eq_left (hr.2 h)]
      simp
    · rw [ite_eq_right h, ite_eq_right (mt hr.1 h)]
      simp [resetX]

end Frame

/-! ## The second stage: identical until a hidden point is evaluated -/

section Stage2

variable {Qd : Type}

/-- Second-stage oracles: coins and table evaluations. -/
abbrev Spec2 (Qd Y : Type) := unifSpec + (Qd →ₒ Y)

/-- The table evaluations. -/
def IsEval : (Spec2 Qd Y).Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance : DecidablePred (IsEval (Qd := Qd) (Y := Y)) := fun q => by
  rcases q with _ | _ <;> simp only [IsEval] <;> infer_instance

/-- Answering the table evaluations by `ev`. -/
def O2 (ev : Qd → Y) : QueryImpl (Spec2 Qd Y) ProbComp
  | .inl n => liftM (unifSpec.query n)
  | .inr q => pure (ev q)

/-- Answering the table evaluations by `ev`, logging them. -/
def logI (ev : Qd → Y) : QueryImpl (Spec2 Qd Y) (StateT (List Qd) ProbComp)
  | .inl n => StateT.mk fun l => (fun r => (r, l)) <$> (liftM (unifSpec.query n) : ProbComp _)
  | .inr q => StateT.mk fun l => pure (ev q, l ++ [q])

theorem logI_fst (ev : Qd → Y) {β : Type} (oa : OracleComp (Spec2 Qd Y) β) (l : List Qd) :
    Prod.fst <$> (simulateQ (logI ev) oa).run l = simulateQ (O2 ev) oa := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure x => simp
  | query_bind i k ih =>
    rw [run_simulateQ_query_bind, map_bind]
    rcases i with n | q
    · simp [logI, O2, ih]
    · simp [logI, O2, ih]

theorem logI_length (ev : Qd → Y) {β : Type} (oa : OracleComp (Spec2 Qd Y) β) {qb : ℕ}
    (hq : oa.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) qb) (l : List Qd) :
    ∀ z ∈ support ((simulateQ (logI ev) oa).run l), z.2.length ≤ l.length + qb := by
  induction oa using OracleComp.inductionOn generalizing l qb with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind i k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hv, hk⟩ := hq
    intro z hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rcases i with n | q
    · simp only [logI, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simpa [IsEval] using ih r (hk r) l z hz
    · simp only [logI, StateT.run_mk, mem_support_pure_iff] at hw
      subst hw
      have hpos : 0 < qb := hv.resolve_left (by simp [IsEval])
      have := ih _ (hk (ev q)) _ z hz
      simp only [IsEval, ite_true, List.length_append, List.length_singleton] at this
      omega

/-- Logging is invisible to the bad event: once a logged evaluation is bad, it stays bad. -/
theorem logI_preserves (ev : Qd → Y) (B : Qd → Prop) :
    QueryImpl.PreservesInv (logI ev) (fun l => ∃ q ∈ l, B q) := by
  intro i l hl z hz
  rcases i with n | q
  · simp only [logI, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact hl
  · simp only [logI, StateT.run_mk, mem_support_pure_iff] at hz
    subst hz
    obtain ⟨q', hq', hB⟩ := hl
    exact ⟨q', List.mem_append_left _ hq', hB⟩

theorem logI_agree (ev ev' : Qd → Y) (B : Qd → Prop) (hB : ∀ q, ¬ B q → ev q = ev' q) :
    QueryImpl.AgreeUntilBad (logI ev') (logI ev) (fun l => ∃ q ∈ l, B q) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun i l _ => ?_
  rcases i with n | q
  · exact .inl rfl
  · by_cases h : B q
    · refine .inr ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
      · simp only [logI, StateT.run_mk, mem_support_pure_iff] at hz
        subst hz
        exact ⟨q, by simp, h⟩
    · exact .inl (by simp [logI, hB q h])

/-- **Identical until bad**, one direction: answering by `ev'` instead of `ev` changes an event
by at most the probability that the run answered by `ev` evaluates a point where they may
differ. -/
theorem prEvent_le_add_bad (ev ev' : Qd → Y) (B : Qd → Prop) (hB : ∀ q, ¬ B q → ev q = ev' q)
    {β : Type} (oa : OracleComp (Spec2 Qd Y) β) (P : β → Prop) :
    Pr{let x ← simulateQ (O2 ev') oa}[P x] ≤ Pr{let x ← simulateQ (O2 ev) oa}[P x] +
      Pr{let z ← (simulateQ (logI ev) oa).run []}[∃ q ∈ z.2, B q] := by
  rw [← logI_fst ev' oa [], ← logI_fst ev oa [], prEvent_map, prEvent_map]
  exact (logI_agree ev ev' B hB).prEvent_simulateQ_run_le_add_bad_right
    (logI_preserves ev B) oa [] (fun z => P z.1)

/-- **Identical until bad**, the other direction, charged to the same run. -/
theorem prEvent_le_add_bad' (ev ev' : Qd → Y) (B : Qd → Prop) (hB : ∀ q, ¬ B q → ev q = ev' q)
    {β : Type} (oa : OracleComp (Spec2 Qd Y) β) (P : β → Prop) :
    Pr{let x ← simulateQ (O2 ev) oa}[P x] ≤ Pr{let x ← simulateQ (O2 ev') oa}[P x] +
      Pr{let z ← (simulateQ (logI ev) oa).run []}[∃ q ∈ z.2, B q] := by
  rw [← logI_fst ev' oa [], ← logI_fst ev oa [], prEvent_map, prEvent_map]
  exact (logI_agree ev ev' B hB).symm.prEvent_simulateQ_run_le_add_bad_left
    (logI_preserves ev B) oa [] (fun z => P z.1)

/-- A point of a hidden-input table `u`: column `col (u r)` of row `r`. -/
def HitU (col : Y → Cl) (pt2 : Qd → Option (Rw × Cl)) (u : Rw → Y) (q : Qd) : Prop :=
  ∃ d, pt2 q = some d ∧ d.2 = col (u d.1)

/-- **The hidden points are found with probability at most `1/|Y|` per evaluation**: a run that
does not depend on the uniform `u` evaluates a point `(r, col (u r))` with probability at most
`q/|Y|`. -/
theorem bad_le [DecidableEq Rw] [Fintype Rw] [Fintype Y] [SampleableType Y]
    (pt2 : Qd → Option (Rw × Cl)) (col : Y → Cl) (hcol : Function.Injective col) (ev : Qd → Y)
    {β : Type} (oa : OracleComp (Spec2 Qd Y) β) {qb : ℕ}
    (hq : oa.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) qb) :
    Pr{let u ← $ᵗ (Rw → Y); let z ← (simulateQ (logI ev) oa).run []}[
      ∃ q ∈ z.2, HitU col pt2 u q] ≤ qb * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  rw [prEvent_bind_bind_swap_of_countable_left]
  have hone : ∀ q, Pr{let u ← $ᵗ (Rw → Y)}[HitU col pt2 u q] ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    intro q
    unfold HitU
    cases hpt : pt2 q with
    | none => simp
    | some d =>
      by_cases hx : ∃ x, col x = d.2
      · obtain ⟨x, hx⟩ := hx
        have : ∀ u : Rw → Y, (∃ d', some d = some d' ∧ d'.2 = col (u d'.1)) ↔ u d.1 = x := by
          intro u
          constructor
          · rintro ⟨d', hd', h⟩
            cases hd'
            exact hcol (h.symm.trans hx.symm)
          · intro h
            exact ⟨d, rfl, by rw [h, hx]⟩
        simp only [this]
        exact (Notions.Generic.Rows.HiddenValue.prEvent_uniformFun_apply_eq d.1 x).le
      · have h0 : ∀ u : Rw → Y, ¬ d.2 = col (u d.1) := fun u h => hx ⟨u d.1, h.symm⟩
        refine le_trans (le_of_eq ?_) bot_le
        simp [h0]
  have key := prEvent_bind_le_of_forall_le_of_support ((simulateQ (logI ev) oa).run [])
    (fun z => (fun u => (z, u)) <$> ($ᵗ (Rw → Y))) (fun w => ∃ q ∈ w.1.2, HitU col pt2 w.2 q)
    (ε := qb * (Fintype.card Y : ℝ≥0∞)⁻¹) (fun z hz => by
      rw [prEvent_map]
      calc _ ≤ ∑ q ∈ z.2.toFinset, Pr{let u ← $ᵗ (Rw → Y)}[HitU col pt2 u q] := by
            refine le_trans (le_of_eq ?_) (prEvent_exists_finset_le z.2.toFinset _ _)
            simp
        _ ≤ ∑ _q ∈ z.2.toFinset, (Fintype.card Y : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun q _ => hone q
        _ = z.2.toFinset.card * (Fintype.card Y : ℝ≥0∞)⁻¹ := by simp
        _ ≤ qb * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
            gcongr
            have := logI_length ev oa hq [] z hz
            simp only [List.length_nil, zero_add] at this
            exact (List.toFinset_card_le _).trans this)
  simpa [map_bind, Functor.map_map, Function.comp_def] using key

end Stage2

/-! ## The ideal-model games of a frame -/

/-- The probability of outputting `true`. -/
noncomputable abbrev pTrue (mx : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← mx}[b = true]

theorem pTrue_bind_le {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool) {c : ℝ≥0∞}
    (h : ∀ a, pTrue (f a) ≤ pTrue (g a) + c) : pTrue (mx >>= f) ≤ pTrue (mx >>= g) + c := by
  have := Notions.Generic.Rows.HiddenValue.prEvent_bind_le_bind_add mx f g (· = true) c h
  simpa only [pTrue, map_bind] using this

theorem pTrue_bind_const {α : Type} (mx : ProbComp α) (my : ProbComp Bool) :
    pTrue (mx >>= fun _ => my) = pTrue my :=
  (EvalDistEq.bind_const mx my).prEvent_eq _

/-- Pointwise additive comparison survives a common first draw, with the slack an event of a
third continuation. -/
theorem pTrue_bind_le_add {α γ : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : α → ProbComp γ) (Q : γ → Prop)
    (H : ∀ a, pTrue (f a) ≤ pTrue (g a) + Pr{let y ← h a}[Q y]) :
    pTrue (mx >>= f) ≤ pTrue (mx >>= g) + Pr{let a ← mx; let y ← h a}[Q y] := by
  let _ : MeasurableSpace α := ⊤
  simp only [pTrue, map_bind]
  rw [prEvent_bind_bind_eq_lintegral_of_discrete, prEvent_bind_bind_eq_lintegral_of_discrete,
    prEvent_bind_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ a, (pTrue (g a) + Pr{let y ← h a}[Q y]) ∂𝒟[mx] :=
        MeasureTheory.lintegral_mono fun a => H a
    _ = _ := by
        rw [MeasureTheory.lintegral_add_left Measurable.of_discrete]

namespace Frame

variable (F : Frame Tw Rw Cl Y Qc) [DecidableEq Tw] [DecidableEq Rw] [DecidableEq Cl]
  [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y] [SampleableType (Tab Rw Cl Y)]
  [DecidablePred F.good] {Qd : Type}

/-- Table evaluations: a point of the table, or a value not read from it. -/
def evT (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (T : Tab Rw Cl Y) (q : Qd) : Y :=
  (pt2 q).elim (gv2 q) T

/-- The challenge records as `(tweak, answer)` pairs. -/
def recs (s : St Tw Y) : List (Tw × Y) := s.1.map fun e => (e.1, e.2.2)

/-- **The ideal-model game** of the frame: a uniform table, the first stage with answer generator
`gen`, then the second stage with evaluations answered from the table. -/
noncomputable def game (p : ℕ) (gen : Tab Rw Cl Y → Tw → ProbComp (Y × Y)) {σ β : Type}
    (pick : OracleComp (Spec1 Tw Y Qc) σ) (ev2 : Tab Rw Cl Y → Qd → Y)
    (prog2 : σ → List (Tw × Y) → OracleComp (Spec2 Qd Y) β) : ProbComp β := do
  let th ← $ᵗ (Tab Rw Cl Y)
  let z ← (simulateQ (F.impl p (gen th) th) pick).run ([], [])
  simulateQ (O2 (ev2 th)) (prog2 z.1 (recs z.2))

omit [DecidableEq Tw] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
theorem mixT_nil (b : Bool) (u : Rw → Y) (th R : Tab Rw Cl Y) :
    F.mixT b u [] (fun _ => none) th R = th := by
  funext d; simp [mixT]

omit [DecidableEq Tw] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
theorem mixT_resetX (b : Bool) (u u₀ : Rw → Y) (s : St Tw Y) (U : Rw × Cl → Option Y)
    (th R : Tab Rw Cl Y) : F.mixT b u (F.resetX u₀ s).1 U th R = F.mixT b u s.1 U th R := by
  funext d
  simp only [mixT, resetX, List.find?_map, Function.comp_def]
  cases s.1.find? (fun e => decide (F.row e.1 = d.1)) <;> rfl

omit [DecidableEq Tw] [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y]
  [SampleableType Y] [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
theorem recs_resetX (u₀ : Rw → Y) (s : St Tw Y) : recs (F.resetX u₀ s) = recs s := by
  simp [recs, resetX, Function.comp_def]

omit [DecidableEq Tw] [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y]
  [SampleableType Y] [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
theorem inv_nil : F.Inv [] [] (fun _ => none) :=
  { good := by simp, disj := by simp, urow := by simp }

omit [DecidableEq Rw] [DecidableEq Cl] [Fintype Rw] [Fintype Cl] [Fintype Y]
  [SampleableType Y] [SampleableType (Tab Rw Cl Y)] in
theorem ovl_none (th : Tab Rw Cl Y) : ovl (fun _ => none) th = th := rfl

/-- **The simulated game** in normal form: the simulated first stage at `th`, the fresh table
`R` for the challenge rows (unpatched). -/
theorem game_sim_nf (p : ℕ) (u₀ : Rw → Y) {σ β : Type} (pick : OracleComp (Spec1 Tw Y Qc) σ)
    (hpick : pick.AllQueriesSatisfy (ChalGood F)) (ev2 : Tab Rw Cl Y → Qd → Y)
    (prog2 : σ → List (Tw × Y) → OracleComp (Spec2 Qd Y) β) :
    F.game p (fun _ => F.simGen u₀) pick ev2 prog2 =ᵈ
      (do let th ← $ᵗ (Tab Rw Cl Y)
          let z ← (simulateQ (F.impl p (F.simGen u₀) th) pick).run ([], [])
          let R ← $ᵗ (Tab Rw Cl Y)
          simulateQ (O2 (ev2 (F.mixT false u₀ z.2.1 (fun _ => none) th R)))
            (prog2 z.1 (recs z.2))) := by
  have hc := (F.core p false u₀ pick hpick [] [] (fun _ => none) F.inv_nil).bind_left
    (fun w => simulateQ (O2 (ev2 w.1)) (prog2 w.2.1 (recs w.2.2)))
  simp only [F.mixT_nil, ovl_none, bind_assoc, bind_map_left, pure_bind, lgen,
    Bool.false_eq_true, ite_false] at hc
  refine EvalDistEq.trans ?_ hc
  exact EvalDistEq.bind_right _ fun th => (EvalDistEq.bind_const _ _).symm

/-- **The real game** in normal form: the simulated first stage at `th`, the fresh table `R` for
the challenge rows, patched with the answers at the hidden points `(row t, col (u (row t)))` of
a uniform `u` drawn last. -/
theorem game_real_nf (p : ℕ) (u₀ : Rw → Y) {σ β : Type} (pick : OracleComp (Spec1 Tw Y Qc) σ)
    (hpick : pick.AllQueriesSatisfy (ChalGood F)) (ev2 : Tab Rw Cl Y → Qd → Y)
    (prog2 : σ → List (Tw × Y) → OracleComp (Spec2 Qd Y) β) :
    F.game p F.freshGen pick ev2 prog2 =ᵈ
      (do let th ← $ᵗ (Tab Rw Cl Y)
          let z ← (simulateQ (F.impl p (F.simGen u₀) th) pick).run ([], [])
          let R ← $ᵗ (Tab Rw Cl Y)
          let u ← $ᵗ (Rw → Y)
          simulateQ (O2 (ev2 (F.mixT true u z.2.1 (fun _ => none) th R)))
            (prog2 z.1 (recs z.2))) := by
  -- presample the hidden inputs
  refine (EvalDistEq.bind_right _ fun th =>
    ((F.presample p th pick).symm.bind_left _).trans (evalDistEq_of_eq (bind_assoc _ _ _))).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  -- the coupling, for each `u`
  have hu : ∀ u : Rw → Y,
      (do let th ← $ᵗ (Tab Rw Cl Y)
          let z ← (simulateQ (F.impl p (F.realGen u th) th) pick).run ([], [])
          simulateQ (O2 (ev2 th)) (prog2 z.1 (recs z.2))) =ᵈ
      (do let th ← $ᵗ (Tab Rw Cl Y)
          let z ← (simulateQ (F.impl p (F.simGen u₀) th) pick).run ([], [])
          let R ← $ᵗ (Tab Rw Cl Y)
          simulateQ (O2 (ev2 (F.mixT true u z.2.1 (fun _ => none) th R)))
            (prog2 z.1 (recs z.2))) := by
    intro u
    have hc := (F.core p true u pick hpick [] [] (fun _ => none) F.inv_nil).bind_left
      (fun w => simulateQ (O2 (ev2 w.1)) (prog2 w.2.1 (recs w.2.2)))
    simp only [F.mixT_nil, ovl_none, bind_assoc, bind_map_left, pure_bind, lgen, ite_true] at hc
    refine EvalDistEq.trans ?_ (hc.trans (EvalDistEq.bind_right _ fun th => ?_))
    · exact EvalDistEq.bind_right _ fun th => (EvalDistEq.bind_const _ _).symm
    · have hr := congrArg (· >>= fun z => $ᵗ (Tab Rw Cl Y) >>= fun R =>
        simulateQ (O2 (ev2 (F.mixT true u z.2.1 (fun _ => none) th R))) (prog2 z.1 (recs z.2)))
        (F.sim_resetX p u u₀ th pick ([], []))
      simp only [bind_map_left, Prod.map_fst, Prod.map_snd, id, F.mixT_resetX, F.recs_resetX]
        at hr
      exact evalDistEq_of_eq (hr.trans (by simp [resetX]))
  refine (EvalDistEq.bind_right _ hu).trans ?_
  -- draw `u` last
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun th => ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun z => ?_)
  exact EvalDistEq.bind_bind_swap _ _ _

omit [DecidableEq Tw] [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]
  [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
/-- The patched and unpatched final tables are evaluated alike except at the hidden points. -/
theorem evT_mixT_eq (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (u u₀ : Rw → Y)
    (Q : List (Tw × Y × Y)) (U : Rw × Cl → Option Y) (th R : Tab Rw Cl Y) (q : Qd)
    (hq : ¬ HitU F.col pt2 u q) :
    evT pt2 gv2 (F.mixT false u₀ Q U th R) q = evT pt2 gv2 (F.mixT true u Q U th R) q := by
  unfold evT
  cases hpt : pt2 q with
  | none => rfl
  | some d =>
    have hd : d.2 ≠ F.col (u d.1) := fun h => hq ⟨d, hpt, h⟩
    simp only [Option.elim, mixT]
    cases Q.find? (fun e => decide (F.row e.1 = d.1)) <;> simp [hd]

omit [DecidableEq Tw] [Fintype Cl] [SampleableType (Tab Rw Cl Y)] [DecidablePred F.good] in
/-- **The per-point comparison**: drawing the hidden inputs `u` last, the patched final table
(real game) and the unpatched one (simulated game) give the second stage the same success up to
`q₂/|Y|`, in both directions. -/
theorem stage2_le (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (u₀ : Rw → Y)
    (hcol : Function.Injective F.col) (Q : List (Tw × Y × Y)) (th R : Tab Rw Cl Y)
    (prog : OracleComp (Spec2 Qd Y) Bool) {q₂ : ℕ}
    (hq : prog.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) q₂) :
    pTrue (do let u ← $ᵗ (Rw → Y)
              simulateQ (O2 (evT pt2 gv2 (F.mixT true u Q (fun _ => none) th R))) prog) ≤
        pTrue (simulateQ (O2 (evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R))) prog) +
          q₂ * (Fintype.card Y : ℝ≥0∞)⁻¹ ∧
    pTrue (simulateQ (O2 (evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R))) prog) ≤
        pTrue (do let u ← $ᵗ (Rw → Y)
                  simulateQ (O2 (evT pt2 gv2 (F.mixT true u Q (fun _ => none) th R))) prog) +
          q₂ * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  set ev₀ := evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R)
  have hbad := bad_le pt2 F.col hcol ev₀ prog hq
  have hlog : ∀ u : Rw → Y, Pr{let z ← (simulateQ (logI ev₀) prog).run []}[
      ∃ q ∈ z.2, HitU F.col pt2 u q] =
      Pr{let y ← (fun z => (u, z)) <$> (simulateQ (logI ev₀) prog).run []}[
        ∃ q ∈ y.2.2, HitU F.col pt2 y.1 q] := fun u => by
    rw [prEvent_map]
  set L := (simulateQ (logI ev₀) prog).run []
  have hbad' : Pr{let u ← $ᵗ (Rw → Y); let y ← (fun z => (u, z)) <$> L}[
        ∃ q ∈ y.2.2, HitU F.col pt2 y.1 q] ≤ q₂ * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    simpa [map_bind, Functor.map_map, Function.comp_def] using hbad
  constructor
  · refine (pTrue_bind_le_add _ _ (fun _ => simulateQ (O2 ev₀) prog)
      (fun u => (fun z => (u, z)) <$> L) (fun y => ∃ q ∈ y.2.2, HitU F.col pt2 y.1 q)
      fun u => ?_).trans ?_
    · rw [← hlog u]
      exact prEvent_le_add_bad ev₀ _ (HitU F.col pt2 u)
        (fun q hq => F.evT_mixT_eq pt2 gv2 u u₀ Q _ th R q hq) prog _
    · rw [pTrue_bind_const]
      exact add_le_add le_rfl hbad'
  · rw [← pTrue_bind_const ($ᵗ (Rw → Y)) (simulateQ (O2 ev₀) prog)]
    refine (pTrue_bind_le_add _ (fun _ => simulateQ (O2 ev₀) prog) _
      (fun u => (fun z => (u, z)) <$> L) (fun y => ∃ q ∈ y.2.2, HitU F.col pt2 y.1 q)
      fun u => ?_).trans (add_le_add le_rfl hbad')
    rw [← hlog u]
    exact prEvent_le_add_bad' ev₀ _ (HitU F.col pt2 u)
      (fun q hq => F.evT_mixT_eq pt2 gv2 u u₀ Q _ th R q hq) prog _

/-- **SM-UD in the ideal model, generic form**: the real and the simulated games of a frame
differ by at most `q₂/|Y|`, `q₂` the number of table evaluations of the second stage (the first
stage evaluates the table only through its oracles; Lemma 4.1 with `q₁ = 0`). -/
theorem ud_le (p : ℕ) (u₀ : Rw → Y) (hcol : Function.Injective F.col) {σ : Type}
    (pick : OracleComp (Spec1 Tw Y Qc) σ) (hpick : pick.AllQueriesSatisfy (ChalGood F))
    (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y)
    (prog2 : σ → List (Tw × Y) → OracleComp (Spec2 Qd Y) Bool) {q₂ : ℕ}
    (hq : ∀ st l, (prog2 st l).IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) q₂) :
    pTrue (F.game p F.freshGen pick (evT pt2 gv2) prog2) ≤
        pTrue (F.game p (fun _ => F.simGen u₀) pick (evT pt2 gv2) prog2) +
          q₂ * (Fintype.card Y : ℝ≥0∞)⁻¹ ∧
    pTrue (F.game p (fun _ => F.simGen u₀) pick (evT pt2 gv2) prog2) ≤
        pTrue (F.game p F.freshGen pick (evT pt2 gv2) prog2) +
          q₂ * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have hr := (F.game_real_nf p u₀ pick hpick (evT pt2 gv2) prog2).prEvent_eq (· = true)
  have hs := (F.game_sim_nf p u₀ pick hpick (evT pt2 gv2) prog2).prEvent_eq (· = true)
  simp only [pTrue] at hr hs ⊢
  rw [hr, hs]
  constructor
  · refine pTrue_bind_le _ _ _ fun th => pTrue_bind_le _ _ _ fun z =>
      pTrue_bind_le _ _ _ fun R => ?_
    exact (F.stage2_le pt2 gv2 u₀ hcol z.2.1 th R _ (hq _ _)).1
  · refine pTrue_bind_le _ _ _ fun th => pTrue_bind_le _ _ _ fun z =>
      pTrue_bind_le _ _ _ fun R => ?_
    exact (F.stage2_le pt2 gv2 u₀ hcol z.2.1 th R _ (hq _ _)).2

end Frame

/-! ## SM-PRE: a fresh row hides any given value -/

section Preimage

variable {Qd : Type}

/-- The second stage followed by the winning check of SM-PRE: one more evaluation `q`, compared
with the target value `y` (`fin` names both; `none` loses). -/
def checkProg [DecidableEq Y] {β : Type} (prog : OracleComp (Spec2 Qd Y) β)
    (fin : β → Option (Qd × Y)) : OracleComp (Spec2 Qd Y) Bool := do
  let o ← prog
  match fin o with
  | none => pure false
  | some qy => do
      let v ← (liftM ((Spec2 Qd Y).query (.inr qy.1)) : OracleComp (Spec2 Qd Y) Y)
      pure (decide (v = qy.2))

theorem isQueryBoundP_checkProg [DecidableEq Y] {β : Type} (prog : OracleComp (Spec2 Qd Y) β)
    (fin : β → Option (Qd × Y)) {q : ℕ}
    (hq : prog.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) q) :
    (checkProg prog fin).IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) (q + 1) := by
  refine isQueryBoundP_bind hq fun o _ => ?_
  cases fin o with
  | none => exact isQueryBoundP_pure _ _ _
  | some qy =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩

namespace Frame

variable (F : Frame Tw Rw Cl Y Qc) [DecidableEq Rw] [DecidableEq Cl]

/-- The answer recorded for row `r`. -/
def tgt (Q : List (Tw × Y × Y)) (r : Rw) : Option Y :=
  (Q.find? (fun e => decide (F.row e.1 = r))).map (fun e => e.2.2)

theorem mixT_false_eq (u₀ : Rw → Y) (Q : List (Tw × Y × Y)) (th R : Tab Rw Cl Y) (d : Rw × Cl) :
    F.mixT false u₀ Q (fun _ => none) th R d = if (F.tgt Q d.1).isSome then R d else th d := by
  unfold mixT tgt
  cases Q.find? (fun e => decide (F.row e.1 = d.1)) <;> simp

/-- The unpatched challenge rows read from `w` through a cache. -/
def cacheI (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (Q : List (Tw × Y × Y))
    (th w : Tab Rw Cl Y) : QueryImpl (Spec2 Qd Y) (StateT (Rw × Cl → Option Y) ProbComp)
  | .inl n => StateT.mk fun s =>
      (fun r => (r, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun s =>
      match pt2 q with
      | some d =>
        if (F.tgt Q d.1).isSome then
          match s d with
          | some v => pure (v, s)
          | none => pure (w d, Function.update s d (some (w d)))
        else pure (th d, s)
      | none => pure (gv2 q, s)

/-- The unpatched challenge rows sampled lazily. -/
noncomputable def lazyI [SampleableType Y] (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y)
    (Q : List (Tw × Y × Y)) (th : Tab Rw Cl Y) :
    QueryImpl (Spec2 Qd Y) (StateT (Rw × Cl → Option Y) ProbComp)
  | .inl n => StateT.mk fun s =>
      (fun r => (r, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun s =>
      match pt2 q with
      | some d =>
        if (F.tgt Q d.1).isSome then
          match s d with
          | some v => pure (v, s)
          | none => (fun v => (v, Function.update s d (some v))) <$> ($ᵗ Y)
        else pure (th d, s)
      | none => pure (gv2 q, s)

/-- The cached reads agree with the plain evaluation of the unpatched final table. -/
theorem cacheI_fst (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (Q : List (Tw × Y × Y))
    (th R : Tab Rw Cl Y) (u₀ : Rw → Y) {β : Type} (oa : OracleComp (Spec2 Qd Y) β)
    (s : Rw × Cl → Option Y) (hs : ∀ d v, s d = some v → R d = v) :
    Prod.fst <$> (simulateQ (F.cacheI pt2 gv2 Q th R) oa).run s =
      simulateQ (O2 (evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R))) oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind i k ih =>
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_query]
    rcases i with n | q
    · simp only [cacheI, O2, StateT.run_mk, bind_map_left]
      simp [ih _ s hs]
    · simp only [cacheI, O2, StateT.run_mk, evT]
      cases hpt : pt2 q with
      | none => simp [hpt, ih _ s hs]
      | some d =>
        by_cases ht : (F.tgt Q d.1).isSome
        · simp only [ht, ite_true]
          cases hsd : s d with
          | some v =>
            simp [hpt, F.mixT_false_eq, ht, ih _ s hs, hs d v hsd]
          | none =>
            have hs' : ∀ d' v, Function.update s d (some (R d)) d' = some v → R d' = v := by
              intro d' v h
              by_cases hd : d' = d
              · subst hd; simpa using h
              · rw [Function.update_of_ne hd] at h; exact hs d' v h
            simp [hpt, F.mixT_false_eq, ht, ih _ _ hs']
        · simp [hpt, F.mixT_false_eq, ht, ih _ s hs]

variable [Fintype Rw] [Fintype Cl] [Fintype Y] [SampleableType Y]

omit [Fintype Y] in
theorem cache_presampleStep (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y)
    (Q : List (Tw × Y × Y)) (th : Tab Rw Cl Y) (i : (Spec2 Qd Y).Domain)
    (s : Rw × Cl → Option Y) :
    Notions.Generic.Rows.HiddenValue.PresampleStep (fun w => F.cacheI pt2 gv2 Q th w)
      (F.lazyI pt2 gv2 Q th) (fun s => Finset.univ.filter fun d => (s d).isSome) i s := by
  rcases i with n | q
  · refine .inr ⟨fun _ => rfl, fun z hz => ?_⟩
    simp only [lazyI, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rfl
  · cases hpt : pt2 q with
    | none =>
      refine .inr ⟨fun _ => by simp [cacheI, lazyI, hpt], fun z hz => ?_⟩
      simp only [lazyI, StateT.run_mk, hpt, mem_support_pure_iff] at hz
      rw [hz]
    | some d =>
      by_cases ht : (F.tgt Q d.1).isSome
      · cases hsd : s d with
        | some v =>
          refine .inr ⟨fun _ => by simp [cacheI, lazyI, hpt, ht, hsd], fun z hz => ?_⟩
          simp only [lazyI, StateT.run_mk, hpt, ht, ite_true, hsd, mem_support_pure_iff] at hz
          rw [hz]
        | none =>
          refine .inl ⟨d, by simp [hsd], fun v => pure (v, Function.update s d (some v)),
            fun w => by simp [cacheI, hpt, ht, hsd],
            by simp [lazyI, hpt, ht, hsd, map_eq_bind_pure_comp], fun v z hz => ?_⟩
          rw [mem_support_pure_iff] at hz
          subst hz
          ext d'
          by_cases hd : d' = d
          · subst hd; simp
          · simp [hd]
      · refine .inr ⟨fun _ => by simp [cacheI, lazyI, hpt, ht], fun z hz => ?_⟩
        simp only [lazyI, StateT.run_mk, hpt, ht, Bool.false_eq_true, ite_false,
          mem_support_pure_iff] at hz
        rw [hz]

/-- A cached value at a challenge row equals the answer recorded for that row. -/
def PreBad (Q : List (Tw × Y × Y)) (s : Rw × Cl → Option Y) : Prop :=
  ∃ d v, s d = some v ∧ F.tgt Q d.1 = some v

omit [Fintype Rw] [Fintype Cl] in
theorem lazy_hazard (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y) (Q : List (Tw × Y × Y))
    (th : Tab Rw Cl Y) {β : Type} (oa : OracleComp (Spec2 Qd Y) β) {q : ℕ}
    (hq : oa.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) q) :
    Pr{let z ← (simulateQ (F.lazyI pt2 gv2 Q th) oa).run (fun _ => none)}[F.PreBad Q z.2] ≤
      q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have h := Notions.Generic.Rows.HiddenValue.prEvent_simulateQ_run_le_of_potential
    (F.lazyI pt2 gv2 Q th) IsEval (F.PreBad Q) (fun _ => 0) (Fintype.card Y : ℝ≥0∞)⁻¹
    (fun i s hs => ?_) oa hq (fun _ => none) (by simp [PreBad])
  · simpa using h
  refine ⟨if i matches .inr _ then (Fintype.card Y : ℝ≥0∞)⁻¹ else 0, 0, fun _ _ => le_rfl, ?_, ?_⟩
  · rcases i with n | qd
    · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => hs ?_)
      simp only [lazyI, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hb
    · simp only
      cases hpt : pt2 qd with
      | none =>
        refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb =>
          hs ?_)) bot_le
        simp only [lazyI, StateT.run_mk, hpt, mem_support_pure_iff] at hz
        rw [hz] at hb; exact hb
      | some d =>
        by_cases ht : (F.tgt Q d.1).isSome
        · cases hsd : s d with
          | some v =>
            refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb =>
              hs ?_)) bot_le
            simp only [lazyI, StateT.run_mk, hpt, ht, ite_true, hsd, mem_support_pure_iff] at hz
            rw [hz] at hb; exact hb
          | none =>
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
            simp only [lazyI, StateT.run_mk, hpt, ht, ite_true, hsd, prEvent_map]
            calc _ ≤ Pr{let v ← $ᵗ Y}[v = y] := by
                  refine prEvent_mono _ _ _ fun v hb => ?_
                  obtain ⟨d', v', h1, h2⟩ := hb
                  by_cases hd : d' = d
                  · subst hd
                    simp only [Function.update_self, Option.some.injEq] at h1
                    rw [hy] at h2
                    exact (h1 ▸ (Option.some.inj h2)).symm
                  · rw [Function.update_of_ne hd] at h1
                    exact absurd ⟨d', v', h1, h2⟩ hs
              _ = _ := SampleableType.prEvent_uniformSample_eq_singleton y
        · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb =>
            hs ?_)) bot_le
          simp only [lazyI, StateT.run_mk, hpt, ht, Bool.false_eq_true, ite_false,
            mem_support_pure_iff] at hz
          rw [hz] at hb; exact hb
  · rcases i with n | qd <;> simp [IsEval]

omit [Fintype Rw] [Fintype Cl] [Fintype Y] in
/-- Winning the check leaves the answer of the checked row in the cache: the state is bad. -/
theorem win_bad [DecidableEq Y] (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y)
    (Q : List (Tw × Y × Y)) (th : Tab Rw Cl Y) {β : Type} (prog : OracleComp (Spec2 Qd Y) β)
    (fin : β → Option (Qd × Y))
    (hfin : ∀ o qy, fin o = some qy → ∃ d, pt2 qy.1 = some d ∧ F.tgt Q d.1 = some qy.2)
    (s₀ : Rw × Cl → Option Y) :
    ∀ z ∈ support ((simulateQ (F.lazyI pt2 gv2 Q th) (checkProg prog fin)).run s₀),
      z.1 = true → F.PreBad Q z.2 := by
  intro z hz hwin
  unfold checkProg at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨o, s₁⟩, -, hz⟩ := hz
  cases hf : fin o with
  | none =>
    simp only [hf, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    rw [hz] at hwin
    exact absurd hwin (by simp)
  | some qy =>
    obtain ⟨d, hpt, ht⟩ := hfin o qy hf
    simp only [hf] at hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨v, s₂⟩, h₂, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    simp only [decide_eq_true_eq] at hwin
    have hts : (F.tgt Q d.1).isSome := by simp [ht]
    refine ⟨d, v, ?_, hwin ▸ ht⟩
    cases hsd : s₁ d with
    | some v' =>
      simp only [lazyI, StateT.run_mk, hpt, hts, ite_true, hsd, mem_support_pure_iff,
        Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      exact hsd
    | none =>
      simp only [lazyI, StateT.run_mk, hpt, hts, ite_true, hsd, support_map,
        Set.mem_image, Prod.mk.injEq] at h₂
      obtain ⟨w, -, rfl, rfl⟩ := h₂
      simp

/-- **SM-PRE: a fresh row hides any given value**. On the unpatched challenge rows (a fresh
uniform table `R`), a second stage with at most `q` evaluations followed by the winning check
(one more evaluation, compared with the answer recorded for its row) wins with probability at
most `(q+1)/|Y|`: every evaluation of a fresh point of a challenge row equals that row's answer
with probability `1/|Y|`. -/
theorem preimage_le [DecidableEq Y] (pt2 : Qd → Option (Rw × Cl)) (gv2 : Qd → Y)
    (Q : List (Tw × Y × Y)) (th : Tab Rw Cl Y) (u₀ : Rw → Y) {β : Type}
    (prog : OracleComp (Spec2 Qd Y) β) {q : ℕ}
    (hq : prog.IsQueryBoundP (IsEval (Qd := Qd) (Y := Y)) q) (fin : β → Option (Qd × Y))
    (hfin : ∀ o qy, fin o = some qy → ∃ d, pt2 qy.1 = some d ∧ F.tgt Q d.1 = some qy.2) :
    pTrue (do
      let R ← $ᵗ (Tab Rw Cl Y)
      simulateQ (O2 (evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R))) (checkProg prog fin))
      ≤ (q + 1 : ℕ) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have hc : ∀ R : Tab Rw Cl Y,
      simulateQ (O2 (evT pt2 gv2 (F.mixT false u₀ Q (fun _ => none) th R))) (checkProg prog fin)
        = Prod.fst <$> (simulateQ (F.cacheI pt2 gv2 Q th R) (checkProg prog fin)).run
          (fun _ => none) := fun R =>
    (F.cacheI_fst pt2 gv2 Q th R u₀ _ _ (by simp)).symm
  simp only [hc]
  -- presampling the fresh table
  have hsamp : ($ᵗ (Tab Rw Cl Y)) =ᵈ ($ᵗ (Rw × Cl → Y)) := by
    let _ : MeasurableSpace (Tab Rw Cl Y) := ⊤
    exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample.trans
      SampleableType.evalDist_uniformSample.symm)
  let _ : MeasurableSpace (Bool × (Rw × Cl → Option Y)) := ⊤
  have hpre := Notions.Generic.Rows.HiddenValue.evalDist_presample_of_used_eq_empty
    (fun w => F.cacheI pt2 gv2 Q th w) (F.lazyI pt2 gv2 Q th)
    (fun s => Finset.univ.filter fun d => (s d).isSome) (F.cache_presampleStep pt2 gv2 Q th)
    (checkProg prog fin) (fun _ => none) (by simp)
  set L := (simulateQ (F.lazyI pt2 gv2 Q th) (checkProg prog fin)).run (fun _ => none)
  have hlazy : ($ᵗ (Tab Rw Cl Y) >>= fun R =>
      (simulateQ (F.cacheI pt2 gv2 Q th R) (checkProg prog fin)).run (fun _ => none)) =ᵈ L :=
    (hsamp.bind_left _).trans (EvalDistEq.of_evalDist_eq hpre)
  have e : pTrue ($ᵗ (Tab Rw Cl Y) >>= fun R => Prod.fst <$>
      (simulateQ (F.cacheI pt2 gv2 Q th R) (checkProg prog fin)).run (fun _ => none)) =
      Pr{let z ← L}[z.1 = true] := by
    rw [← hlazy.prEvent_eq]
    simp [pTrue, map_bind]
  rw [e]
  refine (prEvent_mono_of_support _ _ _ fun z hz hw =>
    F.win_bad pt2 gv2 Q th prog fin hfin _ z hz hw).trans ?_
  exact F.lazy_hazard pt2 gv2 Q th _ (isQueryBoundP_checkProg prog fin hq)

end Frame

end Preimage

end ShrincsSecurity.Ideal.UdPre

end
