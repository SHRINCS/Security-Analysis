module

public import ShrincsSecurity.Ideal.Forger

/-!
# Stage-2 programs that read the hidden tables only through their queries

With the seed embedding (`Ideal/Primitives.lean`), a collection game hands the whole public seed
`pk = (k, Th-table, H_grind-table, H_msg^sl-table)` to the second stage of the
reduction. The ideal-model bounds need that the second stage uses the `Th` and `H_grind` tables
only through its explicit `Th_λ` queries (`Complexity.Stage2ThBound.progM`). The reductions do not
read the tables directly, but they do place `PK.seed` into the keys of their lazily sampled
`H_msg^sf` cache, so the program text depends on the whole seed; what holds is that the output
*distribution* does not depend on the hidden tables, for every way of answering the queries.

`ThOblivious progM` states exactly this: replacing the `Th` and `H_grind` tables of the seed
(keeping the visible part and the `H_msg^sl` table) does not change the output
distribution of `progM`, whatever handler `O` answers its coins and `Th_λ` queries.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace ShrincsSecurity.Ideal

open Scheme Complexity
open SLHDSA (Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ} [Inhabited Yt] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

/-- Two public seeds that agree except possibly on the `Th` and `H_grind` tables. -/
def SameVisible (pk₁ pk₂ : Seed vp.params K Yt Dg MB) : Prop :=
  pk₁.k = pk₂.k ∧ pk₁.hsl = pk₂.hsl

variable (K Yt Dg MB yb) in
/-- **A Stage-2 program reads the hidden `Th` / `H_grind` tables only through its queries**, on
the states `Good`: for every such state and every handler `O` of its coins and `Th_λ` queries,
its output distribution is the same at any two seeds that agree on the visible part and the
`H_msg^sl` table. The restriction to good states is needed because a state
may carry an `H_msg^sf` cache with keys at one particular seed (a cache hit at `pk₁` and a fresh
sample at `pk₂`); the first stages of the reductions built from a lifted forger produce empty
caches. -/
def ThObliviousOn {St Out : Type} (Good : St → Prop)
    (progM : St → Seed vp.params K Yt Dg MB →
      OracleComp (Stage2ThSpec (idealPr vp.params K Yt Dg MB yb)) Out) : Prop :=
  ∀ st, Good st → ∀ (pk₁ pk₂ : Seed vp.params K Yt Dg MB), SameVisible pk₁ pk₂ →
    ∀ O : QueryImpl (Stage2ThSpec (idealPr vp.params K Yt Dg MB yb)) ProbComp,
      simulateQ O (progM st pk₁) =ᵈ simulateQ O (progM st pk₂)

variable (K Yt Dg MB yb) in
/-- `ThObliviousOn` at every state. -/
abbrev ThOblivious {St Out : Type}
    (progM : St → Seed vp.params K Yt Dg MB →
      OracleComp (Stage2ThSpec (idealPr vp.params K Yt Dg MB yb)) Out) : Prop :=
  ThObliviousOn K Yt Dg MB yb (fun _ => True) progM

end ShrincsSecurity.Ideal

end
