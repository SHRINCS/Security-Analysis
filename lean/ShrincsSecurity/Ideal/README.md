# `Ideal/`: Theorem 4.1 in the classical ideal model

Goal: `Ideal.theorem_4_1_ideal` — for every ideal-model forger (an oracle algorithm with
per-function budget `ξ`), `Succ ≤` an explicit closed form in `ξ, q_s, L`, built from the classical
generic rows at the counts the Lean reductions make (`ξ + V_sf`, `ξ + V_sl`), the SM-DSPR term as an
explicit hypothesis (the paper's conjecture), and `ε_gc` (Lemma 3.2) in place of Conjecture 3.1.

## Design

### 1. Seed embedding (`Primitives.lean`)

`Complexity.theorem_4_1_full_precomp` holds for one fixed bundle `pr`. The architecture
"`pr_R` with function fields from `R`, average over `R`" fails in Lean: every reduction, state
and signature type is an inductive family indexed by the whole bundle (`Scheme.Shrincs.Signature
pr`, `Fxmss.Sig pr`, `SfFullTable pr`, …), so `Signature pr_R` and `Signature pr_R'` are different
types and no statement can compare a reduction across `R`.

We use one bundle `idealPr` whose public seed carries the random functions:
`PK.seed = Seed = (k, Th-table, H_grind-table, H_msg^sl-table)`. Uniform `PK.seed` =
`k` and three independent uniform tables. `Th(pk, a, m) = pk.th (encA a, encL m)`, etc.
The keyed functions take their tables from the secret keys: `SK.seed` is the table of
`PRF(·, SK.seed, ·)`, `SK.prf` that of `PRF_msg(SK.prf, ·)`. (A global `PRF` table in the seed,
so that the forger could evaluate `PRF` on guessed keys, would need a further obliviousness
analysis of `B_prf`; `PRF_msg` has no seed argument on its stateless branch at all.)

Finite domains: `encA : Adrs → Option AdrsCode` (the paper's 22-byte `ADRSc`, injective on
`InRange` addresses, `none` otherwise); `encL n` lists of length `≤ n` (injective on them).

`H_grind` is read through `patchG` (rows with no valid counter replaced by a constant valid row),
so `GrindComplete idealPr` is a theorem (`grindComplete_idealPr`) and the pointwise theorem applies;
the patch changes the uniform table with probability `≤ ε_gc` (Lemma 3.2).

### 2. Ideal forgers (`Forger.lean`)

`IdealForger … qs qh L ξ`: `chooseShape : ProbComp`, `forge` on `(k, PK.sl, PK.sf)` with oracles
`ISpec` = coins, session `H_msg^sf`, signing, `Th_λ` (`thSpec`), `H_msg^sl`; budgets
`qs` (sign), `qh` (`H_msg^sf`), `ξ` each for `Th_λ` and `H_msg^sl`. `lift enc A :
BudgetedShrincsForger idealPr Msg enc qs 0 qh L ξ`. Narrowings (documented in the docstring):
oracles at the session seed only; no oracle in `chooseShape`. `IdealForger` has no keyed-function
oracle; the final theorem is stated for `IdealForgerX` (`PrfAccess/Forger.lean`), which adds `PRF`
and `PRF_msg` on keys of the forger's choice (`ξ` each). Its true game `trueSuccSk` (honest index
reads the honest table) is bounded by the lifted game of `toIdeal A` (keyed queries answered from
the forger's own lazy tables) plus the paper's `ξ/|K| + ξ/|K|` (`PrfAccess.lean`).

Remaining narrowings of the adversary class: (i) every oracle is available at the session seed
only (other seeds are independent slices, simulable with the forger's coins, Lemma 4.2 style);
(ii) `chooseShape` makes no oracle query (a structure-phase query needs a guess of `PK.seed` and
would cost `q₁/|P|`, Lemma C.9 — this is why the closed form has no `|P|` summands and is below
`Concrete.Sharp.fullBoundSharp`, which keeps them). The SHRINCS corollaries fix `q_s = 2^40`.

### 3. Tables only through queries (`Oblivious.lean`)

A collection game hands the seed to the reduction's second stage, which puts it into its
`H_msg^sf` cache keys. `ThOblivious progM`: for every handler `O`, `simulateQ O (progM st pk₁) =ᵈ
simulateQ O (progM st pk₂)` for good states `st` (empty stage-1 `H_msg^sf` cache) whenever
`SameVisible pk₁ pk₂` (same `k` and `H_msg^sl` table; `Th`, `H_grind` tables arbitrary)
(`ThObliviousOn Good`).

### 4. Per-term work

| Term | Ingredients | File(s) |
|---|---|---|
| 7 stateful collection terms | `ThOblivious` of `theorem_4_1_stateful_stage2Bounds (lift A)`; game bound; challenge range | `Oblivious/Stateful.lean`, `Games/*`, `Range/Stateful.lean` |
| 9 stateless collection terms | `ThOblivious` of `theorem_4_1_stateless_stage2Bounds (lift A)`; game bound; range | `Oblivious/Stateless.lean`, `Games/*`, `Range/Stateless.lean` |
| SM-rTCR `B₀`, DI-Repro `B₁⁺` | pointwise ROM bounds (`advantage_le_of_one`, `B1S_diAdvantage_le`) | `Theorem.lean` |
| `PRF`, `PRF_msg` | key = (index, table): advantage `0` for the lifted forger; forger access to the keyed families on keys of its choice: `trueSuccSk ≤ succ(lift (toIdeal A)) + ξ/|K| + ξ/|K|` | `Prf.lean`, `PrfMsg.lean`, `PrfAccess*.lean` |
| ITSR (`H_msg^sl`) | table in the seed sampled by `B_itsr`; ITSR Thm 2 + MAP (Remark F.1) | `Itsr.lean` |
| `ε_gc` | `Pr[patchG gr ≠ gr] ≤ ε_gc` | `Grind.lean` |

Game bounds (`Games/`), for a reduction `B` of a member problem of `idealPr.collection` with
`hb : Stage2ThBound … B.forge q₂`, `ThOblivious hb.progM`, and `B.choose.AllQueriesSatisfy
ChalInRange₂` (or `₁`): SM-TCR, S-TCR(Prop), SM-TCR-EXCL `≤ (q₂+1)/|Y|`; SM-PRE
`≤ (q₂+1)/|Y| + (q₂+1)/|Y|`; SM-UD `≤ q₂/|Y|`; SM-DSPR by hypothesis. Route: split the seed,
replace the stage-2 program by its value at a fixed table (`ThOblivious`), eager-to-lazy
(`evalDist_simulateQ_randomOracle_run'_eq_tableExtending`), identify the lazy game with the
collection experiment of `Notions.Generic.CollectionLemma` (`H_grind` answered from the fixed
table), Lemma 4.1 with `q₁ = 0`, the stand-alone rows (`Notions/Generic/Rows/`, `SmTcrExcl`).

## Hygiene

Same as the project: module files, `@[expose] public section`, zero warnings, none of the
forbidden words anywhere under `ShrincsSecurity/`.

## Status

Done: `Ideal.theorem_4_1_ideal` (`Theorem.lean`), `Ideal.theorem_4_1_ideal_le_fullBound` (Claim 6.4
figure) and `Ideal.theorem_4_1_ideal_le_fullBoundSharp` (sharpened figure). Assembly in `Assembly.lean` (`succ_lift_le_idealBound_of`), per-term
instantiations in `Terms.lean`, closed form and arithmetic in `Bound.lean`. Hypotheses beyond the
model: the SM-DSPR conjecture `Games.DsprConj` (paper, Table 6 p. 77), `lsf ≠ 2` (member selection
by message length), message lengths `≤ MB` (`MsgFits`), and address-width facts true at SHRINCS.
