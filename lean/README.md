# SHRINCS security analysis in Lean 4

A machine-checked formalisation of the security proofs in this repository's documents, built on
[VCVio](https://github.com/Verified-zkEVM/VCVio) (the framework behind leanEthereum/leanVM's
leanSPHINCS and leanXMSS proofs), with the same pins as leanVM: Lean `v4.36.0`, mathlib `v4.36.0`,
VCVio `f1e63c7`.

```sh
cd lean
lake exe cache get   # mathlib cache
lake build
```

## Status

Every result of the three documents that is proved in them is formalised, except the items listed
as out of scope in [`DEVIATIONS.md`](DEVIATIONS.md). That file records every departure from the
documents, the reason it was necessary, and suggestions for the documents. Each row names the
document's result and the Lean declaration that proves it. Every declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, `axiom` or `native_decide`.

| Document | Result | Lean | Status |
|---|---|---|---|
| ITSR-Classical | Definitions 1–6 | `ShrincsSecurity/ITSR/Defs.lean` | done |
| ITSR-Classical | Definition 4 (ROM experiment) | `ShrincsSecurity/ITSR/Game.lean` | done |
| ITSR-Classical | Lemmas 1, 5, 7, 8 | `ITSR/Coverage.lean` (`prob_covered_positions`, `prob_covered_tape`, `prob_digestEvent`, `sum_witnessMaps`) | done |
| ITSR-Classical | Lemma 2 (pre-sampled oracle), Lemmas 3, 4 | `ITSR/Presample.lean`, `ITSR/Classification.lean` | done |
| ITSR-Classical | Lemma 6 (pull probability), Lemma 10 | `ITSR/Pull.lean`, `ITSR/Theorem1.lean` | done |
| ITSR-Classical | Theorem 1 | `advantage_le_crudeBound` (`ITSR/Theorem1.lean`) | done |
| ITSR-Classical | Theorem 2 (Lemma 9) | `advantage_le_mainBound` (`ITSR/Theorem2.lean`) | done |
| ITSR-Classical | Corollary 1 | `advantage_le_onePull` (`ITSR/Corollary1.lean`), `mainBound_eq_onePull` | done |
| ITSR-Classical | Lemmas 11–13 | `ITSR/Analytic/` | done |
| ITSR-Classical | Section 7: Tables 3–5 (exact columns), Table 7 Γ and q₁, Table 6 at SHRINCS-sl | `ITSR/Concrete/` (`decide +kernel` certificates; generator `Concrete/generate.py`) | done |
| Main, App. F | Theorem F.2, classical part | `advantage_le_theoremF2` (`ITSR/TheoremF2.lean`, from ITSR Theorem 1) | done |
| Main, §4.7 | Claim 4.10, deterministic core: a fresh verifying forgery contains one of the abort events of F.1–F.9 | `HonestView.extraction`, `claim_4_10` (`Fxmss/Extraction.lean`); with explicit witnesses `Fxmss.Rom.Honest.claim_4_10` (`Fxmss/Claim410.lean`) | done; needs the digest encoding `yToBytes` injective, which the paper's bit-string digests satisfy |
| Main, §3.1 | Lemma 3.1 (ii), Lemma 3.2 (`< 2^-994`), `1/p_sum ∈ (65.6, 65.8)` | `prob_grind_fail`, `prob_not_grindComplete_le_epsGc`, `epsGc_shrincs_lt` (`Scheme/Grinding.lean`) | done |
| Main, App. C | Definitions C.1, C.2; Lemma C.2 (`advantage_le`); Lemma C.4 (`advantage_le_expectedSeedSum`); Lemma C.5 (`experiment_filterRun`); Corollary C.2 (`diAdvantage_le`: `≤ q/|X₁|`, `corollaryC2`) | `ShrincsSecurity/Repro/` | done |
| Main, §4.2–4.5 | Definitions 4.1–4.16 (PRF, SM-TCR, SM-PRE, SM-UD, SM-rTCR, SM-DSPR reused from VCVio with equivalence proofs; SM-TCR-EXCL, S-TCR(Prop), ITSR, collections, EU-CMA games fresh) | `ShrincsSecurity/Notions/` | done |
| Main, App. C–G | Lemma C.6 (`AvgSearch.succ_le`), Lemma C.7 (`ZeroDist.advantage_le`), Lemma C.9 (`HiddenSlice.abs_game_sub_le`), Theorem E.1 classical (`SmTcrExcl.succ_le`), Corollary G.1 (`RandomSamplingTCR.advantage_le`), Lemma 4.1 (i) (`CollectionLemma.prEvent_game0_collInterface_le`) | `ShrincsSecurity/Notions/Generic/` | done |
| Main, §2–3 | Scheme, Lemma 3.1 (i) (correctness) | `Scheme/Shrincs.lean` (`verify_sign`, `execute_correct`) | done |
| Main, §4.3 / App. D.3 | Lemma 4.2, classical (independent functions are harmless), instantiated for Lemma C.9, SM-TCR, Repro, DI-Repro | `gameExt_eq_game_dropExt`, `smtcrGameExt_eq`, `diAdvantageExt_eq` (`Notions/Generic/IndependentFunctions.lean`) | done |
| Main, §4.7 | Theorem 4.2 (FXMSS, classical ROM for `H_msg^sf`, Conjecture 3.1 as hypothesis `GrindComplete`), Claims 4.1–4.10, Remark 4.6, plus Stage-1-full-precomputing reductions & formal Stage-2 `Th_λ` complexity `ξ̃_sf ≤ ξ + V_sf` (`V_sf = 497`) | `Fxmss.Rom.theorem_4_2`, `corollary_4_2`, `claim_4_1` … `claim_4_9`, `Honest.claim_4_10`, `wrap`/`succ_wrap` (`ShrincsSecurity/Fxmss/`); `Complexity.theorem_4_2_precomp`, `theorem_4_2_stage2Bounds`, `fxmssExtractTableM_queryBound` (`ShrincsSecurity/Complexity/{SfTable,Stateful}.lean`) | done (see `DEVIATIONS.md` §4.5) |
| Main, §4.6 | Theorem 4.3 (standalone SLH-DSA EU-CMA, `[HK22]`, 12 terms + perfect completeness; `4 · SM-TCR(F) + 2 · SM-TCR(H)` form), lazy `PRF` reduction, & formal Stage-2 `Th_λ` complexity `ξ̃_sl ≤ ξ + V_sl` (`V_sl = 2741`) | `Slhdsa.theorem_4_3`, `theorem_4_3_of_ud_le`, `slhdsaScheme_perfectlyComplete` (`ShrincsSecurity/Slhdsa/Theorem43.lean`); `Complexity.theorem_4_3_lazy`, `theorem_4_3_stage2Bounds` (`ShrincsSecurity/Complexity/Slhdsa.lean`) | done (see `DEVIATIONS.md` §4.6) |
| Main, §4.8 | Theorem 4.1 (SHRINCS), Claims 4.11–4.16 (stateless route proved unconditionally with 10 post-PRF terms under `yToBytes` and `enc` injectivity; no `StatelessBound` hypothesis), plus Stage-1-full-precomputing reductions & formal Stage-2 `Th_λ` complexity `ξ̃_sf ≤ ξ + 497` and `ξ̃_sl ≤ ξ + 2741` across all 16 collection reductions + Stage-1 `O_coll` query bounds | `Shrincs.theorem_4_1_full`, `theorem_4_1_full_of_ud_le`, `corollary_4_1_full`, `Shrincs.claim_4_16`, `Slhdsa.postPrf_bound`, `claim_4_11` … `claim_4_15` (`ShrincsSecurity/Slhdsa/`, `ShrincsSecurity/Shrincs/`); `Complexity.theorem_4_1_full_precomp`, `claim_4_15_precomp`, `theorem_4_1_stateful_stage2Bounds`, `theorem_4_1_stateless_stage2Bounds`, `slVirtualTreeM_totalQueryBound`, `buildHybTreeM_totalQueryBound`, `sfPrecompM_totalQueryBound` (`ShrincsSecurity/Complexity/`) | done (see `DEVIATIONS.md` §4.6) |
| Main, §6 | Classical figures: Table 5 (122.23 / 122.75 / 121.47 bits), Eqs. (1), (3), (9), Section 6.4, Remark 6.1, Table 8 | `ShrincsSecurity/Concrete/` (kernel-checked evaluation of the paper's sums of Table 6 bounds; SM-DSPR row taken as the paper's conjecture; row links to Cor. G.1, Cor. C.2, Thm. E.1, ITSR Thm. 2, Thm. F.2 in `Concrete/Generic.lean`) | done |
| Main, Table 6 | Classical rows as ROM theorems: SM-TCR and S-TCR(Prop) sharp `(q₂+1)/|N| + q₁/|P|` (Table 6: `(2q+1)/|N| + 2q/|P|`), PRF, SM-UD, SM-PRE; collection versions of the sharp rows | `Notions/Generic/Rows/` (`SmTcr.succ_le`, `STcrProp.succ_le`, `Prf.advantage_le`, `SmUd.advantage_le`, `SmPre.succ_le`, `collSucc_le`) | done |
| Main, §6 | Classical Table 5 with the sharp rows and `w − 2` SM-UD terms: 123.19 (stateful), 122.82 (stateless), 121.99 (full) bits | `Concrete/Sharp/` (`table5_sf_sharp`, `table5_sl_sharp`, `table5_full_sharp`, each ≤ the paper's bound) | done (see `DEVIATIONS.md` §4.7) |
| Main, §4.6–4.7 | Collection budgets `q_{λ,i}` vs the reductions' counts; ITSR term at cap `q_s^sl` | `Evidence/CollectionBudgets.lean`, `Shrincs/ItsrCap.lean` (`theorem_4_1_full_itsrCap`) | done |
| Main, §6 | Quantum figures: Table 5 quantum columns, Claims 6.1–6.4, Remark 6.1 (11.7 / 11.2 bits, floor `2^-3.4`), abstract's `2^58.0`–`2^59.2` | `ShrincsSecurity/Concrete/Quantum/` | done |
| Main, App. C | Lemma C.8 (quantum ZeroDist `≤ 2q/√|P|`); QROM Definitions C.1–C.2, Lemma C.3 (`e ∈ {1, 1/2}`, sharp `√2` ⇒ `4`), Lemma C.1 (`3R/2`), quantum Lemma C.5 (`filterRun`), unconditional quantum Corollaries C.1 & C.3 | `Undetectability/Quantum/ZeroDistAdaptive.lean` (`advantage_le_of_lossless`), `Undetectability/Quantum/ReproQrom.lean` (`lemmaC3_both_sharp`, `lemmaC3_half`, `lemmaC3_one`, `lemmaC1`, `corollaryC1`, `diReproProb_eq_reproProb_filterRun`, `diRepro_corollaryC3`), `Undetectability/Rest/ReproHalf.lean` | done (see `DEVIATIONS.md` §5.2) |
| Undetectability | Lemmas 1, 2, 3 (endpoint form), 7, 8, 10 (proved via polynomial method), 11, 13, 14, 15; Theorems 9, 16; Corollary 12 (unconditional) | `Undetectability/Poly/`, `Marginal/`, `Theorems/` (`lemma10`, `corollary12`), `Rest/` (quantum combs) | done |
| Main, Thm 4.1 + §6 | Theorem 4.1 end to end in the classical ideal model at the paper's budget (`q_s^sl ≤ 2^40`), every oracle (incl. `PRF`, `PRF_msg`) at any seed / key in both stages: success ≤ an explicit sum of proved generic bounds, ≤ the paper's `fullBound` (121.47 bits), ≤ the sharpened sum (121.99 bits); own closed form certified at 122.23 bits; Conjecture 3.1 replaced by `ε_gc`; SM-DSPR conjecture as hypothesis | `Ideal.theorem_4_1_ideal_all`, `theorem_4_1_ideal_all_le_boundG`, `_le_fullBound`, `_le_fullBoundSharp`, `Ideal.Extend.figure_boundG` (`ShrincsSecurity/Ideal/`) | done (see `DEVIATIONS.md` §4.8) |
| — | Evidence for `DEVIATIONS.md` and `notes/paper-issues.md` | `ShrincsSecurity/Evidence/` | done |

## Assumption ledger

The documents' bounds rest on assumptions that are not theorems. The formalisation keeps each one
an explicit hypothesis of the theorems that use it, never an axiom:

- **Conjecture 3.1** (grind-completeness): hypothesis `GrindComplete` of Theorems 4.1 and 4.2.
- **Conjecture 4.1** (collection-oracle queries do not affect insecurity): not assumed. Stage-1
  `O_coll` query counts are bounded for the precomputation builders (`Complexity/Slhdsa.lean`),
  while VCVio's collection games enforce no cap on collection queries. Lemma 4.1 proves the
  ideal-model version with an additive term.
- **Assumption 4.1** (named functions modeled as independent random functions): built into the
  model, in which the named functions are separate objects; `ε_ds` is therefore outside the model.
- **Theorem 4.3 and Claim 4.16** (standalone SLH-DSA and the stateless route of Theorem 4.1, quoted
  from [HK22] in the paper): **both are now proved unconditionally in Lean** (`Slhdsa.theorem_4_3`,
  `Shrincs.claim_4_16`, `Slhdsa.postPrf_bound`), discharging `StatelessBound` completely in
  `theorem_4_1_full` / `corollary_4_1_full` (under `yToBytes` injectivity and `enc.Injective`).
  Only the backwards-compatible `theorem_4_1` alias still accepts abstract `StatelessBound`.
- **The SM-DSPR bound of Table 6** is conjectured: an explicit argument of the Section 6 sums.

`notes/paper-structure.md` maps every definition, lemma and theorem of the three documents, with
their dependencies and the results they quote from other papers.
