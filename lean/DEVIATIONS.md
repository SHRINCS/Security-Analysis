# Where the Lean formalisation departs from the documents, and why

This file covers the three documents in the repository root:

| Code | Document |
|---|---|
| **M** | `SHRINCS-Security-Analysis.pdf` (draft of November 18, 2026) |
| **I** | `ITSR-Classical.pdf` |
| **U** | `Undetectability.pdf` |

Page numbers are printed page numbers. Every quotation was checked on the rendered page: the text
extractions in `notes/txt/` drop absolute-value bars and sub/superscripts, and one early claim in
these notes was wrong for that reason (§6.1). Lean names are given without the `ShrincsSecurity.`
prefix. Every theorem cited builds with `lake build` and depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` occurs anywhere.

Each departure is classified as one of:

- **Forced (proof):** the printed statement, or the obvious formal reading of it, is false or
  unprovable without the change. The evidence is a counterexample or a Lean theorem.
- **Forced (framework):** the change is required by VCVio/Mathlib as they exist at the pinned
  revisions. The evidence is the exact definition that imposes it. These are not claims about the
  mathematics.
- **Quoted:** the document itself does not prove the result; it cites another paper. The Lean
  development states the result as an explicit, named hypothesis and never as an axiom.
- **Choice:** a modelling decision that changes no proved bound. It is listed for transparency,
  not because it was needed.
- **Route:** the statement matches the document, but the proof takes a different path.

---

## 1. What is proved, and under which hypotheses

| Result | Lean | Hypotheses / scope beyond the document's own |
|---|---|---|
| I Theorems 1, 2, Corollary 1 | `ITSR.advantage_le_crudeBound`, `advantage_le_mainBound`, `advantage_le_onePull` | none (§3) |
| I Lemmas 1–13, §7 tables (exact columns) | `ITSR/Coverage*`, `ITSR/Analytic/`, `ITSR/Concrete/`, `ITSR.Concrete.advantage_le_of_mainBound_le` | one-sided upper bounds only (§3) |
| M Lemma 3.1 (i) correctness | `Scheme.Shrincs.verify_sign`, `execute_correct` | none (abstract typed model, §4.1) |
| M Lemma 3.1 (ii), Lemma 3.2 | `Scheme.Grinding.prob_grind_fail`, `Scheme.Shrincs.prob_execute_fail_le`, `Scheme.Grinding.epsGc_shrincs_lt` | none (§4.1) |
| M Definitions 4.1–4.16 | `Notions/` | §4.2 |
| M Lemmas C.2, C.4, C.5, Corollary C.2 | `Repro.advantage_le`, `advantage_le_expectedSeedSum`, `experiment_filterRun`, `diAdvantage_le`, `corollaryC2` | none (§4.3) |
| M Lemmas C.6, C.7, C.9, Theorem E.1, Theorem F.2, Corollary G.1, Lemmas 4.1 (i), 4.2 (classical) | `Notions/Generic/`, `ITSR.advantage_le_theoremF2` | classical only; Lemma 4.1 (i) and Theorem F.2 scope caveats (§4.3) |
| M Claim 4.10 | `Fxmss.HonestView.extraction`, `Fxmss.Rom.Honest.claim_4_10` | digest encoding injective (§4.4) |
| M Theorem 4.2 (classical, ROM for `H_msg^sf`) | `Fxmss.Rom.theorem_4_2`, `theorem_4_2_of_ud_le`, `corollary_4_2`; Stage-1-full-precomputing variant `Complexity.theorem_4_2_precomp` + Stage-2 `Th_λ`-evaluation complexity bounds `Complexity.theorem_4_2_stage2Bounds` (`ξ̃_sf ≤ ξ + V_sf = ξ + 497`) | Conjecture 3.1 (`GrindComplete`), digest encoding injective, `[Nontrivial Msg]`, static `(qh₁, qh₂)` split; tracks worst-case `Th_λ` oracle-evaluation counts (not non-hash RAM/circuit overhead) (§4.5) |
| M Theorem 4.1 (classical) | `Shrincs.theorem_4_1_full`, `theorem_4_1_full_of_ud_le`, `corollary_4_1_full`, `Shrincs.claim_4_16`; Stage-1-full-precomputing variant `Complexity.theorem_4_1_full_precomp` + `Complexity.claim_4_15_precomp` + Stage-2 `Th_λ`-evaluation bounds `Complexity.theorem_4_1_stateful_stage2Bounds` (`ξ̃_sf ≤ ξ + 497`) and `Complexity.theorem_4_1_stateless_stage2Bounds` (`ξ̃_sl ≤ ξ + 2741`) (plus backwards-compatible `StatelessBound` forms `theorem_4_1`, `theorem_4_1_of_ud_le`, `corollary_4_1`) | Conjecture 3.1, digest encoding injective (`yToBytes`), message encoding injective (`enc.Injective`), `[Nontrivial Msg]`, static `(qh₁, qh₂)` split, hedged stateless mode; tracks worst-case `Th_λ` oracle-evaluation counts (`ξ̃_sf ≤ ξ + V_sf`, `ξ̃_sl ≤ ξ + V_sl`) and Stage-1 `O_coll` query counts (not non-hash RAM/circuit overhead; §4.6) |
| M Theorem 4.3 (standalone SLH-DSA, `[HK22]`) | `Slhdsa.theorem_4_3`, `theorem_4_3_of_ud_le`, `slhdsaScheme_perfectlyComplete`, `Complexity.theorem_4_3_stage2Bounds` (`ξ̃_sl ≤ ξ + V_sl = ξ + 2741`), lazy-cached `PRF` variant `Complexity.theorem_4_3_lazy` | digest encoding injective (`yToBytes`), message encoding injective (`enc.Injective`), hedged pure mode, standard model for `Th_λ` and `H_msg^sl` (`ITSR`); tracks worst-case `Th_λ` oracle-evaluation counts (not non-hash RAM/circuit overhead; §4.6) |
| M Lemma 5.1 (verification query counts) | `Scheme.VerifyCount.*`, `Concrete.Vsf_bounds_fxmssVerify`, `Concrete.Vsl_bounds_slVerify` | stateful path proved on explicit-query `fxmssPkFromSigM` (`simulateQ_fxmssPkFromSigM = Fxmss.pkFromSig`); stateless path proved on `SLHDSA.GeneralScheme.verifyInternalM` (`shrincs_verify_stateless_eq_simulateQ = Shrincs.verify`) (§4.7) |
| M §6 classical and quantum figures | `Concrete/`, `Concrete/Quantum/` | evaluation of Table 6/7 sums; the SM-DSPR row is the document's conjecture (§2, §4.7) |
| M Theorem 4.1, end to end in the classical ideal model | `Ideal.theorem_4_1_ideal_all` and corollaries `theorem_4_1_ideal_all_le_boundG`, `_le_fullBound`, `_le_fullBoundSharp`, figure `Ideal.Extend.figure_boundG` (122.23 bits); intermediate forms `theorem_4_1_ideal_full`, `theorem_4_1_ideal` | SM-DSPR conjecture (`Games.DsprConj`); Conjecture 3.1 replaced by `ε_gc` (Lemma 3.2); paper's budget (`q_s^sl ≤ 2^40`, any `q_s`, `L`); every oracle at any seed / key in both stages (§4.8) |
| M Lemma C.8 (quantum ZeroDist) | `Undetectability.ZeroDist.Adaptive.advantage_le_of_lossless` | the document's halting assumption (Remark C.1); stage 2 as effect (§5.2) |
| M Lemmas C.1, C.3, C.5; Corollaries C.1, C.3 (QROM) | `Undetectability.ReproQrom.*` (`lemmaC3_both_sharp`, `lemmaC3_half`, `lemmaC3_one`, `lemmaC1`, `corollaryC1`, `diReproProb_eq_reproProb_filterRun`, `diRepro_corollaryC3`); real algebra in `Undetectability.ReproHalf.*` | multi-stage unitary QROM circuit model (`ReproProg`/`DIReproProg`) with fixed per-stage query counts `q : Fin (R + 1) → ℕ` over any finite `[AddCommGroup Y]` (§5.2); no quantum lifting of `B₁`/`B₁⁺` |
| U Lemmas 1, 2, 3 (endpoint), 7, 8, 10, 11, 13, 14, 15; Theorems 9, 16; Corollary 12 | `Undetectability/` (`TwoStageAdversary.smUdAdv_le`, `smUdAdv_le_xor`, `lemma10`, `lemma11`, `corollary12`) | quantum combs with static `(q₁, q₂)` split (§5.1); `lemma11` uses bare `hopAccept` rather than a comb (§5.1); Lemma 10 and Corollary 12 proved unconditionally for any `[AddCommGroup N]` via the polynomial method (§5.1) |

---

## 2. Results the documents quote rather than prove (Quoted)

Each of these is an explicit hypothesis of the theorems that use it.

| Result | What the document says | Lean |
|---|---|---|
| M Theorem 4.3 (standalone SLH-DSA) / Claim 4.16 (stateless route of Theorem 4.1) | M p. 49: "We quote that bound, restated under the accounting of Section 4.3; its proof is in [HK22]." Claim 4.16 applies the [HK22] reductions, augmented. | **Both Theorem 4.3 and Claim 4.16 are now proved unconditionally in Lean** (`Slhdsa.theorem_4_3`, `Slhdsa.theorem_4_3_of_ud_le`, `Shrincs.claim_4_16`, `Slhdsa.postPrf_bound`), discharging `StatelessBound` in `Shrincs.theorem_4_1_full`, `theorem_4_1_full_of_ud_le`, and `corollary_4_1_full` with all explicit `[HK22]` summands (under `yToBytes` injectivity and `enc.Injective`; §4.6). Only the backwards-compatible `theorem_4_1` alias still accepts abstract `StatelessBound A εsl`. |
| M Conjecture 3.1 | Stated as a conjecture; Theorems 4.1 and 4.2 assume it. Lemma 3.2 bounds its failure only in the ideal model. | `GrindComplete pr` hypothesis. Lemma 3.2 is proved separately (`epsGc_shrincs_lt : < 2^-994`). |
| M SM-DSPR row of Table 6 | Conjectured (M p. 77). | `Concrete/`: the stateless and full sums take `dspr` as an argument; the figures use `dsprRow`, and `slSum_le_slBound` holds for any smaller value. |
| M Conjecture 4.1 (collection oracle harmless) | Conjecture | Not assumed. Stage-1 `O_coll` query counts are formally bounded for the tree builders (`Complexity.slVirtualTreeM_totalQueryBound`, `slChainM_totalQueryBound`, `buildHybTreeM_totalQueryBound`, `sfPrecompM_totalQueryBound`), while VCVio's collection games enforce no cap on collection queries (§4.5–4.6). |

---

## 3. ITSR-Classical (I)

**No departures in statements.** Theorems 1 and 2, Corollary 1 and Lemmas 1–13 are proved as
printed, for any finite instance set `ι` (the document fixes `ι = {0,1}^h`, so `θ = 1/|ι|` is the
document's `2^-h`; `Concrete.theta_fin_two_pow`).

- **I §3.1, Definition 4. Choice.** The challenge oracle returns ⊥ after `r` queries; Lean bounds
  the adversary instead (`ITSR.Adversary.chalBound`, an `IsQueryBoundP` on every execution path).
  An adversary that respects the document's oracle makes at most `r` effective challenges, and a
  bounded adversary never sees ⊥, so the success probabilities coincide (argued in prose, not proved
  as a Lean equivalence theorem).
- **I Lemma 2. Route.** The challenge tape `V` is indexed by fresh challenges rather than by
  challenge number. A run that would exhaust the tape falls back to fresh sampling, and `inv_run`
  proves this never happens for bounded adversaries.
- **I Lemma 4. Route.** Any coordinate witness is accepted rather than preferring a fresh one. This
  makes the union larger, so the inclusion still holds. The search term is the `β = none` summand of
  the same union.
- **I Lemma 6. Route.** It is proved by induction over the adversary program using
  `(c)_m = (c−1)_m + m(c−1)_{m−1}`, not by the union over injective `σ`. The statement (Eq. 9)
  is the same, and uniform in the tapes.
- **I §7. Route and scope.** `(1−θ)^r` is enclosed by repeated squaring with 2^-256 rounding rather
  than by the exponential brackets of Lemma 13(ii)/(iii). `R₂` is evaluated directly, because Lemma
  11(b)'s hypothesis `η ≤ e^-(k−1)/2` fails at the top rows of Tables 4/5, so Lemma 11(b) cannot be
  used there. Every exact (“ex”) figure `v` of Tables 3–5 is certified as a **one-sided upper
  bound** `term ≤ 2^(v + 0.01)` (no lower bound `2^(v − 0.01) ≤ term` is proved); at `q*` the terms
  are evaluated at a certified witness `qStar ≥ 2^(printed − 0.01)`. The per-parameter modules
  bound `ITSR.mainBound` algebraically, and `ITSR.Concrete.advantage_le_of_mainBound_le` bridges
  any such bound directly to `ITSR.advantage A` (with instances `ShrincsSl.advantage_le_q2e64` and
  `SLH128s.advantage_le_q2e64`).
- **I §7. Not certified (scope).** The “up” columns (Lemma 12 upper form), Tables 4–5 `crude`
  columns, Table 6 (`x_m` and `x_m^{ex}` for all 7 parameter sets; only the bottom SHRINCS-sl
  `log₂ T_m` row is certified), the derived columns `q_b, q×, q₋₁₀, q₋₂₀, x_lin, λ, q_d` of Table 7
  and Table 8, Remarks 4–5 numerical values, and §3.4 `OPT` examples are not certified. The
  maximality of `q*` and `q₁` is not proved; only that the bound is ≤ 1 at a certified
  `q ≥ 2^(printed − 0.01)`.

---

## 4. Main paper (M)

### 4.1 Scheme model (Sections 2–3)

- **Byte layouts. Choice.** Addresses, keys and signatures are typed records with injectivity
  lemmas (`Scheme.Address`), not byte strings. The indicator byte is the `Signature` constructor;
  length checks become typed shapes. The domain-separation analysis of SHA-256 inputs (M Lemma 4.3)
  is therefore outside the model; see §4.7 for its consequence `ε_ds`.
- **Stateless path. Choice.** It reuses VCVio's FIPS 205 development
  (`HashSig/SLHDSA`) at the SHRINCS parameters through `Primitives.toSLHDSA`, whose `F`, `H`, `T_ℓ`
  are definitionally SHRINCS's. The parameters match Table 1 (`Scheme.shrincs_table1`,
  `shrincs_slParams`: 24-byte digest, `len = 35`, 5776-byte signature).
- **`keygen` returns `Option`. Choice.** It is `some` for every valid structure
  (`keygen_isSome`). `sign` returns ⊥ for `|ctx| > 255`, which is outside Algorithm 2's domain.
- **Grinding counter type. Choice.** The counter is `Fin (2^c)`. For the S-TCR(Prop) reduction,
  `H_grind` is read on counters in `ℕ` modulo `2^c`. Under Conjecture 3.1 the oracle's least
  counter equals the scheme's (`Fxmss.Rom.leastCounter_thGrind`), which is the document's
  Remark 4.8.
- **Lemma 3.2's ideal function. Forced (framework).** It is sampled on `PkSeed × GrindTweak × Digest`
  rather than on all addresses. VCVio can only sample uniformly from a finite type
  (`SampleableType`, `VCVio/OracleComp/Constructions/SampleableType/Basic.lean:51`, with
  `SampleableType.finite` at :81), and the typed address record is infinite. Only grinding
  addresses are ever passed to `H_grind`, so nothing is lost.
- **Lemma 3.1 (ii) execution bound.** `Scheme.Shrincs.prob_execute_fail_le` bridges
  `Scheme.Grinding.prob_execution_fail_le` directly to `Scheme.Shrincs.execute` for any valid
  structure `S`, proving that an honest execution outputs `⊥` on some call with probability at
  most `|A| · (1 − p_sum)^(2^c)`.

### 4.2 Security notions (Definitions 4.1–4.16)

- **Reuse of VCVio games. Choice.** PRF, SM-TCR, SM-PRE, SM-UD, SM-rTCR and SM-DSPR are VCVio's
  games. Where the formulations differ, equality with the printed game is proved:
  - `Notions.smPrePaperExperiment_eq` (the document records `(T, y)`, VCVio records `(T, m)`);
  - `smUdAdv_toReal` (absolute difference);
  - `smDsprAdv_toReal` (`max(0, succ − triv)`);
  - `secondPreimageExists_iff_card_fiber`;
  - `itsrSucc_eq_ITSRAdvantage` (VCVio's ITSR oracle returns only the key).
- **SM-TCR-EXCL. Choice.** The partition `T₁ ∪ T₂ ∪ T₃` with `ω : T₂ → T₃` is encoded as an
  involution `partner`. `exclReserved_iff_cases` and `mem_Omega_iff_cases` prove that the guards and
  the winning condition are the printed three-case ones.
- **S-TCR(Prop), Definition 4.8. Forced (proof).** The oracle refuses when no counter satisfies
  `Prop`. The printed oracle ("Find the smallest `i ∈ ℕ` with `Prop(...) = 1`", M p. 37) is
  undefined in that case. `Evidence.MainPaper.stcr_no_valid_counter` exhibits a `Th` and `Prop`
  with no valid counter. The two agree whenever a counter exists, in particular under
  Conjecture 3.1.
- **Query caps. Choice.** As in I: bounded adversaries replace "return ⊥ after `p` queries".
- **Collection tweak sets. Choice.** Every member admits every tweak. This only enlarges the
  adversary class; the document's restriction matters only for `H_grind`.
- **Definitions 4.15/4.16. Choice (literal reading).** Every queried message enters `{M_i}`,
  including queries answered ⊥ (`FxmssScheme.signOracle`, `Notions/Signature.lean:195–207`). This
  is the literal reading of `M* ∉ {M_i}_{i=1}^{q_s}` (M pp. 46, 51) and the more cautious one. It
  is what forces §4.5's wrapper budget. Additionally, `FxmssScheme.sign` returns `Sig` rather than
  `Option Sig`, so `Fxmss.Rom.Sig` puts `Option` inside the signature pair (`(R, Option ...)`): if
  grinding ever failed outside Conjecture 3.1, the oracle would return `some (R, none)` rather than
  `none`; under `GrindComplete` (Theorem 4.2) this branch is unreachable.

### 4.3 Generic bounds (Appendices C–G)

- **Table 6 classical rows, now theorems (`Notions/Generic/Rows/`).** Standalone ROM games:
  SM-TCR `≤ (q₂+1)/|N| + q₁/|P|` (`Rows.SmTcr.succ_le`, also derived from Theorem E.1 at the
  trivial partition, `succ_le_viaE1`), S-TCR(Prop) `≤ (q₂+1)/|N| + q₁/|P|` (`Rows.STcrProp.succ_le`,
  every `Prop`, bounded search), PRF `≤ q/|K|`, SM-UD `≤ (q₁+q₂)/|M|`, SM-PRE
  `≤ (q+1)/|N| + (q+1)/|M|`. With the collection oracle: `SmTcr.collSucc_le`,
  `STcrProp.collSucc_le` give `(q₂+1)/|N| + 3q₁/|P|` (Lemma 4.1 plus the stand-alone bound). The
  SM-TCR and S-TCR(Prop) rows are sharper than Table 6 (`succ_le_table6`); see §7.3 item 15. SM-DSPR stays
  the paper's conjecture.
- **Lemma 4.1 (i). Route; scope.** Proved as
  `Pr[collection game] ≤ Pr[stand-alone game](A′) + 2q/|P|` for any property satisfying
  `Discipline`, with `q` the first-stage evaluations (the document's `ξ`):
  - `CollectionLemma.prEvent_game0_collInterface_le` removes `CollSpec` (Steps 1–2 of Appendix D.2),
    and `IndependentFunctions.prEvent_game0_collInterface_singleMember_le` completes Step 3 for
    collections `T × (M ⊕ Rest)` by splitting off and simulating the other members `Rest` via
    `IndependentFunctions.singleMemberStandAlone`, leaving a stand-alone adversary over the single
    member `ROSpec P (T × M) N` alone.
  - Instantiated for both **SM-TCR** (`smtcr_discipline`, `prEvent_smtcrCollGame_le`,
    `prEvent_smtcrCollGame_singleMember_le`) and **bounded `S-TCR(Prop)`** with counter cap `B`
    (`stcr_discipline`, `prEvent_stcrCollGame_le`, `prEvent_stcrCollGame_singleMember_le`, where a
    non-refused search over `Fin B` that finds no valid counter reserves its tweak `T` and returns
    `some none` rather than refusing with `none`).
  - For advantage notions (SM-UD, SM-DSPR) this route would give `4q/|P|`; those instances are not
    formalised.
- **Lemma 4.2. Choice.** Classical only. "Time" is query bounds on the game's oracles. The
  simulated adversary uses only private coins, which are unbounded in every game.
- **Lemma C.4 / Corollary C.2. Route.** The expectation forms are stated in `ℝ≥0∞` and compared
  with the advantage through `ENNReal.ofReal`. Corollary C.2 is proved directly on the DI game
  (pending points), not via Lemma C.4 applied to C.5's adversary; Lemma C.5 is proved separately.
  The part of Lemma C.5 stating that `A′`'s calls have pairwise distinct inputs is not formalised.
- **Repro, one table. Choice.** The experiment keeps only the table the adversary reads, `O_b`;
  the other table is never observable.
- **Theorem E.1. Route.** Classical only. The second game is bounded by a direct per-query argument
  instead of the reduction to Avg-Search (Algorithm 13). The result is the sharper
  `(q₂+1)/|N| + q₁/|P|`, which implies the printed bound for `q₁ ≤ q ∧ q₂ ≤ q` (`succ_le_of_le_each`,
  `succ_le_of_le`).
- **Corollary G.1. Route.** It is proved with a potential argument directly, not via Lemma C.4.
- **Theorem F.2. Route and scope.** Classical half only; derived directly from I Theorem 1 rather
  than via M Appendix F's adaptive-reprogramming proof, and stated for `ITSR.Game` (an oracle with
  uniform digests, `ITSR.advantage_le_theoremF2`). The document's `MAP ∘ H` (Definition 4.11,
  `Notions.itsrSucc`) is such an oracle when `MAP` has equal-size fibres (M Remark F.1); the
  equal-fibre property and the transfer are proved in the ideal model (`Ideal/ItsrMap.lean`, §4.8).

### 4.4 Claim 4.10 and the digest encoding

- **Hypothesis `Function.Injective pr.yToBytes`. Forced (proof) for the abstract model; automatic
  in the document's model.** The proof of Claim 4.10 (M p. 61) uses "d is determined by its `l_sf`
  base-w digits". In Lean the encoded-digest type `pr.Y` is abstract and is read through
  `yToBytes`. If two distinct `d ≠ d_j` have the same bytes, the verifier accepts a signature on
  `d` built from the honest blocks of `d_j`. None of the abort events fires: `H_grind` outputs
  differ in `Y`, and every chain is honest. So the claim is false without the hypothesis. In the
  document `d ∈ {0,1}^n` and `n = l_sf · log₂ w`, so the hypothesis holds:
  `Evidence.MainPaper.n_eq_lsf_mul_log_w : 128 = 32 * Nat.log 2 16 ∧ 2^128 = 16^32` and
  `claim410_digits_determine`.
- **Explicit witnesses in the abort events. Forced (proof).**
  - The first formalisation (`Fxmss.HonestView.extraction`, `Fxmss/Extraction.lean`) states the
    events existentially, e.g. "∃ x ≠ v, F(x) = F(v)".
  - As a game event that is useless: for a uniformly random `F : [N] → [N]` and fixed `v`, the
    other `N − 1` points each miss `F(v)` independently with probability `1 − 1/N`, so
    `Pr[∃ x ≠ v, F x = F v] = 1 − (1 − 1/N)^{N−1} → 1 − 1/e ≈ 0.63`. No reduction can bound such
    an event by a small advantage.
  - Theorem 4.2 therefore uses `Fxmss.Rom.Honest.claim_4_10` (`Fxmss/Claim410.lean`), where every
    event names a witness computed from the forgery. This is what the document's reductions do
    implicitly, since they output the colliding pair.
- **Walk up the path. Route.** In `Claim410.lean` (`Honest.claim_4_10`, used by Theorem 4.2), the
  document's two minimal indices `t*`, `s` are replaced by a single least agreement index `s` found
  via `Nat.find` (the downward induction `Fxmss.climb_walk` is used only in the unused existential
  `Extraction.lean`). Claim 4.10 needs no structure-validity hypothesis, because `treeNode` is ⊥
  off `A ∪ I`.

### 4.5 Theorem 4.2 (FXMSS)

`theorem_4_2` bounds the forger's success by the nine terms of the document, each the advantage of
an explicit reduction `B0`–`B8` with the document's target counts: `L`, `L·l_sf`, `L·l_sf·w`, `L`,
`L − 1 (= I)`, `L + I`. The w-term is `Σ_{γ < w−2}`, relaxed to `w·ε` by `theorem_4_2_of_ud_le`.
`corollary_4_2` replaces two terms by their classical bounds:

- SM-rTCR: `(qh+2)/|Digest| + (qh+1)/|Y|` (Corollary G.1);
- DI-Repro: `qh/|Y|` with `qh = qh₁ + qh₂`, the forger's queries only (`B1_diAdvantage_le`). This
  matches the document's `q_h/2^n` (Corollary C.3).

Departures:

- **Order of hops. Route.** The target-collision events (F.3, F.5, F.7, F.8, F.9) are bounded in
  F.2, with secret-key chains, and the SM-UD hybrid is applied only to the preimage event (F.6).
  The final sum is the document's nine terms.
- **Remark 4.6 inside the games. Route.** After the forgery is verified, the games sign every
  unused anchor with a message different from `M*`, as Remark 4.6's wrapper would.
- **Separate Remark 4.6 wrapper: signing budget `q_s + L`, not `L`. Forced (proof), given §4.2's
  literal freshness.** `Fxmss.Rom.wrap` has `succ_wrap : succ (wrap L A) = succ A` and
  `wrap_signs_all`; it signs only anchors `A` did not name and makes no extra RO query.
  - The budget `L` is unattainable. Take a forger whose `L` queries all name leaves outside the
    structure: every one is answered ⊥, but its message is logged.
  - Signing every anchor then needs `L` further queries, `2L = q_s + L` in total.
  - A wrapper with budget `L` must drop some of `A`'s ⊥ queries. That removes their messages from
    `{M_i}`, so a forgery on such a message wins for the wrapper and not for `A`, and only
    `Succ(A) ≤ Succ(A′)` survives.
  - The document's `q_s = L` assumes "without loss of generality every query names a leaf of the
    structure" (M p. 50, Definition 4.16 item 2). For such forgers, `length_wrapIds` shows the
    wrapper adds `min L |unqueried anchors|` completion queries (so total queries equal
    `|anchors| ≤ L`).
  - The main theorem does not use the wrapper's budget.
- **Static per-stage RO split `(qh₁, qh₂)`. Choice (narrower adversary class).** `Forger` bounds
  Stage 1 (`chooseShape`) at `qh₁` and Stage 2 (`forge`) at `qh₂` separately, whereas the document
  gives a single total budget `q_h` that an adversary may split dynamically between stages.
- **Time `ξ`, Stage-2 `Th_λ`-evaluation complexity `ξ̃_sf ≤ ξ + V_sf`, and remaining scope (`Complexity/{Defs,SfTable,Stateful}.lean`).**
  - The baseline reductions `B₂–B₈` (`Fxmss/Claim43.lean`–`Claim49.lean`) still compute `PK.sf`
    and FXMSS signing in Stage 2 (`stageHyb`) rather than caching them from Stage-1 collection
    queries, and carry no `Stage2ThBound`.
  - `Complexity/Stateful.lean` provides **Stage-1-full-precomputing** replacements
    `B2Pre, B3Pre γ, B4Pre, B5Pre, B6Pre, B7Pre, B8Pre` that precompute the entire FXMSS table
    `SfFullTable` (`PK.sf`, anchor signatures, encoded digests, blocks, chain values, uncompressed
    public keys, leaf values, and internal tree nodes) in Stage 1 via `O_chal` and `O_coll`, run
    zero-`Th_λ` Stage-2 signing (`stageHybPre`), verify and extract the forgery trace in a single
    explicit-`thSpec`-oracle pass (`fxmssExtractTableM`, bounded by `Vsf P = 497` via
    `fxmssExtractTableM_queryBound`), and extract every collision/preimage/distinguisher bit purely
    from `(FxmssTrace, SfFullTable, savedQ)`.
  - `Complexity.theorem_4_2_precomp` proves the full 9-term Theorem 4.2 EU-CMA bound with
    `B2Pre … B8Pre`, and `Complexity.theorem_4_2_stage2Bounds` proves simultaneous worst-case
    Stage-2 `Th_λ`-evaluation bounds `Stage2ThBound ... (ξ + Vsf P)` (`ξ̃_sf ≤ ξ + 497`) for all
    seven reductions built from any `BudgetedFxmssForger` with Stage-2 `Th_λ` budget `ξ`.
  - **Remaining scope:** `Stage2ThBound` tracks worst-case `Th_λ` oracle-evaluation counts (the
    paper's `ξ`, `ξ̃` hash-call complexity accounting), not non-hash RAM/circuit gate overhead;
    VCVio's `SM_DT_*_Problem` games themselves enforce no collection-query cap.
- **Minor collection-model details. Choice.**
  - `probGrind`–`probTcrH` (`Fxmss/Members.lean`) pass the full 6-member `pr.collection` to `cons`,
    yielding 7-member collections in which the attacked member appears twice (harmless).
  - `thExcl` (`Fxmss/Members.lean`) separates `H` and `Th_lsf` messages via disjoint sum `⊕`
    without enforcing `P.lsf ≠ 2` in `Params.Valid` (automatic for SHRINCS, where `lsf = 32`).
- **SM-TCR-EXCL term left as an advantage in `corollary_4_2`. Forced (proof of applicability).**
  Theorem E.1's game has `Th` as a random oracle with no collection oracle; `B8` plays the
  collection game. Lemma 4.1 does not transfer exactly (it has an additive `2q/|P|` loss), so
  substituting E.1 would change the bound.
- **`PK.sl`. Choice.** It is an arbitrary `slKeygen : PK.seed → ProbComp Y` in Theorem 4.2. The
  document generates it from the stateless key generation, which is an instance.
- **Finite, nontrivial message type `Msg`.** DI-Repro needs finite `X₁, X₂, Y` (M Definition C.1:
  "Let X1, X2, and Y be finite sets"), and footnote 16 (M p. 95) states the message set is finite.
  Remark 4.6's completion (`otherMsg`) additionally requires `[Nontrivial Msg]` (`|Msg| ≥ 2`).
  `idx` is `Fin 256 × Fin 2^64`.
- **`idx` injectivity. Implicit in the document, made explicit.** `B0`'s distinct tweaks and the
  never-firing guard of `B1` need `idx = toByte(z*,1) ‖ toByte(i*,8)` to be injective on leaves.
  The ranges are stated (M p. 18: `z ≤ h_sf = 255`, "only positions with `i < 2^64` are
  addressable"), but the reductions do not cite them. Outside the ranges `idx` collides:
  `Evidence.MainPaper.idx_collide_height : idx 256 0 = idx 0 0` and
  `idx_collide_index : idx 0 (2^64) = idx 0 0`. Within them it is injective (`idx_injOn`).

### 4.6 Theorem 4.1 (SHRINCS)

`theorem_4_1_full` bounds the forger's success unconditionally (no `StatelessBound` hypothesis) by
the complete 21-term sum:

- the two PRF terms: `Adv^prf_{q₁}` and `Adv^prf_{q_s}` for `PRF_msg`;
- the nine Theorem 4.2 terms for the augmented stateful reductions `B0(A_F)`, `B1S`, `B2S–B8S`;
- the ten explicit stateless post-PRF terms of Claim 4.16 (`Shrincs.claim_4_16` via
  `Slhdsa.postPrf_bound`): `ITSR` for `H_msg^sl`, `w − 2` WOTS-TW `SM-UD` terms, WOTS-TW `SM-PRE`,
  WOTS-TW `F` `SM-TCR`, XMSS `H` `SM-TCR`, `Th_k` `SM-TCR`, `Th_lsl` `SM-TCR`, FORS `H` `SM-TCR`,
  `3 ·` FORS `F` `SM-TCR`, and FORS `F` `SM-DSPR`.

`theorem_4_1_full_of_ud_le` collapses the `w − 2` stateful and `w − 2` stateless SM-UD terms to
`w · ε_sf` and `w · ε_sl`, and `corollary_4_1_full` replaces `B₀(A_F)` and `B₁⁺` by their classical
ROM bounds (`(q_h+2)/|Digest| + (q_h+1)/|Y|` and `q_h/|Y|` via `B1S_diAdvantage_le`). The earlier
`StatelessBound`-parameterised statements `theorem_4_1`, `theorem_4_1_of_ud_le`, and `corollary_4_1`
remain available for backwards compatibility.

`q₁ = L·l_sf + Σ_{i<d} 2^{h'(d−i)}·l_sl + 2^h·k·2^a`, the exact number of secret elements
(`cacheAdv_Bprf_bound`). This is at most the document's count.

Departures:

- **Stage-1 precomputation in Claim 4.15 (`B2S–B8S`) and Claim 4.16 (`Slhdsa/Bridge.lean`,
  `WotsHybrid.lean`, `PostPrf.lean`, `Shrincs/Claim416.lean`), and remaining time/budget scope.**
  - Following M Claim 4.15 (p. 65), `B2S, B3S γ, B4S, B5S, B6S, B7S, B8S` (`Shrincs/Claim415.lean`)
    do **not** evaluate stateless `Th_λ` hashes in Stage 2. Instead, in Stage 1 each reduction
    samples all stateless secret leaf values `u_sl ←$ (SlSecAdrs vp → pr.Y)` and calls
    `slVirtualTreeM` (`Shrincs/VirtualTree.lean`) to compute `PK.sl` and the complete virtual
    SLH-DSA hypertree lookup table `tbl` via the game's collection oracle `O_coll`
    (`slVirtualTreeDet_spec`).
  - Symmetrically, following M Claim 4.16 (p. 66), every stateless collection reduction
    (`B_ud`, `B_pre`, `B_tcrF_wots`, `B_tcrH_xmss`, `B_tcrThK`, `B_tcrThLsl`, `B_tcrH_fors`,
    `B_tcrF_fors`, `B_dsprF_fors` in `Slhdsa/WotsHybrid.lean` and `Slhdsa/PostPrf.lean`, instantiated
    with `sfStageShrincs`) precomputes the stateful FXMSS subtree (`PK.sf` and all stateful
    anchor signatures) in Stage 1 via `Slhdsa.sfPrecompM` through `O_coll`, and precomputes the
    stateless virtual/hybrid hypertree in Stage 1 via `O_coll` + the challenge oracle, so Stage 2
    makes **zero** stateful or stateless `Th_λ` evaluations during signing.
  - Both directions genuinely exercise stateless-vs-stateful tweak disjointness
    (`Scheme.not_isStateful_of_isStateless`, `Scheme.SfAdrs.isStateful_toAdrs`, and
    `isStateful_of_mem_shrincsX_Omega` for `B8S`'s exclusion partition): every stateful query has a
    stateful tweak and every stateless query has a stateless tweak, so neither path's Stage-1
    collection queries interfere with the other path's challenge tweaks.
- **Remaining scope & audit notes on the stateless route (`PostPrf.lean`, `Claim416.lean`,
  `Theorem43.lean`):**
  - **Post-PRF summand split (`4 · SM-TCR(F) + 2 · SM-TCR(H)` vs. paper `5 · SM-TCR(F) + 1 · SM-TCR(H)`).
    Route.** Paper Theorem 4.3 / Claim 4.16 (and `Concrete/Paths.lean`'s `slColl`) list five
    `SM-TCR(F)` terms (WOTS `F`, an extra FORS-leaf `F` from `[HK22]`, and `3 ·` FORS-leaf `F`)
    and one combined XMSS+FORS `SM-TCR(H)` term. Lean's `Slhdsa.postPrf_bound` omits the redundant
    FORS-leaf `SM-TCR(F)` hop and keeps XMSS `H` (`B_tcrH_xmss`) and FORS `H` (`B_tcrH_fors`) as
    two separate `SM-TCR(H)` terms. Under `SlCharge.uniform` the concrete total coincides, while
    under `SlCharge.perFunction` (footnote 15) `Concrete/Paths.lean` evaluates the paper's multiset.
  - **ITSR query cap in Claim 4.16 (`q_s` vs. `q_s^{sl}`). Resolved by a variant.** Because
    `Notions.ShrincsAdversary` tracks a single aggregate signing cap `qs = q_s^{sf} + q_s^{sl}`,
    `B_itsr` in `claim_4_16` / `theorem_4_1_full` is typed with cap `qs`. For a forger that also
    bounds its stateless signing queries by `qsl` (`Shrincs.SlCapForger`), `claim_4_16_itsrCap` and
    `theorem_4_1_full_itsrCap` (`Shrincs/ItsrCap.lean`) state the ITSR term at the paper's cap
    `p = q_s^{sl}` (`B_itsr_chalBound_cap`); the other terms are unchanged.
  - **Collection budgets `q_{λ,i}` (Theorems 4.1, 4.2).** Each precomputing reduction's Stage-1
    collection-oracle count is proved (`Evidence.CollectionBudgets`: `B2Pre_collBound` …
    `B8SPre_collBound`) and is at most the paper's formula (`theorem_4_2_collBudgets`,
    `theorem_4_1_collBudgets`). The paper's budget exceeds the Lean count by exactly `L·l_sf + q_kg`
    (by `q_kg` for `B4`), because the paper charges `w` steps per chain where a chain has `w − 1`
    (`paper_eq_count`). The budgets do not enter any bound.
  - **Stage-2 `Th_λ`-evaluation complexity (`ξ̃_sf ≤ ξ + V_sf`, `ξ̃_sl ≤ ξ + V_sl`), Stage-1
    `O_coll` query bounds, and remaining scope (`Complexity/{Defs,Slhdsa,SfTable,Stateful}.lean`).**
    - On the **stateless side** (`Slhdsa/TableExtract.lean`, `Slhdsa/WotsHybrid.lean`,
      `Slhdsa/PostPrf.lean`, `Complexity/Slhdsa.lean`), all 9 stateless collection reductions
      (`B_ud`, `B_pre`, `B_tcrF_wots`, `B_tcrH_xmss`, `B_tcrThK`, `B_tcrThLsl`, `B_tcrH_fors`,
      `B_tcrF_fors`, `B_dsprF_fors`) perform zero `Th_λ` evaluations during Stage-2 signing
      (`slSignTable` / `hybSign`), and perform Stage-2 verification and witness extraction directly
      against the precomputed Stage-1 table (`vt` / `HybTree`) in a single explicit-`thSpec`-oracle
      pass (`verifyAndExtractTableM` / `findHybWotsPreM`, bounded by `Vsl = 2741` via
      `verifyAndExtractTableM_queryBound` / `findHybWotsPreM_queryBound`, zero `slRootDet` /
      `forsPkGen` / `xmssRoot` recomputation). `Complexity.postPrf_stage2Bounds`,
      `Complexity.theorem_4_3_stage2Bounds`, and `Complexity.theorem_4_1_stateless_stage2Bounds`
      formally prove `Stage2ThBound ... (ξ + Vsl vp.params)` (`ξ̃_sl ≤ ξ + 2741`) for all 9
      reductions. In `B_dsprF_fors`, non-winning runs output the strictly in-range fallback
      `(0, true)` (`0 < qForsLeaf vp`, `routedTargets_forsLeaf_pos`), complying with Main Paper
      Definition 4.10 (`j ∈ [|Q|]`) while cancelling the shared `Pr[fallback ∧ SP(Q[0])]` term
      identically in `SM_DT_DSPR_Advantage`.
    - On the **stateful side** (`Complexity/Stateful.lean`), `Complexity.claim_4_15_precomp` and
      `Complexity.theorem_4_1_full_precomp` replace `B2S–B8S` (which still ran `stageHyb` in Stage 2)
      with Stage-1-full-precomputing `B2SPre … B8SPre`, and
      `Complexity.theorem_4_1_stateful_stage2Bounds` formally proves
      `Stage2ThBound ... (ξ + Vsf vp.params)` (`ξ̃_sf ≤ ξ + 497`) for all 7 augmented stateful
      reductions. Together, `theorem_4_1_full_precomp` + `theorem_4_1_stateful_stage2Bounds` +
      `theorem_4_1_stateless_stage2Bounds` certify the exact Stage-2 `Th_λ` overhead `ξ + V_sf`
      and `ξ + V_sl` across all 16 collection reductions of Theorem 4.1.
    - **Stage-1 `O_coll` / challenge query bounds** are proved for the precomputation builders in
      `Complexity/Slhdsa.lean`: `slVirtualTreeM_totalQueryBound`, `slChainM_totalQueryBound`,
      `buildHybTreeM_totalQueryBound`, and `sfPrecompM_totalQueryBound`.
    - **Remaining scope:** `Stage2ThBound` tracks worst-case `Th_λ` oracle-evaluation counts (the
      paper's `ξ`, `ξ̃` hash-call complexity), not non-hash RAM/circuit gate overhead; VCVio's
      collection games enforce no collection-query cap; and Theorems 4.1–4.3 remain classical.
      `B₀(A_F)` and `B₁⁺` attack `H_msg^sf` (not `Th_λ`).
- **Hedged mode and message encoding (`enc.Injective`). Forced (proof) for Claim 4.16; automatic in
  the document's model.**
  - `Shrincs/Model.lean` proves algorithm-by-algorithm correspondence with `Scheme.Shrincs`
    (`keygen_eq_scheme`, `slSign_eq_scheme_sign`, `slVerify_eq_scheme_verify`,
    `verifyWith_eq_scheme_verify`, `signSF_eq_scheme_sign`).
  - Stateless signing models **hedged mode only** (`optRand ←$ Y`, `Model.lean:211–213`);
    deterministic mode (`opt_rand = PK.seed`, M fn. 11) is omitted.
  - `MsgEnc` (`Model.lean:77–83`) itself imposes no injectivity condition on `m ↦ (ctx m, body m)`,
    and `roSpec` receives structured `(PK.sl, m)` rather than `boundMessage` bytes. For Claim 4.16
    (`claim_4_16`, `theorem_4_1_full`), we require `enc.Injective` (`Slhdsa/Bridge.lean:49`), which
    gives injectivity of `slMsg pkSf m` (`Slhdsa.slMsg_injective`) so that stateless freshness
    transports from `Msg` to encoded byte strings. Without `enc.Injective`, two distinct
    `m₁ ≠ m₂ : Msg` with identical `(ctx, body)` yield identical stateless signatures and break
    stateless EU-CMA trivially. In the document, messages are pairs `(ctx, M)` with `|ctx| ≤ 255`,
    where `enc` is the identity and injectivity is automatic.
  - `Forger` inherits Theorem 4.2's static `(qh₁, qh₂)` stage split and `[Nontrivial Msg]`.
- **`ε_ds` absent. Forced (framework) / outside the model.**
  - M Assumption 4.1 charges `ε_ds ≤ 2^-n + 10·2^-2n` for SHA-256 calls of two different named
    functions receiving the same input (M Lemma 4.3, p. 43; "charged once in Theorem 4.1, outside
    the sequence of games", M p. 62).
  - In the model these functions are distinct objects with no common underlying hash. They are
    separate fields of `Scheme.Primitives`: `Th` (Primitives.lean:61), `Hgrind` (:63), `PRF` (:65),
    `PRFmsg` (:67), `HmsgSl` (:69).
  - `H_msg^sf` is the separate random oracle `Fxmss.Rom.roSpec` (Fxmss/Model.lean:75).
  - So a Lemma 4.3 event cannot be expressed in the model and no hop meets it. The bound holds as
    stated; adding `ε_ds ≥ 0` is trivial. Justifying the model against SHA-256 is exactly
    Assumption 4.1 and Lemma 4.3, which stay outside the formalisation.
- **`H_msg^sl` a fixed function. Choice.** M p. 47: `H_msg^sl`'s security property "enters through
  the itsr notion (Definition 4.11), which is a standard-model notion". In Lean, Claim 4.16
  (`Shrincs/Claim416.lean`, `Slhdsa/PostPrf.lean`) reduces `H_msg^sl` directly to the standard-model
  `Notions.itsrSucc` game (`Slhdsa.B_itsr`, query budget `q_s`), while Claims 4.11–4.15 hold for an
  arbitrary `HmsgSl`.
- **Shared reprogramming distinguisher `B₁⁺`. Route.** `B1S` runs Algorithm 5 on the augmented
  signing phase covering both branches (`WinNotC1S`).
- **`PRF_msg` budget `q_s`. Route.** The document evaluates it at `q_s^sl + L`. The Lean games
  have no Remark 4.6 completion before the hop, so `q_s` suffices.
- **The `B_prf` reduction caches its answers. Forced (proof), and a gap in M's argument.**
  - M p. 62: "queries its oracle at ADRS instead; the queries are classical and pairwise distinct
    by the unique-address discipline."
  - They are not. The FIPS 205 key generation reads every WOTS secret of the top tree
    (`keygenInternalWithSecretM` → `xmssRootWithSecret`, VCVio `SecretProvider.lean:229, 639`).
  - Every stateless signature reads them again: `signFromPositionWithSecret` (:582) →
    `xmssSignWithSecret` → `intrinsicAuthPathM (xmssLeafWithSecret …)` (:199–207).
  - Addresses are unique per secret element, but the oracle queries repeat. Caching restores
    distinctness at no cost: `Shrincs.CachedPRF.prfAdvantage_cacheAdv` proves the advantage is
    unchanged.
- **GAME.6. Route.** It is implicit: every forgery is on exactly one branch, so
  `Win = Wsf ∨ Wsl`.
- **Standalone Theorem 4.3 (`Slhdsa/Theorem43.lean`, `Complexity/Slhdsa.lean`).** Instantiates
  VCVio's `SignatureAlg ProbComp` (Definition 4.13/4.14, `Notions.EUCMAAdversary`,
  `Notions.euCmaSucc`) with pure-mode hedged FIPS 205 SLH-DSA (`Slhdsa.slhdsaScheme`, proved
  perfectly complete in `slhdsaScheme_perfectlyComplete`), and proves `Slhdsa.theorem_4_3` and
  `theorem_4_3_of_ud_le` with all 12 explicit summands: `Adv^prf_{PRF, q₁}(B_sl_prfAdv A)` (exact
  budget `q₁ = slSecretCount vp.sl`, querying every `SlSecAdrs vp` once via `tableM`),
  `Adv^prf_{PRF_msg^sl, q_s}(B_sl_prfmsgAdv A)` (exact budget `q_s`), plus all 10 post-PRF
  summands via `Slhdsa.postPrf_bound` with trivial `SfStage1.unit`. `Complexity/Slhdsa.lean` also
  provides a lazy-cached `PRF` reduction `B_sl_prfLazyAdv` (querying only on-demand during keygen
  and signing with `≤ slSecretCount vp.sl` queries, avoiding eager full-table enumeration) via
  `Complexity.theorem_4_3_lazy`, together with `Complexity.theorem_4_3_stage2Bounds` proving
  `Stage2ThBound ... (ξ + Vsl vp.params)` (`ξ̃_sl ≤ ξ + 2741`) for all 9 collection reductions.
  Unlike Theorem 4.1, standalone Theorem 4.3 does **not** require `[Fintype Msg]`, `[Nontrivial Msg]`,
  or Conjecture 3.1 (it works for any `Msg` with `enc.Injective` and `Function.Injective pr.yToBytes`);
  remaining scope caveats are hedged pure mode only, standard model for `Th_λ` and `H_msg^sl`, and
  `Th_λ` oracle-evaluation complexity tracking (not non-hash RAM/circuit overhead).

### 4.7 Section 6 figures

Every figure listed below reproduces: the certified interval contains the printed value under the
document's rounding rule. Classical: Table 5, Eqs. (1), (3), (9), Section 6.4, Remark 6.1, Table 8.
Quantum: Table 5, Claims 6.1–6.4, Remark 6.1, the abstract's `2^58.0–2^59.2`.

- **Lemma 5.1 (verification query counts).** Proved directly on the verification algorithms in
  `Scheme/VerifyCount.lean` and linked to `Concrete/Conventions.lean`:
  - Stateful path: `fxmssPkFromSigM` is proved equal to `Scheme.Fxmss.pkFromSig` under
    `simulateQ (sfVerifyImpl pr)` (`simulateQ_fxmssPkFromSigM`), with per-function bounds `1`
    `H_grind` (`fxmssPkFromSigM_hgrindBound`), `lsf(w − 1) − Swn = 240` `F`
    (`fxmssPkFromSigM_fBound`), `1` `Th_lsf` (`fxmssPkFromSigM_thLsfBound`), `hsf = 255` `H`
    (`fxmssPkFromSigM_hBound`), and total `Vsf = 497` (`fxmssPkFromSigM_totalBound`,
    `Concrete.Vsf_bounds_fxmssVerify`).
  - Stateless path: `SLHDSA.GeneralScheme.verifyInternalM` is proved equal to `Scheme.Shrincs.verify`
    on the stateless branch under `|ctx| ≤ 255` (`shrincs_verify_stateless_eq_simulateQ`), with
    WOTS-TW chain work bounded by `smax = 510` (`sum_complement_chainStepsCore_le_smax`),
    tweakable-hash queries bounded by `Vsl = 2741` (`verifyInternalM_thashBound`,
    `Concrete.Vsl_bounds_slVerify`), and total public-hash queries bounded by `1 + Vsl = 2742`
    (`verifyInternalM_isTotalQueryBound_smax`).
- **Scope.** The `Concrete/` files evaluate the document's sums of Table 6/7 generic bounds; they
  do **not** link the composite Theorem 4.1–4.3 sums to `Shrincs.theorem_4_1_full`,
  `Fxmss.Rom.theorem_4_2`, or `Slhdsa.theorem_4_3`. Individual Table 6/7 row bridges exist only for
  the proved generic bounds:
  - Classical (`Concrete/Generic.lean`): Corollary G.1 (`smRtcrBound_corollaryG1`), Corollary C.2
    (`diReproBound_corollaryC2`), Theorem E.1 (`smTcrExclBound_theoremE1`), ITSR Theorem 2
    (`itsrBound_theorem2`), and classical Theorem F.2 (`itsrBoundF2_theoremF2`).
  - Quantum (`Concrete/Quantum/Generic.lean`): Theorem 16 (`smUdQ_theorem16`) and Corollary 12
    (`smPreQ_corollary12`).
- **Constants. Choice.** `w = 16` and the `2^128`/`2^256` space sizes are literals; verification
  counts and budgets are derived from `Scheme.Params`.
- **Not certified (scope):**
  - the "ν" sentence of Claims 6.1, 6.2, 6.4 ("ν moves log₂ ξ* by less than 0.01");
  - footnote 13 (constants `2√2`, `16`);
  - footnote 15's "changes nothing else";
  - Section 6.8's "unchanged under Convention M" for the full scheme. The stateless and stateful
    rows are certified.
- **Theorems F.3, G.1 (quantum). Scope.** They are not formalised; their Table 6 rows are
  definitions.
- **Sharpened figures (`Concrete/Sharp/`).** The same sums with (a) the sharp SM-TCR and
  S-TCR(Prop) rows and (b) `w − 2 = 14` SM-UD terms, which is what the Lean theorems carry
  (`Σ_{γ < w−2}`; the paper relaxes Claim 4.4's `w − 2` to `w`), every other row and convention
  unchanged, including the SM-DSPR conjecture:

  | Path | Paper (p. 76) | Sharp rows (certified) | Closed form |
  |---|---|---|---|
  | Stateless (Thm 4.3) | 122.23 (−111.4) | [122.82, 122.83] (−111.88…−111.87) | `(36ξ+71277)/2^128 + itsrSl(ξ+1)` |
  | Stateful (Thm 4.2), any `L` | 122.75 (−114.2) | [123.19, 123.20] (−114.65…−114.64) | `(28ξ+10445)/2^128 + (ξ+2)/2^256` |
  | Full (Thm 4.1), any `L` | 121.47 (−111.2) | [121.99, 122.00] (−111.69…−111.68) | `(64ξ+81723)/2^128 + itsrSl(ξ+1) + (ξ+12)/2^256` |

  `table5_sl_sharp`, `table5_sf_sharp`, `table5_full_sharp`; each sharp bound is ≤ the paper's for
  all `ξ, L` (`slBoundSharp_le`, `sfBoundSharp_le`, `fullBoundSharp_le`). Like the rest of
  `Concrete/`, these are evaluations of sums of generic bounds under Convention I. §4.8 proves the
  full-scheme figure as a consequence of Theorem 4.1 in the ideal model.

### 4.8 Theorem 4.1 end to end in the classical ideal model (`Ideal/`)

`Ideal.theorem_4_1_ideal` bounds the success of every ideal-model forger by an explicit sum: every
term of `Complexity.theorem_4_1_full_precomp` replaced by its classical ROM bound at the query
counts the reductions make (`ξ + 497`, `ξ + 2741`, `q_h`), plus `ξ/|K|` for each of `PRF` and
`PRF_msg`. `theorem_4_1_ideal_le_fullBound` and `theorem_4_1_ideal_le_fullBoundSharp` show the sum is
at most the paper's Claim 6.4 bound (`Concrete.fullBound`, 121.47 bits) and the sharpened sum
(`Concrete.Sharp.fullBoundSharp`, 121.99 bits). This is the first place where a Section 6 figure is
a consequence of the scheme's security theorem rather than an evaluation of a sum. A reviewer
agent checked the game, the budgets, the encodings and every hypothesis for faithfulness and
vacuity.

- **The model. Forced (framework).** The paper's ideal model draws each named function uniformly.
  Averaging `theorem_4_1_full` over a family of primitive bundles cannot be stated in Lean: every
  signature, state and reduction type is indexed by the whole bundle (`Scheme.Shrincs.Signature pr`,
  `SfFullTable pr`, …), so a reduction for one bundle and the same reduction for another have
  different types. The formalisation uses one bundle `idealPr` whose public seed carries the random
  tables (`PK.seed = (k, Th, H_grind, H_msg^sl)`, all uniform) and whose secret keys carry the
  `PRF` / `PRF_msg` tables with a uniform key index; `H_msg^sf` stays the lazily sampled oracle.
  Addresses are encoded as the paper's 22-byte ADRS (injective on in-range addresses); the
  reductions' challenge tweaks are proved in range (`Ideal/Range/`). The forger is an oracle
  algorithm (`IdealForgerX`) that sees only the 128-bit `k`, never the tables, and every reduction
  is proved to read the tables only through its queries (`Ideal/Oblivious/`, exact program
  equality under a change of the hidden tables).
- **Conjecture 3.1 replaced by `ε_gc`.** `H_grind` is read through a patch that replaces grinding
  rows with no valid counter; the patch changes the uniform table with probability at most `ε_gc`
  (Lemma 3.2, `< 2^-994`), which is added to the S-TCR(Prop) term. The patched `H_grind` is not
  itself uniform; moving to an unpatched game would cost one more `ε_gc` (not proved; numerically
  inside the corollaries' slack).
- **Conjecture 4.1 not needed.** In the ideal model the reductions' collection queries are free
  (they evaluate the hidden tables at tweaks disjoint from the challenge tweaks); only first-stage
  direct queries would pay `q₁/|P|`, and there are none.
- **SM-DSPR.** Hypothesis `Games.DsprConj`: the paper's conjectured row for every SM-DSPR adversary
  at `idealPr` whose second stage reads the tables only through its `≤ q` queries. The restriction
  is necessary: the seed carries the tables, so without it an adversary could read them.
- **Adversary class: oracles at any seed, in both stages (`Ideal/Extend/`).** `IdealForgerG` may
  query `Th_λ` (incl. `H_grind`), `H_msg^sl` and `H_msg^sf` at any seed, in the structure phase
  (`chooseShape`, before key generation) and in the signing phase; the faithful game `trueSuccG`
  has one global random function per name, the session tables being its slice at the uniformly
  sampled `k`. Signing-phase queries at other seeds read independent slices and cost nothing;
  structure-phase queries cost `q₁/|K|` once (`trueSuccG_le`: the games differ only if `k` lands on
  a seed queried before key generation), with `q₁ ≤ 2ξ + q_h`. The paper instead charges a
  `q₁/|P|` summand to each of 13 collection terms (Table 6, |P| summands).
- **Keyed functions (`Ideal/Extend/All/`).** `IdealForgerA` additionally queries `PRF` (at any key
  and any `PK.seed`) and `PRF_msg` (any key) in both stages; stage-1 keyed queries count towards
  the same `ξ`. The faithful game `trueSuccA` differs from the session-seed game only if a keyed
  query in either stage hits an honest key index, so the existing `ξ/|K| + ξ/|K|` covers both
  stages (`Ideal/Extend/All/Compare.lean`); `theorem_4_1_ideal_all` has the same bound as
  `theorem_4_1_ideal_full`. No narrowing of the adversary class remains (signing is unavailable
  in the structure phase because no keys exist yet).
- **Signing budget.** `IdealForgerXS` / `IdealForgerG` / `IdealForgerA` carry a separate stateless
  cap `qsl`, and the ITSR term is evaluated at `p = qsl` (`itsr_lift_le_cap`); the corollaries take
  the paper's budget:
  `qsl ≤ 2^40`, any `q_s`, any `L`, `q_h ≤ ξ`. (The earlier `theorem_4_1_ideal_le_fullBound(Sharp)`
  fix `q_s = 2^40` in total.)
- **Closed form and figure.** `theorem_4_1_ideal_all_le_boundG` (and `_full_le_boundG`):
  `boundG ξ = (54ξ + 81722)/2^128 + itsrSl(ξ+1) + (ξ+12)/2^256` (slope 51 from the rows and the two
  `ξ/|K|` terms, plus 3 from `q₁/|K|`). `figure_boundG`: log₂ ξ* ∈ [122.23, 122.24], value at ξ = 0
  in [−111.69, −111.68]; `gain_boundG_paper` (+0.76 to +0.77 bits over 121.47) and
  `gain_boundG_sharp` (+0.24 to +0.25 over the sharp sum). Rests on the SM-DSPR conjecture.
- **Remark F.1** (the digest-to-index map has equal fibres) is proved (`Ideal/ItsrMap.lean`).

---

## 5. Undetectability (U) and the main paper's quantum lemmas

### 5.1 Program model

- **Quantum combs, not general adaptive programs. Forced (framework).**
  - Lemma 1 (the polynomial method) is proved for VCVio `QuantumComb`s (fixed query slots, lossless
    instruments `lossless_step`/`lossless_final`, mixed initial state;
    `QuantumComb.isMarginalLinear_outcome`) and for `TwoStageAdversary` (`Marginal/Comb.lean`,
    which drops losslessness and allows arbitrary trace-nonincreasing steps, with a **static
    `(q₁, q₂)` stage split** rather than a dynamic `q₁ + q₂ ≤ q` split).
  - VCVio does not prove that a general `QuantumComp` program has an equivalent comb, and its
    design notes show this needs extra hypotheses (`VCVio/docs/design/quantum-layer.md` §1, lines
    75–96: "The converse, that a program has an equivalent comb, is not proved").
  - The document's adversaries are circuits with a fixed number of queries, i.e. combs.
  - Lemma C.8 (ZeroDist) does cover general adaptive programs (`ZeroDist.Adaptive`).
- **Abelian output group. Forced (framework).** U Theorem 16 is "for every group law on N"
  (U p. 18). VCVio's oracle unitary needs `[AddCommGroup Y]`
  (`QuantumFoundations/Oracle/Unitary.lean:90`, the section variable before `oracleUnitary` at
  :96). Theorem 16 is therefore proved for finite abelian groups. The SHRINCS instance (XOR,
  Theorem 9) is abelian (`TwoStageAdversary.smUdAdv_le_xor`). A non-abelian version needs a new
  oracle unitary; the proof (Lemmas 7, 13, 15) does not use commutativity.
- **Challenge answers fixed in a table. Choice that strengthens the result.**
  - In every world the challenge answer on a fresh tweak is fixed before the run (U p. 8: "we may
    therefore sample, before the run, one independent uniform input `x_T`").
  - The Lean adversary is indexed by the whole table `ch : T → N` and may read it in both stages.
    That class contains every Definition 4 adversary, and the bound `4q²/|M|` holds for it.
  - No Definition 4 stateful challenge oracle is formalised; the embedding of the document's
    adversaries into this class is argued in the docstrings, not proved in Lean.
- **Lemma 10, Lemma 11's reduction `C`, and Corollary 12. Route / choice.** `C` is given only by its
  acceptance function `hopAccept` (run `A`, then classically check `Th(P, T, x*) = ch(T)`), not as
  a comb with an extra slot; `TwoStageAdversary.lemma11` is therefore `abs_sub_comm` on `rfl`
  identities, while the nontrivial query-count step is `isMarginalLinear_hopAccept` (`2(q+1)`-point
  linearity). **U Lemma 10** (`TwoStageAdversary.lemma10`, `smOw_le_of_marginalLinear`, quoted by
  the paper from [11]) is proved directly in Lean in this full-table model for every `[AddCommGroup N]`
  via a planted target/non-target product distribution, Lemma 15, the rescaled endpoint Markov bound
  (`eval_le_two_mul_sq_mul_of_unitInterval`), and the Mean Value Theorem, yielding
  `A.succOw ≤ 8(q+1)²/|N|`. Consequently `TwoStageAdversary.corollary12`, `corollary12_xor`, and
  `Concrete.Quantum.smPreQ_corollary12` are completely unconditional (no `lemma10` hypothesis).

### 5.2 Individual results

- **M Lemmas C.1, C.3, C.5 and Corollaries C.1, C.3 (`Undetectability/Quantum/ReproQrom.lean`,
  `Undetectability/Rest/ReproHalf.lean`). Route and scope.**
  - `ReproQrom.lean` formalises Definitions C.1 (`ReproProg`, `reproProb`) and C.2 (`DIReproProg`,
    `diReproProb`) in the QROM over any finite `[AddCommGroup Y]` (in particular `{0, 1}^ν` with
    bitwise XOR) using VCVio's unitary Fourier transform `Quantum.fourierMatrix Y`.
  - Using Fourier-support tracking and a Parseval Kraus identity (`isQuadForm_reproProbFrom`,
    `sum_reproProbFrom_reproBranch_zero_le`), it proves the multi-stage Bernoulli fidelity bound
    `repro_fidelity` directly without relying on external hypotheses, yielding sharp constant `√2`
    for both `e = 1/2` and `e = 1` (`lemmaC3_both_sharp`), and hence unconditionally:
    - **M Lemma C.3** (`lemmaC3_half`, `lemmaC3_one`, constant `4`),
    - **M Lemma C.1** (`lemmaC1`, constant `3R/2`, since `√2 < 3/2` and `√R ≤ R`),
    - **Quantum Lemma C.5** (`diReproProb_eq_reproProb_filterRun` via `filterRun`), and
    - **Unconditional Quantum Corollaries C.1 and C.3** (`corollaryC1`, `diRepro_corollaryC3`).
  - **Model scope:** `ReproProg` / `DIReproProg` models multi-stage pure-state unitary circuits
    with fixed per-stage query counts `q : Fin (R + 1) → ℕ`, unconditional classical readout
    `callX2` after each stage (in `DIReproProg`, skipping reprogramming only via duplicate `x₂` in
    `filterRun`), and a projective final measurement (rather than general adaptive `QuantumComp`
    programs with random query schedules `q̂_j`; purifying mixed states and intermediate
    measurements into workspace `E` is standard in prose, not formalised as a Lean equivalence).
    The real-number algebraic helpers in `ReproHalf.lean` remain reusable over abstract reals
    `p₀, p₁ : ℝ`. No quantum lifting of the SHRINCS/FXMSS reductions `B₁`/`B₁⁺` is formalised
    (Theorems 4.1 and 4.2 remain classical).
- **U Lemma 3 (Markov brothers). Scope.** Only the endpoint form `|P′(±1)| ≤ d²` is proved
  (`abs_derivative_eval_one_le`), from Mathlib's Chebyshev extremality. That is the only use in U
  (p. 9, proof of Lemma 7: "t = −1 gives…"). The full interior inequality is not in Mathlib.
- **U Lemma 7. Choice.** The measure-theoretic version needs the acceptance function to be
  `Measurable`; this is automatic on the document's discrete spaces.
- **U Lemma 14. Route; stronger.** It is proved by factoring the product point by point, for all
  real `λ`, not only `[0,1]`.
- **U Lemma 2. Choice.** It is an exact operator identity with a clean ancilla
  (`selection_mul_ancillaEmbed`). `U` carries an additive group so that `s(x)` can be written into
  it, as in the document (U §2.1 and the proof of Lemma 2: "U carries the group law of ℤ_|U|").
- **M Lemma C.8.**
  - In the adaptive model the bound `2q/√|P|` needs the first stage to be lossless. That is the
    document's standing assumption (M Remark C.1, p. 94: quantum adversaries "halt with
    probability 1"), so it is not a departure.
  - For possibly aborting programs only `4q/√|P|` is proved (`ZeroDist.Adaptive.advantage_le`).
  - The second stage is modelled as a measurement on the first stage's output. The reduction from
    an oracle-free second-stage program to its effect `(√E, √(1−E))` is not proved.

### 6.1 A correction to earlier notes

`notes/paper-structure.md` and `notes/quantum-feasibility.md` first claimed that U prints a
*signed* SM-UD advantage, making Lemma 11 inconsistent. That was an extraction artifact. U p. 8
(Definition 4) and p. 13 (Lemma 11) print absolute values, and Lemma 11 is correct as printed
(`Undetectability.lemma11 : |succPre − succOw| = smUdAdv …`). The notes have been corrected. The
signed reading is false on a 4-element instance (`Evidence.SmUdHop.Fixed.lemma11_signed_false`),
which only shows the bars matter.

---

## 7. Suggestions for the documents

Each item was checked on the rendered page. The full evidence is in `notes/paper-issues.md`
(sections A–L).

### 7.1 Gaps (a statement is undefined, or a step does not hold as written)

1. **M Definition 4.8 (S-TCR(Prop)), p. 37.**
   - "Find the smallest `i ∈ ℕ` with `Prop(Th(P,T,m‖i)) = 1`" can have no solution.
   - Remark 4.8 (p. 54) resolves this only under Conjecture 3.1.
   - Suggest: search `i < 2^c` and return ⊥ when none exists.
   - Lean: `stcr_no_valid_counter`.
2. **M Claim 4.11, p. 62.**
   - "the queries are classical and pairwise distinct by the unique-address discipline" is false
     for the reduction as described: the stateless signer re-reads top-tree secrets in every
     signature (§4.6).
   - Suggest: "the reduction caches its answers, so its queries are pairwise distinct".
3. **M Definition 4.9 (SM-rTCR), p. 37.**
   - Step 5 evaluates `Th(P, T_j, m_j‖ρ_j)` at `ρ_j = ⊥`; only App. G (p. 121) says to read this
     as a loss.
   - Suggest stating it in the definition. There is no effect on SHRINCS (`K = 1`, `Prop ≡ 1`).
4. **M Definition 4.16 / Remark 4.6, pp. 50–51.**
   - "without loss of generality every query names a leaf of the structure" is not free under the
     literal freshness condition `M* ∉ {M_i}`, which also covers queries answered ⊥.
   - Dropping such a query frees its message for a forgery. A wrapper that keeps them needs
     `q_s + L` queries, not `L` (§4.5).
   - Suggest: either define `{M_i}` as the answered queries only, or let the wrapper budget be
     `q_s + L`. The theorem itself is unaffected.

### 7.2 Hypotheses used but not cited

5. **`idx` injectivity (M pp. 18, 52–53).** The reductions `B0` (distinct tweaks) and `B1` (the
   DI guard never fires) need `idx = toByte(z*,1) ‖ toByte(i*,8)` injective on leaves, which holds
   only for `z ≤ 255` and `i < 2^64`. Suggest citing p. 18's ranges at both places. Lean:
   `idx_collide_height`, `idx_collide_index`, `idx_injOn`.
6. **Claim 4.10, p. 61.** "d is determined by its `l_sf` base-w digits" holds because `d ∈ {0,1}^n`
   with `n = l_sf · log₂ w = 128 = 32 · 4`. Suggest saying so; the step is false for any encoding
   with more than `l_sf · log₂ w` bits (§4.4).
7. **Abort events should name their witnesses (M §4.7).** Events such as "the forgery reaches a
   chain value via an input distinct from the honest one" are reduction outputs, not existential
   statements about `F`; read existentially they hold with probability about `1 − 1/e` for a random
   function (§4.4). The reductions already compute the witnesses. Phrasing the events as "the
   reduction's extracted pair collides" removes the ambiguity.

### 7.3 Imprecisions (stated results are correct)

8. **M Lemma 4.1 (i), p. 41 / proof p. 107.** The stated `2ξ/|P|` is correct but looser than the
   proof: `ξ₁/|P|` for success notions, `2ξ₁/|P|` for advantage notions.
9. **M §6.4, quantum item 1, p. 79.**
   - "they add less than `2^-102.3` on the stateful path to the value of the bound at `ξ = 0`"
     holds for the collection summands themselves.
   - The stateful bound's minimum at `ξ = 0` uses e = 1/2 at the hop, which doubles them to
     `≥ 2^-101.36` (`section_6_4_quantum_verification_doubled`).
   - Suggest "to the value of these summands". Also: "stoped" → "stopped".
10. **Symbol `q`.** It is the challenge cap in M Definition 4.11 (`ITSR_{H,q}`, p. 39) and the
    hash-query count in App. F and Table 6, where challenges are renamed `p` (pp. 77, 117).
    Suggest `p` in Definition 4.11 too.
11. **M Definition 4.7 vs Theorem E.1.** `p ∈ [|T₁ ∪ T₂|]` vs "p ≤ |T|". Harmless: the game admits
    at most `|T₁| + |T₂|` challenges and the bound is independent of `p`.
12. **M abstract and §6.1.** "between 121.4 and 122.7 bits" while Table 5 gives 122.75. This is
    consistent with the document's round-down convention; saying so once would help.
13. **M Theorem 4.3, p. 49: `q₅ < 2^{h_sl}` and `q₈ < 2^{h_sl}·kt`.** The exact counts are
    `q₅ = 2^{h_sl}` (one `Th_k` root compression per FORS instance) and `q₈ = 2^{h_sl}·kt` (one
    target per FORS leaf), so both should be `≤`. The other printed target counts hold strictly,
    and the Stage-1 virtual-hypertree work is below `Q^sl_Λ`. No figure changes, since the generic
    bounds do not depend on the number of targets. Lean: `Evidence.TargetCounts.counts_shrincs`,
    `printed_bounds`, `slTreeAddresses_le_QslLambda`.
14. **M Theorem 4.2, p. 48: collection budgets.** Correct but loose: they count `w` chain steps per
    WOTS+C chain where there are `w − 1`, so each `q_{λ,i}` except `q_{λ,2}` exceeds the
    reductions' actual count by `L·l_sf` (`Evidence.CollectionBudgets.paper_eq_count`). No figure
    depends on them.
15. **M Table 6, p. 77: the SM-TCR and S-TCR(+C) rows are loose.** Table 6 gives
    `(2q+1)/|N| + 2q/|P|`. SM-TCR (Definition 4.4) is SM-TCR-EXCL (Definition 4.7) with
    `T₂ = T₃ = ∅`, so the paper's own Theorem E.1 gives `(q₂+1)/|N| + q₁/|P|`; the same bound holds
    for S-TCR(Prop) (the search points all carry `m_j` and winning needs `m* ≠ m_j`). Lean:
    `Rows.SmTcr.succ_le`, `succ_le_viaE1`, `Rows.STcrProp.succ_le`. With these rows and Claim 4.4's
    unrelaxed `w − 2`, the classical figures rise by 0.44 (stateful), 0.59 (stateless) and 0.52
    (full) bits (§4.7). Also: the row is labelled `S-TCR(+C)` in Table 6 and `S-TCR(Prop)` in
    Theorem 4.1.

### 7.4 Results that hold under weaker hypotheses than printed (optional tightening)

- **I Lemma 11.**
  - (a) and the step of (c) hold for every `m ≥ 1`, not only `m ≤ min(k,q,r)`.
  - (b) needs no extra hypothesis.
  - The geometric bound needs only `1 ≤ m ≤ k`. `t ≥ 1` is used for `A_m > 0`; it is stated on
    I p. 4.
- **I Lemma 12** holds for all `j, m, t`.
- **I Lemma 13.**
  - (i) needs only `0 ≤ θ ≤ 1` and `rθ < G+2`.
  - (ii) needs only the one-sided conditions.
  - (iii) holds without `M ≥ x`, as an absolute-value bound.
- **M Theorem E.1** holds with the stage-split constants `(q₂+1)/|N| + q₁/|P|`.
- **U Lemma 14** holds for all real `λ`.
