# Reprogramming note in Lean 4

A Lean 4 formalisation of [`Reprogramming-Techniques.pdf`](../Reprogramming-Techniques.pdf)
("Note on reprogramming techniques with application to hash-based signatures"), built on
[VCVio](https://github.com/Verified-zkEVM/VCVio) with Lean `v4.36.0`, mathlib `v4.36.0` and
VCVio `f1e63c7`.

> [!WARNING]
>
> **This Lean formalisation is fully AI-generated and has not been reviewed by a human.**
> It was written by an AI coding agent (Claude). No person has checked that the Lean statements
> match the paper, that the models are the right ones, or that the documentation below is accurate.
> A green build shows only that Lean accepts the proofs of the statements as written.

```sh
cd lean-reprogramming
lake exe cache get   # mathlib cache
lake build
```

## Scope

This is a standalone Lake project. It does not depend on the Lean formalisation of the other
documents in this repository. It contains two modules from that formalisation, copied unchanged,
because the note's Lemma `lem:repro` builds on them:
`ShrincsSecurity/Undetectability/Quantum/ReproQrom.lean` (the multi-stage QROM reprogramming
experiment) and `ShrincsSecurity/Undetectability/Rest/ReproHalf.lean` (real-number algebra).

The statements were compared with the LaTeX source of the note as of 2026-12-08 by AI statement
audits, not by a person, and not against the published PDF. Every departure from the note, with
its reason, is in [`DEVIATIONS.md`](DEVIATIONS.md). Every declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry`, `axiom` or `native_decide`. The CI
workflow `.github/workflows/lean-reprogramming.yml` checks this on every push.

## Results

| Document | Result | Lean | Status |
|---|---|---|---|
| Reprogramming note | Section 2: Lemma `lem:fourier` (Fourier representation with several reprogrammings, measured requests) | `ReproNote/Fourier.lean` (`lem_fourier`, `lem_fourier_noRepro`); second proof following the note's three hybrids [Jaeger, App. A]: `ReproNote/FourierJaeger.lean` (`lem_fourier_jaeger`, `hybrid1`, `hybrid2`, `hybrid3`); Definition `def:classical-requests` and the measurement step, `lem:fourier` for unmeasured algorithms: `ReproNote/Deferred.lean` (`deferred_a`, `deferred_b`, `lem_fourier_coherent`) | done (see `DEVIATIONS.md` §8.2) |
| Reprogramming note | Section 3: Theorem `thm:o2h` (sharpened double-oracle O2H, `e ∈ {1, 1/2}`), Corollary `cor:o2h-xor`, Remark `rem:o2h-tight` (the note's instance, both `e`) | `ReproNote/O2H.lean` (`o2h`, `o2h_fun`, `tight_single_sqrt_fails`, `tight_single_sqrt_fails_half`) | done (see `DEVIATIONS.md` §8.1) |
| Reprogramming note | Section 4: Theorem `thm:ghhm` (tighter adaptive reprogramming, `e ∈ {1, 1/2}`, both-game expectations), Corollary `cor:ghhm-pointwise`; sharper `√(2√Σ₀√Σ₁)` (not in the note) | `ReproNote/Ghhm.lean` (`thm_ghhm`, `cor_ghhm_pointwise`, `thm_ghhm_fidelity`, `thm_ghhm_sharp`); second proof following the note (algorithm `D`, games `G₀`–`G₃`, `claim:ghhm-count`, `O2H.o2h`): `ReproNote/GhhmPaper.lean` (`thm_ghhm_paper`) | done (see `DEVIATIONS.md` §8.3) |
| Reprogramming note | Section 5: Lemma `lem:ghhm-variable` (running query counts, bounded-length algorithms), Definition `def:repro`, Lemma `lem:repro`, Corollary `cor:repro-half`, Remark `rem:padding` (sums); sharper `√2` forms (not in the note) | `ReproNote/Variable.lean` (`lem_ghhm_variable`, `lem_ghhm_variable_sharp`); second proof following the note (fixed schedule with record-controlled real and dummy query slots, `D'`, `O2H.o2h`): `ReproNote/VariablePaper.lean` (`lem_ghhm_variable_paper`), `ReproNote/Repro.lean` (`lem_repro`, `lem_repro_of_le`, `lem_repro_sharp`, `cor_repro_half`, `rem_padding`, `rem_padding_after`); Remark `rem:padding` in full (reduction model, count, order of the added calls, failure without the restriction): `ReproNote/Padding.lean` (`padding_count`, `padding_bound`, `padding_bound_after`, `padding_order`, `padding_order_fails`) | done (see `DEVIATIONS.md` §8.4) |
| Reprogramming note | Section 6: Definition `def:repro-ret`, Lemma `lem:repro-reads` (both bounds; `√2` form not in the note), Corollaries `cor:reads-distinct`, `cor:reads-attempts`, Remarks `rem:reads-tight`, `rem:reads-example` | `ReproNote/Reads.lean` (`lem_repro_reads`, `lem_repro_reads_sharp`), second proof following the note (`D` with return queries, `claim:reads-count`, union bound split at `U_j`, `O2H.o2h`): `ReproNote/ReadsPaper.lean` (`lem_repro_reads_paper`), `ReproNote/ReadsCor.lean` (`cor_reads_distinct`, `cor_reads_attempts`, `sum_min_attempts`, `tight_prob_one`, `tight_prob_zero`, `tight_prob_distinct`, `tight_any_S`, `tight_numbers`, `example_*`) | done (see `DEVIATIONS.md` §8.5) |
| Reprogramming note | Closing gaps: `cor:ghhm-pointwise` with the hypothesis only for messages that occur; algorithms with fewer than `R` calls (the convention of Section 5); `rem:padding` with a separate input per added call | `ReproNote/Complete.lean` (`cor_ghhm_pointwise_occurring`; `LAdv`, `vProb_toVAdv`, `qBound_toVAdv`, `lem_repro_atMost`, `lem_repro_of_le_atMost`, `cor_repro_half_atMost`; `ReductionK`, `paddingK_count`, `paddingK_bound`, `paddingK_bound_after`, `paddingK_order`, `reduceK_ofReduction`) | done (see `DEVIATIONS.md` §8.3, §8.4) |
| Reprogramming note | Remaining remark sentences: `Hd⁻¹ = Hdᴴ = Hd` on `{0,1}ⁿ`; hops by arbitrary increasing functions; the `e = 1` charge of `rem:reads-tight` is non-zero and of order `R²(R−1)²/(16\|X₁\|)`; attainment of `k_j ≤ q + j − 1` and of the per-index bound after `cor:reads-attempts`; Section 7 simulations are unitary and agree with the target oracle on the subspace with the fresh register at 0 | `ReproNote/RemarksMore.lean` (`hd_inv`, `star_fEntry_hadamard`, `hop_chain_mono`, `hop_chain_of_mono`, `tight_e_one_pos`, `tight_e_one_ge`, `same_input_attains`, `attempts_attain_prog`, `attempts_single_lt`, `attempts_fixed`, `addByXor_unitary`, `addByXor_mulVec`, `xorByAdd_unitary`, `xorByAdd_mulVec`) | done (see `DEVIATIONS.md` §8.2, §8.6) |
| Reprogramming note | Fact 1 (`preliminaries.tex`: intermediate measurements replaced by copies into fresh registers, same output and control-register distributions, same number of queries) and the copy `\|v⟩\|0⟩ ↦ \|v⟩\|v⟩` over any finite set (proof of `rem:abelian`) | `ReproNote/Unitary.lean` (`copyPerm`, `copyPerm_unitary`, `deferred_measurement`, `deferred_joint`; `QExact`, `toUnitary`, `fact1_game`, `fact1_msg_from`, `fact1_pMax`, `stageU_projBlk`; the record measured at the end: `fact1_record`, `fact1_record_one`, `fact1_record_zero`, `fact1_record_marg`, `fact1_game_of_record`; `fact1_dummy_game`) | done (see `DEVIATIONS.md` §8.2) |
| Reprogramming note | Section 6 for algorithms with at most `R` calls (`lem:repro-reads` with the completing calls on inputs of the algorithm's choice; the halting step's fresh inputs under `\|X₂\| ≥ R`) | `ReproNote/CompleteReads.lean` (`LRAdv`, `retProb_toRAdv`, `lem_repro_reads_completed`, `kBound_toRAdv_of_fresh`, `exists_freshCmp`, `lem_repro_reads_atMost`, `exists_not_kBound_toRAdv`, `lem_repro_reads_ofRAdv`) | done (see `DEVIATIONS.md` §8.5) |
| Reprogramming note | The remaining variants "over all executions": `_of_le`, `_sharp`, fewer than `R` calls (Sections 5 and 6), `rem:padding` and the reduction of `cor:reads-distinct` | `ReproNote/ExecMore.lean` (`lem_ghhm_variable_sharp_exec`, `lem_repro_of_le_exec`, `lem_repro_sharp_exec`, `lem_repro_reads_sharp_exec`, `lem_repro_atMost_exec`, `lem_repro_of_le_atMost_exec`, `cor_repro_half_atMost_exec`, `lem_repro_reads_completed_exec`, `lem_repro_reads_atMost_exec`, `padding_bound_exec`, `padding_bound_after_exec`, `paddingK_bound_exec`, `paddingK_bound_after_exec`, `reads_reduction_bound_exec`; with the read-back and verification budgets also only over the run: `padding_count_run`, `padding_count_after_run`, `padding_bound_run`, `padding_bound_after_run`, `paddingK_count_run`, `paddingK_count_after_run`, `paddingK_bound_run`, `paddingK_bound_after_run`; the order of the added calls over the run: `padding_order_run`, `padding_order_stable`, `paddingK_order_run`, `paddingK_order_stable`, `reads_reduction_order_run`, `reads_reduction_order_stable`) | done (see `DEVIATIONS.md` §8.4, §8.5) |
| Reprogramming note | Sections 5–6 with the note's hypotheses "over all executions" (pruning) | `ReproNote/Exec.lean` (`lem_ghhm_variable_exec`, `lem_repro_exec`, `cor_repro_half_exec`, `lem_repro_reads_exec`, `cor_reads_distinct_exec`, `cor_reads_attempts_exec`) | done (see `DEVIATIONS.md` §8.4, §8.5) |
| Reprogramming note | Section 6, the reduction behind `cor:reads-distinct` (count, bound, fresh inputs, order of the added calls) and "`lem:repro-reads` does not imply `lem:repro`" | `ReproNote/ReadsPadding.lean` (`reads_reduction_count`, `reads_reduction_bound`, `exists_pad`, `reads_reduction_order`, `toRet_prob`, `toRet_not_kBound`) | done (see `DEVIATIONS.md` §8.5) |
| Reprogramming note | Remark `rem:o2h-tight` in full (the family, the pure-state Helstrom bound, the optimal measurement) | `ReproNote/Tight.lean` (`pure_helstrom`, `fam_adv_le`, `fam_adv_opt`, `fam_gt`, `fam_tight`) | done (see `DEVIATIONS.md` §8.6) |
| Reprogramming note | Comparisons and remaining remarks (Table `tab:compare`, `rem:o2h-compare`, [GHHM21] comparison, hop chain, `rem:reads-tight` with `e = 1`, after `cor:reads-attempts`, `rem:reads-limits` (removed from the current note)) | `ReproNote/Remarks.lean` | done (see `DEVIATIONS.md` §8.6) |
| Reprogramming note | Section 7 (`rem:abelian`: bit strings and the Hadamard transform, `eq:abelian-reversal`, two-query simulations for `ℤ_N`, `ℤ_N` instance, min-entropy) | `ReproNote/Sets.lean` | done (see `DEVIATIONS.md` §8.6) |
