# Where the Lean formalisation departs from the reprogramming note, and why

> [!WARNING]
>
> **This Lean formalisation is fully AI-generated and has not been reviewed by a human.**
> It was written by an AI coding agent (Claude). No person has checked that the Lean statements
> match the paper, that the models are the right ones, or that the documentation below is accurate.
> A green build shows only that Lean accepts the proofs of the statements as written.

This file covers **R**, the note [`Reprogramming-Techniques.pdf`](../Reprogramming-Techniques.pdf).
It was split out of the departures file of the full SHRINCS formalisation; its section is still
numbered 8, so that the references in the Lean docstrings (`§8.x`) stay valid. References to `M`
are to `SHRINCS-Security-Analysis.pdf`. Lean names are given without the `ShrincsSecurity.`
prefix.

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
| R Lemma `lem:fourier` | `ReproNote.Fourier.lem_fourier`, `lem_fourier_noRepro` | measured-request form (`Prog`); for unmeasured algorithms with classical requests (`def:classical-requests`): `ReproNote.Deferred.deferred_a`, `deferred_b`, `lem_fourier_coherent` (§8.2) |
| R Theorem `thm:ghhm`, Corollary `cor:ghhm-pointwise` | `ReproNote.Ghhm.thm_ghhm`, `cor_ghhm_pointwise`; sharper `thm_ghhm_sharp` | fixed per-stage query counts (as in the note); measured messages; corollary hypothesis for every message (§8.3) |
| R Lemmas `lem:ghhm-variable`, `lem:repro`, Corollary `cor:repro-half`, Remark `rem:padding` (sums) | `ReproNote.Variable.lem_ghhm_variable`, `ReproNote.Repro.lem_repro`, `lem_repro_of_le`, `cor_repro_half`, `rem_padding`, `rem_padding_after`; sharper `lem_ghhm_variable_sharp`, `lem_repro_sharp` | bounded-length algorithms; query bound on every path of the tree (§8.4) |
| R Section 6: `lem:repro-reads`, `cor:reads-distinct`, `cor:reads-attempts`, `rem:reads-tight`, `rem:reads-example` | `ReproNote.Reads.lem_repro_reads`, `lem_repro_reads_sharp`; `ReproNote.ReadsCor.*` | count on every path and basis state; no `|X₂| ≥ R` needed (§8.5) |
| R `rem:o2h-tight` (family), Section 7, the comparisons and remaining remarks, the reduction of `cor:reads-distinct` | `ReproNote.Tight.*`, `ReproNote.Sets.*`, `ReproNote.Remarks.*`, `ReproNote.ReadsPadding.*` | §8.5, §8.6 |
| R the note's hypotheses over executions (Sections 5–6) | `ReproNote.Exec.*` | pruning (§8.4, §8.5) |
| R Theorem `thm:o2h`, Corollary `cor:o2h-xor`, Remark `rem:o2h-tight` (instance) | `ReproNote.O2H.o2h`, `o2h_fun`, `tight_single_sqrt_fails`, `tight_single_sqrt_fails_half` | none beyond the note's model; averaging route and remark scope in §8 |

---

## 8. Reprogramming note (R)

All sections are formalised (Section 6 against the LaTeX of 2026-12-08 14:52; a statement audit
against the text of 17:44 found no statement of any section that no longer matches).

### 8.1 Section 3, `thm:o2h`, `cor:o2h-xor`, `rem:o2h-tight` (`ReproNote/O2H.lean`)

- **Choice (model).** The note's unitary oracle algorithm (R §2.2) is `ReproNote.O2H.Alg`: unit
  initial vector `ψ_z`, unitaries `U₁, …, U_q`, and the binary projective measurement given by a
  Hermitian idempotent matrix `M` (`p = ‖M Ψ‖²`), on a finite register `W × E`. The in-place
  oracle is `inPlace P ψ = ψ ∘ (P⁻¹ × id)`, i.e. `|w⟩ ↦ |P w⟩`.
- **Choice (distribution).** A distribution with finite support on triples `(P₀, P₁, z)` is a
  weight function `μ ≥ 0`, `∑ μ = 1`, on a finite index type `T` with maps `P₀, P₁, z` (`Dist`);
  taking `T` to be the support gives every such distribution. The input `z` may have any type,
  not only bit strings (it is used only through `ψ_z`).
- **Stronger.** `o2h` holds for every `q`, including `q = 0` (the note assumes `q ≥ 1`; with
  `q = 0` the one-way probability is `0` by the convention `0⁻¹ = 0`, and both runs coincide).
  `o2h_fun` holds for oracles `(x, y) ↦ (x, y + G x)` into any finite additive commutative group;
  XOR on `{0,1}^n` is `Y = Fin n → ZMod 2`.
- **Route.** The note averages over the triple with the joint concavity of the root fidelity
  (eq:concave) and applies [AHU19, Lemma 4] (`lem:ahu`) to the two mixed states. Lean works with
  the pure final states of each triple: `Re⟨Ψ₀^τ, Ψ₁^τ⟩ = 1 − ½‖Ψ₀^τ − Ψ₁^τ‖²` (eq:fid-norm),
  `Re⟨Ψ₀^τ, Ψ₁^τ⟩ ≤ √p₀(τ)√p₁(τ) + √(1−p₀(τ))√(1−p₁(τ))` (Cauchy–Schwarz on the two measurement
  branches), Cauchy–Schwarz over `τ`, and the real inequality
  `Undetectability.ReproQrom.abs_sqrt_sub_and_abs_sub_le_of_fidelity`. No density operator,
  fidelity of mixed states or AHU lemma is formalised; the statements about `p_b`, `ω_b` are the
  note's.
- **Route and scope (`rem:o2h-tight`).** The note's instance (`q = 1`, `W = {0,1,2}`,
  `P₀ = (0 1)`, `P₁ = id`, `ψ = (4|0⟩ − 4|1⟩ + 7|2⟩)/9`) is formalised with `ω₀ = ω₁ = 32/81` and
  `⟨Ψ₀, Ψ₁⟩ = 17/81`. Instead of the optimal (Helstrom) measurement, Lean uses
  `M = 1 − |Ψ₁⟩⟨Ψ₁|` (rational entries), with `p₀ = 6272/6561`, `p₁ = 0`; this already exceeds
  `√(q(ω₀ + ω₁)) = 8/9` for both `e = 1` and `e = 1/2`. The family `a|0⟩ − a|1⟩ + c|2⟩`, the
  optimality of the Helstrom measurement and "tight up to `√(1 − s)`" are in
  `ReproNote/Tight.lean` (§8.6).

### 8.2 Section 2, Lemma `lem:fourier` (`ReproNote/Fourier.lean`)

- **Choice (model).** `ReproNote.Fourier.Prog` is the measured form to which the note's proof
  reduces the algorithms: stages `U_m Q ⋯ Q U₀`, a request measured as a computational-basis
  function `req : Reg → Option X`, and an outcome-dependent continuation; the output is a
  computational-basis predicate after the last unitary (equivalent to a binary projective
  measurement by absorbing a unitary). This is slightly more general than the note's algorithms
  (the continuation may differ per outcome and may modify the measured register).
- **The measurement step (`ReproNote/Deferred.lean`).** `def:classical-requests` and the lemma's
  first sentence are formalised for unmeasured algorithms (`Deferred.Op` lists: unitaries,
  queries, requests controlled by `c : Reg → Option X`): `ClassicalRequests` says that every
  operation after a request is block-diagonal for the values of its control (unitaries) or leaves
  the control unchanged (queries); `deferred_a`, `deferred_b` prove that measuring each control at
  its request (the program `toProg`) changes no output probability, in (a) and in (b), and
  `lem_fourier_coherent` is `lem:fourier` for the unmeasured algorithm. Choices: one control
  function `c` covers both conditions (i) "whether" and (ii) "where" (more general than "a
  register"); the unmeasured way (a) is the register picture of the note's proof (one uniform
  fresh register per request, exchanged with `𝖧_x` under the control).
- **Stronger.** Domain any finite `X`; range any finite additive commutative group `Y` with the
  oracle `|x, y⟩ ↦ |x, y + H x⟩` (the analogue the note asserts in the proof of `rem:abelian`).
- **Choice (encoding).** In way (b) the table registers are labelled by the dual group
  `AddChar Y ℂ`, initially the trivial character, and a query is `Fᴴ ∘ FPO ∘ F` with
  `F = Quantum.fourierMatrix Y` and `FPO : |x, χ⟩|D⟩ ↦ |x, χ⟩|D[x ↦ D x · χ⁻¹]⟩` (the note's
  `Φ_Y ∘ FPO^Y ∘ Φ_Y†` of `sets.tex`). For `Y = {0,1}ⁿ` this is the note's `Hd ∘ FPO ∘ Hd` on
  n-qubit registers after the relabelling `a ↦ χ_a = (-1)^{a·(·)}`; that identification is not
  formalised.
- **Choice (encoding).** The fresh register of a request is never used again, so it is traced
  out: `probB` sums over its content `χ` the probabilities of the branch `resetBranch x χ`
  (components with `𝖧_x = 0`, old content of `𝖧_x` equal to `χ`) instead of carrying the fresh
  registers.
- **Route.** The note recalls Jaeger's three hybrids. Lean proves the equality by induction over
  the program, with the oracle table held in a register: the Fourier transform of the table
  intertwines queries, unitaries and request measurements, and at a request the Parseval identity
  for the quadratic form `probA` turns the average over the fresh value into the sum over the
  branches.
- **Second proof, following the note (`ReproNote/FourierJaeger.lean`, `lem_fourier_jaeger`, same
  statement, independent of the first).** Outcome paths of a `Prog` (`Path`, `probA_eq_pathSum`,
  `probB_eq_pathSum`); way (a) with the table in registers `𝖧_u` and the fresh values in explicit
  registers `𝖥_k`, a request being the exchange of `𝖧_x` and `𝖥_k` (`contribA_eq_registers`);
  hybrid 1, uniform superposition instead of classical uniform values (`hybrid1`); hybrid 2,
  [Jaeger, Lemma 1] (`hybrid2_query`, `hybrid2_exch`, `hybrid2`); hybrid 3, the transforms cancel
  in pairs and the last one does not change the output (`hybrid3_cancel`, `hybrid3_init`,
  `hybrid3_final`, `hybrid3`); and tracing out the explicit fresh registers gives the branch sum
  of `probB` (`outP_registersB_eq_contribB`), which justifies the encoding of the fresh register
  above. Differences of wording: one Fourier transform is applied to all table and fresh
  registers in both identities of hybrid 2 (the query does not act on the fresh registers), and
  `Hd⁻¹` is the conjugate transpose (for `{0,1}ⁿ` equal to `Hd`: `RemarksMore.hd_inv`,
  `star_fEntry_hadamard`).
- **Fact 1 and the copy (`ReproNote/Unitary.lean`).** The adversary models of Lean have
  measurement nodes, so Fact 1 (`preliminaries.tex`: intermediate measurements are replaced by
  copies into fresh registers) is not used by the proofs; it is formalised separately.
  `copyPerm`: the copy `|v⟩|0⟩ ↦ |v⟩|v⟩` over any finite set extends to the basis permutation
  `(v, w) ↦ (v, swap(0, v) w)` (proof of `rem:abelian`), unitary. `deferred_measurement`,
  `deferred_joint`: a multi-outcome computational-basis measurement followed by outcome-dependent
  unitaries on the whole register gives the same acceptance probability (the final measurement may
  read the outcome) and the same joint distribution of outcome and final predicate as copy +
  controlled unitaries. For `VAdv`: `QExact A 0 q` (every path of stage `i` makes exactly `q i`
  queries, on every path) gives `toUnitary A q`, a `Ghhm.Adv` with exactly `q` (no dummy
  queries, no intermediate measurement; one record block of `depth A` bits per segment between
  queries), with the same `gameProb`/`vProb` in both games for every `P` (`fact1_game`), the same
  message expectations (`fact1_msg_from`) and every `p^j_max` (`fact1_pMax`); the record is only a
  control after it is written (`stageU_projBlk`, `micro_projSlot`, `queryA_projRec`) and is read
  by the message and output measurements (allowed by `def:classical-requests`). The note's second
  sentence for the whole conversion is `fact1_record`: for every record value `ρ` and every
  predicate `F` on the output bit and the original register, `Pr[F ∧ record = ρ]` in the game of
  `toUnitary A q` (the final measurement refined by the record projection, `mapAcc`, `recAcc`)
  equals `Pr[F ∧ the outcomes of A's measurements form ρ]`, the latter defined by its own
  recursion on `A` (`vRecFrom`: a measurement keeps the branch of the bit of `ρ` at its slot;
  slot = (queries and messages so far, nodes so far in the segment)); `fact1_record_one`,
  `_zero`, `_marg`; summing over `ρ` gives back `fact1_game` (`fact1_game_of_record`). For trees whose paths make different numbers of queries, only a
  version with dummy queries is proved (`fact1_dummy_game`, via `VariablePaper.toFixed`; real
  queries obey `QBound`); it is the rebuild of `lem:ghhm-variable`, not Fact 1 with the same number
  of queries: `N = depth A` query slots per stage, messages `M × Rec N` (the record is measured
  with each message, `extP`), and `𝖰` starts in `|x₀⟩|+⟩` as part of the initial state (`canonA`).
  A version with exactly the largest number of queries on a path is not formalised.

### 8.3 Section 4, `thm:ghhm`, `cor:ghhm-pointwise` (`ReproNote/Ghhm.lean`)

- **Choice (model).** The adversary `ReproNote.Ghhm.Adv` has `r + 1` stages on one register
  `(X × Y) × E` with exactly `q i` queries in stage `i`; the message `d_i` is a measured
  computational-basis function `msg : Reg → M` (the note: a register not modified afterwards; a
  measured message is equivalent, since a stage can copy it and later stages receive it
  classically); the next stage receives `(d_i, x_i, x'_i)`, never `y'_i`; the output is a
  computational-basis predicate after the last unitary. The distributions described by the
  messages are a weight function `MsgDist`.
- **Stronger.** Domain any finite nonempty `X`, range any finite additive commutative group `Y`.
- **Route.** The note applies the O2H lemma to an algorithm `D` that runs the game and queries an
  in-place oracle at the reprogrammings (games `G₀`–`G₃`). Lean works directly in the Fourier
  picture: at the `j`-th reprogramming the overlap of the two games' states drops by at most the
  average over `x ← p^j` of `‖Π_x^⊥ w₀‖ ‖Π_x^⊥ w₁‖`, which sparsity and Cauchy–Schwarz bound by
  `√(q̂ⱼ p^j_{max,0}) √(q̂ⱼ p^j_{max,1})`; summing gives `thm_ghhm_fidelity`
  (`1 − √Σ₀ √Σ₁ ≤ √p₀√p₁ + √(1−p₀)√(1−p₁)`), which implies the note's bound.
- **Second proof, following the note (`ReproNote/GhhmPaper.lean`, `thm_ghhm_paper`, the same
  statement as `thm_ghhm`, independent of the overlap proof).** The algorithm `D` is an explicit
  `O2H.Alg` with `r` queries to the in-place oracle on `W = 𝖱 𝖧 𝖹` (`algD`), the bound between
  `G₁` and `G₂` is `O2H.o2h` applied to `D` with `P = id` and `P'` (`hiding_D`, `oneWay_D_le`),
  `claim:ghhm-count` is `claim_ghhm_count`, and `G0`–`G3` are the game equalities. Encoding
  choices: the registers `𝖣ᵢ𝖷ᵢ𝖷'ᵢ𝖸'ᵢ` are one register with an empty value, and "copy `d`, then
  `V_i`" is one Householder unitary (so `V_i` exists without samplability, `rem:samplable`); `𝖱`'s
  empty value is `(0, x₀, 0)`; `O2H.Alg` has no unitary before the first query, so `D`'s initial
  state is its state just before query `1`; the measurement of the records (deferred
  measurement) is proved for `D` directly, and `lem:fourier` is applied per fixed record through
  `FourierJaeger.hybrid1`/`hybrid3`; `r = 0` is included.
- **Stronger (not in the note).** `thm_ghhm_sharp`: `|p₀^e − p₁^e| ≤ √(2 √Σ₀ √Σ₁)`, at most the
  note's `√Σ₀ + √Σ₁` and smaller by up to `√2` (for `Σ₀ = Σ₁ = Σ`: `√(2Σ)` against `2√Σ`; the
  same constant as `Undetectability.ReproQrom.lemmaC3_both_sharp`).
- **Weaker hypothesis form (`cor:ghhm-pointwise`).** The note assumes `max_u p^i(u) ≤ pmax` for
  every message that occurs with positive probability in either game; `cor_ghhm_pointwise`
  assumes it for every `d ∈ M`. **Closed** in `ReproNote/Complete.lean`:
  `cor_ghhm_pointwise_occurring` assumes it only for messages `d` with `Occurs` (positive
  probability `msgProb` of being the `(j+1)`-th message in either game; `sum_msgProb`: these are
  probabilities). Route: `p^{j+1}_{max,b} = Σ_d maxMarg d · msgProb b j d` (linearity), so messages
  of probability zero contribute nothing; no hypothesis on `pmax` (not even `1/|X| ≤ pmax`) is
  needed, unlike the replacement argument previously recorded here.

### 8.4 Section 5, `lem:ghhm-variable`, `lem:repro`, `cor:repro-half`, `rem:padding` (`ReproNote/Variable.lean`, `ReproNote/Repro.lean`)

- **Choice (model).** An algorithm in the standard query model is a finite program tree
  `ReproNote.Variable.VAdv`: unitary, query, binary computational-basis measurement with a
  continuation per outcome, message (measured, then the game's sampling and, in game 1, the
  reprogramming), output bit. Multi-outcome measurements (in sequence), measurements in other
  bases (between unitaries), discarded outcomes, coins and ancillas (in the finite workspace `E`
  and the initial vector) are expressible.
- **Weaker (scope).** A tree has bounded depth, so only algorithms whose runs have bounded length
  are covered. The note's class of algorithms that halt with probability 1 also contains
  algorithms with unbounded runs; its truncation-and-limit step is not formalised.
- **Weaker (hypothesis form).** The query bound `VAdv.QBound A 0 qh` must hold on every path of
  the tree, including paths of probability zero (and, in `Repro`, points the game never sends);
  the note bounds the queries over all executions of the two games. **Closed** in
  `ReproNote/Exec.lean`: `lem_ghhm_variable_exec`, `lem_repro_exec`, `cor_repro_half_exec` assume
  the bound only over executions (`VAdv.QBoundOn`: calls reached with a non-zero state, sampled
  points of positive probability, in either game, from any initial oracle), proved by pruning
  (dead subtrees replaced by query-free ones); `QBound.toOn` shows the path bound implies it.
  The `_of_le` and `_sharp` variants: execution forms in `ReproNote/ExecMore.lean`
  (`lem_ghhm_variable_sharp_exec`, `lem_repro_of_le_exec`, `lem_repro_sharp_exec`,
  `lem_repro_reads_sharp_exec`), same conclusions.
- **Route.** The note rebuilds every stage with a fixed schedule of real and dummy query slots
  and reruns the proof of `thm:ghhm` with the count of real queries; Lean reruns the overlap
  argument of §8.3 on the tree.
- **Second proof, following the note (`ReproNote/VariablePaper.lean`,
  `lem_ghhm_variable_paper`, the same statement as `lem_ghhm_variable`).** Every stage of the tree
  is rebuilt as a fixed schedule of `N = depth A` rounds (`toFixed`), a record register (`Rec`)
  deciding which query slots hold real queries (exchange of the stage's query registers with `𝖰`)
  and which hold dummy queries; the fixed-schedule adversary is an `Adv` of `def:ghhm`, and
  `D' = GhhmPaper.algD` on it; dummy queries change no table register (`qok_B`), so
  `claim:ghhm-count` holds with the real queries, at most `qh j` by `QBound` (`claim_count_real`);
  `O2H.o2h` applied to `D'` gives the bound. Choices: each stage sends its record with its
  message (`extP` describes the same distributions, so every `p^j_max` is unchanged) and the next
  stage resets the record register, instead of keeping every stage's record as a quantum control;
  `game_fixed`, `msg_fixed` prove that this changes no output or message distribution. `𝖰` starts
  in `|x₀⟩|+⟩` as part of the initial state.
- **Choice (encoding, `def:repro`).** `Repro_b` is the game of `def:ghhm` for `VAdv` with domain
  `X₁ × X₂`, messages `x₂ ∈ X₂`, side information `Unit`, and the uniform distribution on
  `X₁ × {x₂}` (`reproDist`); `Reprogram` returns `x₁`, and the continuation receives the point
  `(x₁, x₂)` (with `x₂` the message it sent). `X₁ × X₂` is used directly (the note's injective
  encoding into `{0,1}^m` is a proof device); `[Nonempty X₂]` is assumed (no call is possible
  otherwise). Every branch makes exactly `R` calls (by typing). The note's convention (an
  algorithm with fewer calls continues with the remaining ones) is **closed** in
  `ReproNote/Complete.lean`: `LAdv` allows the output while calls are left; `LAdv.toVAdv pad`
  makes the remaining calls on a fixed input `pad` and ignores the results; `vProb_toVAdv`
  (same probabilities in both games, for every `P`) and `qBound_toVAdv` (same `QBound`, where at
  an early output all queries of the path count for the calls not made) give `lem_repro_atMost`,
  `lem_repro_of_le_atMost`, `cor_repro_half_atMost`. Narrower: the remaining calls use one fixed
  input (an "arbitrary input" as in the note). Execution form (`ExecMore`): `LAdv.QBoundOn` (an
  early output reached with a non-zero state charges its queries to every call not made),
  `lem_repro_atMost_exec`, `lem_repro_of_le_atMost_exec`, `cor_repro_half_atMost_exec`.
- **Stronger.** `Y` any finite additive commutative group; `R = 0` allowed.
- **Mixed (`lem_repro_of_le`).** The note assumes at most `q` queries in every execution; Lean
  assumes at most `q` queries before every call on every path (does not bound queries after the
  last call, but must hold on zero-probability paths).
- **Stronger (not in the note).** `lem_ghhm_variable_sharp` (`√(2√Σ₀√Σ₁)`) and `lem_repro_sharp`
  (constant `√2` instead of `2`; with `cor:repro-half`'s argument this would give `4` instead of
  `8`).
- **`rem:padding` (`ReproNote/Padding.lean`).** The summations are `Repro.rem_padding`,
  `rem_padding_after`; the rest of the remark is formalised for an explicit model of the
  reduction:
  - **Choice (model).** The signature adversary is `SAdv` (hash queries, at most `s` signing
    queries, each answered with the randomizer and the digest; the signature, a classical function
    of these and the key, is absorbed into the continuation), and the reduction is `Reduction`: a
    read-back gadget run immediately after each genuine call (the note: "after"), a verification
    gadget given the forgery's measured second input `m`, and one input `pad m` for all added
    calls. `reduce` makes the added calls right before the verification, `reduceAfter` after it.
    **Per-call inputs** (the note allows a different input per added call): `Complete.ReductionK`
    with `pad m k` for the `(k+1)`-th added call, and `paddingK_count`, `paddingK_count_after`,
    `paddingK_bound`, `paddingK_bound_after`, `paddingK_order` (hypothesis `pad m k ≠ m`); the
    one-input reduction is the special case (`reduceK_ofReduction`, `padding_order_of_paddingK`).
  - **The count** (`padding_count`, `padding_count_after`, `padding_bound`,
    `padding_bound_after`): at most `q` hash queries and one query per read-back (and per
    verification, for the after order) give `q̂ⱼ ≤ q + j − 1` (resp. `q + j`) and the bounds
    `2√((Rq + R(R∓1)/2)/|X₁|)`. The query hypotheses `SAdv.QLe`, `Frag.QLe` hold on every path
    (weaker than per execution, as above). Execution forms (`ExecMore`): `SAdv.QLeOn` (the
    adversary's budget over the executions of the reduction's run, in either game),
    `padding_count_exec`, `padding_count_after_exec`, `padding_bound_exec`,
    `padding_bound_after_exec`, and the per-call `paddingK_*_exec` (read-back and verification
    bounds from every oracle and state). Strongest form: `Reduction.RunOn` / `RunAfterOn` (and
    `ReductionK.RunOn` / `RunAfterOn`) require the adversary's budget and each read-back's budget
    (at most one query) only at the oracle and state the run reaches right after its genuine call
    (`SAdv.FragsOn`), and, for the after order, the verification's budget only at the state
    reached at the forgery (`VerifyOn`); the before order needs no verification budget (its
    queries precede no call). `padding_count_run`, `padding_count_after_run`, `padding_bound_run`,
    `padding_bound_after_run`, `paddingK_*_run`; both earlier forms imply these hypotheses
    (`runOn_of_qLe`, `runOn_of_exec`, `runAfterOn_of_qLe`, `runAfterOn_of_exec`). The order
    theorems over the run (`ExecMore`): `Reduction.OrderOn` (and for `ReductionK`, `RetReduction`)
    requires `pad m ≠ m` and the verification condition (`VerifiesAtOn`: same output at every
    oracle agreeing with the reached one on `X₁ × {m}`) only for forgery inputs `m` with a
    non-zero projected state, at the oracle and state reached at the output, from every initial
    oracle in the game of the conclusion; `padding_order_run`, `paddingK_order_run`,
    `reads_reduction_order_run`. Weaker still, `StableOn` / `VerifyStableOn` require only that the
    verification's output is unchanged on the oracles the added calls can produce (differing
    only in game 1, only at points whose second input is a padding input of that path), with no
    `pad m ≠ m`: `padding_order_stable`, `paddingK_order_stable`, `reads_reduction_order_stable`.
    The original hypotheses imply `OrderOn`, which implies `StableOn`
    (`orderOn_of_verifiesAt`, `stableOn_of_orderOn`).
  - **The order** (`padding_order`): if `pad m ≠ m` and the verification reads the oracle only
    on `X₁ × {m}` (`Reduction.VerifiesAt`, a semantic condition for every state; a classical
    query at a point with second input `m` satisfies it after a guard measurement of the input's
    second component), both orders give the same output probability, in both experiments.
  - **Without the restriction** (`padding_order_fails`, `padding_order_fails_game0`): an instance
    with `X₂ = Unit`, `Y = ZMod 2` where the added call on the verification's second input changes
    `Pr[Repro₁]` from `1` to `1 − 1/(2|X₁|)` (the point is reprogrammed with probability `1/|X₁|`),
    while `Pr[Repro₀] = 1`. The `1/|X₁|` itself is not a separate statement.
  - The sentence on returned values is Section 6 (§8.5).

### 8.5 Section 6, reads at other inputs (`ReproNote/Reads.lean`, `ReproNote/ReadsCor.lean`)

Formalised against `reads.tex` of 2026-12-08 14:52 (marked RED, being edited); statements
re-audited against the text of 17:44 (no mismatch beyond the entries below).

- **Choice (model).** `Repro_b^ret` (`def:repro-ret`) for program trees `Reads.RAdv` (as
  `Variable.VAdv`; bounded length, §8.4): a call measures the input `msg`, the game samples
  `(x₁, y')`, reprograms in game 1 and returns `(x₁, O_b(x₁, x₂))` after the reprogramming; exactly
  `R` calls by typing.
- **Hypothesis form.** `RAdv.KBound A 0 [] qh` requires `k_j ≤ q̂ⱼ` on every path and for every
  basis state at a call; the note bounds `k_j` over executions. **Closed** in
  `ReproNote/Exec.lean`: `lem_repro_reads_exec`, `cor_reads_distinct_exec`,
  `cor_reads_attempts_exec` assume the count (and distinctness, resp. at most `t` uses per input)
  only over executions (`RAdv.KBoundOn`, `QBeforeOn`, `InputsOKOn`: inputs with a non-zero
  projected state, in either game, from any initial oracle), proved by pruning and by redefining
  each call's input outside the support of the live states; `KBound.toOn` shows the path bound
  implies it.
- **At most `R` calls (`ReproNote/CompleteReads.lean`).** `LRAdv` allows the output while calls
  are left (against `reads.tex` of 20:42); `toRAdv cmp` makes the remaining calls on inputs
  `cmp prev k`, ignores the returned values and keeps the output probability in both games
  (`retProb_toRAdv`). **Narrower:** `cmp` depends only on the inputs of the earlier calls on the
  path, while the note's completing inputs may depend on the whole record (outcomes, randomizers,
  returned values); such a completion is itself an `RAdv`, covered by `Reads.lem_repro_reads`.
  `lem_repro_reads_completed` is `lem:repro-reads` with the note's hypothesis (`q̂ⱼ` bounds `k_j`
  of the completed algorithm, completing calls included), no condition on `|X₂|`. The
  fresh-input part of the halting step (the truncation and the continuation argument for the
  query part are not formalised: bounded trees; the query part is the hypothesis below, implied
  by the note's): `LRAdv.KBound` charges a call not made with the queries of the path only; with fresh
  pairwise distinct completing inputs (`FreshCmp`, which exist when `1 ≤ R ≤ |X₂|`,
  `exists_freshCmp`) it implies the bound for the completed algorithm (`kBound_toRAdv_of_fresh`),
  giving `lem_repro_reads_atMost` under `R ≤ |X₂|`; `exists_not_kBound_toRAdv`: for `|X₂| < R`
  no rule works (pigeonhole), which shows `R ≤ |X₂|` is needed for this step, not for the lemma. The completing calls are made right before the output measurement
  (no query, state unchanged). Execution form (`ExecMore`): `LRAdv.KBoundOn`,
  `kBoundOn_toRAdv_of_fresh`, `lem_repro_reads_completed_exec`, `lem_repro_reads_atMost_exec`.
  `RAdv` embeds with the same
  probabilities and counts (`lem_repro_reads_ofRAdv`).
- **Stronger.** No hypothesis `|X₂| ≥ R` (`lem:repro-reads`, `rem:reads-tight`) or `|X₂| ≥ st`
  (`cor:reads-attempts`): the note uses them only for the completing calls of the truncated
  algorithm, which bounded-length trees do not need. `R = 0` allowed; `Y` any finite additive
  commutative group.
- **Core form (`cor:reads-attempts`).** The note states it for the reduction `B` of
  `cor:reads-distinct` with grouped calls; Lean states the core (`ReadsCor.cor_reads_attempts`,
  `Exec.cor_reads_attempts_exec`) for any `RAdv` meeting the hypotheses below, which `B` meets;
  there is no reduction-level version (`ReadsPadding.lean` covers `cor:reads-distinct` only).
- **Stronger (`cor:reads-attempts`).** The hypothesis is "every input is used by at most `t` calls"
  (on every path), weaker than the note's groups (at most `s` groups of at most `t` calls with the
  same input, distinct inputs across groups); the count `k_j ≤ q + min(t − 1, j − 1)` and the sum
  `s t q + (2s − 1) t (t − 1)/2` (for `R = s t`, `s ≥ 1`) are as in the note.
- **Stronger (not in the note).** `lem_repro_reads_sharp`: constant `√2` instead of `2`.
- **Route.** The note runs the games `G₀`–`G₃` of `thm:ghhm` with return queries
  (`def:ghhm-ret`) and the O2H lemma, with the count `claim:reads-count`. Lean reruns the overlap
  argument of §8.4 with that count: non-zero Fourier table entries outside the points of earlier
  calls are at most the queries; a returned value is a read of the table at the point of the call.
- **Second proof, following the note (`ReproNote/ReadsPaper.lean`, `lem_repro_reads_paper`, the
  same statement as `lem_repro_reads`, checked by an `example` at the end of the file).** The
  calls are encoded as an adversary of `def:ghhm` (`enc`, `encoding`) whose stages start with the
  return query at the sampled point (`retQ`: copy `v`, query into `𝖸''`, uncompute;
  `return_query`); `D` is `GhhmPaper.algD` on the fixed schedule of `VariablePaper` (`algDR`,
  `hiding_DR`, games `G0_ret`–`G3_ret`); `claim:reads-count` is `claim_reads_count` (invariant
  `JJ`: a query of `A` adds at most one table entry outside `U_j`, the return query adds none);
  the union bound split at `U_j` is `card_split`, giving `eq_reads_target` and `oneWay_DR_le`;
  `O2H.o2h` gives the bound. No overlap machinery is used. Choices (route): the `i`-th return
  query runs in the first query slots of stage `A_i` (after `D`'s `i`-th `W` query and the
  emptying of `𝖱`, before `A_i`'s first operation) instead of as a separate step of `D`; one
  register `𝖸''` is reused, measured by a cascade of binary measurements whose outcomes go into
  the record, then reset, instead of a fresh `𝖸''_i` per call; `G^{ghhm,ret}_b` is `G^{ghhm}_b`
  for the encoded adversary; the note's paragraph on the distribution of the record (via
  `lem:fourier`) is not needed, since `KBound` holds on every path; halting and completing calls
  are not needed (bounded trees, exactly `R` calls; §8.4). `Nonempty X₂` is derived from
  `normSq init = 1` inside the proof.
- **`cor:reads-distinct`.** `ReadsCor.cor_reads_distinct` states the core (at most `q` queries
  before every call and pairwise distinct inputs give `k_j ≤ q` and the bounds with `R q`).
  The reduction layer is `ReproNote/ReadsPadding.lean`: the signature adversary `Padding.SAdv` run
  in `Repro^ret` with returned digests (no read-back), added calls on inputs `pad m prev k`
  (freshness required only for the lists of earlier inputs that occur), the count and bound
  (`reads_reduction_count`, `reads_reduction_bound`), the existence of such inputs when
  `|X₂| ≥ R + 1` (`exists_pad`), and the order of the added calls (`reads_reduction_order`, with
  `RetReduction.VerifiesAt` as in §8.4). The hypotheses on the adversary (`SAdv.QLe`,
  `SignDistinct`) are on every path; execution forms (`ExecMore`: `SAdv.QLeOnRet`,
  `SignDistinctOn`, `reads_reduction_count_exec`, `reads_reduction_bound_exec`), not for
  `reduceRetAfter`. An earlier draft of the freshness hypothesis quantified over
  all lists and was unsatisfiable (found by the statement audit, fixed before the proof).
- **"`lem:repro-reads` does not imply `lem:repro`."** `toRet_prob`: an algorithm of `Repro_b` run
  in `Repro_b^ret`, ignoring the returned values, has the same output probabilities;
  `toRet_kBound`: its count is at most `q̂ⱼ + j − 1`; `toRet_not_kBound`: two calls on one input
  and no query meet the query bound `0` but not the count bound `0`.
- **`rem:reads-tight`.** Formalised: the algorithm `collide`, its count `k_j = j − 1`, the three
  probabilities, the two inequalities for `N₁ (p₀ − 2p₁)/8` (true for all `R`, no hypothesis
  `R ≤ |X₁|` needed: `P(N, R) = 0` for `R > N`), and the numbers for `2¹²⁸`, `2²⁵⁶`,
  `R ∈ {2, 2⁴, 2⁸}`, and "every `S` for which the additive bound holds for this algorithm
  satisfies `S ≥ R(R−1)/16 (1 − R(R−1)/(4|X₁|) − 2|X₁|/|Y|)`" (`tight_any_S`). Not formalised: the
  `e = 1` sentence (in `ReproNote/Remarks.lean`, §8.6).
- The paragraph after `cor:reads-attempts`, `rem:reads-limits` and the `e = 1` sentence of
  `rem:reads-tight` are in `ReproNote/Remarks.lean` (§8.6). **Stale:** the paragraph after
  `cor:reads-attempts` and `rem:reads-limits` are no longer in the note (`reads.tex` of 20:37 and
  later; they survive only in `reads-classical.tex`, which `main.tex` does not input). The Lean
  theorems formalising them (`Remarks.attempts_*`, `kBound_same_input`; `RemarksMore.
  same_input_attains`, `attempts_attain`, `attempts_attain_prog`, `attempts_single_lt`,
  `attempts_fixed`) remain true but support no claim of the current note. `attempts_fixed` was a
  formalisation choice with no sentence of its own even in the old text.

### 8.6 The remaining remarks, `rem:o2h-tight` in full, and Section 7

**`ReproNote/Remarks.lean`.** The constants of Table `tab:compare` (from the form with `e = 1/2`),
`rem:o2h-compare`, the comparison with [GHHM21] after `cor:ghhm-pointwise` (the iff with
`r(1 + u/2)² > 4`, the factor `√r/2` for `r ≥ 4`, the case `1 ≤ r ≤ 3`), the hop chain and the
comparison of the two forms after `cor:repro-half`, the `e = 1` sentence of `rem:reads-tight`,
the arithmetic after `cor:reads-attempts`, and the count of `rem:reads-limits`.
- **Scope, closed in `ReproNote/RemarksMore.lean`.** `hop_chain` is the special case with additive
  hops and one halving hop; the sentence on arbitrary increasing functions is `hop_of_sandwich`,
  `hop_chain_mono` (and `hop_chain_of_mono` recovers `hop_chain` without `tᵢ ≥ 0`). The `e = 1`
  sentence: the charge is non-zero (`tight_e_one_pos`, for `2 ≤ R ≤ |Y|`) and at least
  `R²(R−1)²/(16|X₁|)·(1 − R(R−1)/(4|X₁|))²·(1 − R(R−1)/(2|Y|))²` (`tight_e_one_ge`), with the upper
  bound `tight_e_one_le`. `kBound_same_input` is attained when all inputs coincide
  (`same_input_attains`). After `cor:reads-attempts` (an informal paragraph; reading: an
  execution is `s` consecutive groups of calls on one input each, then added calls on fresh
  inputs, as the straight-line program `line`): every index attains `min(t − 1, j − 1)` in some
  execution (`attempts_attain`, `attempts_attain_prog`), a single execution stays below the sum
  for `s, t ≥ 2` (`attempts_single_lt`), and the first call of the second group has `k = q`
  (`attempts_fixed`).
- **Imprecisions in the note (minor).** "For `r ≤ 3` the bound of [GHHM21] is the smaller one":
  for `r = 0` both bounds are `0` (Lean assumes `1 ≤ r`). In `rem:o2h-tight`, "for every `s < 1/2`"
  fails at `s = 0` (both sides `0`; Lean assumes `0 < s`).

**`ReproNote/Tight.lean`.** `rem:o2h-tight` for the whole family `a|0⟩ − a|1⟩ + c|2⟩`
(`2a² + c² = 1`, `s = 2a²`): `ω₀ = ω₁ = s`, `⟨Ψ₀, Ψ₁⟩ = 1 − 2s`, every projective measurement has
advantage at most `2√(s(1 − s))` (`pure_helstrom`, the pure-state Helstrom bound, for projective
measurements on the finite register; the workspace is trivial), the Helstrom projector attains it
(`fam_adv_opt`, stated for `a, c ≥ 0`; the value is the same for all signs), it exceeds
`√(q(ω₀ + ω₁))` for `0 < s < 1/2`, and the bound `2√s` of `thm:o2h` is tight up to `√(1 − s)`.

**`ReproNote/Sets.lean`, Section 7.** The theorems of Sections 2–6 are stated for any finite
domain and any finite additive commutative group `Y` (`rem:abelian`); `lem_repro_zmod` is the
instance `ℤ_N` (`N ≥ 1`, the note says `N ≥ 2`).
- **Bit strings.** For `Y = Fin n → ZMod 2`: the addition is the XOR, `a ↦ χ_a = (−1)^{a·(·)}` is
  a bijective homomorphism onto the characters, every character is its own inverse, and
  `Quantum.fourierMatrix` is the Hadamard transform. This establishes, ingredient by ingredient,
  that the Fourier picture of §8.2 (table registers labelled by characters, `Fᴴ ∘ FPO ∘ F`) is the
  note's `Hd ∘ FPO ∘ Hd` with `y_x ↦ y_x ⊕ y` after the relabelling; no single operator-level
  theorem states it.
- **Choice (encoding).** `abelian_reversal` (`eq:abelian-reversal`) is stated in dual-group labels:
  `Φ|χ⟩ ⊗ Φ|ξ⟩ ↦ Φ|χ⟩ ⊗ Φ|ξ χ⁻¹⟩`, the note's `Φ|a⟩ ⊗ Φ|b − a⟩` under `a ↦ χ_a`.
- **Scope.** The two-query simulations between the addition oracle on `ℤ_N` and the XOR oracle on
  a bit encoding (`add_by_xor`, `xor_by_add`) are stated as computations on basis states with the
  fresh register at `0`; `RemarksMore` states that each step is a basis permutation, the
  simulation is unitary (`addByXor_unitary`, `xorByAdd_unitary`), and it agrees with the target
  oracle on every state with the fresh register at `0` (`addByXor_mulVec`, `xorByAdd_mulVec`). `thm_ghhm_min_entropy` is the pointwise form `2√(r q₀ 2^{−k})` with the min-entropy
  bound for every message; the sharper `2√(∑ⱼ q̂ⱼ 2^{−k})` follows from `thm_ghhm` directly.

