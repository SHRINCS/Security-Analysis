# One collection comparison for the full scheme

For the fixed sizes in [Table 5](./SHRINCS-Security-Analysis.pdf), assume the ideal collection of Lemma 4.1 and retain the other hypotheses. The following argument avoids Conjecture 4.1 in §4.8.

**After Claim 4.12**, apply Lemma C.9 with an empty first-stage interface $\Sigma$. Sample the uniform seed $P$ privately. Run only the structure chooser in stage one. At key generation replace the entire collection at $P$ by a fresh independent table. Keep this table in every later game and preserve all other entries and independent oracles across the transition. With at most $\xi$ direct evaluations before key generation and $N=|\mathcal P|$, the cost is at most $\Delta=\xi/N$ classically or $2\xi/\sqrt N$ quantumly.

**For the collection terms of Claims 4.15–4.16**, simulate the chooser using a local random collection. Before learning $P$, build both trees by relaying challenges and sampling consistent answers at disjoint auxiliary tweaks. After learning $P$, reuse the local collection away from $P$ and preserve the auxiliary answers at $P$ as in Appendix D.2, Steps 2–3 (Remark C.2 for quantum queries). Thus each standalone reduction makes zero first-stage direct queries and at most $\xi+V$ later ones.

**In Claim 6.3**, the new cost precedes Claim 4.14, so Eq. (8) leaves it undoubled. The first-stage $|\mathcal P|$ terms removed from §6.6 total $(9+16)\Delta$ before doubling. Hence the existing full-scheme bounds still cover this cost.
