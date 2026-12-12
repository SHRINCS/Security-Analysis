# Multi-target SM-DSPR in the ideal model

This note addresses §7, p. 86 of the [SHRINCS security analysis](https://github.com/SHRINCS/Security-Analysis/blob/1507370cb408d53e527c4411de88079adf7f2972/SHRINCS-Security-Analysis.pdf). Section 7 cites Bernstein and Hülsing [BH19] for the single-target case. Here we hide second preimages for all targets at once. The bias toward the trivial guess in this comparison game lets us bound the advantage by the **squared** distance between the two final states.

## Claim

Use Definition 4.10, optionally with the collection oracle of Definition 4.12. Assume the independent random functions of Lemma 4.1. Let $N=|\mathcal M|=|\mathcal N|\ge64$ for the challenged member and $K=|\mathcal P|\ge N$. In the application $K=N=2^{128}$.

The tables and the uniform hidden parameter $P$ are independent of each other and of the player's initial state. The first-stage interfaces are classical. Each accepted challenge uses a fresh tweak, and challenge and collection tweaks are disjoint in both orders. The player receives $P$ at the classical stage transition and loses both interfaces. Let $q$ cap direct evaluations across both stages, at arbitrary parameters and across all members, on every execution. Use Remarks C.1–C.2 for quantum queries.

For any permitted number of targets, the SM-DSPR advantage is at most $(q+1)/N$ classically and $16q^2/N$ quantumly. Both bounds imply the corresponding entries in Table 6.

## Payoff and classical bound

Write $(T_j,m_j,y_j)$ for challenge $j$ with its response. Let $U_j$ mean that $m_j$ is the unique preimage of $y_j$ at $(P,T_j)$. Definition 4.10 uses the same selected index $j$ for success and the baseline. The scores cancel when $b=1$, so the advantage is $\max(0,\mathbb E D)$ for

$$
D=\mathbf 1_{\{b=0\}}(2\mathbf 1_{U_j}-1).
$$

Fix a classical transcript, the player's coins and $P$. At the selected parameter and tweak, at most $d\le q+1$ distinct inputs of the challenged member have been read, including the challenge itself. A second preimage already seen rules out $U_j$. Otherwise the unread entries are still independent uniforms, even for this choice of $j$. With $x=(N-d)/N\in[0,1]$,

$$
\Pr[U_j\mid\text{transcript, coins},P]
\le (1-1/N)^{N-d}\le e^{-x}\le 1/(1+x)\le 1-x/2.
$$

Thus the conditional expected payoff is at most $d/N$. In fact the advantage is zero for $q\le N/4$, since then $x\ge47/64$ and $e^{-x}<1/2$.

## Quantum bound

### One comparison for all targets

Sample a full random collection $R$ and an independent random row $g$ containing all members at one parameter. Both games answer the classical interfaces from $g$. The real direct oracle uses $g$ at $P$ and $R$ elsewhere throughout.

The reference direct oracle uses $R$ everywhere before disclosure. At disclosure, for every accepted challenge $(T_j,m_j,y_j)$, consider all entries of the challenged member at $(P,T_j,x)$ with $x\ne m_j$. Flag an entry if its value in $g$ equals $y_j$. Replace each flagged value by an independent uniform value other than $y_j$, keeping all other entries. Use this modified row at $P$ and $R$ elsewhere for all later direct queries. **Score both games using the original row** $g$.

Fix $P,R$ and the reference history of classical calls and replies at disclosure. No alternative entry has been read from $g$. The two-way reservation excludes collection reads there, and earlier direct queries saw only $R$. Varying these entries leaves the history and reference state unchanged. They remain independent uniforms.

For either value of an entry's flag, its modified value is uniform outside $\{y_j\}$. The alternatives for distinct challenges are disjoint, even when their outputs coincide. Hence, conditional also on the modified row, the flags are independent Bernoulli variables of mean $1/N$. Here we do not condition on the original alternatives or the private replacement coins. The subsequent reference computation has access only to the modified oracle and its state at disclosure. Even its decision to output $b=0$ and its choice of $j$ reveal nothing further about the flags. Thus, writing $B$ for a valid output with $b=0$,

$$
\Pr_{\rm ref}[B\cap U_j]=(1-1/N)^{N-1}\Pr_{\rm ref}[B]
\le \tfrac38\Pr_{\rm ref}[B],
$$

since $(1-1/N)^{N-1}\le e^{-63/64}<3/8$.

### Distance

First truncate at finite time, assigning zero payoff to unfinished or over-budget branches. Pad unused direct query slots with identities. Purify measurements, keeping inaccessible copies of classical histories. Put the common random samples in orthogonal registers with square-root probability amplitudes. Replacement coins can be sampled in advance for every coordinate and possible challenge value. Between direct queries the games use the same isometries controlled by the recorded histories.

Just before a direct query in the reference game, let $w_1,w_2$ be the squared norms of active branches before and after disclosure, respectively. Their sum is at most one.

* On pre-disclosure branches the reference computation is independent of $P$. Their expected query weight at $P$ is $w_1/K$, even when other branches have reached disclosure.
* After disclosure, given the reference data above, the query state is independent of the flags. Summing over orthogonal addresses gives expected weight at most $w_2/N$ on flagged entries.

Thus the weight where answers can differ is at most $1/N$ in the joint state. XOR queries preserve addresses and the difference of two unitaries has norm at most two. Each query therefore contributes at most $2/\sqrt N$ in norm. Telescoping with reference prefixes and real suffixes gives final states $\psi$ (real) and $\phi$ (reference) with $\|\psi-\phi\|\le 2q/\sqrt N$.

### Using the reference bias

Project both states onto $B\cap U_j$ and $B\setminus U_j$, denoting the components by subscripts $+$ and $-$, respectively. Using the original row for both scores gives common projectors. We have $\mathbb E_{\rm real}D=\|\psi_+\|^2-\|\psi_-\|^2$. The reference bound gives $5\|\phi_+\|^2\le3\|\phi_-\|^2$. Completing squares yields

$$
\begin{aligned}
4\sum_{\sigma\in\{+,-\}}\|\psi_\sigma-\phi_\sigma\|^2
 -\mathbb E_{\rm real}D
&=\tfrac13\|3\psi_+-4\phi_+\|^2
 +\tfrac15\|5\psi_--4\phi_-\|^2\\
&\quad+\tfrac45\|\phi_-\|^2-\tfrac43\|\phi_+\|^2\ge0 .
\end{aligned}
$$

By orthogonality the advantage is at most $4\|\psi-\phi\|^2\le16q^2/N$. The bound holds uniformly in the cutoff. The real computation halts almost surely and the payoff is bounded, so the result follows by taking the cutoff to infinity.

## Lean checks

Run `lean SM_DSPR.lean` with Lean 4.36.0 and its standard library. [The companion file](./SM_DSPR.lean) checks the classical payoff from the unread-entry estimate. In a finite model it proves the adaptive selection identity, the flagged query weight for a table-dependent choice, and the $3/8$ bound. The model labels nonmatching outputs separately for each target using the same $N-1$ labels.

`SMDSPR.quantumBound` derives the final inequality assuming the reference probabilities equal the finite sums and the stated distance and projection estimates hold. The oracle arguments establishing these hypotheses, the classical transcript estimate and the cutoff limit remain informal.
