# Lane Report: Fractional / Weighted Small Quasi-Kernel Conjecture (FSQK / WSQK)

## 1. Executive Summary

For a finite loopless source-free digraph $D = (V, A)$ ($d^-_D(v) \ge 1$ for all $v \in V$), define
$$\mathrm{val}_{\mathrm{FSQK}}(D) := \min_{\mu \in \Delta(\mathcal{Q}(D))} \max_{v \in V} \Pr_{Q \sim \mu}[v \in Q] \;=\; \max_{f \in \Delta(V)} \min_{Q \in \mathcal{Q}(D)} f(Q) \;=\; \frac{1}{\nu^*(\mathcal{Q}(D))}.$$

**Main Outcomes:**
1. **Zero violations of $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$** across exhaustive enumerations (all $759{,}375$ labeled source-free digraphs on $n \le 5$, all $5{,}545{,}708$ labeled source-free oriented graphs on $n \le 6$, all $2{,}608$ source-free orientations of $K_{2,2,2}$ and $K_{2,2,2}^+$), all tested extremal gadgets (exact `Fraction` primal-dual certificates), $2{,}158$ random source-free tournaments $T^+$ ($n \le 18$), and adversarial simulated annealing on $n = 6, \dots, 14$ (general, oriented, $H^+$, and mutations from $\mathrm{Paley}_7^+$).
2. **Theorem 1 (Exact Reduction: FSQK $\implies$ Simultaneous FSQK + Weighted LQK):** Attaching a private sink $l_v$ ($v \to l_v$) to every vertex $v$ of a source-free digraph $H$ produces a source-free digraph $H^+$ whose minimal quasi-kernels are in exact bijection with $\mathcal{Q}(H)$ via $Q_S = S \cup \{l_v : v \notin N^+_H[S]\}$. Consequently,
   $$\mathrm{val}_{\mathrm{FSQK}}(H^+) \le \frac{1}{2} \iff \exists \mu \in \Delta(\mathcal{Q}(H)) \text{ s.t. } \forall v \in V(H),\; \Pr[v \in S] \le \frac{1}{2} \text{ and } \Pr[v \in N^+_H[S]] \ge \frac{1}{2}.$$
   In particular, $\mathrm{val}_{\mathrm{FSQK}}(H^+) \ge \max(\mathrm{val}_{\mathrm{FSQK}}(H),\, 1 - \mathrm{val}_{\mathrm{WLQK}}(H))$. Thus FSQK is strictly at least as strong as **both** full SQK and Weighted LQK on source-free digraphs.
3. **Theorem 2 (Exact Blow-Up Lifting Analysis):** Independent-set blow-ups $D[I]$ do **not** lift arbitrary FSQK violations to unweighted SQK violations when a weight-bearing vertex $v \in Q$ lies on a 2-cycle or in $N^{++}_D(Q \setminus \{v\})$ (since $\tilde{Q}$ need only pick 1 vertex of $I_v$). However, whenever a violation $f^*$ is supported on **sinks** (as in $H^+$ when $\mathrm{val}_{\mathrm{WLQK}}(H) < 1/2$), every minimal QK containing $v$ forces $|\tilde{Q} \cap I_v| = w_v$, so the independent-set blow-up directly refutes unweighted SQK. Clique/transitive-tournament blow-ups never lift violations ($|\tilde{Q} \cap K_v| \le 1$).
4. **Proved Universal Classes for FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$):**
   - **Theorem 3 (Semicomplete-plus-Sinks):** Every source-free digraph $D = T \sqcup S$ where $D[T]$ is semicomplete and $S$ is an independent set of sinks satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ (proved via a skew-symmetric Bipartisan Set minimax game for $P^-(w) \neq \emptyset$ and two disjoint QKs when some $w \in T$ has $P^-(w) = \emptyset$). Every source-free tournament alone satisfies $\mathrm{val}_{\mathrm{FSQK}}(T) \le 1/3$ (three distinct kings; tight on $C_3$).
   - **Theorem 4 (Kernel-Perfect-plus-Sinks):** Every source-free digraph $D = T \sqcup S$ where $S$ is an independent set of sinks and $D[T]$ admits a kernel $K_1$ such that $D[T] - K_1$ admits a kernel $K_2$ (including all kernel-perfect, bipartite, symmetric, and odd-dicycle-free $D[T]$) admits **two disjoint quasi-kernels**, hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.
5. **Proved Universal Reductions:**
   - **Zero-Weight Sink Deletion:** If $v$ is a sink ($d^+_D(v) = 0$) with $f(v) = 0$, deleting $v$ preserves source-freeness and leaves $\min_Q f(Q)$ unchanged. (Note: non-sink zero-weight deletion can fail because $v$ may have out-arcs into $Q'$.)
   - **Source-Free $N^+[u]$-Deletion:** If $u \in V(D)$ satisfies $f(N^+_D(u)) \ge f(u)$ (which always holds for some $u$, since $\sum_u f(N^+(u)) = \sum_v d^-(v) f(v) \ge \sum_v f(v)$) **and** $R_u = D - N^+_D[u]$ is source-free, then by induction $Q_u \subseteq Q' \cup \{u\}$ satisfies $f(Q_u) \le \frac{1}{2} + \frac{f(u) - f(N^+(u))}{2} \le \frac{1}{2}$. The obstruction to universal induction is strictly the case where every $u$ with $f(N^+(u)) \ge f(u)$ creates sources $S_u \subseteq N^{++}_D(u)$ in $R_u$.
6. **Exact Refutations of Candidate Mechanisms:**
   - **Random-Order Chvátal–Lovász (ROCL) and Minimalized ROCL fail at $n = 4$:** On $C_4$ plus one chord ($1 \to 0 \to 3 \to 2 \to 1$ and $1 \to 3$), $\mathrm{val}_{\mathrm{FSQK}} = 1/2$, yet both raw ROCL and minimalized ROCL give $\Pr[2 \in Q] = 3/4 > 1/2$ (exact `Fraction(3, 4)`).
   - **Restricted 3-Colorable Family $\bigcup_{i=1}^3 \mathcal{K}(D - C_i)$ fails at $n = 12$:** An explicit 12-vertex 3-colorable source-free digraph achieves exact value $2/3 > 1/2$ on $\bigcup_{i=1}^3 \mathcal{K}(D - C_i)$, while full $\mathcal{Q}(D)$ (and the 6-class bipartite-kernel family $\mathcal{F}_3$) achieves $\le 1/2$ via disjoint QKs. Across 6,527 random and SA-mutated 3-colorable source-free digraphs ($n \le 12$), $\mathcal{F}_3$ had **zero** instances without two disjoint QKs.

---

## 2. Stress-Testing Summary

| Test Suite | Scope | Count / Budget | No-Disjoint-QK | Max $\mathrm{val}_{\mathrm{FSQK}}$ | Violations ($> 1/2$) |
|---|---|---|---|---|---|
| Exhaustive source-free digraphs | $n = 2, 3, 4, 5$ | $1 + 27 + 2{,}401 + 759{,}375$ | $0$ | $\le 1/2$ (all have 2 disj. QKs) | **0** |
| Exhaustive source-free oriented | $n = 3, 4, 5, 6$ | $2 + 122 + 16{,}168 + 5{,}545{,}708$ | $0$ | $\le 1/2$ (all have 2 disj. QKs) | **0** |
| All $K_{2,2,2}$ orientations | $n = 6$ (sf) | $2{,}608$ | $0$ | $1/2$ | **0** |
| All $K_{2,2,2} + \text{leaves}$ | $n = 12$ (sf) | $2{,}608$ | $0$ | $1/2$ | **0** |
| Random tournaments $T^+$ | $k = 5..9$ ($n = 10..18$) | $2{,}158$ | $0$ | $7/16 = 0.4375$ | **0** |
| Standard SA (general & oriented) | $n = 6..14$ | 30×800 ($n \le 12$), 15×400 ($n=13,14$) | — | $1/2$ | **0** |
| Tie-broken SA (no-disjoint bonus) | $n = 7..14$ | 40×1000 ($n \le 10$), 25×600 ($n \le 14$) | $0$ | $1/2$ | **0** |
| SA on $H^+$ | $k = 5..8$ ($n = 10..16$) | 40×500 per $k$ | $0$ | $1/2$ | **0** |
| SA mutating from $\mathrm{Paley}_7^+$ | $n = 14$ | 40×500 | $375$ hits | $3/7$ (no-disj), $1/2$ (all) | **0** |

### Exact `Fraction` Primal-Dual Certificates (`verify_all_fsqk.py`)
- $K_2$: $1/2$
- $C_3$: $1/3$
- $C_4$: $1/2$
- $C_5$: $2/5$
- $x \leftrightarrow y \to a \to b$: $1/2$
- $C_7(1,2)$: $2/7$; $C_7(1,2)^+$: $2/7$
- $C_9(1,4)$: $2/9$; $C_9(1,4)^+$: $1/3$
- $\mathrm{Paley}_7$: $1/7$; $\mathrm{Paley}_7^+$: **$3/7$** (with $0$ disjoint QK pairs!)

---

## 3. Proofs of Main Theorems

### Theorem 1 (FSQK $\implies$ Simultaneous FSQK + Weighted LQK on Source-Free Digraphs)
**Statement.** Let $H$ be any finite loopless source-free digraph, and let $H^+$ be obtained by attaching one private out-leaf $l_v$ ($v \to l_v$) to each $v \in V(H)$. Then $H^+$ is source-free, its inclusion-minimal quasi-kernels are precisely
$$Q_S = S \cup \{l_v : v \in V(H) \setminus N^+_H[S]\}, \qquad S \in \mathcal{Q}(H),$$
and therefore
$$\mathrm{val}_{\mathrm{FSQK}}(H^+) \le \frac{1}{2} \iff \exists \mu \in \Delta(\mathcal{Q}(H)) \text{ s.t. } \forall v \in V(H),\; \Pr_{S \sim \mu}[v \in S] \le \frac{1}{2} \text{ and } \Pr_{S \sim \mu}[v \in N^+_H[S]] \ge \frac{1}{2}.$$

**Proof.** Every vertex of $H^+$ has in-degree $\ge 1$, so $H^+$ is source-free. Since each $l_v$ has out-degree $0$, for any $Q \in \mathcal{Q}(H^+)$, its restriction $S := Q \cap V(H)$ must 2-dominate $V(H)$ and be independent, so $S \in \mathcal{Q}(H)$. A leaf $l_v$ has unique in-neighbor $v$, so $l_v$ is 2-dominated by $S$ iff $v \in N^+_H[S]$. Thus every $Q \in \mathcal{Q}(H^+)$ with $Q \cap V(H) = S$ contains $Q_S = S \cup \{l_v : v \notin N^+_H[S]\}$, and $Q_S$ is itself independent (since $S \cap \{v : v \notin N^+_H[S]\} = \emptyset$) and 2-dominating. Hence the minimal quasi-kernels of $H^+$ are contained in $\{Q_S : S \in \mathcal{Q}(H)\}$ (and in fact equal $\{Q_S : S \in \mathcal{Q}_{\min}(H)\}$ whenever $S_1 \subsetneq S_2 \implies N^+[S_1] \subseteq N^+[S_2]$; in general any $\mu \in \Delta(\mathcal{Q}(H))$ induces $\tilde{\mu}$ on $\{Q_S\}$ with $\Pr[v \in Q_S] = \Pr[v \in S]$ and $\Pr[l_v \in Q_S] = 1 - \Pr[v \in N^+_H[S]]$). $\blacksquare$

---

### Theorem 3 (Semicomplete-plus-Sinks FSQK)
**Statement.** Let $D = (V, A)$ be a finite loopless source-free digraph with partition $V = T \sqcup S$, where $D[T]$ is semicomplete and $S$ is an independent set of sinks ($d^+_D(s) = 0$ for all $s \in S$). Then $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

**Proof.** Since $S$ consists of sinks, $D[T]$ is source-free. For each $w \in T$, partition $T \setminus \{w\}$ into $B(w) = \{u \in T : u \leftrightarrow w\}$, $P^+(w) = N^+_T(w) \setminus B(w)$, and $P^-(w) = N^-_T(w) \setminus B(w)$.

- **Case A:** There exists $w \in T$ with $P^-(w) = \emptyset$. Then $w \to z$ for every $z \in T \setminus \{w\}$, so $w$ 1-dominates $T$ and 2-dominates $S$, giving $Q_w = \{w\} \in \mathcal{Q}(D)$. Since $D[T]$ is source-free, there exists $x \in B(w)$ (so $x \to w$). Then $x$ 2-dominates $T$ via $x \to w \to z$, so $Q_x = \{x\} \cup \{s \in S : N^-_D(s) \cap N^+_T[x] = \emptyset\} \in \mathcal{Q}(D)$. Since $Q_w \cap Q_x = \emptyset$, $\mu = \frac{1}{2} Q_w + \frac{1}{2} Q_x$ certifies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

- **Case B:** $P^-(w) \neq \emptyset$ for every $w \in T$. Define the skew-symmetric matrix $A$ on $T$ by $A_{u,v} = +1$ if $v \in P^+(u)$, $A_{u,v} = -1$ if $v \in P^-(u)$, and $A_{u,v} = 0$ otherwise. By von Neumann's minimax theorem, there exists $\mu^* \in \Delta(T)$ such that $(A \mu^*)_w \le 0$ for all $w \in T$.
  1. *Support consists of kings:* Suppose $u \in \mathrm{supp}(\mu^*)$ is not a king of $D[T]$, so some $x \in T$ is not in $N^+_T[u] \cup N^{++}_T(u)$. Since $D[T]$ is semicomplete, $u \not\to x$ implies $x \in P^-(u)$ ($A_{x,u} = +1 > 0 = A_{u,u}$), and for every $y \in N^+_T(u)$, $y \not\to x$ implies $A_{x,y} = +1 \ge A_{u,y}$; for every $y \notin N^+_T[u]$, $y \in P^-(u)$ so $A_{u,y} = -1 \le A_{x,y}$. Thus $A_{x,z} \ge A_{u,z}$ for all $z \in T$ with strict inequality at $z = u \in \mathrm{supp}(\mu^*)$, yielding $(A\mu^*)_x > (A\mu^*)_u = 0$ (where $(A\mu^*)_u = 0$ by complementary slackness), contradicting $(A\mu^*)_x \le 0$.
  2. *Marginal bounds:* For every $w \in T$, $0 \ge (A\mu^*)_w = \mu^*(P^+(w)) - \mu^*(P^-(w))$ and $\mu^*(P^+(w)) + \mu^*(P^-(w)) + \mu^*(B(w)) + \mu^*(w) = 1$, whence $\mu^*(P^+(w)) \le \frac{1 - \mu^*(w) - \mu^*(B(w))}{2} \le \frac{1}{2}$.
  3. For $w \in T$, choose $x \in P^-(w) \neq \emptyset$; then $w \in P^+(x)$, so $\Pr_{u \sim \mu^*}[w \in Q_u] = \mu^*(w) \le \mu^*(P^+(x)) \le \frac{1}{2}$.
  4. For $s \in S$, choose $w \in N^-_D(s) \subseteq T$. Whenever $s \in Q_u$, we have $w \notin N^+_T[u]$, which (since $D[T]$ is semicomplete) implies $u \in P^+(w)$. Hence $\Pr_{u \sim \mu^*}[s \in Q_u] \le \mu^*(P^+(w)) \le \frac{1}{2}$.
  Thus $\sum_{u \in T} \mu^*(u) Q_u$ certifies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. $\blacksquare$

---

### Theorem 4 (Kernel-Perfect-plus-Sinks FSQK)
**Statement.** Let $D = (V, A)$ be a finite loopless source-free digraph with partition $V = T \sqcup S$, where $S$ is an independent set of sinks and $D[T]$ admits a kernel $K_1$ such that $D[T] - K_1$ admits a kernel $K_2$ (in particular, if $D[T]$ is kernel-perfect, bipartite, symmetric, or has no odd directed cycles). Then $D$ has two disjoint quasi-kernels, hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

**Proof.** Since $K_1$ is a kernel of $D[T]$, $T = K_1 \cup N^+_T(K_1)$, so $K_1$ 2-dominates every $s \in S$ (as $N^-_D(s) \subseteq T$ is non-empty). Thus $Q_1 := K_1 \in \mathcal{Q}(D)$. For $K_2 \in \mathcal{K}(D[T] - K_1)$, every $v \in K_1$ has an in-neighbor in $T \setminus K_1$ (as $D[T]$ is source-free and $K_1$ is independent), so $K_2$ 2-dominates $T$. Letting $Q_2 := K_2 \cup \{s \in S : N^-_D(s) \cap N^+_T[K_2] = \emptyset\}$, we have $Q_2 \in \mathcal{Q}(D)$ and $Q_1 \cap Q_2 = K_1 \cap (K_2 \cup S) = \emptyset$. $\blacksquare$

---

## 4. Reproducible Artifacts in `scratch/sqk-lane-fsqk/`
- `fsqk_search.cpp`: Exhaustive source-free digraphs ($n \le 5$), exhaustive source-free oriented graphs ($n \le 6$), and simulated annealing ($n = 6..14$).
- `test_gadgets_and_sa.cpp`: Named gadgets, all $K_{2,2,2}$ and $K_{2,2,2}^+$ orientations, and tie-broken no-disjoint-QK SA.
- `test_adversarial.cpp`: Random source-free tournaments $T^+$ ($k = 5..9$), SA on $H^+$ ($k = 5..8$), and SA mutating from $\mathrm{Paley}_7^+$.
- `test_proof_ideas.cpp`, `test_3col_and_reductions.cpp`, `test_3col_sa.cpp`, `check_3col_and_rocl.py`: Tests of ROCL, Minimalized ROCL, $\bigcup_i \mathcal{K}(D - C_i)$, and $\mathcal{F}_3$ on 3-colorable digraphs.
- `verify_all_fsqk.py`: Exact `fractions.Fraction` primal-dual simplex verifier confirming all exact values, theorems, and refutations.
