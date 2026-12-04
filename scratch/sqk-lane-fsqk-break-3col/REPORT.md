# FSQK & Simultaneous FSQK+WLQK on Generalized Break, 3-Colorable, and $\alpha(D) \le 2$ Digraphs

All scripts, proofs, and exact `Fraction` verifications live in `scratch/sqk-lane-fsqk-break-3col/`. No Lean files or tracked repository files were edited.

---

## 1. Proved Theorems

### Theorem A (Two Disjoint Quasi-Kernels and $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ for All $\alpha(D) \le 2$)
**Statement.** Every finite source-free digraph $D = (V, A)$ (digons allowed) with independence number $\alpha(D) \le 2$ admits two disjoint quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$. Consequently,
```math
\mathrm{val}_{\mathrm{FSQK}}(D) \le \frac{1}{2} \qquad \text{and} \qquad \gamma_{\mathrm{QK}}(D) \le \left\lfloor \frac{|V(D)|}{2} \right\rfloor.
```

**Proof.**
1. **Claim (No Forced Vertex in Any Source-Free Digraph).** For every source-free digraph $D$ and every $x \in V(D)$, there exists $Q \in \mathcal{Q}(D)$ with $x \notin Q$.
   *Proof of Claim.* Since $D$ is source-free, $x$ has an in-neighbor $u \in V(D)$ ($u \ne x$, $u \to x$). Let $D_u = D - N^+_D[u]$; note $u, x \notin V(D_u)$. By Chvátal–Lovász (1974), $D_u$ has a quasi-kernel $Q' \in \mathcal{Q}(D_u)$ (with $Q' = \emptyset$ if $V(D_u) = \emptyset$).
   - If some $q \in Q'$ has $q \to u$, then $Q'$ is independent in $D$, 2-dominates $V(D_u)$ in $D_u \subseteq D$, 1-dominates $u$, and 2-dominates $N^+_D(u)$ via $q \to u \to y$. Hence $Q' \in \mathcal{Q}(D)$ and $x \notin Q'$.
   - Otherwise no vertex of $Q'$ has an arc to $u$, and $u$ has no arc to $Q' \subseteq V \setminus N^+_D[u]$. Thus $Q = Q' \cup \{u\}$ is independent in $D$, $u$ 1-dominates $N^+_D[u]$, and $Q'$ 2-dominates $V(D_u)$. Hence $Q \in \mathcal{Q}(D)$ and $x \notin Q$. $\square$
2. **Main argument.** Let $\mathcal{Q}_{\min}(D)$ be the family of inclusion-minimal quasi-kernels of $D$. Since $\alpha(D) \le 2$, every $Q \in \mathcal{Q}_{\min}(D)$ has $|Q| \in \{1, 2\}$. Suppose for contradiction that $\mathcal{Q}_{\min}(D)$ is pairwise intersecting.
   - *Case 1:* Some $\{x\} \in \mathcal{Q}_{\min}(D)$. Because $\mathcal{Q}_{\min}(D)$ is an intersecting antichain, $\mathcal{Q}_{\min}(D) = \{\{x\}\}$, so $x$ belongs to every $Q \in \mathcal{Q}(D)$, contradicting the Claim.
   - *Case 2:* Every $Q \in \mathcal{Q}_{\min}(D)$ has $|Q| = 2$. Viewing $\mathcal{Q}_{\min}(D)$ as the edge set of a simple graph $G_2$ on $V(D)$, $G_2$ is triangle-free (a triangle $\{a,b,c\}$ would be an independent set of size 3 in $D$, contradicting $\alpha(D) \le 2$). Every pairwise-intersecting edge set in a triangle-free graph is a star: if $e_1 = \{x, y\}$ and $e_2 = \{x, z\}$ are distinct edges, any third edge $e_3$ avoiding $x$ would equal $\{y, z\}$, forming a triangle. Hence some $x \in V(D)$ belongs to every $Q \in \mathcal{Q}_{\min}(D)$, again contradicting the Claim.
3. Therefore $\mathcal{Q}_{\min}(D)$ contains two disjoint quasi-kernels $Q_1, Q_2$. Taking $\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ yields $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. $\blacksquare$

---

### Theorem B (No-Odd-Cycle Tail Closure of Simultaneous FSQK + WLQK)
**Statement.** Let $H = T \sqcup S$ be a source-free digraph with **no arcs from $S$ to $T$** such that:
1. Either $T = \emptyset$, or $H[T]$ is source-free and satisfies $\mathrm{val}_{\mathrm{FSQK}}(H[T]^+) \le 1/2$ (e.g., $H[T]$ is semicomplete or bipartite), and
2. $H[S]$ has **no odd directed cycle** (in particular, $H[S]$ is acyclic, has no directed cycle of length $\ge 3$, or is bipartite).

Then $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$ (i.e., $H$ satisfies Simultaneous FSQK + WLQK: $\exists \mu \in \Delta(\mathcal{Q}(H))$ with $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V(H)$).

This strictly generalizes Lane 24 Theorem 2 (Semicomplete + independent sinks) to arbitrary no-odd-cycle tails $S$ (including acyclic and no-cycle-$\ge 3$ tails) and immediately yields Simultaneous FSQK + WLQK for all source-free digraphs with no odd directed cycle ($T = \emptyset$).

**Proof.**
Decompose $H[S]$ into its strongly connected components $C_1, \dots, C_r$ in topological order (so no arc goes from $C_j$ to $C_i$ for $j > i$, and no arc goes from $S$ to $T$). Starting from a Simultaneous FSQK+WLQK distribution $\mu_0$ on $H_0 = H[T]$ (for $H[T]$ semicomplete, the Bipartisan Set distribution or a $\frac{1}{2}\delta_v + \frac{1}{2}\delta_u$ digon pair when some $v$ has no strict in-neighbor; for $T = \emptyset$, $\mu_0 = \delta_\emptyset$), inductively extend $\mu_{i-1}$ on $H_{i-1} = H[T \cup C_1 \cup \dots \cup C_{i-1}]$ to $\mu_i$ on $H_i = H_{i-1} \cup C_i$:

- **Case 1: $|C_i| = 1$, say $C_i = \{s\}$.** Since $H$ is source-free and $C_i$ is a sink SCC of $H_i$, $s$ has an in-neighbor $u \in V(H_{i-1})$ and $N^+_{H_i}(s) = \emptyset$. For $Q \sim \mu_{i-1}$, partition the probability space into three disjoint events:
  - $D_s = \{s \in N^+_{H_i}(Q)\}$ (1-dominated by $Q$),
  - $B_s = \{s \in N^{++}_{H_i}[Q] \setminus N^+_{H_i}[Q]\}$ (2-dominated, not 1-dominated),
  - $F_s = \{s \notin N^{++}_{H_i}[Q]\}$ (not 2-dominated by $Q$).
  Whenever $u \in N^+_{H_{i-1}}[Q]$, we have $s \in N^{++}_{H_i}[Q]$ (via $u \to s$), so $F_s \subseteq \{u \notin N^+_{H_{i-1}}[Q]\}$ and $\Pr[F_s] \le 1 - \Pr[u \in N^+_{H_{i-1}}[Q]] \le 1/2$. Set $Q' = Q$ on $D_s$, $Q' = Q \cup \{s\}$ on $F_s$, and on $B_s$ independently include $s$ with probability $q_s = \max(0, 1 - \frac{1}{2\Pr[B_s]})$ (or $0$ if $\Pr[B_s] = 0$). Then $Q' \in \mathcal{Q}(H_i)$ always (as $s$ is a sink and $s \notin N^+_{H_i}(Q)$ on $F_s \cup B_s$), marginals on $V(H_{i-1})$ are unchanged, and for $s$:
  - $\Pr[s \in Q'] = \Pr[F_s] + q_s \Pr[B_s] \le \max(\Pr[F_s], \Pr[F_s] + \Pr[B_s] - 1/2) \le 1/2$,
  - $\Pr[s \in N^+_{H_i}[Q']] = 1 - (1 - q_s)\Pr[B_s] \ge 1/2$.

- **Case 2: $|C_i| \ge 2$.** Since $C_i$ is strongly connected and has no odd directed cycle, directed-path parity from a fixed root $r \in C_i$ is well-defined modulo 2 (two paths of opposite parity from $r$ to $v$ combined with a path from $v$ to $r$ would produce an odd closed directed walk, hence an odd directed cycle). Thus $C_i$ is bipartite with bipartition $A \sqcup B$, and because $C_i$ is strongly connected with $|C_i| \ge 2$, every $b \in B$ has an in-neighbor in $A$ and every $a \in A$ has an in-neighbor in $B$. Given $Q \sim \mu_{i-1}$, independently set $Q' = Q \cup (A \setminus N^+_{H_i}(Q))$ with probability $1/2$ and $Q' = Q \cup (B \setminus N^+_{H_i}(Q))$ with probability $1/2$.
  - *Validity:* $A$ (resp. $B$) is independent, has no arcs to $H_{i-1}$, and $A \setminus N^+_{H_i}(Q)$ has no arcs from $Q$. Every $a \in A$ is in $Q'$ or $N^+_{H_i}(Q)$ (distance $\le 1$), and every $b \in B$ has an in-neighbor in $A$ (distance $\le 2$).
  - *Marginals:* Marginals on $V(H_{i-1})$ are unchanged. For every $a \in A$, $\Pr[a \in Q'] = \frac{1}{2}\Pr[a \notin N^+_{H_i}(Q)] \le 1/2$, and on the $A$-branch $a$ is always in $N^+_{H_i}[Q']$, so $\Pr[a \in N^+_{H_i}[Q']] \ge 1/2$. The same holds symmetrically for $b \in B$. $\blacksquare$

---

## 2. Exact `Fraction` Refutations & Structural Findings

All witnesses below were verified with exact rational simplex (`verify_all.py`):

| Target / Family Tested | Result | Smallest Witness & Exact `Fraction` Value | Full $\mathcal{Q}$ Value |
| :--- | :--- | :--- | :--- |
| **Break Special QKs ($M_1(v) = S \setminus (N^+(v) \cup N^-(v))$)** | **Refuted** | $n=5$ ($n_T=3, n_S=2$): $\mathrm{val}_{M_1}(H) = 1$ | $\mathrm{val}(H) = 1/3$ |
| **Break Special QKs ($M_2(v) = S \setminus (N^{++}[v] \cup N^-(v))$)** | **Refuted** | $n=5$ ($n_T=3, n_S=2$): $\mathrm{val}_{M_2}(H) = 1$ | $\mathrm{val}(H) = 1/2$ |
| **Break Special QKs ($M_1 \cup M_2$ on $H^+$)** | **Refuted** | $n=6$ ($n_T=3, n_S=3$): $\mathrm{val}_{M_{12}}(H^+) = 1$ | $\mathrm{val}(H^+) = 1/2$ |
| **3-Col `F_maxbip`** ($\mathcal{K}(D[U]) \cap \mathcal{Q}(D)$, max bipartite $U$) | **Refuted** | $n=7$ oriented: $\mathrm{val}_{\mathrm{maxBip}} = 1$ | $\mathrm{val}(D) = 1/2$ |
| **3-Col `F1_allcol`** ($\bigcup_{I \text{ indep},\, D-I \text{ bip}} \mathcal{K}(D-I)$) | **Refuted** | $n=10$ oriented: 0 disj pairs, $\mathrm{val} = 2/3$ | $\mathrm{val}(D) = 1/3$ |
| **3-Col `F12_fixed`** (Lane 24 fixed-coloring $\mathcal{F}_1^{\mathrm{all}} \cup \mathcal{F}_2^{\mathrm{all}}$) | **Refuted** | $n=10$ oriented: 0 disj pairs, $\mathrm{val} = 2/3$ | $\mathrm{val}(D) = 1/3$ |
| **3-Col `F_peel`** ($\exists Q_1 \in \mathcal{Q}_{\min}(D), Q_2 \in \mathcal{K}(D - Q_1)$) | **Refuted** | $n=12$ oriented: 0 peel pairs (7 full disj pairs) | $\mathrm{val}(D) = 1/3$ |
| **3-Col `F12_allcol`** ($\bigcup_{I} (\mathcal{K}(D-I) \cup \mathcal{F}_2(I))$) | **0 Failures** | Repairs both $n=10$ witnesses ($\mathrm{val}=1/2$, 1 disj pair); 0 fails across $>170{,}000$ instances ($n=8..12$, incl. 82,529 uniquely 3-colorable) | $\le 1/2$ |

### Why Special QKs Fail on Two-Way Generalized Break Digraphs ($S \to T$ Arcs Allowed)
- $M_1(v)$ forces length-2-reached sinks of $S$ into $A_v$ unnecessarily ($n=5$: `[(0,2),(1,0),(1,3),(2,1),(2,3),(3,0),(3,4)]`, where $\{1\}$ and $\{2\}$ are kings but $M_1$ forces vertex $4$ into every QK).
- $M_2(v)$ excludes vertices $s' \in S \cap N^{++}[v]$ that are *needed* to dominate a vertex $s \in S \cap N^-(v)$ that $v$ cannot include or 2-dominate ($n=5$: `[(0,2),(0,3),(1,0),(2,1),(3,2),(3,4),(4,1)]`, where $\{1,3\}$ is required because $4 \to 1$ and $3 \to 4$ while $1 \to 0 \to 3$).
- Even $M_1 \cup M_2$ fails on $H^+$ at $n=6$ (`[(0,4),(1,0),(1,3),(2,0),(2,1),(3,5),(5,2)]`), because $H^+$ requires toggling length-2-reached sink $4$ independently of including $3$ or $5$ (`{2,3}` vs `{2,3,4}` and `{1,5}` vs `{1,4,5}`).

---

## 3. Computational Stress-Test Summary
- **Generalized Break Digraphs (Two-Way $S \leftrightarrow T$, acyclic & no-cycle-$\ge 3$ $H[S]$):** Zero violations of $\mathrm{val}_{\mathrm{FSQK}}(H) \le 1/2$ or $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$, and zero no-disjoint-QK instances in $H$, across SA up to $(n_T, n_S) = (7, 5)$ (including mutations from $\mathrm{Paley}_7 + S$).
- **3-Colorable Source-Free Digraphs:** Zero no-disjoint-QK instances in full $\mathcal{Q}(D)$ across all SA runs ($n = 7..12$), and zero failures of `F12_allcol` across $>170{,}000$ sparse and dense (uniquely 3-colorable) instances.
- **$\alpha(D) = 2$ Source-Free Digraphs:** Exhaustive $n = 4$ (90 oriented) and $n = 5$ (14,064 oriented), plus SA up to $n = 14$ (including $>25{,}000$ 0-king and $>45{,}000$ 1-king instances) and $\mathrm{Paley}_7 - (0,1)$ ($\mathrm{val}(D)=1/7$, $\mathrm{val}(H^+)=1/3$, 4 disj in $H^+$) and $\mathrm{Paley}_{11} - (0,1)$ ($\mathrm{val}(D)=1/11$, $\mathrm{val}(H^+)=2/5$, 3 disj in $H^+$): zero violations of $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ or $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$.
- **Exact Rational Verification:** `python3 scratch/sqk-lane-fsqk-break-3col/verify_all.py` passes all assertions (Theorem A exhaustive $n=4$ + Paley deletions, 60 exact rational Theorem B constructions, and all 7 exact `Fraction` refutation certificates).
