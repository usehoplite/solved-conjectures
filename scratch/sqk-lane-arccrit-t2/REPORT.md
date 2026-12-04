# Lane 101: Arc-Criticality & $t = 2$ Pure-Deletion Engine for Universal Integral SQK

All theorems, structural reductions, benchmark evaluations, and counterexample witnesses below are independently verified with exact integer arithmetic in `scratch/sqk-lane-arccrit-t2/verify_all.py` (exit code `0`) and supported by C++17 search sources in `scratch/sqk-lane-arccrit-t2/`. Zero tracked repository files were modified.

---

## Part 1 — Target 1: Arc-Criticality Exact Consequences & $\Delta^-(D) \le 3$ Sink Reduction

Let $\mathcal{C}$ be any **arc-hereditary** (resp. **subgraph-hereditary**, i.e. closed under both induced subgraphs and arc deletions) class of finite loopless digraphs — including all digraphs, oriented digraphs, $\Delta^-(D) \le k$, $\Delta^+(D) \le k$, and $k$-colorable digraphs. Let $D \in \mathcal{C}$ be a **minimum-order**, and among those **minimum-arc**, source-free counterexample to Integral SQK ($|Q| \le h := \lfloor n/2 \rfloor$).

### Theorem 1.1 (Universal Arc-Criticality & Exact $Q_e \setminus \{b\}$ Lemma)
For every arc $e = (a \to b) \in A(D)$ with $d^-_D(b) \ge 2$:
1. $D - e \in \mathcal{C}$ is source-free of order $n$ with $|A(D - e)| < |A(D)|$, hence admits a quasi-kernel $Q_e$ of size $|Q_e| \le h$ containing **both $a$ and $b$**.
2. $(b \to a) \notin A(D)$, and $D[Q_e]$ has exactly one arc, namely $e$.
3. $P_e := Q_e \setminus \{b\}$ is an independent set of $D$ of size $|P_e| \le h - 1$ containing $a$, whose uncovered set $M_e := V(D) \setminus N^{\le 2}_D[P_e]$ satisfies

```math
\emptyset \neq M_e \subseteq N^+_D\bigl(N^+_D(b) \setminus N^+_D[a]\bigr) \setminus \bigl(N^{\le 2}_D[a] \cup N^+_D[b]\bigr).
```

**Proof.** Since $Q_e$ is a QK of $D - e$, $Q_e$ 2-dominates $V(D)$ in $D$ as well (adding $e$ cannot increase distances). If $\{a, b\} \not\subseteq Q_e$, then $Q_e$ remains independent in $D$, contradicting that $D$ is a counterexample. Thus $\{a, b\} \subseteq Q_e$, which forces $(b \to a) \notin A(D)$ (otherwise $Q_e$ would not be independent in $D - e$). Deleting $b$ removes the unique arc of $D[Q_e]$, so $P_e$ is independent in $D$ of size $\le h - 1$. If $M_e = \emptyset$, then $P_e$ is a QK of $D$ of size $\le h - 1$, contradiction. For any $y \in M_e$, $y$ is 2-dominated by $Q_e$ in $D - e$ but not by $P_e$ in $D$, so $\operatorname{dist}_{D-e}(b, y) \le 2$. Since $a \in P_e$ and $a \to b$, we have $N^+_D[b] \subseteq N^{\le 2}_D[a] \subseteq N^{\le 2}_D[P_e]$, so $y \notin N^{\le 2}_D[a] \cup N^+_D[b]$, and there exists $t \in N^+_D(b)$ with $t \to y$. If $t \in N^+_D[a]$, then $\operatorname{dist}_D(a, y) \le 2$, contradicting $y \in M_e$; hence $t \in N^+_D(b) \setminus N^+_D[a]$. $\square$

### Corollary 1.1 (Complete List of Immediate Structural Exclusions)
Assume $\mathcal{C}$ is subgraph-hereditary and $D \in \mathcal{C}$ is a minimum-order, then minimum-arc, source-free Integral SQK counterexample.

- **(a) Zero Digons (10-line self-contained proof):** Suppose $a \leftrightarrow b$ is a digon in $D$. By Theorem 1.1(2), neither $d^-_D(b) \ge 2$ nor $d^-_D(a) \ge 2$ can occur. Hence $d^-_D(a) = d^-_D(b) = 1$, so $N^-_D(a) = \{b\} \subseteq N^+_D(a)$ and $d^+_D(a) \ge 1$. Initialize $K := \{a\}$ and $H := D - N^+_D[a]$; note $|N^+_D[a]| \ge 2 = 2|K|$, every source of $H$ is already 2-dominated by $K$, and there are no arcs between $K$ and $H$. Repeatedly delete isolated sources of $H$ (cost $0$ in $K$, $\ge 1$ vertex removed); if a non-isolated source $x$ of $H$ remains, add $x$ to $K$ and delete $N^+_H[x]$ (cost $+1$ in $K$, $\ge 2$ vertices removed; newly exposed sources remain 2-dominated by $K$, and $x$ has no in-neighbors in the remaining $H$). When $H_{\mathrm{final}} \in \mathcal{C}$ is source-free, $|V(H_{\mathrm{final}})| \le n - 2|K| < n$, so by order-minimality $H_{\mathrm{final}}$ has a QK $R$ of size $\le \lfloor (n - 2|K|)/2 \rfloor$. Since there are zero arcs between $K$ and $H_{\mathrm{final}}$, $K \cup R$ is a QK of $D$ of size $\le \lfloor n/2 \rfloor$, contradiction. (More generally, no vertex $a$ can satisfy $N^-_D(a) \subseteq N^+_D(a)$ and $d^+_D(a) \ge 1$.)
- **(b) Universal $d^-(z) = 1$ Sink Theorem (5-line proof):** Every sink $z \in Z(D)$ satisfies **$d^-_D(z) = 1$**, because $N^+_D(z) = \emptyset \implies N^{++}_D(z) = \emptyset$, contradicting $M_e \neq \emptyset$ in Theorem 1.1(3) for any $e = (a \to z)$ if $d^-_D(z) \ge 2$. Similarly, no vertex $b$ with $d^-_D(b) \ge 2$ can have $N^+_D(b) \subseteq Z(D)$. Combined with Lane 95 Theorem 1.1 ($|S_D(r)| \ge d^+_D(r) + 1$ for every non-sink $r$), even $d^-_D(b) = 1$ cannot have $N^+_D(b) \subseteq Z(D)$ (since then $S_D(b) = \emptyset$, giving $|S_D(b)| = 0 < d^+_D(b)$). Hence the non-sink core $D' := D[W]$ ($W = V(D) \setminus Z(D)$) is automatically **oriented, source-free, and sink-free**.
  - *Immediate consequence for $\Delta^-(D) \le 3$:* Eliminates **all** $d^-(z) \ge 2$ sinks in 5 lines (for arbitrary $b_{\max}$, strictly generalizing Lane 97 Theorem 2.1's $d^-(z) \ge 2, b_{\max} \le 1$ closure). Any minimum-order, minimum-arc $\Delta^-(D) \le 3$ Integral SQK counterexample must be oriented, of odd order $n = 2k+1$, with sink-free core $D' = D[W]$ and every sink $z \in Z(D)$ having $d^-_D(z) = 1$ ($N^-_D(z) = \{u_z\}$, $|R_D(z)| = d^-_{D'}(u_z) \in \{1, 2, 3\}$).
- **(c) Transitive-Arc / Dominated-Neighborhood Elimination:** For every arc $e = (a \to b)$ with $d^-_D(b) \ge 2$, Theorem 1.1(3) forces $N^+_D(b) \not\subseteq N^+_D[a]$ and $N^{++}_D(b) \not\subseteq N^{\le 2}_D[a] \cup N^+_D[b]$. In particular, no vertex $b$ with $d^-_D(b) \ge 2$ is a 1-vertex QK (and $\operatorname{ecc}^+_D(b) \ge 2$).
- **(d) $P_e$ Repair Obstruction & Sharpness Witness:** Every $y \in M_e$ has $N^-_D(y) \cap P_e = \emptyset$ automatically. If $y \in M_e$ 2-dominates $M_e$ (in particular, if $|M_e| = 1$ or $y$ is a 1-vertex QK of $D[M_e]$), then necessarily $N^+_D(y) \cap P_e \neq \emptyset$ (otherwise $P_e \cup \{y\}$ is a QK of $D$ of size $\le h$).
  - *Sharpness of naive 1-step swap:* On the 6-vertex oriented, source-free, sink-free digraph $H_6^{\mathrm{swap}}$ (`adj = [6, 4, 8, 50, 32, 5]`), arc $e = (5 \to 2)$ ($d^-(2) = 3 \ge 2$) has $Q_e = \{2, 5\}$, $P_e = \{5\}$, and $M_e = \{4\}$ ($|M_e| = 1$), with $N^+(4) \cap P_e = \{5\}$, yet the 1-step swap $(P_e \setminus N^+(4)) \cup \{4\} = \{4\}$ fails to 2-dominate $\{1, 3\}$. Across 8,833 nontrivial $(D, e, Q_e)$ triples on random oriented digraphs ($n = 6 \dots 14$, `probe_arccrit_t1.cpp`), $|M_e| = 1$ occurred in 5,830 cases, of which 1,966 failed 1-step swap and 270 failed 5-step iterated greedy swap.
- **(e) Separation of $|S_D(r)| \le d^+_D(r)$ on $d^-(z) = 1, b_{\max} = 1$ in $\Delta^-(D) \le 3$:** The 17-vertex odd-order oriented $\Delta^-(D) = 3$ digraph $C_3[I_3] + 8\text{ pendant sinks}$ (one sink on each of 8 of the 9 hubs) has $d^-(z) = 1$ for all 8 sinks and $b_{\max} = 1$, yet satisfies $|S_D(r)| \ge d^+_D(r) + 1$ for every $r \in W$. Thus $|S_D(r)| \le d^+_D(r)$ alone does not close $d^-(z) = 1, b_{\max} = 1$ (though Clow's $t = 1$ pure deletion closes this witness with margin $+5$).

---

## Part 2 — Target 2: $t = 2$ Pure-Deletion Engine (2-IS + Directed Arc)

### Theorem 2.1 (Exact $t$-IS and Directed-Arc Pure-Deletion Theorem for Integral SQK)
Let $\mathcal{C}$ be any vertex-hereditary class of finite loopless digraphs, and let $D \in \mathcal{C}$ be source-free of order $n$. For any nonempty $X \subseteq V(D)$, define $S(X) := \{s \in V(D) \setminus N^+_D[X] : N^-_D(s) \subseteq N^+_D[X]\}$ and $U(X) := N^+_D[X] \cup S(X) \cup N^+_D(S(X))$. Suppose every source-free $H \in \mathcal{C}$ of order $< n$ has a QK of size $\le \lfloor |V(H)|/2 \rfloor$.
1. **($t$-IS Pure Deletion):** If $X$ is an independent set, set $a_{\mathrm{IS}}(X) := |X \setminus N^+_D(S(X))|$. If $|U(X)| \ge 2(|S(X)| + a_{\mathrm{IS}}(X))$, then $D$ has a QK of size $\le \lfloor n/2 \rfloor$.
2. **(Directed-Arc Pure Deletion, $t = 2$):** If $X = \{u, v\}$ with $(u \to v) \in A(D)$, set $a_{\mathrm{arc}}(u, v) := 0$ if $\{u, v\} \subseteq N^+_D(S(X))$ and $a_{\mathrm{arc}}(u, v) := 1$ otherwise. If $|U(X)| \ge 2(|S(X)| + a_{\mathrm{arc}}(u, v))$, then $D$ has a QK of size $\le \lfloor n/2 \rfloor$.

**Proof.** Initialize $K := S(X)$ and $H_0 := D - U(X)$. Every source $w$ of $H_0$ is not a source of $D - N^+_D[X]$, so $w$ has an in-neighbor in $S(X) \cup N^+_D(S(X))$ and is already 2-dominated by $S(X)$. Run source-peeling on $H_0$: delete isolated sources (cost $0$ in $K$, $\ge 1$ vertex removed); for a non-isolated source $x$ of $H$, add $x$ to $K$ and delete $N^+_H[x]$ (cost $+1$ in $K$, $\ge 2$ vertices removed). Let $H_{\mathrm{final}} \in \mathcal{C}$ be the resulting source-free induced subgraph, $K_{\mathrm{add}} := K \setminus S(X)$, and $V_{\mathrm{peel}} := V(H_0) \setminus V(H_{\mathrm{final}})$; then $|V_{\mathrm{peel}}| \ge 2|K_{\mathrm{add}}|$, every vertex of $V_{\mathrm{peel}}$ is 2-dominated by $K$, and there are zero arcs between $K$ and $H_{\mathrm{final}}$. Let $R$ be a QK of $H_{\mathrm{final}}$ of size $\le \lfloor |V(H_{\mathrm{final}})|/2 \rfloor$, and set $Q_0 := K \cup R$. Then $Q_0$ is independent, 2-dominates $V(D) \setminus N^+_D[X]$, and satisfies $N^+_D(X) \cap Q_0 = \emptyset$ (since $N^+_D[X] \subseteq U(X)$).
- In (1), set $Q := Q_0 \cup (X \setminus N^+_D(Q_0))$. Since $X$ is independent and $N^+_D(X) \cap Q_0 = \emptyset$, $Q$ is independent; every $x \in X \cap N^+_D(Q_0)$ has $N^+_D[x] \subseteq N^{\le 2}_D[Q_0]$, so $Q$ 2-dominates $D$. Also $|X \setminus N^+_D(Q_0)| \le |X \setminus N^+_D(S(X))| = a_{\mathrm{IS}}(X)$.
- In (2), define $Q_{\mathrm{add}}$ as $\{u\}$ if $u \notin N^+_D(Q_0)$, else $\{v\}$ if $v \notin N^+_D(Q_0)$, else $\emptyset$, and set $Q := Q_0 \cup Q_{\mathrm{add}}$. Since $N^+_D(\{u, v\}) \cap Q_0 = \emptyset$, $Q$ is independent in all three branches. If $Q_{\mathrm{add}} = \{u\}$, then $u \to v$ ensures $u$ 2-dominates $N^+_D[u] \cup N^+_D[v] = N^+_D[X]$; if $Q_{\mathrm{add}} = \{v\}$, then $u \in N^+_D(Q_0)$ ensures $Q_0$ 2-dominates $N^+_D[u]$ while $v$ 1-dominates $N^+_D[v]$; if $Q_{\mathrm{add}} = \emptyset$, then $\{u, v\} \subseteq N^+_D(Q_0)$ ensures $Q_0$ 2-dominates $N^+_D[X]$. Always $|Q_{\mathrm{add}}| \le a_{\mathrm{arc}}(u, v)$.

In both cases,
```math
|Q| \le a(X) + |S(X)| + |K_{\mathrm{add}}| + \left\lfloor \frac{n - |U(X)| - |V_{\mathrm{peel}}|}{2} \right\rfloor \le \left\lfloor \frac{n}{2} \right\rfloor. \qquad \square
```

### Theorem 2.2 (Exact Benchmark Closures by $t = 2$ Directed-Arc Pure Deletion)
Define the pure-deletion margins $m_1(v) := |U(v)| - 2(|S(v)| + a(v))$, $m_{2,\mathrm{IS}}(u,v) := |U(\{u,v\})| - 2(|S(\{u,v\})| + a_{\mathrm{IS}}(\{u,v\}))$, and $m_{2,\mathrm{arc}}(u,v) := |U(\{u,v\})| - 2(|S(\{u,v\})| + a_{\mathrm{arc}}(u,v))$.
1. **Lane 88's Infinite 5-Colorable Family $O(T_5, m)$ ($x \to L_x \to x + 4 \pmod 5$, $n = 5(m+1)$):** For all $m \ge 1$, $\max m_1 = \max m_{2,\mathrm{IS}} = 3 - m$ (both fail for all $m \ge 4$), **yet $\max m_{2,\mathrm{arc}} = m + 3 \ge 4$** (at any hub arc $x \to x+1$: $N^+[\{x,x+1\}]$ covers 4 of 5 hubs and their $2m$ leaves, $S(\{x,x+1\})$ is the 5th hub $x+4$ plus $2m$ leaves of $x+2, x+3$, and $N^+(x+4)$ contains both $x, x+1$ and $L_{x+4}$, so $|U| = 5m+5$, $|S| = 2m+1$, $a_{\mathrm{arc}} = 0$, margin $(5m+5) - 2(2m+1) = m + 3$).
2. **Lane 92's $D_{15} = O(T_5, 2)$ ($x \to L_x \to x+3$, $\Delta^- = 4$, $n = 15$):** Closed with $m_1 = +3$, $m_{2,\mathrm{IS}} = +3$, $m_{2,\mathrm{arc}} = +5$.
3. **Lane 96's $G_{21}^{\mathrm{ori}} = P_7 + 2\text{ sinks/v}$ ($\Delta^- = 3$, $n = 21$) and $G_{17}^{\mathrm{dig}}$ ($n = 17$):** Both fail $t = 1$ ($-1$) and $t = 2$ IS ($-2, -1$), **yet $t = 2$ directed-arc pure deletion closes both** at margin $+3$ (and closes $P_7 + k\text{ sinks/v}$ for all $k \le 5$, exact margin $5 - k$).
4. **Lane 95's $\Delta^+ \le 3$ witnesses $G_{24}, G_{24}', G_{48}$:** Already closed by Clow $t = 1$ with margin $\ge +2/+3$ (hence automatically closed by $t \le 2$).

### Theorem 2.3 (Sharp Refutations of $t = 1$ and $t \le 2$ Pure Deletion)
| Witness | Order $n$ | Properties | $\Delta^-$ | $\max m_1$ | $\max m_{2,\mathrm{IS}}$ | $\max m_{2,\mathrm{arc}}$ | Best $t \le 2$ |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| $C_3[I_2] + 2\text{ partner-leaves/v}$ | $18$ | Oriented, SC, sink-free, **3-colorable** | $4$ | **$-1$** | $0$ | $+2$ | $+2$ (PASS) |
| $C_4[I_2] + 2\text{ partner-leaves/v}$ | $24$ | Oriented, SC, sink-free, **bipartite** | $4$ | **$-1$** | $0$ | $+1$ | $+1$ (PASS) |
| **$C_4[I_3] + 2\text{ partner-leaves/v}$** | **$36$** | Oriented, SC, sink-free, **bipartite (2-col)** | **$5$** | **$-1$** | **$-1$** | **$-1$** | **$-1$ (FAIL)** |
| $C_{10}(1,2,3,4) + 3\text{ leaves/v} \to x+9$ | $40$ | Oriented, SC, sink-free, **5-colorable** | $7$ | $-2$ | $-3$ | $-2$ | **$-2$ (FAIL)** |
| $C_8(1,2,3) + 4\text{ leaves/v} \to x+7$ | $40$ | Oriented, SC, sink-free, **4-colorable** | $7$ | $-3$ | $-4$ | $-1$ | **$-1$ (FAIL)** |
| $G(P_{11}, 3)$ | $44$ | Oriented, SC, sink-free | $8$ | $-2$ | $-3$ | $-3$ | **$-2$ (FAIL)** |
| $O(P_7, 6) \to x+3$ | $49$ | Oriented, SC, sink-free | $9$ | $-5$ | $-6$ | $-1$ | **$-1$ (FAIL)** |
| **$P_7 + 6\text{ sinks/v}$** | **$49$** | Oriented, sink-bearing, all $d^-(z) = 1$ | **$3$** | **$-1$** | **$-2$** | **$-1$** | **$-1$ (FAIL)** |

**Construction of the sharpest witness $C_4[I_3] + 2\text{ partner-leaves/v}$ ($n = 36$):** Take 4 independent blocks $B_0, B_1, B_2, B_3$ of 3 hubs each with all arcs $B_c \to B_{c+1 \bmod 4}$. For each hub $(c, j)$ ($j \in \mathbb{Z}_3$), attach 2 private leaves $l_{c,j,0}, l_{c,j,1}$ with arcs $(c, j) \to l_{c,j,r} \to (c, j+1 \bmod 3)$. Coloring $B_0, B_2$ and leaves of $B_1, B_3$ with color $0$, and $B_1, B_3$ and leaves of $B_0, B_2$ with color $1$, yields a proper **2-coloring (bipartite)**! Thus $C_4[I_3] + 2\text{ partner-leaves/v}$ simultaneously refutes $t \le 2$ pure deletion on **bipartite, 3-, 4-, 5-colorable, $\Delta^- \le 5$, and general oriented strongly connected sink-free digraphs**.

### Finite Search Evidence on the Surviving Open Core ($\Delta^-(D) \le 4$ Oriented Sink-Free)
Across **600,000+ C++17 SA evaluations** (`probe_t2_engine.cpp`, `probe_t2_deep.cpp`, `probe_5col_and_delta4.cpp`, `probe_delta4_deep_sa.cpp`, covering $n = 10 \dots 24$, including random starts and runs seeded directly at the $t = 1$-failing witnesses $C_3[I_2] + 2\text{ partner-leaves/v}$ and $C_4[I_2] + 2\text{ partner-leaves/v}$), **0 counterexamples** to $t \le 2$ pure deletion were found on oriented sink-free $\Delta^-(D) \le 4$ digraphs (minimum observed $\max\{m_1, m_{2,\mathrm{IS}}, m_{2,\mathrm{arc}}\} = +1$). This pins the exact pure-deletion threshold on oriented sink-free digraphs:
- $\Delta^-(D) \le 3$: $t = 1$ holds unconditionally (Lane 92 Thm 1.1).
- $\Delta^-(D) = 4$: $t = 1$ is refuted ($n = 18$, $C_3[I_2]+2\text{ partner}$), while $t \le 2$ has **0 counterexamples** (open surviving core).
- $\Delta^-(D) = 5$: $t \le 2$ is sharply refuted ($n = 36$, bipartite $C_4[I_3]+2\text{ partner}$).
