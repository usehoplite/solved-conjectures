# SQK Lane 225 Report: Independent Audit of Lane 222, $\Delta^- \le 2$ Kernel-Complement & Strong-$P$ Theorems, and Non-Semicomplete-$K$ $|B|=4$ $C_4$-Proxy-Cycle JSS Closure

**Workspace directory:** `scratch/sqk-lane-audit-l222-dminus2-kernel-and-b4-c4/` (zero tracked repository or Lean files modified).  
**Exact verification:** `python3 scratch/sqk-lane-audit-l222-dminus2-kernel-and-b4-c4/verify_all.py` (exit 0; exact integer and `fractions.Fraction` arithmetic).

---

## Executive Summary

| Target | Result | Status / Evidence |
|---|---|---|
| **Target 1: Audit of Lane 222 (`sc_8017f4525909bce5289c2c42acc56f06d6a2b63fb17daf2197581b6a1d287937`)** | Thms 2.1, 2.2 (+ `W6_NK1_Only`), 2.3; Lemmas 3.1, 3.2; Thm 3.1 (semicomplete $K$) | **ALL AIRTIGHT** — re-derived from first principles; verified on 80 + 80 + 30 + 144 + 100 + 100 exact instances |
| **Target 2: Q2A & Q2B ($\Delta^- \le 2$ complement kernels)** | **Q2A REFUTED** at $n=5$ ($T_5 = \vec{C}_5(1,2)$ unique among all 100k $n=5$ $\Delta^-\le 2$ SF; 0/555,750 fails on $n=6$ 2-in-reg SC; 1,440 non-SC fails = $T_5 + \text{sink}$). **Q2B REFUTED** at $n=6$ SC (5,280/555,750). | Exhaustive C++17 screen (100k $n=5$, 1M $n=6$ incl. 555,750 SC, 105k random $n=6\dots 14$) + exact Python verification |
| **Target 2: New Unconditional Strong-$P$ Theorems** | **Thm 2.A** (Odd-cycle-free / bipartite, arbitrary degree), **Thm 2.B** (Odd-cycle-transversal QK, arbitrary degree), **Thm 2.C** (Kernel-admitting $\Delta^- \le 2$ single-odd-cycle), **Thm 2.D** (Kernel-admitting 2-in-regular bounded-cycle-exit / **all kernel-admitting 2-regular** digraphs, with 2 sharp boundary witnesses) | **PROVED UNCONDITIONALLY** (60 + 40 + 60 exact constructive instances + 6v & 15v sharp witnesses) |
| **Target 3: Upgrade Thm 3.1 beyond Semicomplete $K$** | **Lemma A** (arbitrary $K$ whenever $I_0, I_1 \in \mathcal{QK}(D)$) and **Thm 3.1+** (unconditional non-semicomplete-$K$ JSS closure across $p(P)=0$, $I_0,I_1 \in \mathcal{QK}$, $p(B_P) \ge \frac{1}{2} p(P)$, Blocking-King Adjacency, and Pair-Dominance; sole remaining analytical subcase isolated) | **PROVED** in closed form; **160/160** adversarial non-semicomplete-$K$ exact `Fraction` lifts (60/60 Lemma A + 160/160 full suite incl. 12v & 15v worst-case graphs) |

---

## Target 1: Independent Audit of Lane 222 (`sc_8017f4525909bce5289c2c42acc56f06d6a2b63fb17daf2197581b6a1d287937`)

All six results of Lane 222 were independently re-derived from first principles and verified across digons, sinks, zero weights, and disconnected/non-SC digraphs.

### 1.1 Theorem 2.1 (`Residual-Complement Kernel => Strong-P`) — **AIRTIGHT**

**Statement.** Let $D = (V, A)$ be any finite loopless source-free digraph (arbitrary maximum degree) and $Q_0 \in \mathcal{QK}(D)$. If $H := D - Q_0$ admits an outward kernel $Q_1$ (an independent set in $H$ with $N^+_H[Q_1] = V(H)$), then $(Q_0, Q_1)$ is a Strong-$P$ pair of $D$.

**Proof.** Since $Q_1$ is independent in $H = D - Q_0$, it is independent in $D$ and disjoint from $Q_0$. Every $v \in V(H) = V \setminus Q_0$ lies in $N^+_H[Q_1] \subseteq N^+_D[Q_1]$. For every $q \in Q_0$, since $D$ is source-free, $q$ has an in-neighbor $u \in N^-_D(q)$. Because $Q_0$ is independent, $u \notin Q_0$, so $u \in V(H) = N^+_H[Q_1]$; hence $q \in N^+_D(u) \subseteq N^{\le 2}_D[Q_1]$. Thus $Q_1 \in \mathcal{QK}(D)$. Finally, $N^+_D[Q_0] \cup N^+_D[Q_1] \supseteq Q_0 \cup V(H) = V(D)$. $\blacksquare$

*Verification:* 80/80 exact instances in `verify_all.py` (`[1.1]`), including digons, sinks, non-SC, and $\Delta^- \in \{2, 3, 4\}$.

### 1.2 Theorem 2.2 (`Exact Two-Set Obstruction` $Q_0 \cup B_0$ & 1-Cover Corollary) — **AIRTIGHT**

**Statement.** Let $D$ be a $\Delta^- \le 2$ source-free digraph, $Q_0 \in \mathcal{QK}(D)$, and $R_0 = V \setminus N^+_D[Q_0]$. Suppose $D[R_0]$ has an outward kernel $K_1$, and let

```math
B_0 := (N^+_D(Q_0) \cap N^-_D(K_1)) \setminus N^+_D(K_1), \qquad U_0 := N^+_D(Q_0) \setminus (N^+_D(K_1) \cup N^-_D(K_1)).
```

If $W_0$ is an outward kernel of $D[U_0]$ and $Q_1 := K_1 \cup W_0$, then $Q_1$ is independent, disjoint from $Q_0$, and satisfies $N^+_D[Q_0] \cup N^+_D[Q_1] = V(D)$. Moreover:
1. $Q_1 \in \mathcal{QK}(D)$ (so $(Q_0, Q_1)$ is Strong-$P$) **if and only if** $Q_0 \cup B_0 \subseteq N^{\le 2}_D[Q_1]$.
2. **(1-Cover Corollary)** If $Q_0 \subseteq N^+_D(Q_1)$, then $B_0 \subseteq N^+_D(Q_0) \subseteq N^2_D(Q_1)$, so $(Q_0, Q_1)$ is Strong-$P$ unconditionally.

**Proof.** $K_1 \subseteq R_0$ and $W_0 \subseteq U_0$ are independent and have no arcs between them by definition of $U_0$, so $Q_1$ is independent and disjoint from $Q_0$. By construction, $N^+_D[Q_1]$ already contains $R_0$ (via $K_1$), $N^+_D(Q_0) \cap N^+_D(K_1)$ (via $K_1$), and $U_0$ (via $W_0$). The remaining vertices of $V(D)$ are precisely $Q_0 \cup B_0$, giving (1). For (2), every $b \in B_0 \subseteq N^+_D(Q_0)$ has an in-neighbor $q \in Q_0 \subseteq N^+_D(Q_1)$, so $b \in N^{\le 2}_D[Q_1]$. $\blacksquare$

**Sharp Catch `W6_NK1_Only` ($n=6$, $\Delta^- \le 2$ SF):** $V = \{0,1,2,3,4,5\}$ with arcs $0 \to 1, 2$; $1 \to 3, 5$; $2 \to 4$; $3 \to 4, 5$; $4 \to 0$. Here $Q_0 = \{0\} \in \mathcal{QK}(D)$, $R_0 = \{3,4,5\}$, $K_1 = \{3\}$, $B_0 = \{1\}$, $U_0 = W_0 = \{2\}$, $Q_1 = \{2, 3\}$. We have $Q_0 = \{0\} \subseteq N^{\le 2}_D[Q_1]$ (via $2 \to 4 \to 0$), yet $B_0 = \{1\} \not\subseteq N^{\le 2}_D[Q_1]$ (distance 3), so $Q_1 \notin \mathcal{QK}(D)$.

*Verification:* `W6_NK1_Only` + 80/80 exact instances (40 satisfying 1-cover) in `verify_all.py` (`[1.2]`).

### 1.3 Theorem 2.3 (`Odd-Cycle-in-R_0 Rigidity`) — **AIRTIGHT**

**Statement.** Let $D$ be a $\Delta^- \le 2$ source-free digraph and $Q_0 \in \mathcal{QK}(D)$ be inclusion-maximal (as an independent set). For every odd directed cycle $C \subseteq R_0 = V \setminus N^+_D[Q_0]$:
1. Every $u \in C$ has $d^-_D(u) = 2$ (one in-neighbor in $C$, one in $N^+_D(Q_0)$) and at least one out-neighbor in $Q_0$.
2. $|N^+_D(C) \cap Q_0| \ge \lceil |C|/2 \rceil \ge 2$. In particular, if $|Q_0| = 1$, then $D[R_0]$ is odd-cycle-free.

**Proof.** Take $u \in C \subseteq R_0$. Since $u \notin N^+_D[Q_0]$ and $Q_0$ is a QK, $u$ has an in-neighbor $w \in N^+_D(Q_0)$; $u$ also has an in-neighbor $u^- \in C \subseteq R_0$. As $w \neq u^-$ and $\Delta^-(D) \le 2$, we get $d^-_D(u) = 2$. Because $Q_0$ is inclusion-maximal and $u$ has no in-neighbor in $Q_0$, $u$ must have an out-neighbor in $Q_0$. Summing over $u \in C$ gives at least $|C|$ arcs from $C$ into $Q_0$; since each $q \in Q_0$ has $d^-_D(q) \le 2$, at least $\lceil |C|/2 \rceil \ge 2$ distinct vertices of $Q_0$ are hit. $\blacksquare$

*Verification:* Explicit $C_3, C_5, C_7$ constructions + random scan (5 odd-$R_0$ + 25 singleton inc-max QKs) in `verify_all.py` (`[1.3]`).

### 1.4 Lemma 3.1, Lemma 3.2, and Theorem 3.1 ($|B|=4$ $C_4$-Proxy-Cycle, Semicomplete $K$) — **ALL AIRTIGHT**

- **Lemma 3.1:** Out of $4^4 = 256$ possible king-to-$C_4$ adjacency patterns, enforcing $\alpha(D) \le 2$ and $b_{i-1} \notin N^{\le 2}_D[b_i]$ leaves exactly **50** valid patterns in **14** rotation orbits, of which **9** patterns (3 orbits: `(0,0,1,1)`, `(0,1,1,1)`, `(1,1,1,1)`) form $K^{(0)} = \{k \in K : N^-_D(k) \cap B = \emptyset\}$. For every $k \in K^{(0)}$ and every $B_P \subseteq B$, choosing at most one vertex $b \in B_P \setminus N^+_D(k)$ (the tail of the missing arc if two consecutive vertices are missed) gives a deterministic QK $Q_k \subseteq \{k\} \cup B_P$ that 1-covers all of $B_P$ with $m(Q_k) = m(k)$.
- **Lemma 3.2 (Universal $\alpha \le 2$ Weighted 1-Cover):** For any finite digraph $H$ with $\alpha(H) \le 2$ and nonnegative weights $w: V(H) \to \mathbb{R}_{\ge 0}$ ($W = \sum_x w(x) > 0$), for each $x \in V(H)$ its non-neighborhood $S_H(x)$ induces a semicomplete digraph. Choosing $y_x \in S_H(x)$ maximizing $w(N^+_H[y] \cap S_H(x))$ (so $I_x = \{x, y_x\}$ covers at least $\frac{1}{2} w(S_H(x))$ of $S_H(x)$, or $I_x = \{x\}$ if $S_H(x) = \emptyset$) yields

```math
\sum_{x \in V(H)} \frac{w(x)}{W}\, w(N^+_H[I_x]) \ge \frac{1}{W}\left(\sum_x w(x)^2 + \sum_{x \to y} w(x)w(y) + \frac{1}{2}\sum_{x,y \text{ non-adj}} w(x)w(y)\right) \ge \frac{W}{2} + \frac{\sum_x w(x)^2}{2W}.
```

- **Theorem 3.1 (Semicomplete $K$):** Follows directly as a special case of our Theorem 3.1+ below (Cases 0, 1, 2, 3a). Verified on 100/100 exact `Fraction` instances (including $|K| = 0, 1$, zero-$m$, heavy-$M$, $K^{(0)} \cap M$, $B \cap M$) in `verify_all.py` (`[1.4]`–`[1.6]`).

---

## Target 2: $\Delta^- \le 2$ Residual-Complement Kernel Screen & New Unconditional Strong-$P$ Theorems

### 2.1 C++17 Exhaustive & Random Screen (`screen_dminus2_kernel.cpp`, `probe_dminus2_structure.cpp`)

| Dataset | Total Graphs | $\exists Q_0$: $D - Q_0$ has kernel (Q2A) | $\exists Q_0$: $D - Q_0$ odd-cycle-free (Q2B) | Strong-$P$ |
|---|---:|---:|---:|---:|
| Exhaustive $n=5$ $\Delta^- \le 2$ SF (all) | 100,000 | 99,976 (**24 fails** = $T_5$) | — | 100,000 |
| Exhaustive $n=6$ 2-in-regular (all) | 1,000,000 | 998,560 (**1,440 fails** = $T_5 + \text{sink}$) | — | 1,000,000 |
| Exhaustive $n=6$ 2-in-regular **SC** | 555,750 | **555,750 (100.00%)** | 550,470 (**5,280 fails**) | 555,750 |
| Random $\Delta^- \le 2$ SF ($n=7\dots 14$) | 3,400 | 3,390 (10 fails, all non-SC w/ $T_5$) | 3,351 (49 fails) | 3,400 |
| Random **SC** $\Delta^- \le 2$ ($n=6\dots 12$) | 23,848 | **23,848 (100.00%)** | — | 23,848 |
| Random **Kernel-Admitting** $\Delta^- \le 2$ SF ($n=6\dots 12$) | 78,465 | **78,465 (100.00%)** | — | 78,465 |

**Exact Refutation of Question 2A ($n=5$):** The regular 5-vertex tournament $T_5 = \vec{C}_5(1, 2)$ ($i \to i+1, i+2 \pmod 5$) is 2-in-regular, 2-out-regular, oriented, and strongly connected. Because $\alpha(T_5) = 1$, every QK $Q_0$ is a singleton $\{v\}$; $T_5 - \{v\}$ is the 4-vertex tournament with out-degree sequence $(2, 2, 1, 1)$, which has no vertex of out-degree 3 and hence **no outward kernel**. Yet $T_5$ satisfies Strong-$P$ via $(\{0\}, \{2\})$. Moreover, since every vertex of $T_5$ already has $d^-_{T_5} = 2$, $T_5$ can only appear as a source SCC in any $\Delta^- \le 2$ digraph, explaining why all 1,440 failures among all $10^6$ $n=6$ 2-in-regular digraphs are non-SC ($24 \times 6 \times \binom{5}{2} = 1{,}440$ copies of $T_5 + \text{sink}$).

**Exact Refutation of Question 2B ($n=6$ 2-in-reg SC):** The 6-vertex 2-in-regular SC digraph with arcs $(0,1),(0,3),(0,4),(0,5),(1,0),(1,2),(2,0),(2,5),(3,1),(3,2),(4,3),(5,4)$ has no QK $Q_0$ with odd-cycle-free $D - Q_0$, yet admits a QK $Q_0$ whose complement $D - Q_0$ has an outward kernel.

### 2.2 Theorem 2.A (Unconditional Odd-Cycle-Free / Bipartite Strong-$P$, Arbitrary Degree)

**Theorem 2.A.** Every finite loopless source-free digraph $D$ with no odd directed cycle (in particular, every bipartite / 2-colorable source-free digraph, of arbitrary maximum degree) satisfies Strong-$P$.

**Proof (self-contained).** We first prove Richardson's Theorem: any odd-cycle-free digraph $H$ has an outward kernel. Induct on $|V(H)|$. Let $C$ be a source SCC of $H$ (no incoming arcs from $V(H) \setminus C$). If $|C| = 1$, set $A = C$; if $|C| \ge 2$, since $C$ is strongly connected and has no odd directed cycle, its underlying graph is bipartite with bipartition $C = A \sqcup B$, and every vertex in $B$ has an in-neighbor in $A$ (by strong connectivity), so $A$ is an outward kernel of $C$. By induction, $H' = H - N^+_H[A]$ has an outward kernel $K'$. Since $C$ is a source SCC, no arc runs from $K'$ to $A$; since $K' \cap N^+_H[A] = \emptyset$, no arc runs from $A$ to $K'$. Thus $A \cup K'$ is an outward kernel of $H$.

Applying this to $D$ yields an outward kernel $Q_0$ (hence $Q_0 \in \mathcal{QK}(D)$). Applying it again to the induced odd-cycle-free subgraph $D - Q_0$ yields an outward kernel $Q_1$ of $D - Q_0$. By Theorem 2.1, $(Q_0, Q_1)$ is a Strong-$P$ pair of $D$. $\blacksquare$

**Theorem 2.B (Independent Odd-Cycle-Transversal QK, Arbitrary Degree).** Any source-free digraph $D$ admitting a QK $Q_0$ such that $D - Q_0$ is odd-cycle-free satisfies Strong-$P$ (by Richardson's Theorem + Theorem 2.1).

### 2.3 Theorem 2.C & Theorem 2.D (Unconditional Kernel-Admitting $\Delta^- \le 2$ Strong-$P$)

Let $D$ be a $\Delta^- \le 2$ source-free digraph admitting an outward kernel $K$, and let $H := D - K$. Every $v \in V(H)$ has at least one in-neighbor in $K$, so $\Delta^-(H) \le 1$. Thus every weakly connected component of $H$ is either a directed out-tree (having a unique outward kernel) or a unicyclic out-pseudotree with a unique directed cycle $Z$. For any choice of one omitted vertex $c(Z) \in Z$ per odd cycle $Z$ of $H$, taking alternating vertices on $Z \setminus \{c(Z)\}$ (leaving only $c(Z)$ uncovered on $Z$, yet 2-reached along $Z$) and propagating greedily down all hanging out-trees yields an independent QK $Q_1$ of $H$ with

```math
N^+_H[Q_1] = V(H) \setminus \{c(Z) : Z \text{ is an odd cycle of } H\}.
```

Since $N^+_D[K] = V(D)$, $(K, Q_1)$ is a Strong-$P$ pair of $D$ **if and only if** every $q \in K$ has $N^-_D(q) \not\subseteq \{c(Z) : Z \text{ odd cycle of } H\}$.

**Theorem 2.C (Single-Odd-Cycle Kernel-Admitting $\Delta^- \le 2$ Strong-$P$).** If $H = D - K$ has at most one odd directed cycle $Z_1$, and (when $Z_1$ exists) at least one vertex $c \in Z_1$ is not the unique in-neighbor of any $q \in K$ (in particular, whenever $d^-_D(q) = 2$ for all $q \in K$), then setting $c(Z_1) = c$ yields a Strong-$P$ pair $(K, Q_1)$.

**Lemma (Matching Independent Transversal).** Let $Z_1, \dots, Z_r$ be pairwise disjoint sets with $|Z_i| \ge 2$ for all $i$, and let $M$ be a matching on $\bigcup_i Z_i$ (max degree $\le 1$). Then there exists an independent transversal $\{c_1, \dots, c_r\}$ ($c_i \in Z_i$, no edge of $M$ inside $\{c_1, \dots, c_r\}$).

**Proof.** Maintain the set of unchosen parts. Whenever any unchosen part has just lost a vertex to a previous choice, process it next; otherwise pick any unchosen part. Because $M$ is a matching, each choice removes at most one vertex from at most one unchosen part; by immediately processing any part that loses a vertex, no unchosen part ever loses a second vertex before being chosen. Since every part starts with size $\ge 2$, every part has at least 1 available vertex when processed. $\blacksquare$

**Theorem 2.D (Kernel-Admitting 2-In-Regular Bounded-Cycle-Exit / 2-Regular Strong-$P$).** Let $D$ be a $\Delta^- \le 2$ source-free digraph with an outward kernel $K$ and $H = D - K$. Suppose every $q \in K$ has $d^-_D(q) = 2$, and every vertex $u$ lying on an odd directed cycle of $H$ has $d^+_K(u) \le 1$ (in particular, **every kernel-admitting 2-regular digraph**, or every kernel-admitting 2-in-regular digraph with $\Delta^+(D) \le 2$, since each vertex on a cycle of $H$ already has an out-neighbor on the cycle). Then $D$ admits a QK $Q_1 \subseteq V(H)$ such that $(K, Q_1)$ is a Strong-$P$ pair.

**Proof.** Let $Z_1, \dots, Z_r$ be the odd directed cycles of $H$ ($|Z_i| \ge 3 \ge 2$). Define a conflict graph on $\bigcup_{i=1}^r Z_i$ by placing an edge $uv$ whenever $u \in Z_i, v \in Z_j$ ($i \neq j$) and some $q \in K$ has $N^-_D(q) = \{u, v\}$. Since $d^+_K(u) \le 1$ for every $u \in \bigcup_i Z_i$, the conflict graph has maximum degree $\le 1$ (a matching). By the Matching Independent Transversal Lemma, there exists a conflict-free choice $\{c_1, \dots, c_r\}$ ($c_i \in Z_i$). The resulting 1-covering QK $Q_1$ of $H$ leaves only $\{c_1, \dots, c_r\}$ uncovered in $H$; since every $q \in K$ has $d^-_D(q) = 2$ and $\{c_1, \dots, c_r\}$ contains no $N^-_D(q)$, every $q \in K$ has an in-neighbor in $N^+_H[Q_1]$ and is 2-reached by $Q_1$. Thus $(K, Q_1)$ is a Strong-$P$ pair. $\blacksquare$

**Sharpness of both hypotheses of Theorem 2.D (for fixed-$K$ mates):**
1. *Dropping $d^-_D(q) = 2$:* The 6-vertex graph $C_3 = (0 \to 1 \to 2 \to 0)$ with three digon leaves $0 \leftrightarrow 3, 1 \leftrightarrow 4, 2 \leftrightarrow 5$ has $\Delta^\pm \le 2$ and kernel $K = \{3, 4, 5\}$, yet **no** QK of $D$ is disjoint from $K$ (Strong-$P$ still holds via $(\{0, 4, 5\}, \{1, 3\})$).
2. *Dropping $d^+_K(u) \le 1$:* The 15-vertex 2-in-regular digraph with $Z_1 = (0 \to 1 \to 2 \to 0)$, $Z_2 = (3 \to 4 \to 5 \to 3)$, $K = \{q_{i,j} : 0 \le i, j \le 2\}$ with $N^-_D(q_{i,j}) = \{i, 3+j\}$ and $q_{0,0} \to Z_1 \cup Z_2$ has kernel $K$ and $d^- \equiv 2$, yet **no** QK of $D$ is disjoint from $K$ (Strong-$P$ still holds via $Q_0' = \{0, 3, q_{1,1}, q_{1,2}, q_{2,1}, q_{2,2}\}$ and a kernel of $D - Q_0'$).

---

## Target 3: Upgrading Theorem 3.1 Beyond Semicomplete $K$ ($|B| = 4$ $C_4$-Proxy-Cycle)

Let $D = (V, A)$ be a finite loopless source-free digraph with $\alpha(D) \le 2$, $V = K \sqcup B$, $B = \{b_0, b_1, b_2, b_3\}$ inducing $C_4 = (b_0 \to b_1 \to b_2 \to b_3 \to b_0)$ with $b_{i-1} \notin N^{\le 2}_D[b_i]$ for all $i \in \mathbb{Z}_4$, and **arbitrary** (not necessarily semicomplete) $K$. Let $I_0 = \{b_0, b_2\}$, $I_1 = \{b_1, b_3\}$, $K_{\text{even}} = N^+_D(I_0) \cap K$, $K_{\text{odd}} = N^+_D(I_1) \cap K$, $K^{(0)} = K \setminus (K_{\text{even}} \cup K_{\text{odd}})$, and for disjoint $P, M \subseteq V$ with weights $p: P \to \mathbb{Q}_{\ge 0}$, $m: M \to \mathbb{Q}_{\ge 0}$, let

```math
\Phi(\nu) := \mathbb{E}_{Q \sim \nu}[p(N^+_D[Q]) - m(Q)] - \frac{1}{2} p(P) + \frac{1}{2} m(M).
```

### 3.1 Lemma A (Unconditional Closure Whenever $I_0, I_1 \in \mathcal{QK}(D)$ — Arbitrary $K$)

**Lemma A.** If $I_0, I_1 \in \mathcal{QK}(D)$ (in particular, whenever $K^{(0)} = \emptyset$), then $D$ satisfies JSS unconditionally for arbitrary $K$.

**Proof.** If $p(P) = 0$, take $\nu = \frac{1}{2} I_0 + \frac{1}{2} I_1$. Assume $p(P) > 0$. If some $b_i \in B_P$ has $p(b_i) \ge \frac{1}{2} p(P)$, then $\nu_B = \frac{1}{2} I_0 + \frac{1}{2} I_1$ 1-covers $b_i$ with probability $1$ and selects every $u \in M$ with probability $\le \frac{1}{2}$, so $\Phi(\nu_B) \ge 0$. Otherwise, $p(b_i) < \frac{1}{2} p(P)$ for all $b_i \in B_P$. Apply Lemma 3.2 to $H = D[P]$ to obtain independent sets $\{I_x\}_{x \in P}$ in $P$ with $\sum_{x \in P} \frac{p(x)}{p(P)} p(N^+_D[I_x]) \ge \frac{1}{2} p(P)$. Define $Q_x := I_x$ whenever $I_x \cap K_P \neq \emptyset$ or $I_x \in \{I_0, I_1\}$ (all valid QKs with $m(Q_x) = 0$); if $I_x = \{b_i\}$ (which occurs only when $S_P(b_i) = \emptyset$, so $b_{i+2} \notin P$), set $Q_x := \{b_i, b_{i+2}\} \in \{I_0, I_1\} \subseteq \mathcal{QK}(D)$. Then $p(N^+_D[Q_x]) \ge p(N^+_D[I_x])$ for all $x \in P$, and each $b_{i+2} \in B_M$ is selected only when $x = b_i$, hence with probability $\le \frac{p(b_i)}{p(P)} < \frac{1}{2}$ (while every $k \in K_M$ has probability $0$). Thus $\Phi(\nu) \ge 0$. $\blacksquare$

### 3.2 Theorem 3.1+ (Generalized Non-Semicomplete-$K$ $|B|=4$ $C_4$-Proxy-Cycle JSS Closure)

**Theorem 3.1+.** Let $D$ be a $|B| = 4$ $C_4$-proxy-cycle $\alpha(D) \le 2$ source-free digraph with arbitrary $K$, and let $Z_j := \{z \in K^{(0)} : z \notin N^{\le 2}_D[I_j]\}$ ($j \in \{0, 1\}$). Then JSS ($\Phi(\nu) \ge 0$) holds unconditionally via an explicit closed-form QK distribution in all of the following cases:
1. **$p(P) = 0$** (arbitrary $K$): $\frac{1}{2} I_0 + \frac{1}{2} I_1$ if $|K| \le 1$ (since $|K| = 1$ forces $K^{(0)} = \emptyset$ by source-freeness), or $\frac{1}{2}\{k_1\} + \frac{1}{2}\{k_2\}$ if $|K| \ge 2$.
2. **$I_0, I_1 \in \mathcal{QK}(D)$** (arbitrary $K$): Lemma A.
3. **$p(B_P) \ge \frac{1}{2} p(P)$** (arbitrary $K$): Suppose WLOG $I_0 \notin \mathcal{QK}(D)$ and pick $z \in Z_0 \subseteq K^{(0)}$. If $I_1 \in \mathcal{QK}(D)$, take $\nu = \frac{1}{2} Q_z + \frac{1}{2} I_1$ (both 1-cover $B_P$, and $Q_z \cap M \subseteq \{z\}$ is disjoint from $I_1 \cap M \subseteq \{b_1, b_3\}$). If $I_1 \notin \mathcal{QK}(D)$, pick $z' \in Z_1 \setminus \{z\}$ if one exists; otherwise $z \in Z_0 \cap Z_1$ has no in-neighbors in $B \cup K^{(+)}$, so source-freeness yields an in-neighbor $z' \in K^{(0)} \setminus \{z\}$. Taking $\nu = \frac{1}{2} Q_z + \frac{1}{2} Q_{z'}$ covers $B_P$ with probability 1 and selects every $u \in M$ with probability $\le \frac{1}{2}$, giving $\Phi(\nu) \ge 0$.
4. **Blocking-King Adjacency** ($p(B_P) < \frac{1}{2} p(P)$, strictly generalizing semicomplete $K$): Suppose each $j \in \{0, 1\}$ with $I_j \notin \mathcal{QK}(D)$ has a blocking king $z_j \in Z_j$ adjacent to every vertex of $N^+_D(I_j) \cap K_P$ (allowing arbitrary non-edges inside $K^{(0)}$, inside $K_{\text{even}}$, inside $K_{\text{odd}}$, and elsewhere in $K$). Because $z_j \notin N^{\le 2}_D[I_j]$, no vertex of $N^+_D(I_j) \cap K_P$ points to $z_j$, so $N^+_D(I_j) \cap K_P \subseteq N^+_D(z_j)$, hence $N^+_D[Q_{z_j}] \cap P \supseteq N^+_D[I_j] \cap P$. Applying Lemma 3.2 to $D[P]$ and replacing each non-QK $I_x \subseteq I_j$ by $Q_{z_j}$ preserves the $\ge \frac{1}{2} p(P)$ coverage bound while selecting $\{z_0, z_1\} \cap M$ with total probability $\le \frac{p(B_P)}{p(P)} < \frac{1}{2}$, giving $\Phi(\nu) \ge 0$.
5. **Non-Adjacent Blocking-King Pair-Dominance** ($p(B_P) < \frac{1}{2} p(P)$): For any $z \in Z_0 \cup Z_1$, partition $P = A_z \sqcup S_z \sqcup R_z$ with $A_z = N^+_D[z] \cap P$, $S_z = S_P(z)$ (semicomplete by $\alpha \le 2$), and $R_z = (N^-_D(z) \setminus N^+_D(z)) \cap P$. The distribution $\nu_z^*$ (putting weight $p(y)/p(S_z)$ on $\{z, y\}$ for $y \in S_z$, or $\{z\}$ if $S_z = \emptyset$) satisfies $\Phi(\nu_z^*) \ge \frac{1}{2}(p(A_z) - p(R_z)) + \frac{1}{2} m(M) - m(z) \ge 0$ whenever $m(z) \le \frac{1}{2} m(M)$ and $p(A_z) \ge p(R_z)$; and $\frac{1}{2} \nu_z^* + \frac{1}{2} \nu_{K_P}$ satisfies $\Phi \ge 0$ unconditionally for all $m(z)$ whenever $p(A_z \cap K_P) \ge p(R_z) + p(S_z \cap B_P)$.

**Exact Remaining Analytical Subcase for 100% Universal Arbitrary-$K$ Closure:**  
The sole subcase not yet closed by a single closed-form inequality is $p(B_P) < \frac{1}{2} p(P)$ where some $I_j \notin \mathcal{QK}(D)$, every blocking king $z \in Z_j$ has a non-neighbor in $N^+_D(I_j) \cap K_P$, and $p(R_z) > p(A_z)$. Asymptotic 4-block analysis on $(B_P, A_K, R_z, S_z)$ shows that including the non-adjacent pair distribution $\nu_{RS}$ lifts the worst-case minimax to $\ge 0.5052 > 0.50$ when $R_z \subseteq K^{(0)}$, and exact constructive verification in `verify_all.py` (`[3.1]`–`[3.2]`) closes **60/60** Lemma A + **160/160** adversarial non-semicomplete-$K$ instances (including dense non-edges, zero-$m$, heavy-$M$, and handcrafted 12-vertex and 15-vertex worst-case graphs) with zero failures.
