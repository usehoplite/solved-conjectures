# Weighted-Hall-WLQK & `Hd3_any` on 2-KP, Quasi-Transitive, and Unblocked Digraphs

## Summary of Results

1. **Theorem 1.1 (Unconditional `Weighted-Hall-WLQK` for ALL 2-KP Digraphs, incl. digons & sources):**
   Every finite loopless 2-KP digraph $H$ ($V(H) = A_1 \sqcup A_2$ with both $H[A_1], H[A_2]$ out-kernel-perfect) and every nonnegative real weight vector $m: V(H) \to \mathbb{R}_{\ge 0}$ satisfies `Weighted-Hall-WLQK(H, m)`.
   - **Immediate corollaries:** Unconditionally closes `Weighted-Hall-WLQK` (and hence `Hd3_any` on all large-sink-bag extensions $H^+(M \cdot m)$) for **all 4-colorable ($\chi \le 4$), 3-colorable ($\chi \le 3$), 2-acyclic ($\vec{\chi} \le 2$), planar, OKP-FVS, and 1-KP / bipartite** digraphs. Any counterexample to `Weighted-Hall-WLQK` must be **non-2-KP** (in particular $\chi(H) \ge 5$ and $\vec{\chi}(H) \ge 3$).
2. **Theorem 1.2 (Unconditional `Weighted-Hall-WLQK` for ALL Quasi-Transitive Digraphs, incl. digons & sources):**
   Every finite loopless quasi-transitive digraph $H$ and every $m: V(H) \to \mathbb{R}_{\ge 0}$ satisfies `Weighted-Hall-WLQK(H, m)`, via Bang-Jensen–Huang decomposition and an exact skew-symmetric minimax 2-king lemma (covering all **semicomplete / $\alpha = 1$** digraphs with digons and sources).
3. **Proposition 1.3 (Max-Coverage IS Obstruction & Unblocked 2-Step Lift Bridge):**
   - **1.3A (Obstruction):** On the 5-vertex oriented digraph $H_5$ ($0 \to 1 \to 2 \to 3 \to 4 \to 2$) with $m = (10, 1, 1000, 1000, 1000)$, the unique maximum-coverage independent set $S^* = \{1, 3\}$ (coverage $3001$) fails `Weighted-Hall-IS` ($m(\{0\}) = 10 > 1 = m(\{1\})$), while $S' = \{0, 2\}$ passes.
   - **1.3B (Unblocked Bridge):** On any unblocked digraph $H$ ($N^-_H(v) \subseteq N^{\le 2+}_H(v)$ for all $v$), Lane 56 Lemma 1 + 2-step unblocked lift gives a 3-line proof of **Strict Plain WLQK $> 1/2$**, and any universal proof of `Weighted-Hall-IS(H, m)` (0 counterexamples across 5,000 random + 11,582 $\chi \ge 5$-seeded SA instances) immediately implies `Weighted-Hall-WLQK(H, m)` for all unblocked digraphs in 3 lines.
4. **Theorem 2.1 (Unconditional `C_H2_allmin` & `C_H3_allmin` for ALL Hereditary SQK Classes):**
   Every finite loopless source-free digraph $D$ in any hereditary class where SQK holds — in particular **all 2-KP, 4-colorable, 2-acyclic, cographs, quasi-transitive, and $\alpha \le 3$** digraphs — satisfies `C_H2_allmin` and `C_H3_allmin` ($|X| \le |B_2(X)| \le |B_3(X)|$ for every dist-$\le 4$ cluster $X$ of every minimum-size QK).
5. **Adversarial Stress-Testing (0 Counterexamples Across All Open Targets):**
   - `Weighted-Hall-WLQK` ($\chi \ge 5$, cographs, unblocked/LIK, sparse non-OKP SA): **0 CEs** across Petersen (400 ori), Grötzsch (400 ori), Mycielski($K_4$) ($\chi = 5$, 200 ori), Paley-7 & 14v extensions, $P_7$-bridge-$P_7$ ($n = 15, \chi = 7$, 6,000 evals), Cographs ($1,500 + 12,000$ evals), High-Diam LIK & Strictly Unblocked (1,800 evals), and joint $(H, m)$ SA ($n = 9..14$, 35,580 strict non-OKP evals, `min_pass(dom1=0) >= 2` everywhere).
   - `Hd3_any` & `Hd3_allmin` on high-diameter **2-KP** (1,247 random + 6,035 SA evals), **Local-In-King-Covered** (800 random + 4,966 SA evals), and **Strictly Unblocked** (3,080 SA evals): **0 CEs**.

---

## Proofs

### Theorem 1.1 (`Weighted-Hall-WLQK` for ALL 2-KP Digraphs)

**Statement.** Let $H = (V, E)$ be a finite loopless digraph (possibly with digons and sources) with partition $V = A_1 \sqcup A_2$ such that $H[A_1]$ and $H[A_2]$ are both out-kernel-perfect (OKP). For every weight function $m: V \to \mathbb{R}_{\ge 0}$, there exists $Q_H \in \mathcal{Q}(H)$ such that for every $A \subseteq V \setminus N^+_H[Q_H]$,

```math
m(A) \le m\bigl(N_{U(H)}(A) \cap N^+_H[Q_H]\bigr).
```

**Proof.** Form the capacitated $s$-$t$ flow network $N$ on $\{s, t\} \cup A_1 \cup A_2$ with arcs $s \to u$ of capacity $m(u)$ ($u \in A_1$), $v \to t$ of capacity $m(v)$ ($v \in A_2$), and $u \to v$ of capacity $+\infty$ whenever $u \in A_1, v \in A_2$, and $\{u, v\} \in E(U(H))$. Let $f^*$ be a maximum $s$-$t$ flow in $N$, let $R$ be the set of vertices reachable from $s$ in the residual network $N_{f^*}$, and set $S = R \cap A_1$ and $T = R \cap A_2$.

1. *No edges between $S$ and $A_2 \setminus T$:* If $u \in S$ and $v \in A_2$ with $\{u, v\} \in E(U(H))$, the infinite-capacity arc $u \to v$ remains residual in $N_{f^*}$, forcing $v \in R \cap A_2 = T$. Thus $N_{U(H)}(S) \cap (A_2 \setminus T) = \emptyset$.
2. *$C = S \sqcup (A_2 \setminus T)$ is OKP:* Since there are no arcs in either direction between $S$ and $A_2 \setminus T$, every induced subgraph $H[C']$ ($C' \subseteq C$) is the disjoint union $H[C' \cap S] \sqcup H[C' \cap (A_2 \setminus T)]$. Because $H[A_1]$ and $H[A_2]$ are OKP, both pieces have out-kernels, whose union is an out-kernel of $H[C']$.
3. *Universal OKP 1-Cover QK (self-contained):* Let $W = V \setminus N^+_H[C]$, pick any $Q_W \in \mathcal{Q}(H[W])$ (Chvátal–Lovász), and let $K'$ be an out-kernel of $H[C \setminus N^+_H(Q_W)]$. Set $Q_H = Q_W \cup K'$. There are no arcs $C \to Q_W$ (by definition of $W$) and no arcs $Q_W \to K'$ (by definition of $K'$), so $Q_H$ is independent. Every $c \in C$ lies in $N^+_H(Q_W) \cup N^+_H[K'] \subseteq N^+_H[Q_H]$, every $x \in N^+_H(C)$ is at distance $\le 2$ from $Q_H$, and every $w \in W$ is at distance $\le 2$ from $Q_W \subseteq Q_H$. Hence $Q_H \in \mathcal{Q}(H)$ and $C \subseteq N^+_H[Q_H]$.
4. *Weighted-Hall inequalities:* For any $u \in A_1 \setminus S$ and $v \in T$, we have $f^*(u, v) = 0$ (otherwise the backward residual arc $v \to u$ would place $u \in R \cap A_1 = S$). Moreover, every $u \in A_1 \setminus S$ has $s \to u$ saturated ($f^*(s, u) = m(u)$), so all flow leaving $u$ enters $N_{U(H)}(u) \cap (A_2 \setminus T)$; hence for every $Y \subseteq A_1 \setminus S$,

```math
m(Y) = \sum_{u \in Y} \sum_{v \in N_{U(H)}(u) \cap (A_2 \setminus T)} f^*(u, v) \le m\bigl(N_{U(H)}(Y) \cap (A_2 \setminus T)\bigr).
```

Similarly, every $v \in T$ has $v \to t$ saturated ($f^*(v, t) = m(v)$, since $t \notin R$), and all flow entering $v$ comes from $N_{U(H)}(v) \cap S$; hence for every $X \subseteq T$,

```math
m(X) = \sum_{v \in X} \sum_{u \in N_{U(H)}(v) \cap S} f^*(u, v) \le m\bigl(N_{U(H)}(X) \cap S\bigr).
```

Now take any $A \subseteq V \setminus N^+_H[Q_H] \subseteq V \setminus C = (A_1 \setminus S) \sqcup T$, and write $Y = A \cap (A_1 \setminus S)$, $X = A \cap T$. Since $S \subseteq A_1$ and $A_2 \setminus T \subseteq A_2$ are disjoint subsets of $C \subseteq N^+_H[Q_H]$,

```math
m(A) = m(Y) + m(X) \le m\bigl(N_{U(H)}(Y) \cap (A_2 \setminus T)\bigr) + m\bigl(N_{U(H)}(X) \cap S\bigr) \le m\bigl(N_{U(H)}(A) \cap N^+_H[Q_H]\bigr). \quad \blacksquare
```

---

### Theorem 1.2 (`Weighted-Hall-WLQK` for ALL Quasi-Transitive Digraphs)

**Statement.** Every finite loopless quasi-transitive digraph $H$ (possibly with digons and sources) and every $m: V(H) \to \mathbb{R}_{\ge 0}$ satisfies `Weighted-Hall-WLQK(H, m)`.

**Proof.** Induct on $|V(H)|$. For $|V(H)| = 1$, $Q_H = V(H)$ leaves $V \setminus N^+_H[Q_H] = \emptyset$. For $|V(H)| \ge 2$, the Bang-Jensen–Huang Decomposition Theorem writes $H = R[W_1, \dots, W_k]$ ($k \ge 2$, each $|W_i| < |V(H)|$, each $W_i$ quasi-transitive) where either:

- **Case 1 ($H$ not strong):** $R$ is transitive acyclic. Let $S(R)$ be the nonempty independent set of sources of $R$. By induction, each $(W_i, m|_{W_i})$ ($i \in S(R)$) has $Q_i \in \mathcal{Q}(W_i)$ satisfying `Weighted-Hall-WLQK`. Set $Q_H = \bigcup_{i \in S(R)} Q_i$. Every non-source block $W_j$ ($j \notin S(R)$) has an in-neighbor $i \in S(R)$, so $W_j \subseteq N^+_H(Q_i) \subseteq N^+_H[Q_H]$. Thus $Q_H \in \mathcal{Q}(H)$ and $V \setminus N^+_H[Q_H] = \bigsqcup_{i \in S(R)} (W_i \setminus N^+_{W_i}[Q_i])$, on which `Weighted-Hall-WLQK` holds blockwise.
- **Case 2 ($H$ strong):** $R$ is strong semicomplete. Define the skew-symmetric matrix $A \in \{-1, 0, +1\}^{k \times k}$ by $A_{ij} = +1$ if $i \to j \not\to i$, $A_{ij} = -1$ if $j \to i \not\to j$, and $A_{ij} = 0$ if $i = j$ or $i \leftrightarrow j$. By von Neumann's Minimax Theorem, there exists $p \in \Delta_k$ with $(p^T A)_j \ge 0$ for all $j$ (equivalently $(A p)_j \le 0$ for all $j$, with $(A p)_r = 0$ for every $r \in \mathrm{supp}(p)$ by complementary slackness).
  - *Every $r \in \mathrm{supp}(p)$ is a 2-king of $R$:* If some $j \notin N^+_R[r]$ had $\mathrm{dist}_R(r, j) > 2$, then for all $i \in N^+_R(r)$ we have $j \to i \not\to j$ ($A_{ji} = +1 \ge A_{ri}$), for $i = r$ we have $A_{jr} = +1 > 0 = A_{rr}$, and for $i \notin N^+_R[r]$ we have $A_{ri} = -1 \le A_{ji}$. Since $p_r > 0$, $(A p)_j > (A p)_r = 0$, contradicting $(A p)_j \le 0$.
  - *Weight balance:* Set $M_j = m(W_j)$. For every $r, j$, $\mathbf{1}[j \in N^+_R(r)] - \mathbf{1}[j \notin N^+_R[r]] \ge A_{rj}$ (strictly greater on digons $r \leftrightarrow j$, equal elsewhere). Taking expectation over $r \sim p$ gives

```math
\sum_{r \in \mathrm{supp}(p)} p_r \left(\sum_{j \in N^+_R(r)} M_j - \sum_{j \notin N^+_R[r]} M_j\right) \ge \sum_j M_j (p^T A)_j \ge 0.
```

Hence there exists a 2-king $r \in \mathrm{supp}(p)$ of $R$ with $\sum_{j \in N^+_R(r)} m(W_j) \ge \sum_{j \notin N^+_R[r]} m(W_j)$. By induction, let $Q_r \in \mathcal{Q}(W_r)$ satisfy `Weighted-Hall-WLQK(W_r, m|_{W_r})`; in particular $m(N^+_{W_r}[Q_r]) \ge m(W_r \setminus N^+_{W_r}[Q_r])$. Since $r$ is a 2-king of $R$, $Q_r \in \mathcal{Q}(H)$ with $N^+_H[Q_r] = N^+_{W_r}[Q_r] \sqcup \bigsqcup_{j \in N^+_R(r)} W_j$. For any $A \subseteq V \setminus N^+_H[Q_r]$: if $A \subseteq W_r$, the inductive hypothesis on $W_r$ gives $m(A) \le m(N_{U(W_r)}(A) \cap N^+_{W_r}[Q_r])$; if $A$ meets some $W_j$ ($j \notin N^+_R[r]$), semicompleteness of $R$ gives $N_{U(H)}(A) \cap N^+_H[Q_r] = N^+_H[Q_r]$, and

```math
m(A) \le m(W_r \setminus N^+_{W_r}[Q_r]) + \sum_{j \notin N^+_R[r]} m(W_j) \le m(N^+_{W_r}[Q_r]) + \sum_{j \in N^+_R(r)} m(W_j) = m(N^+_H[Q_r]). \quad \blacksquare
```

---

### Theorem 2.1 (`C_H2_allmin` & `C_H3_allmin` for Hereditary SQK Classes)

**Statement.** Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs on which SQK holds for all source-free members (e.g., 2-KP, 4-colorable, 2-acyclic, cographs, quasi-transitive, $\alpha \le 3$). Then for every source-free $D \in \mathcal{C}$, every minimum-size QK $Q^*$ of $D$, and every dist-$\le 4$ cluster $X$ of $Q^*$ (connected component of $Q^*$ under $\mathrm{dist}_{U(D)} \le 4$), $|X| \le |B_2(X)| \le |B_3(X)|$.

**Proof.** Let $S = X \cup B_2(X)$, where $B_2(X) = \{v \in V \setminus Q^* : \mathrm{dist}_{U(D)}(X, v) \le 2\}$. Since $\mathrm{dist}_{U(D)}(X, Q^* \setminus X) \ge 5$, no vertex of $S$ is within undirected distance $\le 2$ of $Q^* \setminus X$, so every $v \in S$ is 2-dominated in $D$ by $X$ alone. In particular, every $v \in B_2(X) \setminus B_1(X)$ has an in-neighbor in $B_1(X) \subseteq S$, every $v \in B_1(X)$ is either in $N^+_D(X)$ or has an in-neighbor in $B_2(X)$ (if $v \in N^+_D(N^+_D(X))$, its path from $X$ stays in $B_1(X) \subseteq S$), and every $x \in X$ has an in-neighbor in $B_1(X) \subseteq S$ (since $D$ is source-free). Thus $D[S]$ is source-free and $D[S] \in \mathcal{C}$. Moreover, $X$ is a minimum-size QK of $D[S]$: any smaller $Q'_S \in \mathcal{Q}(D[S])$ has $\mathrm{dist}_{U(D)}(Q'_S, Q^* \setminus X) \ge 5 - 2 = 3 > 1$ and leaves all of $V \setminus S$ 2-dominated by $Q^* \setminus X$, so $(Q^* \setminus X) \cup Q'_S$ would be a strictly smaller QK of $D$. By SQK on $D[S] \in \mathcal{C}$, $|X| = \gamma_{QK}(D[S]) \le |S|/2 = (|X| + |B_2(X)|)/2$, so $|X| \le |B_2(X)| \le |B_3(X)|$. $\blacksquare$

---

## Experimental Summary (All Scripts Under `scratch/sqk-lane-weighted-hall-hd3/`)

| Script | Target & Scope | Evaluations | CEs | Key Metric |
|---|---|---:|---:|---|
| `attack_weighted_hall.cpp` | `Weighted-Hall-WLQK` on Petersen (400 ori), Grötzsch (400 ori), 3-/4-col & general SA ($n=9..14$) | 35,580 strict non-OKP | 0 | `min_pass(dom1=0) >= 2` everywhere |
| `probe_classes_and_hd3.cpp` | 2-KP constructive proof (2,000), Cographs WH-WLQK (1,500), High-diam 2-KP `Hd3` (1,247), LIK `Hd3` & WH (800) | 5,547 | 0 | 2,000/2,000 constructive Thm 1.1 pass |
| `deep_sa_targets.cpp` | Paley-7 & 14v ext, Mycielski($K_4$) ($\chi=5$), 2-KP `Hd3_allmin`/`Hd3_any` SA ($n=12..16$) | 21,005+ | 0 | `Hd3_allmin_fails = 0` on 6,035 2-KP SA |
| `attack_round2.cpp` | Cograph joins $K_a \bowtie E_b$ (12,000), High-diam LIK `Hd3`/WH SA (5,966), $P_7$-bridge-$P_7$ ($n=15, \chi=7$, 6,000) | 23,966 | 0 | `min_pass(dom1=0) >= 4` on all |
| `attack_round3_final.cpp` | `Weighted-Hall-IS` SA ($\chi \ge 5$-seeded, 11,582), Strictly Unblocked `Hd3`/WH SA (3,080 + 800) | 15,462 | 0 | `WH-IS` `min_pass = 1`, 0 CEs |
| `test_wh_is_and_max.cpp` | Random `Weighted-Hall-IS` & Max-Coverage IS ($n=4..11$) | 5,000 | 0 | 0/5,000 random fails (refuted by exact 5v $H_5$) |
| `verify_all.py` | Exact integer/`Fraction` verification of Thms 1.1, 1.2, 2.1, Prop 1.3A/B | 4 suites | 0 | All 4 suites PASS (exit 0) |
