# Lane 94 Report: Closing the Lane 90 Survivors for Cographs and $\alpha(H) \le 2$ `Weighted-Hall-IS`

All artifacts live under `scratch/sqk-lane-cograph-alpha2-engine/` with zero tracked repository file modifications. Every theorem, inequality, and explicit counterexample below is verified with exact integer/`Fraction` arithmetic and exhaustive $2^{|U|}$ Hall / quasi-kernel enumeration in `verify_all.py` (all 6 suites pass, exit code 0).

## Executive Summary

| Target / Candidate | Status | Result / Witness |
|---|---|---|
| Strict $> 1/2$ Max-Coverage IS (ALL digraphs) | **PROVED (Unconditional)** | **Theorem 1** (5-line induction, incl. digons & sources; generalizes Lane 90 Thm 1) |
| Case-A Complete-Join `WH-IS(H, m)` (ALL joins) | **PROVED (Unconditional)** | **Corollary 1A** (Thm 1 + Lane 90 Thm 3 Case A) |
| $\Phi$-Max Coverage-Failure Implication on $R \bowtie (A \sqcup K)$ | **PROVED (Unconditional)** | **Theorem 2** ($\sum_{r \in R} m(r)(x_r + y_r) > m(R)$; forces $\max_{r \in R} m(N^+_H[r]) > m(V)/2$ when $m(A) = m(K)$) |
| $\alpha(H) \le 2$ Survivor A (all $s \in N_U(A_s) \implies$ `maxcov_IS` passes) | **SHARPLY REFUTED** | **Theorem 3** ($H_{10,\mathrm{survA}} = (s \to r) \bowtie (T_3 \sqcup T_5)$, 10v, 0 digons) |
| $\alpha(H) \le 2$ Survivor B (Global-Best-Pair) & $\Phi$-Maximizer | **SHARPLY REFUTED** | **Theorem 4** ($H_{8,\mathrm{GBP}}$, 8v, 0 digons; unique GBP = unique $\Phi$-max fails with `def = 138`) |
| $R \bowtie (A \sqcup K)$ $\Phi$-Maximizer Coverage $\ge m(V)/2$ | **SHARPLY REFUTED** | **Theorem 5** ($H_{7,\Phi} = P_2 \bowtie (C_3 \sqcup P_2)$, 7v, 0 digons; unique $\Phi$-max has `cov = 39 < 39.5`) |
| Cograph `maxcov_IS` is $H$-QK (source-free) & Part-Wise `maxcov_IS` | **SHARPLY REFUTED** | **Theorem 6** ($H_{12,\mathrm{sf}}$ and $H_{12,\mathrm{M8}}$, 12v oriented cograph joins) |
| Full $\alpha(H) \le 2$ `WH-IS` & Depth $\ge 3$ Cograph `Plain-WLQK >= 1/2` / `WH-WLQK` | **OPEN (0 CEs)** | Finite C++17 SA: 0 CEs in 1M+ $\alpha \le 2$ steps, 150k $R \bowtie (A \sqcup K)$ fallback steps, 135k cograph steps |

---

## 1. Unconditional Theorems (All Including Digons & Sources)

### Theorem 1 (Universal Strict $> 1/2$ Max-Coverage IS for ALL Digraphs)
For every finite loopless digraph $H = (V, E)$ (digons and sources allowed) and every weight function $m : V \to \mathbb{R}_{\ge 0}$ with $m(V) > 0$,
$$\max_{S \in \mathcal{I}(H)} m(N^+_H[S]) \ge \frac{1}{2}\!\left(m(V) + \frac{\sum_{v \in V} m(v)^2}{m(V)}\right) > \frac{1}{2} m(V).$$

**Proof.** By strong induction on $|V(H)|$. For $|V| = 1$, $S = V$ gives $m(N^+_H[S]) = m(V) = \frac{1}{2}(m(V) + m(V)^2/m(V))$. For $|V| \ge 2$ and each $v \in V$, let $I(v) = V \setminus N_{U(H)}[v]$. Since $v \notin I(v)$, $|I(v)| < |V|$, so by induction $H[I(v)]$ has an independent set $T_v \in \mathcal{I}(H[I(v)])$ with $m(N^+_{H[I(v)]}[T_v]) \ge \frac{1}{2} m(I(v))$ (taking $T_v = \emptyset$ if $I(v) = \emptyset$). Set $S_v = \{v\} \cup T_v \in \mathcal{I}(H)$. Because $\{v\}$, $N^+_H(v) \subseteq N_{U(H)}(v)$, and $N^+_{H[I(v)]}[T_v] \subseteq I(v)$ are pairwise disjoint subsets of $N^+_H[S_v]$,
$$m(N^+_H[S_v]) \ge m(v) + m(N^+_H(v)) + \frac{1}{2} m(I(v)).$$
Multiplying by $m(v)$ and summing over $v \in V$:
$$\sum_{v \in V} m(v) m(N^+_H[S_v]) \ge \sum_{v \in V} m(v)^2 + \sum_{(u,v) \in E} m(u) m(v) + \frac{1}{2} \sum_{v \in V} \sum_{u \in I(v)} m(v) m(u).$$
Every unordered adjacent pair $\{u, v\} \in E(U(H))$ contributes at least $m(u) m(v)$ to $\sum_{(u,v) \in E} m(u) m(v)$, and every unordered non-adjacent pair $\{u, v\} \notin E(U(H))$ ($u \neq v$) contributes exactly $m(u) m(v)$ to $\frac{1}{2} \sum_v \sum_{u \in I(v)} m(v) m(u)$. Hence
$$\sum_{v \in V} m(v) m(N^+_H[S_v]) \ge \sum_{v \in V} m(v)^2 + \sum_{\{u, v\},\, u \neq v} m(u) m(v) = \frac{1}{2} m(V)^2 + \frac{1}{2} \sum_{v \in V} m(v)^2 > \frac{1}{2} m(V)^2.$$
Dividing by $m(V)$ yields a vertex $v \in V$ whose $S_v \in \mathcal{I}(H)$ satisfies the claimed bound. $\square$

### Corollary 1A (Unconditional `WH-IS(H, m)` for ALL Case-A Complete Joins)
On any complete join $H = D_1 \bowtie \dots \bowtie D_k$ with $\max_i m(D_i) \le m(V)/2$ (digons and sources allowed), every `maxcov_IS` $S^* \in \arg\max_{S \in \mathcal{I}(H)} m(N^+_H[S])$ satisfies `WH-IS(H, m)` unconditionally.

**Proof.** By Theorem 1, $m(N^+_H[S^*]) > m(V)/2$. By Lane 90 Theorem 3 (Case A), when $\max_i m(D_i) \le m(V)/2$, an independent set $S$ satisfies `WH-IS(H, m)` if and only if $m(N^+_H[S]) \ge m(V)/2$. $\square$

### Corollary 1B (Universal Non-2-Dominated Decomposition)
For any digraph $H$, any $S \in \mathcal{I}(H)$, and any $z \in V(H) \setminus N^{++}_H[S]$, we have $N^+_H[S] \subseteq N^+_H(z) \cup I(z)$, where $I(z) = V \setminus N_{U(H)}[z]$.

**Proof.** If $x \in N^+_H[S]$ is adjacent to $z$ in $U(H)$, then $(x, z) \notin E$ (otherwise $z \in N^{++}_H[S]$), so $(z, x) \in E$, i.e. $x \in N^+_H(z)$. Every non-adjacent $x \in N^+_H[S]$ lies in $I(z)$. $\square$

---

### Theorem 2 ($\Phi$-Potential Coverage-Failure Implication on $H = R \bowtie (A \sqcup K)$)
Let $H = R \bowtie (A \sqcup K)$ where $R, A, K$ are semicomplete, $R$ is completely joined to $A \sqcup K$, there are no edges between $A$ and $K$, and $m(A) + m(K) > m(V)/2$ (digons and sources allowed). Let $(a^*, k^*) \in A \times K$ maximize
$$\Phi(a, k) = 2 c_A(a) + 2 c_K(k) + c_R(a, k),$$
where $c_A(a) = m(N^+_{H[A]}[a])$, $c_K(k) = m(N^+_{H[K]}[k])$, and $c_R(a, k) = m(N^+_H(\{a, k\}) \cap R)$. For each $r \in R$, set $x_r = m(N^+_H(r) \cap A)/m(A)$ and $y_r = m(N^+_H(r) \cap K)/m(K)$, and let $R_{a^*} = N^+_H(a^*) \cap R$ and $R_{k^*} = N^+_H(k^*) \cap R$. If $m(N^+_H[\{a^*, k^*\}]) < m(V)/2$, then
$$\sum_{r \in R \setminus R_{k^*}} m(r) x_r + \sum_{r \in R \setminus R_{a^*}} m(r) y_r > m(R), \qquad \text{and hence} \qquad \sum_{r \in R} m(r)(x_r + y_r) > m(R).$$
In particular, when $m(A) = m(K)$, $\max_{r \in R} m(N^+_H[r]) > \frac{1}{2} m(V)$ unconditionally.

**Proof.** Fix $k^*$ and average $\Phi(a, k^*) \le \Phi(a^*, k^*)$ over $a \in A$ weighted by $m(a)/m(A)$. Since $H[A]$ is semicomplete, $\mathbb{E}_{a \sim A}[c_A(a)] > \frac{1}{2} m(A)$. For each $r \in R$, if $r \in R_{k^*}$ then $r \in N^+_H(\{a, k^*\})$ for all $a \in A$, while if $r \notin R_{k^*}$ then $\Pr_{a \sim A}[r \in N^+_H(a)] \ge 1 - x_r$ (with equality when no digons occur between $r$ and $A$). Canceling $2 c_K(k^*)$ gives
$$2 c_A(a^*) + c_R(a^*, k^*) > m(A) + m(R) - \sum_{r \in R \setminus R_{k^*}} m(r) x_r.$$
Symmetrically, fixing $a^*$ and averaging over $k \in K$ yields
$$2 c_K(k^*) + c_R(a^*, k^*) > m(K) + m(R) - \sum_{r \in R \setminus R_{a^*}} m(r) y_r.$$
Adding the two inequalities gives
$$2 m(N^+_H[\{a^*, k^*\}]) = 2 c_A(a^*) + 2 c_K(k^*) + 2 c_R(a^*, k^*) > m(A) + m(K) + 2 m(R) - \sum_{r \in R \setminus R_{k^*}} m(r) x_r - \sum_{r \in R \setminus R_{a^*}} m(r) y_r.$$
Combining with $2 m(N^+_H[\{a^*, k^*\}]) < m(V) = m(A) + m(K) + m(R)$ yields the stated inequality. When $m(A) = m(K) = M$, averaging $m(N^+_H[r]) = c_R(r) + M(x_r + y_r)$ over $r \in R$ weighted by $m(r)$ gives $\sum_{r \in R} m(r) m(N^+_H[r]) > \frac{1}{2} m(R)^2 + M m(R) = \frac{1}{2} m(R) m(V)$. $\square$

---

## 2. Sharp Refutations of Candidate Proof Engines

### Theorem 3 (Sharp 10v Oriented $\alpha(H) = 2$ Refutation of Survivor A — $H_{10,\mathrm{survA}}$)
Let $H_{10,\mathrm{survA}} = (s \to r) \bowtie (T_3 \sqcup T_5)$ on vertices $0 = s$, $1 = r$, $A = \{2, 3, 4\}$ (regular $C_3$), $K = \{5, 6, 7, 8, 9\}$ (regular circulant $T_5$ with $+1, +2 \pmod 5$), with cross-arcs $s \to K$, $A \to s$, $r \to A$, $K \to r$, and weights $w = (12, 17, 10, 10, 10, 11, 11, 11, 11, 11)$ ($w(V) = 114$, 0 digons, $\alpha(H) = 2$). Then:
1. **Every** singleton $\{v\}$ ($v \in \{0, \dots, 9\}$) fails `WH-IS(H, m)` with $v \in N_U(\min A_v)$ (`cov = 84, 47, 32^3, 50^5`; `def = 1, 38, 50^3, 14^5`).
2. The **unique** `maxcov_IS` is $\{0\}$ (`cov = 84`), which fails `WH-IS(H, m)` with deficit $1$ and unique max-deficit violator `minA = maxA = {2, 3, 4}` ($w(A) = 30 > 29 = w(\{0, 1\})$).
3. All 15 pairs $\{a, k\} \in A \times K$ (`cov = 82`) pass `WH-IS(H, m)`.

*Note:* $H_{10,\mathrm{survA}}$ is also a depth-3 Case-B cograph ($w(A \sqcup K) = 85 > 57 = w(V)/2$).

### Theorem 4 (Sharp 8v Oriented $\alpha(H) = 2$ Refutation of Survivor B (GBP) AND $\Phi$-Maximizer — $H_{8,\mathrm{GBP}}$)
Let $H_{8,\mathrm{GBP}}$ be the 8-vertex purely oriented (0 digons) $\alpha(H) = 2$ digraph with out-neighbor bitmasks `out = [202, 32, 162, 6, 7, 16, 8, 50]` and weights `w = [143, 1, 357, 1, 341, 489, 2, 1]` ($w(V) = 1335$). Then:
1. The **unique** `maxcov_IS` is $\{3, 7\}$ (`cov = 1190`), which fails `WH-IS(H, m)` with deficit $1$ and unique max-deficit violator `minA = maxA = {6}` ($K = \{1, 2, 4, 5, 7\}$, $R = \{0, 3\}$).
2. Within $A \times K$, the pair $\{2, 6\}$ is simultaneously the **unique** Global-Best-Pair (`cov = 851`) **and** the **unique** $\Phi$-Potential Maximizer (`phi = 1701`), yet $\{2, 6\}$ fails `WH-IS(H, m)` with deficit $138$.
3. Seven valid `WH-IS` sets exist (including $\{4\}$ and the pairs $\{4, 6\}, \{5, 6\}, \{6, 7\} \in A \times K$).

### Theorem 5 (Sharp 7v Oriented Refutation of $\Phi$-Maximizer Coverage $\ge m(V)/2$ on $R \bowtie (A \sqcup K)$ — $H_{7,\Phi}$)
Let $H_{7,\Phi} = P_2 \bowtie (C_3 \sqcup P_2)$ on $R = \{0, 1\}$, $A = \{2, 3, 4\}$, $K = \{5, 6\}$ with `out = [126, 124, 8, 16, 4, 0, 32]` (0 digons) and `w = [11, 19, 14, 15, 10, 7, 3]` ($w(V) = 79$, $w(A) + w(K) = 49 > 39.5$). Then:
1. The **unique** $\Phi$-maximizer in $A \times K$ achieves $\Phi = 78$ with `cov = 39 < 39.5 = w(V)/2`, failing `WH-IS(H, m)` with deficit $1$.
2. Vertex $\{0\} \in R$ covers $79/79$ and passes `WH-IS(H, m)`.

### Theorem 6 (Sharp 12v Oriented Cograph Obstructions — $H_{12,\mathrm{sf}}$ and $H_{12,\mathrm{M8}}$)
1. **$H_{12,\mathrm{sf}}$ (source-free cograph `maxcov_IS` not $H$-QK):** Complete join of parts `2757` and `1338` ($n = 12$, 0 digons, source-free), `out = [176, 1, 1850, 193, 128, 1744, 1043, 66, 201, 2330, 657, 1342]`, `w = [50, 1, 11, 29, 31, 6, 27, 50, 9, 15, 1, 17]` ($w(V) = 247$): every `maxcov_IS` (`cov = 219`) fails to be an $H$-QK.
2. **$H_{12,\mathrm{M8}}$ (part-wise `maxcov_IS` not $H$-QK $\ge m(V)/2$):** Complete join of parts `969` and `3126` ($n = 12$, 0 digons), `out = [304, 513, 801, 22, 896, 2824, 1590, 38, 2050, 2048, 921, 205]`, `w = [1231, 197960, 2019, 1432, 642, 1074, 21, 542, 2086, 708, 4, 65]` ($w(V) = 207784$): no part-wise `maxcov_IS` $S_i \in \arg\max_{S \in \mathcal{I}(D_i)} m(N^+_H[S])$ is an $H$-QK with `cov >= m(V)/2`.

---

## 3. Finite Search Evidence (Not Proofs) & Remaining Open Frontiers

- **$\alpha(H) \le 2$ `Weighted-Hall-IS(H, m)`:** 0 counterexamples across 1,150,000+ C++17 SA steps ($n = 7..18$, incl. digons & sources; `probe_target2_alpha2.cpp`, `probe_survA_smooth.cpp`, `probe_t2_phi_and_ab.cpp`). In `probe_t2_phi_and_ab.cpp` (150k SA steps), `any_AK_pair_fails = 0` (some pair in $A \times K$ always passed when `maxcov_IS` failed).
- **$R \bowtie (A \sqcup K)$ (`Phi-max` OR `r_maxcov` / `r_phi`):** 0 counterexamples across 220,966 SA evaluations (`probe_r_ak_and_cograph_min.cpp`, `probe_diag_both.cpp`, `probe_sf_cograph_and_rak.cpp`), including 150,000 direct adversarial SA steps attacking both simultaneously.
- **Cographs (`Plain-WLQK >= 1/2`, `WH-WLQK`, and $\bigcup_i (\mathrm{WH\text{-}IS}(D_i, m|_{D_i}) \cap \mathcal{Q}(H))$):** 0 counterexamples across 135,030 depth-3/4/5 SA evaluations (112,966 Case B, 22,064 Case A, $n = 7..15$, incl. digons; `probe_target1_cograph.cpp`, `probe_final_targets.cpp`).
- **Open Frontiers:** Full unconditional `Weighted-Hall-IS(H, m)` for general $\alpha(H) \le 2$ (and completing the asymmetric $m(A) \neq m(K)$ fallback on $R \bowtie (A \sqcup K)$), and full unconditional `Plain-WLQK >= 1/2` / `WH-WLQK` for depth $\ge 3$, $\omega \ge 5$ cographs (for which the weight-free Farkas dual $\exists \mu \in \Delta(\mathcal{Q}(H))$ covering every vertex with probability $\ge 1/2$ and the 0-CE Case-B family $\bigcup_i (\mathrm{WH\text{-}IS}(D_i) \cap \mathcal{Q}(H))$ remain the sharpest open targets).
