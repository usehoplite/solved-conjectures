# SQK Lane Report: Computational Extremal Probing & Structural Invariant Discovery for Weighted LQK

## 1. Executive Summary

We built fast exact bitmask + two-phase revised-simplex LP solvers (`lqk_solver.cpp`, `sharp_and_orient_sa.cpp`, `sa_trifree.cpp`, `uniform_sa.cpp`, `stress_omega.cpp`, `test_pair_quad.cpp`) for the **LQK minimax value**
$$\mathrm{val}_{\mathrm{LQK}}(D) = \max_{\mu \in \Delta(\mathcal{Q}(D))} \min_{v \in V(D)} \Pr_{Q \sim \mu}[v \in N^+_D[Q]] = \min_{f \in \Delta(V(D))} \max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q])$$
and the **sharp LQK minimax value** $\mathrm{val}_{\mathrm{sharp}}(D) = \min_{f \in \Delta(V)} \max_{Q \in \mathcal{Q}(D)} \left(f(N^+_D(Q)) + \frac{1}{2} f(Q)\right)$.

Across **all 64 digraphs on $n=3$**, **all 4,096 digraphs on $n=4$**, **all 59,049 oriented graphs on $n=5$**, **4,600+ structured digraphs** (Paley tournaments, circulants, lexicographic/Cartesian/tensor products, Petersen, Grötzsch, Chvátal, Clebsch, Paley(17), $R(3,4)$, $R(3,5)$, complements of triangle-free graphs, Kneser $KG(6,2), KG(7,2)$, shift graphs, $\chi=4,5$ Mycielskians), and **$> 500,000$ simulated annealing steps** (including plateau-breaking uniform-weight SA), we discovered a stark extremal picture:

1. **Tournaments are the global extremizers for $\mathrm{val}_{\mathrm{LQK}}(D)$**: Every tight digraph approaching $1/2$ is a tournament (or blow-up of a tournament). Non-tournaments sit strictly and substantially higher—never dropping below $5/8$ on any non-tournament tested, below $2/3$ on any $K_4$-free (or even $K_5$-free!) graph tested, or below $4/5$ on any triangle-free graph tested (even at $\chi = 4, 5$).
2. **Three unconditionally proved universal theorems** emerged directly from the extremal analysis:
   - **Theorem 1 (Exact Semicomplete / Tournament Bound & Quadratic LQK)**: $\max_{Q \in \mathcal{Q}(T)} f(N^+_T[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2 \ge \frac{n+1}{2n}$ for every semicomplete digraph $T$, with equality iff $n$ is odd and $T$ is a regular tournament; and $\mathrm{val}_{\mathrm{sharp}}(T) \ge 1/2$.
   - **Theorem 2 (Kernel-Perfect Subset Coverage Theorem)**: For *every* finite loopless digraph $D$ and *every* subset $S \subseteq V(D)$ such that $D[S]$ is kernel-perfect, there exists $Q \in \mathcal{Q}(D)$ with $S \subseteq N^+_D[Q]$. (Immediately yields universal Pair-Coverage, Weighted LQK for $|\mathrm{supp}(f)| \le 4$, and a 3-line proof of Weighted LQK for $\chi(D) \le 4$.)
   - **Theorem 3 (Kernel-Perfect Expansion Reduction)**: In any minimum-order counterexample $(D, f)$ to Weighted LQK, *every* nonempty kernel-perfect induced subdigraph $D[S]$ satisfies $f(N^+_D(S) \setminus S) > f(S)$.
3. **Four sharp stronger universal conjectures** survived every computational stress test with **zero counterexamples** (Section 4), while one natural dual candidate ($\Pr[v \in Q] \le 1/2$ simultaneously with $\Pr[v \in N^+[Q]] \ge 1/2$ on source-free digraphs) was refuted on $C_3$ with private sinks.

Full Weighted LQK and full SQK remain open; no Lean files were edited.

---

## 2. Computational Extremal Landscape

### 2.1 Exhaustive Small-Order Results (0 LP Failures)

| Class | Count | $\min \mathrm{val}_{\mathrm{LQK}}(D)$ | Extremizers | $\min$ Non-Tournament |
|---|---:|---:|---|---:|
| All loopless digraphs, $n=3$ | 64 | $2/3 = 0.666667$ | $C_3$ (2 orientations) | $1$ |
| All loopless digraphs, $n=4$ | 4,096 | $2/3 = 0.666667$ | $C_3 + 1$ vertex (208 digraphs) | $2/3$ |
| All oriented graphs, $n=5$ | 59,049 | $3/5 = 0.600000$ | Regular tournament $T_5$ (all 24 labelings) | $2/3 = 0.666667$ |

### 2.2 Structured Families & Adversarial Ramsey / High-$\chi$ Stress Tests

| Family | $n$ | $\omega(D)$ | $\chi(D)$ | $\min \mathrm{val}_{\mathrm{LQK}}(D)$ | $\frac{\omega+1}{2\omega}$ | Witness / Notes |
|---|---:|---:|---:|---:|---:|---|
| Paley tournaments $P_p$ | $7,11,19,23$ | $p$ | $p$ | $\frac{p+1}{2p}$ ($0.5217$ at $p=23$) | $\frac{p+1}{2p}$ | Exact equality |
| Even tournaments (SA + 27k rand) | $6,8,10,12$ | $n$ | $n$ | $3/5, 4/7, 26/47, 21/38$ | $\frac{n+1}{2n}$ | Strictly $> \frac{n+1}{2n}$ |
| Lexicographic $T_7[C_3]$ | $21$ | $21$ | $21$ | $11/21 = 0.523810$ | $11/21$ | Tournament |
| Lexicographic $T_7[E_r], T_7[P_r], T_7[K_2]$ | $14, 21$ | $7$ | $7$ | $4/7 = 0.571429$ | $4/7$ | Tight for $\omega=7$ |
| `Circ_16_[1,12,5,10]` (4-reg, non-tourn) | $16$ | $5$ | $\ge 5$ | $5/8 = 0.625000$ | $3/5 = 0.600$ | Exact rational verified ($10/16$) |
| `Lex_C5[C3]` | $15$ | $6$ | $6$ | $2/3 = 0.666667$ | $7/12 = 0.583$ | Non-tournament |
| `Girth4Circ_14_[1,2,3,4]` (girth 4) | $14$ | $5$ | $\ge 5$ | $5/7 = 0.714286$ | $3/5 = 0.600$ | Exact $10/14$; part of $C_{3k+2}(1..k)$ |
| `Girth4Circ_17_[1,2,3,4,5]` (girth 4) | $17$ | $6$ | $\ge 6$ | $12/17 = 0.705882$ | $7/12 = 0.583$ | Exact $12/17$; $\frac{2k+2}{3k+2} \to 2/3$ |
| `Lex_C5[C5]` (girth 4) | $25$ | $4$ | $\ge 7$ | $18/25 = 0.720000$ | $5/8 = 0.625$ | Non-break, girth 4 |
| $R(3,4) = \overline{M_8}$ ($\alpha=2$, 504 orient + SA) | $8$ | $3$ | $4$ | $2/3 = 0.666667$ | $2/3$ | $\mathrm{supp}(f^*) = 3$ ($C_3$) |
| Paley(17) ($\alpha=3$, 8-reg, 316 orient + SA) | $17$ | $3$ | $6$ | $2/3 = 0.666667$ | $2/3$ | Uniform SA: $\ge 14/17$ |
| $\overline{\text{Petersen}}$ ($\alpha=2$, 6-reg, SA) | $10$ | $4$ | $5$ | $2/3 = 0.666667$ | $5/8 = 0.625$ | Uniform SA: $\ge 7/10$ |
| $\overline{C_{13}(1,5)}$ ($\alpha=2$, 8-reg, circ+SA) | $13$ | $4$ | $7$ | $0.685714$ | $5/8 = 0.625$ | Circulants: $9/13, 10/13$ |
| $\overline{\text{Clebsch}}$ ($\alpha=2$, 10-reg, SA) | $16$ | $5$ | $8$ | $0.690171$ | $3/5 = 0.600$ | Uniform SA: $\ge 12/16$ |
| $R(3,5) = C_{13}(1,5)$ (tri-free, 302 orient+SA) | $13$ | $2$ | $4$ | $4/5 = 0.800000$ | $3/4 = 0.750$ | $\mathrm{supp}(f^*) = 5$ ($C_5$) |
| Petersen / Grötzsch / Chvátal / Clebsch | $10..16$ | $2$ | $3,4$ | $4/5 = 0.800000$ | $3/4 = 0.750$ | Unbroken $\ge 4/5$ |
| Mycielski(Grötzsch) ($\chi=5$, tri-free) | $23$ | $2$ | $5$ | $9/10 = 0.900000$ | $3/4 = 0.750$ | 40 random + balanced |
| Mycielski(Mycielski($K_3$)) ($\chi=5$) | $15$ | $3$ | $5$ | $2/3 = 0.666667$ | $2/3$ | 120 orient (incl. digons) |
| Free SA $\omega \le 2$ ($n=8..18$, 125k steps) | $8..18$ | $2$ | var | $4/5 = 0.800000$ | $3/4 = 0.750$ | Uniform cov $\ge (n-1)/n$ |
| Free SA $\omega \le 3$ ($n=8..17$, 125k steps) | $8..17$ | $3$ | var | $2/3 = 0.666667$ | $2/3$ | Never $< 2/3$ |
| Free SA $\omega \le 4$ ($n=7..12$, 150k steps) | $7..12$ | $4$ | var | $2/3 = 0.666667$ | $5/8 = 0.625$ | Never $< 2/3$ |

### 2.3 Key Extremal Observation on `Girth4Circ` (Directed Girth $\ge 4$)

For every $k \ge 1$, the Caccetta–Häggkvist circulant $C_{3k+2}(1, 2, \dots, k)$ has directed girth $4$ (no digons or directed $C_3$), clique number $\omega = k+1$, and maximum QK coverage $2k+2$ (achieved by $Q = \{0, k+1\}$), giving:
$$\mathrm{val}_{\mathrm{LQK}}\big(C_{3k+2}(1, \dots, k)\big) = \frac{2k+2}{3k+2} \searrow \frac{2}{3} \quad (k \to \infty).$$
No directed-girth-$\ge 4$ digraph in our entire search dropped below $2/3$.

---

## 3. Rigorously Proved Theorems

### Theorem 1 (Exact Semicomplete / Tournament Bound & Quadratic LQK)
Let $T = (V, A)$ be any finite loopless semicomplete digraph (at least one arc between every distinct pair of vertices) on $n \ge 1$ vertices. Then for every $f \in \Delta(V)$:
1. There exists a king (hence quasi-kernel) $Q = \{k\} \in \mathcal{Q}(T)$ such that
   $$f(N^+_T[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2 \ge \frac{n+1}{2n}.$$
   In particular, $\mathrm{val}_{\mathrm{LQK}}(T) \ge \frac{n+1}{2n}$, with equality iff $n$ is odd and $T$ is a regular tournament. For every even $n = 2m$, $\mathrm{val}_{\mathrm{LQK}}(T) > \frac{2m+1}{4m}$ strictly.
2. There exists a king $Q = \{k\} \in \mathcal{Q}(T)$ such that $f(N^+_T(k)) + \frac{1}{2} f(k) \ge \frac{1}{2}$, so $\mathrm{val}_{\mathrm{sharp}}(T) \ge \frac{1}{2}$.

**Proof.**
If $u \in V$ is not a king of $T$, there exists $w \in V$ not reachable from $u$ in $\le 2$ steps. Since $T$ is semicomplete, $w \to u$ and $w \to z$ for every $z \in N^+_T(u)$, so $N^+_T[u] \subsetneq N^+_T[w]$ (strict inclusion since $w \notin N^+_T[u]$). Iterating on finite $V$ yields a king $k \in K(T)$ with $N^+_T[u] \subseteq N^+_T[k]$ and $u \in N^+_T(k)$ (if $k \neq u$). Thus:
$$\max_{k \in K(T)} f(N^+_T[k]) = \max_{u \in V} f(N^+_T[u]) \ge \sum_{u \in V} f(u) f(N^+_T[u]).$$
Let $M_{v, u} = \mathbf{1}[v \in N^+_T[u]]$. Since $T$ is semicomplete, $M + M^T \ge J + I$ entrywise, so
$$\sum_{u \in V} f(u) f(N^+_T[u]) = f^T M f = \frac{1}{2} f^T (M + M^T) f \ge \frac{1}{2}\left(\sum_{u \in V} f(u)\right)^2 + \frac{1}{2}\sum_{u \in V} f(u)^2 = \frac{1}{2} + \frac{1}{2}\|f\|_2^2 \ge \frac{1}{2} + \frac{1}{2n}$$
by Cauchy–Schwarz. Equality requires $\|f\|_2^2 = 1/n$ (so $f \equiv 1/n$) and $|N^+_T[u]| = (n+1)/2$ for all $u$, which is impossible for even $n$ and characterizes regular tournaments for odd $n$. For (2), $N^+_T[u] \subsetneq N^+_T[w]$ with $w \to u$ gives $f(N^+_T(w)) + \frac{1}{2}f(w) \ge f(u) + f(N^+_T(u)) \ge \frac{1}{2}f(u) + f(N^+_T(u))$, and $\sum_u f(u)\big(f(N^+_T(u)) + \frac{1}{2}f(u)\big) = f^T M f - \frac{1}{2}\|f\|_2^2 \ge \frac{1}{2}$. $\blacksquare$

---

### Theorem 2 (Kernel-Perfect Subset Coverage Theorem)
Let $D = (V, A)$ be any finite loopless digraph, and let $S \subseteq V$ be any subset whose induced subdigraph $D[S]$ is **kernel-perfect** (every induced subdigraph of $D[S]$ has an out-dominating independent set $K$ with $S' \subseteq N^+_{D[S']}[K]$). Then there exists a quasi-kernel $Q \in \mathcal{Q}(D)$ such that $S \subseteq N^+_D[Q]$.

**Proof.**
Let $D' = D - N^+_D[S]$, and let $Q' \in \mathcal{Q}(D')$ be any quasi-kernel of $D'$ (existing by Chvátal–Lovász). Define $S_0 = S \setminus N^+_D(Q')$. Since $D[S]$ is kernel-perfect, $D[S_0]$ admits a kernel $K \subseteq S_0$ (an independent set with $S_0 \subseteq N^+_{D[S_0]}[K]$). Set $Q = Q' \cup K$.
- **Independence**: $Q'$ and $K$ are independent. There is no arc from $K \subseteq S$ to $Q' \subseteq V \setminus N^+_D[S]$ by definition of $D'$, and no arc from $Q'$ to $K \subseteq S_0$ by definition of $S_0$. Thus $Q$ is independent.
- **Coverage of $S$**: Every $x \in S \setminus S_0$ lies in $N^+_D(Q') \subseteq N^+_D[Q]$, and every $x \in S_0$ lies in $N^+_{D[S_0]}[K] \subseteq N^+_D[Q]$. Hence $S \subseteq N^+_D[Q]$.
- **2-step absorption**: Every $z \in V(D')$ lies in $N^{\le 2}_{D'}[Q'] \subseteq N^{\le 2}_D[Q]$; every $x \in S$ lies in $N^+_D[Q]$; and every $y \in N^+_D(S) \setminus S$ has an in-neighbor $x \in S \subseteq N^+_D[Q]$, so $y \in N^{\le 2}_D[Q]$.
Thus $Q \in \mathcal{Q}(D)$ and $S \subseteq N^+_D[Q]$. $\blacksquare$

**Immediate Corollaries of Theorem 2:**
- **Universal Pair-Coverage**: Every 2-vertex digraph is kernel-perfect, so for all $u, v \in V(D)$, $\exists Q \in \mathcal{Q}(D)$ with $\{u, v\} \subseteq N^+_D[Q]$. (Verified independently on all 59,049 $n=5$ oriented graphs + 36,000 random $n=6..10$ digraphs.)
- **Small-support Weighted LQK**: For $|\mathrm{supp}(f)| \le 3$, $\max_Q f(N^+[Q]) \ge \frac{2}{3} f(V)$; for $|\mathrm{supp}(f)| \le 4$, $\max_Q f(N^+[Q]) \ge \frac{1}{2} f(V)$.
- **3-line proof of Weighted LQK for $\chi(D) \le 4$**: Taking the two heaviest color classes $V_1 \cup V_2$ gives a bipartite (hence Richardson kernel-perfect) $S$ with $f(S) \ge \frac{1}{2} f(V)$; Theorem 2 gives $Q$ with $f(N^+[Q]) \ge f(S) \ge \frac{1}{2} f(V)$. Similarly $\chi(D) \le 3 \implies \mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{2}{3}$.

---

### Theorem 3 (Kernel-Perfect Expansion Reduction for Weighted LQK)
Let $(D, f)$ be a minimum-order counterexample to Weighted LQK with threshold $c \in (0, 1)$ (i.e. $f(N^+_D[Q]) < c \cdot f(V)$ for all $Q \in \mathcal{Q}(D)$, while every proper induced subdigraph satisfies the bound). Then for **every** nonempty subset $S \subseteq V(D)$ such that $D[S]$ is kernel-perfect,
$$f\big(N^+_D(S) \setminus S\big) > \frac{1 - c}{c} f(S).$$
In particular, for Weighted LQK ($c = 1/2$), every nonempty kernel-perfect $S$ (every independent set, bipartite set, acyclic set, or odd-cycle-free set) satisfies $f(N^+_D(S) \setminus S) > f(S)$.

**Proof.**
Apply the construction of Theorem 2 to $D' = D - N^+_D[S]$ (which has $|V(D')| < |V(D)|$ since $S \neq \emptyset$). By minimality of $D$, there exists $Q' \in \mathcal{Q}(D')$ with $f(N^+_{D'}[Q']) \ge c \cdot f(V(D'))$. Lifting $Q'$ to $Q = Q' \cup K \in \mathcal{Q}(D)$ yields $N^+_D[Q] \supseteq N^+_{D'}[Q'] \sqcup S$, whence
$$f(N^+_D[Q]) \ge c\big(f(V) - f(S) - f(N^+_D(S) \setminus S)\big) + f(S) = c \cdot f(V) + (1 - c) f(S) - c \cdot f(N^+_D(S) \setminus S).$$
If $f(N^+_D(S) \setminus S) \le \frac{1-c}{c} f(S)$, then $f(N^+_D[Q]) \ge c \cdot f(V)$, contradicting that $(D, f)$ is a counterexample. $\blacksquare$

---

## 4. Sharpest Surviving Universal Conjectures & Refuted Candidate

| Candidate | Statement | Status | Evidence |
|---|---|---|---|
| **C1 (Clique-Number LQK)** | $\mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{\omega(D)+1}{2\omega(D)}$ | **UNBROKEN** | Tight on $T_{2k+1}, T_{2k+1}[E_r]$; 0 violations across all exhaustive, Ramsey, high-$\chi$, and 500k+ SA runs |
| **C2 (Triangle-Free $4/5$)** | $\omega(D) \le 2 \implies \mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{4}{5}$ | **UNBROKEN** | Tight on $C_5$; 0 violations on Petersen, Grötzsch, Chvátal, Clebsch, $R(3,5)$, Mycielski(Grötzsch) ($\chi=5$), 125k SA steps |
| **C3 (Girth-4 $2/3$)** | $\mathrm{girth}_{\mathrm{dir}}(D) \ge 4 \implies \mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{2}{3}$ | **UNBROKEN** | Asymptotically tight on $C_{3k+2}(1..k)$ ($\frac{2k+2}{3k+2} \to \frac{2}{3}$) |
| **C4 (Quadratic LQK)** | $\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$ | **UNBROKEN** | Proved for all semicomplete digraphs (Thm 1); 0 violations across direct $f$-optimization on 48 tight/random graphs |
| **Refuted Dual Bound** | Source-free $\exists \mu$: $\Pr[v \in N^+[Q]] \ge \frac{1}{2}$ & $\Pr[v \in Q] \le \frac{1}{2}$ | **FALSE** | Refuted by $C_3$ with 1 private sink per vertex (forces $\max_v \Pr[v \in Q] \ge 2/3$) |

## 5. Next Directions Toward a Full Proof

1. **Proving Weighted LQK for Triangle-Free Digraphs ($\omega(D) \le 2$, arbitrary $\chi$)**: Our computational evidence shows triangle-free digraphs have a massive buffer ($\mathrm{val}_{\mathrm{LQK}} \ge 4/5$, far above $1/2$). Theorem 3 gives $f(N^+(S) \setminus S) > f(S)$ for every bipartite/acyclic/independent $S$ in a minimal counterexample, and in triangle-free digraphs every $N(v)$ is independent. Combining Theorem 3 with a weight-transfer or iterative kernel-perfect-set peeling is the sharpest next attack on an open class far outside break digraphs.
2. **Proving Quadratic LQK (C4) or Clique-Number LQK (C1)**: Quadratic LQK ($\max_Q f(N^+[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$) explains *why* regular tournaments are the exact global extremizers of $\mathrm{val}_{\mathrm{LQK}}(D)$ and strictly implies $\mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{n+1}{2n} > \frac{1}{2}$. Testing whether a symmetric quadratic form $f^T M(\mu) f$ can be constructed from a QK-distribution $\mu$ on non-tournaments is a concrete algebraic next step.
