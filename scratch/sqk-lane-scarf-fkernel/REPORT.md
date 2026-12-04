# Lane Report: Scarf's Lemma, Fractional Kernels, & Bipartisan Local-King Constructions

All exact rational checks are reproduced by `scratch/sqk-lane-scarf-fkernel/verify_all.py` (100% `fractions.Fraction`, exit code 0). No Lean files were modified.

## Executive Summary

1. **Target 1 (S1) — Aharoni–Holzman Fractional Kernels (`REFUTED` for $\sum_v x_v \le |V|/2$):**
   - Scarf's Aharoni–Holzman output already exceeds $|V|/2$ at $n=5$ (`W5`, $\sum x_v = 3 > 5/2$) and on oriented source-free `Paley7 + 8 sinks` ($n=15$, $\sum x_v = 23/3 > 15/2$).
   - **Universal Refutation (Strongly Connected Oriented Family):** On $D_k$ ($n = 7(k+1)$, constructed from $\mathrm{Paley}_7$ by attaching $k$ vertices $w_{v,j}$ to each $v \in \mathbb{Z}_7$ with arcs $v \to w_{v,j} \to (v-1) \pmod 7$), **every** Aharoni–Holzman out-dominating fractional kernel satisfies $\sum_{u \in V} x_u \ge (14k+7)/3 > 7(k+1)/2 = |V|/2$ for all $k \ge 2$ (asymptotic ratio $2/3$, and $\to 1$ using $\mathrm{Paley}_p$). Verified by exact LP at $k=2$ ($n=21$: $\min \sum x_u = 35/3 > 21/2$).

2. **Target 1 (S2) — Direct Scarf's Lemma on $\mathcal{Q}(D)$ (`REFUTED` for WLQK and ALL global-order FSQK; `POSITIVE` structural insight for cyclic preferences):**
   - **(S2a-WLQK)** ($A_{v,Q} = \mathbf{1}[v \in N^+[Q]]$): Refuted at $n=5$ ($C_5$: $\sum x_Q = 1$, $\min_v \Pr[v \in N^+[Q]] = 0 < 1/2$ for both `inQ_first` and `outN_first`), because Scarf's packing $Ax \le \mathbf{1}$ only forces tightness on a hitting set of rows.
   - **(S2b-FSQK)** ($A_{v,Q} = \mathbf{1}[v \in Q]$):
     - `large|Q|` and `large|N+|` fail at $n=6$ (exact $\sum x_Q = 1$, $\max_v \Pr[v \in Q] = 1 > 1/2$).
     - `small|Q|` and `small|N+|` achieved **0/36,497 failures** ($\max P \le 1/2$) across all random ($n=5..10$, 4,864 graphs) and SA ($n=6..11$, 31,633 evals) source-free digraphs — because the smallest source-free digraph with no two disjoint quasi-kernels has $n=14$!
     - **Theorem (Global-Order Scarf Obstruction):** On the 14-vertex oriented source-free split digraph $G_{14}^{\mathrm{GKTY}}$ ($\mathrm{Paley}_7$ plus 7 sinks $z \to w_z$; 56 QKs, 7 minimal QKs, **0 disjoint QK pairs**), **every** global strict preference order on $\mathcal{Q}(D)$ has its top QK $Q^*$ intersecting every other QK, so $x = \mathbf{1}_{Q^*}$ is a Scarf dominating BFS with $\sum x_Q = 1$ and $\max_v \Pr[v \in Q] = 1 > 1/2$.
     - **Cyclic Vertex-Specific Recovery:** On the same $G_{14}^{\mathrm{GKTY}}$, a cyclic Fano-plane preference order on rows $w_z$ makes Scarf return the exact optimal FSQK solution $x = (1/3)^7$, $\sum x_Q = 7/3$, $\max_v \Pr[v \in Q] = 3/7 < 1/2$. Thus any universal Scarf-FSQK engine must use **non-global (cyclic / Condorcet-free)** row preferences.

3. **Target 2 — Bipartisan-Pivot CL Variants (`REFUTED` in general; `PROVED` Local-King Extension Engine):**
   - `B1_StdCL` (WLQK $0 < 1/2$ at $n=6$, FSQK $1 > 1/2$ at $n=4$), `B2_KingCL` (WLQK $0 < 1/2$ at $n=4$), `B5_2Step` (WLQK $0 < 1/2$ at $n=4$), `M2_KingCL` (WLQK $0 < 1/2$ at $n=4$), and `B_LocalKing` Hybrid fallback (WLQK $1/3 < 1/2$ at $n=8$ and $n=5$ co-bipartite) are all refuted with exact witnesses.
   - **Theorem 1 (Bipartisan Local-King Plain WLQK Engine):** Let $\mathcal{C}$ be any hereditary class of digraphs (digons allowed) such that every $H \in \mathcal{C}$ admits an optimal strategy $\pi \in \Delta(V(H))$ of $M_1(a,b) = \mathbf{1}[a \to b] - \mathbf{1}[b \to a]$ whose support consists of **local in-kings** ($N^-_{\mathrm{strict}}(a) \subseteq N^{++}_H[a]$). Then Plain WLQK ($\mathrm{val}_{\mathrm{WLQK}}(H) \ge 1/2$) holds unconditionally on $\mathcal{C}$.

4. **Target 3 — Unconditional New Theorem (Quasi-Transitive Plain WLQK, with arbitrary digons):**
   - **Theorem 2:** Every finite **quasi-transitive** digraph $H$ (allowing digons) satisfies Plain WLQK ($\mathrm{val}_{\mathrm{WLQK}}(H) \ge 1/2$).
   - Proved in 10 self-contained lines via Theorem 1 without Bang-Jensen–Huang decomposition; strictly generalizes semicomplete, transitive, comparability, and complete multipartite digraphs (with digons). Verified on 32 diverse quasi-transitive digraphs up to $n=10$ (0 non-local-king hits, exact $\min \mathrm{WLQK} = 1/2$).

---

## Complete Proofs

### Proof of Target 1 (S1) Universal Lower Bound on $D_k$
Let $T = \mathrm{Paley}_7$ on $\mathbb{Z}_7$ ($i \to i + \{1,2,4\} \pmod 7$). For each $v \in \mathbb{Z}_7$, attach $k \ge 2$ vertices $w_{v,1}, \dots, w_{v,k}$ with arcs $v \to w_{v,j}$ and $w_{v,j} \to (v-1) \pmod 7$. Then $D_k$ is oriented (no digons, since $(v-1) \to v$ in $\mathrm{Paley}_7$) and strongly connected, with $|V(D_k)| = 7(k+1)$.

Let $x \in \mathbb{R}_{\ge 0}^V$ be **any** Aharoni–Holzman out-dominating fractional kernel of $D_k$ (so $x(K) \le 1$ for every transitive clique $K$ and $x(N^-[u]) \ge 1$ for every $u \in V$).
1. $\mathrm{Paley}_7$ contains 21 transitive 3-cliques, each vertex lying in 9 of them. Summing $x(K) \le 1$ over all 21 cliques yields $9 \sum_{v \in \mathbb{Z}_7} x_v \le 21$, so $\sum_{v \in \mathbb{Z}_7} x_v \le 7/3$.
2. For each $w_{v,j}$, $N^-[w_{v,j}] = \{v, w_{v,j}\}$, so $x_v + x_{w_{v,j}} \ge 1$, i.e., $x_{w_{v,j}} \ge 1 - x_v$.
3. Summing over all $u \in V(D_k)$:
   $$\sum_{u \in V(D_k)} x_u \ge \sum_{v \in \mathbb{Z}_7} x_v + \sum_{v \in \mathbb{Z}_7} k(1 - x_v) = 7k - (k-1)\sum_{v \in \mathbb{Z}_7} x_v \ge 7k - (k-1)\frac{7}{3} = \frac{14k + 7}{3}.$$
For all $k \ge 2$, $(14k+7)/3 > 7(k+1)/2 = |V(D_k)|/2$. $\blacksquare$

### Proof of Theorem 1 (Bipartisan Local-King Plain WLQK Engine) & Theorem 2 (Quasi-Transitive Plain WLQK)
Let $H = (V, A)$ be a finite digraph (digons allowed) and $M_1(x,y) = \mathbf{1}[x \to y] - \mathbf{1}[y \to x]$. Since $M_1^T = -M_1$, the zero-sum game has value $0$; let $\pi \in \Delta(V)$ satisfy $\sum_x \pi(x) M_1(x,y) \ge 0$ for all $y \in V$ (equivalently $\sum_x M_1(y,x)\pi(x) \le 0$ for all $y$, with equality for all $a \in \mathrm{supp}(\pi)$).

**Identity:** Partitioning $V$ around any $b \in V$ into $\{b\}$, digon neighbors $D(b)$, strict in/out-neighbors $N^-_{\mathrm{strict}}(b), N^+_{\mathrm{strict}}(b)$, and non-neighbors $M(b)$, $\pi(N^-_{\mathrm{strict}}(b)) \ge \pi(N^+_{\mathrm{strict}}(b))$ implies
$$\pi(N^-[b]) + \frac{1}{2}\pi(M(b)) \ge \frac{1}{2} + \frac{1}{2}\pi(b) + \frac{1}{2}\pi(D(b)) \ge \frac{1}{2}.$$

**Inductive step (Theorem 1):** Suppose every $a \in \mathrm{supp}(\pi)$ is a local in-king ($N^-_{\mathrm{strict}}(a) \subseteq N^{++}_H[a]$) and by induction $H[M(a)]$ admits $\mu_a \in \Delta(\mathcal{Q}(H[M(a)]))$ with $\Pr_{Q' \sim \mu_a}[b \in N^+_{H[M(a)]}[Q']] \ge 1/2$ for all $b \in M(a)$. For every $Q' \in \mathcal{Q}(H[M(a)])$, $Q' \cup \{a\}$ is independent (no arcs between $a$ and $M(a)$), $a$ 1-dominates $\{a\} \cup N^+_H(a)$ (including $D(a)$), $a$ 2-dominates $N^-_{\mathrm{strict}}(a)$, and $Q'$ 2-dominates $M(a)$; hence $Q' \cup \{a\} \in \mathcal{Q}(H)$. Sampling $a \sim \pi$ and $Q' \sim \mu_a$ yields for every $b \in V$:
$$\Pr[b \in N^+_H[Q' \cup \{a\}]] \ge \pi(N^-[b]) \cdot 1 + \pi(M(b)) \cdot \frac{1}{2} \ge \frac{1}{2}.$$

**Local In-King Lemma for Quasi-Transitive Digraphs (Theorem 2):** Assume $H$ is quasi-transitive (a hereditary class). Suppose for contradiction that $a \in \mathrm{supp}(\pi)$ has $u \in N^-_{\mathrm{strict}}(a) \setminus N^{++}_H[a]$. Comparing $M_1(u, x)$ vs $M_1(a, x)$ for every $x \in V$:
- $x = a$: $M_1(u,a) = 1 > 0 = M_1(a,a)$.
- $x = u$: $M_1(u,u) = 0 > -1 = M_1(a,u)$.
- $x \in N^+_H(a)$: $u \to a \to x$ forces $u,x$ adjacent by quasi-transitivity; since $u \notin N^{++}_H[a]$, $x \not\to u$, so $u \to x$ strictly and $M_1(u,x) = 1 \ge M_1(a,x)$.
- $x \in M(a)$: $x \not\to u$ (else $x \to u \to a$ forces $x,a$ adjacent, contradicting $x \in M(a)$), so $M_1(u,x) \ge 0 = M_1(a,x)$.
- $x \in N^-_{\mathrm{strict}}(a) \setminus \{u\}$: $M_1(u,x) \ge -1 = M_1(a,x)$.

Hence $\sum_x M_1(u,x)\pi(x) \ge \sum_x M_1(a,x)\pi(x) + \pi(a) = \pi(a) > 0$, contradicting $\sum_x M_1(u,x)\pi(x) \le 0$. $\blacksquare$

---

## Files Produced
- `scratch/sqk-lane-scarf-fkernel/test_target1_scarf.py` — Exact `Fraction` Scarf pivoting solver + exact two-phase simplex + (S1)/(S2) benchmark.
- `scratch/sqk-lane-scarf-fkernel/test_s2_stress.py` — Python stress test of (S2b-FSQK) (0/180 fails on $n=4..8$).
- `scratch/sqk-lane-scarf-fkernel/attack_s2b_scarf.cpp` — C++17 stress test of (S2b-FSQK) (4,864 random sf digraphs $n=5..10$).
- `scratch/sqk-lane-scarf-fkernel/sa_s2b_smallQ.cpp` — C++17 SA attack on `small|Q|` and `small|N+|` (31,633 evals $n=6..11$, 0 fails).
- `scratch/sqk-lane-scarf-fkernel/test_gkty14_and_debug.py` — Exact Scarf on $G_{14}^{\mathrm{GKTY}}$ (refuting all global orders, recovering $3/7$ with cyclic Fano order).
- `scratch/sqk-lane-scarf-fkernel/test_target2_bipartisan.cpp` — C++17 benchmark for `B1_StdCL`, `B2_KingCL`, `B5_2Step`, `M2_KingCL`.
- `scratch/sqk-lane-scarf-fkernel/test_bipartisan_ext.cpp` — C++17 benchmark for Hybrid `B_LocalKing` on general ($n=4..9$) and co-bipartite ($n=4..9$) digraphs.
- `scratch/sqk-lane-scarf-fkernel/verify_all.py` — Self-contained exact `Fraction` verifier for all theorems and counterexamples.
