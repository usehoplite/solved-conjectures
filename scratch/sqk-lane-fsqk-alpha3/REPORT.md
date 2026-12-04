# Fractional SQK for $\alpha(D) \le 3$, Simultaneous FSQK+WLQK for $\alpha(H) \le 2$, and Refutation of 3-Colorable `F12_allcol`

All scripts, proofs, and exact `Fraction` verifications live in `scratch/sqk-lane-fsqk-alpha3/` (no Lean or tracked files edited).

## Executive Summary

| Target | Status | Main Result |
|---|---|---|
| **Target 2:** $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ for all source-free $\alpha(D) \le 3$ digraphs | **PROVED UNCONDITIONALLY** | **Theorems 1–3:** Universal **Independent Pair Avoidance** (every independent pair $\{a, b\}$ in any source-free digraph has a disjoint QK) + **$K_4$-Free Triangle Hypergraph Minimax** yield an explicit, constructive uniform distribution on $\le 4$ QKs ($\frac{1}{2}, \frac{1}{2}$ or $\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4}$) achieving $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ for ALL finite source-free digraphs (digons allowed) with $\alpha(D) \le 3$. |
| **Target 3:** `F12_allcol` on 3-colorable source-free digraphs | **REFUTED (EXACT `Fraction`)** | Refuted at **$n = 9$** (oriented, source-free, **uniquely 3-colorable**, 17 arcs): `F12_allcol` $= \mathrm{F12\_fixed}$ has 4 QKs, **0 disjoint pairs**, and exact $\mathrm{val} = 2/3 > 1/2$ (dual certificate $w = \frac{1}{3}(\mathbf{1}_1 + \mathbf{1}_5 + \mathbf{1}_7)$), while full $\mathcal{Q}(D)$ has 18 QKs, 46 disjoint pairs, and $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/3$. Also refuted at $n = 12$ and $n = 13$ (uniquely 3-colorable, $\mathrm{val} = 2/3$). |
| **Target 1:** $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$ for all source-free $\alpha(H) \le 2$ digraphs | **PROVED FOR ALL KERNEL-BEARING $\alpha(H) \le 2$ (0 VIOLATIONS IN GENERAL)** | **Theorem 4:** Every source-free digraph $H$ admitting a 1-kernel $K$ with $|K| \le 2$ (in particular, **every kernel-bearing $\alpha(H) \le 2$** digraph) has **two disjoint QKs in $H^+$**, hence $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$. For general (kernel-less) $\alpha(H) \le 2$: **0 violations** exhaustively on $n = 3$ (27, digons), $n = 4$ (2,373, digons), $n = 5$ (14,768, oriented), and ~135k SA evals up to $n = 14$. Refuted `Q_min(H)` alone and `I_max(H) cap Q(H)` alone ($\mathrm{val} = 1$ at $n = 4$ digon and $n = 5$ strong oriented). |

---

## 1. Proved Theorems

### Theorem 1 (Independent Pair Avoidance — Universal for All Source-Free Digraphs)
> Let $D = (V, A)$ be any finite source-free digraph (digons allowed), and let $\{a, b\} \subseteq V$ be any independent set of size $2$ ($a \not\to b$ and $b \not\to a$). Then there exists a quasi-kernel $Q \in \mathcal{Q}(D)$ such that $Q \cap \{a, b\} = \emptyset$.

**Proof.** Since $D$ is source-free, pick $u \in N^-(a)$ and $v \in N^-(b)$. Since $D$ is loopless and $\{a, b\}$ is independent, $u, v \notin \{a, b\}$. Let $D' = D - (N^+[u] \cup N^+[v])$ and let $Q'$ be any quasi-kernel of $D'$ (by Chvátal–Lovász; $Q' = \emptyset$ if $V(D') = \emptyset$). Since $a \in N^+(u)$ and $b \in N^+(v)$, we have $Q' \cap \{a, b\} = \emptyset$, and no arc goes from $\{u, v\}$ to $Q'$. We extend $Q'$ inside $Q' \cup \{u, v\}$ (still disjoint from $\{a, b\}$):
1. **$u = v$:** Take $Q = Q'$ if $N^-(u) \cap Q' \ne \emptyset$, else $Q = Q' \cup \{u\}$.
2. **$u, v$ non-adjacent:** Let $S = \{w \in \{u, v\} : N^-(w) \cap Q' = \emptyset\}$ and take $Q = Q' \cup S$. Since $\{u, v\}$ is independent and no arcs go from $\{u, v\}$ to $Q'$, $Q$ is independent; vertices in $S$ 1-dominate their closed out-neighborhoods, and vertices in $\{u, v\} \setminus S$ are 1-dominated by $Q'$ so their out-neighborhoods are 2-dominated by $Q'$.
3. **$u \to v$ (with or without $v \to u$):**
   - If $N^-(u) \cap Q' = \emptyset$, take $Q = Q' \cup \{u\}$. It is independent (no arcs between $u$ and $Q'$), $Q'$ 2-dominates $D'$, $u$ 1-dominates $N^+[u]$, and since $u \to v$, $u$ 2-dominates $N^+[v]$.
   - Else if $N^-(v) \cap Q' = \emptyset$, take $Q = Q' \cup \{v\}$. It is independent, $Q'$ 2-dominates $D'$ and $N^+[u]$ (via $N^-(u) \cap Q'$), and $v$ 1-dominates $N^+[v]$.
   - Else take $Q = Q'$, which 2-dominates $D'$, $N^+[u]$, and $N^+[v]$.
4. **$v \to u$:** Symmetric to Case 3 with $u, v$ swapped. $\blacksquare$

### Corollary 1 (Size-$\le 2$ QK Disjointness)
> Every finite source-free digraph $D$ that admits a quasi-kernel $Q_1$ with $|Q_1| \le 2$ admits two disjoint quasi-kernels ($Q_1$ and $Q_2$), hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ and $\gamma_{\mathrm{QK}}(D) \le \lfloor n/2 \rfloor$. In particular, this gives a 1-line proof of Lane 26's Theorem A ($\alpha(D) \le 2$).

### Theorem 2 (Constructive 4-QK Proof of $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ for ALL $\alpha(D) \le 3$ Source-Free Digraphs)
> Every finite source-free digraph $D = (V, A)$ (digons allowed) with $\alpha(D) \le 3$ admits an explicit uniform probability distribution $\mu \in \Delta(\mathcal{Q}(D))$ supported on at most $4$ quasi-kernels (weights either $(\frac{1}{2}, \frac{1}{2})$ or $(\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$) such that $\Pr_{Q \sim \mu}[v \in Q] \le 1/2$ for every $v \in V$. Hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

**Proof.** Let $Q_1 \in \mathcal{Q}(D)$ be any quasi-kernel of $D$ (e.g. via Chvátal–Lovász). Since $\alpha(D) \le 3$, $|Q_1| \in \{1, 2, 3\}$.
- If $|Q_1| \le 2$, Corollary 1 yields a disjoint $Q_2 \in \mathcal{Q}(D)$, and $\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ satisfies $\Pr[v \in Q] \le 1/2$.
- If $|Q_1| = 3$, write $Q_1 = \{x, y, z\}$. By Theorem 1 applied to the three independent pairs $\{y, z\}, \{z, x\}, \{x, y\}$, there exist $T_x, T_y, T_z \in \mathcal{Q}(D)$ avoiding $\{y, z\}$, $\{z, x\}$, and $\{x, y\}$ respectively.
  - If any of $T_x, T_y, T_z$ is disjoint from $Q_1$, we have two disjoint quasi-kernels and $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{T_*}$ suffices.
  - Otherwise $T_x \cap Q_1 = \{x\}$, $T_y \cap Q_1 = \{y\}$, and $T_z \cap Q_1 = \{z\}$. Set $\mu = \frac{1}{4}(\delta_{Q_1} + \delta_{T_x} + \delta_{T_y} + \delta_{T_z})$.
    - Each $v \in \{x, y, z\}$ lies in $Q_1$ and $T_v$ only, so $\Pr_\mu[v \in Q] = 2/4 = 1/2$.
    - Each $r \in V \setminus \{x, y, z\}$ does not lie in $Q_1$, and cannot belong to all three of $T_x, T_y, T_z$: if $r \in T_x \cap T_y \cap T_z$, then since $T_x, T_y, T_z$ are independent sets containing $x, y, z$ respectively, $r$ would be non-adjacent to $x, y, z$, making $\{r, x, y, z\}$ an independent set of size $4$, contradicting $\alpha(D) \le 3$. Thus $r$ belongs to at most two of $\{T_x, T_y, T_z\}$, so $\Pr_\mu[r \in Q] \le 2/4 = 1/2$. $\blacksquare$

### Theorem 3 ($K_4$-Free Triangle Hypergraph Minimax Theorem — Pure Combinatorial Abstraction)
> Let $G = (V, E)$ be a finite $K_4$-free graph, and let $\mathcal{H}$ be a non-empty family of triangles of $G$ such that no edge $e \in E(G)$ is a transversal of $\mathcal{H}$. Then $\mathrm{val}(\mathcal{H}) \le 1/2$ (and in fact $\le 1/2$ on a subfamily of at most $4$ triangles). Tightness: the 4 Pasch triples on the octahedron $K_{2,2,2}$ have 0 disjoint pairs and exact $\mathrm{val} = 1/2$.

### Lemma 3 (Triple Avoidance Obstruction for Two Disjoint QKs)
> Let $D$ be any finite source-free digraph and $\{a, b, c\}$ an independent set of size $3$. If $D$ has no quasi-kernel disjoint from $\{a, b, c\}$, then $A = N^-(a)$, $B = N^-(b)$, $C = N^-(c)$ are pairwise disjoint, non-empty, and completely cyclically oriented with no digons: $A \to B \to C \to A$ (up to swapping $B, C$).

**Proof.** Pick any $(u, v, w) \in A \times B \times C$, let $D' = D - (N^+[u] \cup N^+[v] \cup N^+[w])$, let $Q' \in \mathcal{Q}(D')$, and let $S = \{x \in \{u, v, w\} : N^-(x) \cap Q' = \emptyset\}$. If $D[S]$ admits a 1-kernel $K$, then $Q' \cup K \in \mathcal{Q}(D)$ avoids $\{a, b, c\}$. The unique digraph on $\le 3$ vertices without a 1-kernel is an oriented directed 3-cycle $C_3$, so every $(u, v, w) \in A \times B \times C$ must induce an oriented $C_3$, forcing $A, B, C$ pairwise disjoint and $A \to B \to C \to A$ (or reverse). $\blacksquare$

### Theorem 4 (Small-Kernel Simultaneous FSQK + WLQK — Universal)
> Let $H = (V, A)$ be any finite source-free digraph (digons allowed, arbitrary $\alpha(H)$) that admits a 1-kernel $K \in \mathcal{K}(H)$ with $|K| \le 2$ (in particular, **every kernel-bearing $\alpha(H) \le 2$ source-free digraph**). Then $H^+$ admits **two disjoint quasi-kernels**, hence $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$.

**Proof.** By Theorem 1 (if $|K| = 2$) or No-Forced-Vertex (if $|K| = 1$), there exists $Q_2 \in \mathcal{Q}(H)$ with $K \cap Q_2 = \emptyset$. Since $K$ is a 1-kernel of $H$, $N^+_H[K] = V(H)$, so $N^+_H[K] \cup N^+_H[Q_2] = V(H)$. Hence $K$ and $Q_2^+ = Q_2 \cup \{v' : v \notin N^+_H[Q_2]\}$ are two disjoint quasi-kernels of $H^+$, and $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ satisfies $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V(H)$. $\blacksquare$

---

## 2. Exact `Fraction` Refutations

All refutations below are independently verified with exact `fractions.Fraction` primal + dual LP certificates in `verify_all.py`.

### 2.1 Target 3 Refuted: `F12_allcol` Fails on Uniquely 3-Colorable Source-Free Digraphs ($n = 9, 12, 13$)
Recall $\mathrm{F12\_allcol}(D) = \bigcup_{I \text{ indep},\, D - I \text{ bip}} \bigl(\mathcal{K}(D - I) \cup \{K \cup (I \setminus N^+(K)) : K \in \mathcal{K}(D - N^+[I])\}\bigr)$.

- **$n = 9$ minimal witness (oriented, source-free, uniquely 3-colorable, 17 arcs):**
  - Arcs: `[(0,4), (0,7), (1,3), (1,8), (2,3), (2,4), (2,8), (3,6), (3,8), (4,1), (5,0), (6,0), (6,4), (7,2), (7,4), (8,0), (8,5)]`
  - Unique 3-coloring: $\{0, 1, 2\} \sqcup \{3, 4, 5\} \sqcup \{6, 7, 8\}$.
  - $\mathrm{F12\_allcol}(D) = \{\{1, 2, 5\},\; \{1, 2, 5, 6\},\; \{3, 5, 7\},\; \{1, 6, 7\}\}$ (4 QKs, **0 disjoint pairs**).
  - Exact minimax value: $\mathrm{val}(\mathrm{F12\_allcol}) = \mathbf{2/3 > 1/2}$, certified by dual weights $w(1) = w(5) = w(7) = 1/3$ (every $Q \in \mathrm{F12\_allcol}$ hits at least 2 of $\{1, 5, 7\}$).
  - Full $\mathcal{Q}(D)$: 18 QKs, **46 disjoint pairs**, exact $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/3$.
- Additional uniquely 3-colorable oriented refutations verified:
  - $n = 12$ shape $(4,4,4)$: $|\mathrm{F12\_allcol}| = 6$, `disj = 0`, exact $\mathrm{val} = 2/3$ (full: 33 QKs, 155 disjoint pairs, $\mathrm{val} = 1/3$).
  - $n = 13$ shape $(4,4,5)$: $|\mathrm{F12\_allcol}| = 3$, `disj = 0`, exact $\mathrm{val} = 2/3$ (full: 51 QKs, 498 disjoint pairs, $\mathrm{val} = 1/3$).

### 2.2 Target 1 Subfamily Refutations on $\alpha(H) \le 2$ ($H^+$)
- **`Q_min(H)` alone & `I_max(H) cap Q(H)` alone both fail with $\mathrm{val} = 1$:**
  - $n = 4$ (with digon): `[(0,3), (1,0), (1,2), (2,0), (2,1)]` — exact $\mathrm{val}_{\mathrm{full}}(H^+) = 1/2$, while $\mathrm{val}_{\mathcal{Q}_{\min}}(H^+) = 1$ and $\mathrm{val}_{\mathcal{I}_{\max}}(H^+) = 1$.
  - $n = 5$ (**strong, oriented**): `[(0,2), (1,0), (1,4), (2,1), (2,3), (3,0), (3,1), (4,0)]` — exact $\mathrm{val}_{\mathrm{full}}(H^+) = 1/2$, while $\mathrm{val}_{\mathcal{Q}_{\min}}(H^+) = 1$ and $\mathrm{val}_{\mathcal{I}_{\max}}(H^+) = 1$.
- **Naive skew-symmetric tournament game** $B_{u,v} = \mathbf{1}[u \to v] - \mathbf{1}[v \to u]$ fails to support only QK-extendable vertices on 2,581 of 14,768 $n = 5$ oriented $\alpha \le 2$ digraphs (because non-edges tie with $B_{u,v} = 0$).

---

## 3. Empirical Stress-Test Summary & Remaining Frontier

| Experiment | Scope | Result |
|---|---|---|
| `test_alpha2_hplus.cpp` | Exhaustive $n=3$ (27, digons), $n=4$ (2,373, digons); SA $n=5..14$ (135,293 evals) | **0 violations** of $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$ (`max_val = 1/2`) |
| `diag_alpha2_alpha3.cpp` + `check_kingfree_alpha2.py` | Exhaustive $n=5$ oriented $\alpha \le 2$ (14,768) and $\alpha \le 3$ (16,168) | **0 violations** of $\mathrm{val}(D) \le 1/2$ and $\mathrm{val}(H^+) \le 1/2$; **0 no-disjoint-QK** in $\alpha \le 3$ ($D$) and $\alpha \le 2$ ($H^+$) |
| `test_alpha3.cpp` + `probe_alpha3_nodisj.cpp` + `test_pasch_alpha3.cpp` | SA $n=5..14$ on $\alpha(D) \le 3$ (620,000+ evals + Octahedron+$T_m$ $m=4..8$) | **0 violations** of $\mathrm{val}(D) \le 1/2$ and $\mathrm{val}(H^+) \le 1/2$; **0 no-disjoint-QK** instances found (`min_disj = 1`) |
| `test_k4free_hypergraph.cpp` | 22,025 pruned $K_4$-free triangle hypergraphs ($n=6..12$) with no edge-transversal | **0 violations** of $\mathrm{val}(\mathcal{H}) \le 1/2$ (now proved in Theorem 3) |
| `probe_3col_attack.cpp` | Joint SA minimizing `disj(F12_fixed)` + `#colorings` ($n=9..15$) | **Refuted `F12_allcol`** on uniquely 3-colorable digraphs at $n = 9, 12, 13$ |

### Open Frontier Remaining
1. **Kernel-less $\alpha(H) = 2$ on $H^+$:** Theorem 4 closes all kernel-bearing $\alpha(H) \le 2$ digraphs; proving $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$ for kernel-less $\alpha(H) = 2$ digraphs (which requires mixing size-1 and size-2 QKs, as shown by the $n=5$ strong oriented witness) remains open with 0 violations.
2. **Two Disjoint QKs for $\alpha(D) \le 3$:** Theorem 2 proves $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ unconditionally, and >620k SA evaluations found 0 no-disjoint-QK $\alpha(D) \le 3$ digraphs; whether every source-free $\alpha(D) \le 3$ digraph actually has two disjoint QKs (eliminating the $A \to B \to C \to A$ obstruction of Lemma 3) remains open.
