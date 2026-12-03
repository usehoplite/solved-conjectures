# Lane $\vec{\chi}(D) = 3$: Weighted LQK / SQK Frontier Report

## 1. Executive Summary

We investigated Weighted LQK (and hence SQK) on the first open dichromatic frontier: digraphs admitting a partition $V(D) = A_1 \cup A_2 \cup A_3$ into three acyclic parts ($\vec{\chi}(D) = 3$, a subclass of $\chi_{\mathrm{kp}}(D) = 3$).

- **Main open target:** Weighted LQK for $\vec{\chi}(D) = 3$ remains **open**. No universal proof was established; no Lean files were edited.
- **What is rigorously established (exact rational certificates in `verify_all_results.py`):**
  1. **Refutation of the 6-permutation stitching family $F_1 = \{Q_{i,j} \cup K_i\}$:** Fails on $\mathrm{Paley}_7$ (partition $\{0,1,2\}, \{3,4,5\}, \{6\}$) with exact primal/dual certified LP value **$2/5 < 1/2$**, and drops to **$1/3$** on the 9-vertex strictly oriented digraph $D_0$ ($\vec{\chi}(D_0) = 3$).
  2. **Refutation of the full $H_i$-lift family $F_2 = \bigcup_{i=1}^3 \{Q_i \cup K(A_i \setminus N^+(Q_i)) : Q_i \in \mathcal{Q}(H_i)\}$:** Drops to exact value **$1/3$** on $D_0$ ($n = 9$, strictly oriented, $\vec{\chi}(D_0) = 3$), even though $D_0$ itself trivially satisfies Weighted LQK ($Q = \{x_0\}$ achieves $2/3$).
  3. **Refutation of 1-shift and iterated 1-shift closures ($F_3$ and $F_{\text{iter-1-shift}}$):** On the 12-vertex strictly oriented digraph $D_{\mathrm{rigid}}$ ($\vec{\chi}(D_{\mathrm{rigid}}) = 3$), every part $A_i$ is **maximal acyclic** (which forces $H_i = V \setminus N^+[A_i] = \emptyset$ automatically) and **zero valid 1-shifts exist**—the partition $(A_0, A_1, A_2)$ is an isolated vertex in the 1-shift graph. Consequently,
     $$\mathrm{val}(F_1) = \mathrm{val}(F_2) = \mathrm{val}(F_3) = \mathrm{val}(F_{\text{iter-1-shift}}) = \frac{1}{3},$$
     whereas full $\mathcal{Q}(D_{\mathrm{rigid}})$ achieves $2/3$.
  4. **Refutation of maximum-weight acyclic 1-kernel selection $K(S^*)$ on $\vec{\chi}=3$ tournaments:** On the 8-vertex tournament $\mathrm{Paley}_7 + \{s\}$ ($\vec{\chi} = 3$), a perturbed uniform weighting gives unique maximum-weight acyclic subset $S^* = \{s, 0, 1, 2\}$ with $K(S^*) = \{s\}$ and $f(N^+[K(S^*)]) = \frac{300421}{700000} \approx 3/7 < 1/2$.
  5. **Complete proof of Multipartite Semicomplete Quadratic LQK:** For every complete $k$-partite digraph $D$ ($V = I_1 \sqcup \dots \sqcup I_k$, 2-cycles allowed) and every probability weight $f$, the lexicographically maximal part $I_{a^*}$ is a valid QK with
     $$f(N^+_D[I_{a^*}]) \ge \frac{1}{2} + \frac{1}{2}\sum_{a=1}^k f(I_a)^2 \ge \frac{1}{2} + \frac{1}{2k}.$$
     For $k = 3$, this yields $f(N^+_D[I_{a^*}]) \ge 2/3$.
- **Important scope boundaries:**
  - All obstructions above refute **restricted candidate QK families**, not Weighted LQK itself (both $D_0$ and $D_{\mathrm{rigid}}$ have valid QKs of weight $2/3$).
  - The sibling lane's counterexample $T_{36}$ (Brandt–Grundbacher tournament) refuting $\mathrm{val}_{\mathrm{LQK}}(F_4) \ge 1/2$ for $F_4 = \{K(S) : S \text{ maximal acyclic}\}$ has maximum transitive subtournament size $10$, hence $\vec{\chi}(T_{36}) \ge \lceil 36/10 \rceil = 4$ (`check_t36_chi.py`). Thus whether $\mathrm{val}(F_4) \ge 1/2$ holds specifically for $\vec{\chi}(D) = 3$ remains open (0 failures across all bounded screens here, with $\min \ge 4/7$).

---

## 2. Exact Obstructions to 3-Part Stitching Families

Let $V(D) = A_0 \sqcup A_1 \sqcup A_2$ be a partition into three acyclic parts, and for each $i \in \{0,1,2\}$ let $H_i = D - N^+_D[A_i]$. Since $H_i \subseteq \bigcup_{j \neq i} A_j$ has $\vec{\chi}(H_i) \le 2$, every $Q_i \in \mathcal{Q}(H_i)$ lifts to a valid QK $Q_i \cup K(A_i \setminus N^+_D(Q_i)) \in \mathcal{Q}(D)$.

### 2.1. $\mathrm{Paley}_7$: Exact $2/5$ Obstruction to $F_1$ (6-Permutation Family)

On $\mathrm{Paley}_7$ ($V = \mathbb{Z}_7$, $u \to v \iff v - u \in \{1, 2, 4\} \pmod 7$) with 3-acyclic partition $A_0 = \{0,1,2\}$, $A_1 = \{3,4,5\}$, $A_2 = \{6\}$:
- The 6-permutation family $F_1 = \{Q_{i,j} \cup K_i : i \neq j\}$ has exact LP value **$2/5$**:
  - **Primal weight:** $f = (0, 1/5, 1/5, 2/5, 0, 0, 1/5)$ satisfies $\max_{Q \in F_1} f(N^+[Q]) = 2/5$.
  - **Dual distribution:** $\mu(\{3\}) = 2/5$, $\mu(\{0\}) = \mu(\{4\}) = \mu(\{5\}) = 1/5$ covers every vertex with probability $\ge 2/5$.
- On this same partition, $F_2$ (all $H_i$-lifts) achieves $1/2$, while $F_3$ (1-shift) and $F_4$ (maximal acyclic) achieve $4/7$.

### 2.2. $D_0$ ($n = 9$, Strictly Oriented, $\vec{\chi} = 3$): Exact $1/3$ Obstruction to $F_1$ and $F_2$

Let $V(D_0) = A_0 \sqcup A_1 \sqcup A_2$ where each $A_i = \{s_i, x_i, y_i\}$ induces the transitive triple $s_i \to x_i \to y_i$ ($s_i \to y_i$), with strictly oriented cross arcs (indices mod $3$):
- $x_i \to s_{i+1}, x_{i+1}$;
- $x_{i+1} \to s_i$;
- $y_{i+1} \to s_i, x_i, y_i$ (all of $A_i$).

With weights $f(x_0) = f(x_1) = f(x_2) = 1/3$ and $0$ elsewhere:
- For each $i$, $H_i = \{y_{i+1}\}$, whose only QK is $Q_i = \{y_{i+1}\}$; since $y_{i+1}$ dominates all of $A_i$, its lift is $\{y_{i+1}\}$ (which covers only $x_i$, weight $1/3$).
- Thus $\mathrm{val}(F_1) = \mathrm{val}(F_2) = 1/3$ (certified exactly in `verify_all_results.py`).
- Meanwhile, $Q = \{x_0\}$ is a valid QK of $D_0$ covering $\{x_0, x_1\}$ with weight $2/3$.

### 2.3. $D_{\mathrm{rigid}}$ ($n = 12$, Strictly Oriented, $\vec{\chi} = 3$): Exact $1/3$ Obstruction to $F_1, F_2, F_3$, and Iterated 1-Shifts

**Observation:** If every part $A_i$ of a 3-acyclic partition is **maximal acyclic** in $D$, then automatically:
1. $H_i = V \setminus N^+_D[A_i] = \emptyset$ (any $v \in H_i$ has no in-neighbor in $A_i$, so $A_i \cup \{v\}$ would be acyclic, contradicting maximality);
2. Zero valid 1-shifts exist (moving any $v \in A_i$ to $A_j$ creates a directed cycle in $A_j \cup \{v\}$).

Hence $F_1 = F_2 = F_3 = F_{\text{iter-1-shift}} = \{K(A_0), K(A_1), K(A_2)\}$.

We realize this on $n = 12$ vertices with no 2-cycles: let $A_i = \{s_i, t_i, x_i, y_i\}$ ($i \in \mathbb{Z}_3$) induce the transitive tournament $s_i \to t_i \to x_i \to y_i$, and add the following 12 oriented cross-arc patterns per $i$ (with $j = i + 1 \bmod 3$):
- $s_i \to s_j$, $t_j \to s_i$, $x_j \to s_i$;
- $s_j \to t_i$, $t_i \to t_j$, $x_j \to t_i$;
- $x_i \to s_j$, $x_i \to x_j$, $y_j \to x_i$;
- $y_i \to t_j$, $x_j \to y_i$, $y_i \to y_j$.

Every unordered pair has at most one arc, and every vertex $v \in A_i$ forms a directed 3-cycle with **both** $A_{i+1}$ and $A_{i-1}$:
- $s_i$: $s_i \to s_{i+1} \to x_{i+1} \to s_i$ and $s_i \to t_{i-1} \to x_{i-1} \to s_i$;
- $t_i$: $t_i \to t_{i+1} \to x_{i+1} \to t_i$ and $t_i \to s_{i-1} \to t_{i-1} \to t_i$;
- $x_i$: $x_i \to s_{i+1} \to y_{i+1} \to x_i$ and $x_i \to s_{i-1} \to x_{i-1} \to x_i$;
- $y_i$: $y_i \to t_{i+1} \to x_{i+1} \to y_i$ and $y_i \to x_{i-1} \to y_{i-1} \to y_i$.

With $f(x_0) = f(x_1) = f(x_2) = 1/3$ (and $0$ elsewhere), $K(A_i) = \{s_i\}$ has no arc to $x_{i+1}$ or $x_{i-1}$ (since $x_{i+1} \to s_i$ and $x_{i-1} \to s_i$). Thus:
- $H_0 = H_1 = H_2 = \emptyset$,
- $0$ valid 1-shifts exist,
- $\mathrm{val}(F_1) = \mathrm{val}(F_2) = \mathrm{val}(F_3) = \mathrm{val}(F_{\text{iter-1-shift}}) = 1/3$,
- while full $\mathcal{Q}(D_{\mathrm{rigid}})$ achieves $2/3$.

### 2.4. $\mathrm{Paley}_7 + \{s\}$ ($n = 8$, Tournament, $\vec{\chi} = 3$): Exact $\approx 3/7$ Obstruction to $K(S^*)$

Add vertex $s$ to $\mathrm{Paley}_7$ with $s \to \{0,1,2\}$ and $\{3,4,5,6\} \to s$. Then $V = \{s,0,1,2\} \sqcup \{3,4,5\} \sqcup \{6\}$ is a 3-acyclic partition. With $\varepsilon = 10^{-3}$, $\delta = 10^{-5}$, $f(s) = \varepsilon$, $f(0,1,2) = \frac{1-\varepsilon}{7} + \delta$, and $f(3,4,5,6) = \frac{1-\varepsilon}{7} - \frac{3}{4}\delta$:
- $S^* = \{s,0,1,2\}$ is the **unique** maximum-weight acyclic subset of $D$;
- Its 1-kernel is $K(S^*) = \{s\}$, achieving $f(N^+[K(S^*)]) = \frac{300421}{700000} \approx 0.42917 < 1/2$.

---

## 3. Theorem: Multipartite Semicomplete Quadratic LQK

**Theorem.** Let $D$ be a complete $k$-partite digraph ($V(D) = I_1 \sqcup \dots \sqcup I_k$, each $I_a$ independent, and every pair $u \in I_a, v \in I_b$ with $a \neq b$ joined by at least one arc; 2-cycles allowed), and let $f : V(D) \to \mathbb{R}_{\ge 0}$ satisfy $\sum_{v \in V} f(v) = 1$. Let $a^* \in \{1, \dots, k\}$ maximize the lexicographic pair $(f(N^+_D[I_a]), |N^+_D[I_a]|)$. Then:
1. $I_{a^*}$ is a valid quasi-kernel of $D$;
2. $f(N^+_D[I_{a^*}]) \ge \frac{1}{2} + \frac{1}{2}\sum_{a=1}^k f(I_a)^2 \ge \frac{1}{2} + \frac{1}{2k}$.

**Proof.**
1. *Quasi-kernel:* $I_{a^*}$ is independent. Suppose $v \in V(D) \setminus N^{++}_D[I_{a^*}]$. Then $v \in I_b$ for some $b \neq a^*$. Since $v \notin N^+_D[I_{a^*}]$ and $D$ is complete $k$-partite, $v$ dominates every vertex of $I_{a^*}$, so $I_{a^*} \subseteq N^+_D(v) \subseteq N^+_D[I_b]$. For any $w \in N^+_D(I_{a^*})$: either $w \in I_b \subseteq N^+_D[I_b]$, or $w \notin I_b$, in which case $w \not\to v$ (as $v \notin N^{++}_D[I_{a^*}]$) forces $v \to w$, so $w \in N^+_D(v) \subseteq N^+_D[I_b]$. Hence $N^+_D[I_{a^*}] \cup \{v\} \subseteq N^+_D[I_b]$ with $v \notin N^+_D[I_{a^*}]$, contradicting lexicographic maximality of $a^*$.
2. *Quadratic bound:* Let $p_a = f(I_a)$. For every $a < b$ and every $u \in I_a, v \in I_b$, completeness gives $\mathbf{1}[v \in N^+_D(I_a)] + \mathbf{1}[u \in N^+_D(I_b)] \ge 1$. Multiplying by $f(u)f(v)$ and summing over $u \in I_a, v \in I_b$ yields
   $$p_a f(N^+_D(I_a) \cap I_b) + p_b f(N^+_D(I_b) \cap I_a) \ge p_a p_b.$$
   Summing over all $a < b$ and adding $\sum_a p_a^2$:
   $$\sum_{a=1}^k p_a f(N^+_D[I_a]) \ge \sum_{a=1}^k p_a^2 + \sum_{a < b} p_a p_b = \frac{1}{2}\Bigl(\sum_{a=1}^k p_a\Bigr)^2 + \frac{1}{2}\sum_{a=1}^k p_a^2 = \frac{1}{2} + \frac{1}{2}\sum_{a=1}^k p_a^2.$$
   Since $\sum_a p_a = 1$, $f(N^+_D[I_{a^*}]) = \max_a f(N^+_D[I_a])$ is at least this weighted average. $\square$

---

## 4. Computational Screens & Benchmarks (Exploratory Evidence)

All finite computational checks below are exploratory screens (not universal proofs):

| Test suite | Digraph class | $F_1$ (6-perm) | $F_2$ (all $H_i$ lifts) | $F_3$ (1-shift 6p) | $F_4$ (max-acyc) |
|---|---|---|---|---|---|
| `test_chi3_families` | $\mathrm{Paley}_7$ ($\{0,1,2\},\{3,4,5\},\{6\}$) | `0.400000` (exact $2/5$) | `0.500000` | `0.571429` ($4/7$) | `0.571429` ($4/7$) |
| `test_chi3_families` | 1,200 random oriented $\vec{\chi}\le 3$ | min `0.333333` (10 fails) | min `0.333333` (10 fails) | min `0.500000` (0 fails) | min `0.600000` (0 fails, $n\le 10$) |
| `test_chi3_families` | 1,200 random 2-cycle $\vec{\chi}\le 3$ | min `0.333333` (6 fails) | min `0.333333` (6 fails) | min `0.333333` (1 fail) | min `0.666667` (0 fails, $n\le 10$) |
| `benchmark_chi3_all` | $\mathrm{Paley}_{11} - v$ ($n=10$) | `0.333333` | — | `0.500000` | `0.600000` |
| `benchmark_chi3_all` | $\mathrm{Paley}_{11} - \{u,v\}$ ($n=9$) | `0.333333` | — | `0.600000` | `0.600000` |
| `benchmark_chi3_all` | Grötzsch (50), Clebsch (50), $KG(7,2)$ (30), $M(\text{Grötzsch})$ (30) | min `0.500000` (0 fails) | — | min `0.750000` (0 fails) | — |
| `benchmark_chi3_all` | 4,000 random oriented $\vec{\chi}\le 3$ ($n=7..10$) | — | — | min `0.500000` (0 fails) | — |
| `test_ker_deletion` | 1,800 oriented + 1,800 2-cycle $\vec{\chi}\le 3$ | Kernel-deletion $H'_i = D - N^+[K_i]$: min `0.000000` (25 oriented / 5 2-cycle fails) | — | — | — |

Notes:
- $\mathrm{Paley}_{11}$ itself has **no** 3-acyclic partition ($\vec{\chi}(\mathrm{Paley}_{11}) = 4$); deleting any 1 or 2 vertices drops $\vec{\chi}$ to $3$.
- `check_t36_chi.py` confirms $T_{36}$ has maximum transitive subtournament size $10$, hence $\vec{\chi}(T_{36}) \ge 4$.

---

## 5. Structural Diagnosis for Future Work on $\vec{\chi}(D) = 3$

Why did $F_1, F_2, F_3$, and iterated 1-shifts all collapse to $1/3$?
- Any QK family anchored to a **fixed** 3-acyclic partition $(A_0, A_1, A_2)$ (or its 1-shift neighborhood) can be completely trapped whenever each $A_i$ is maximal acyclic and $K(A_i)$ is forced onto a zero-weight "blocker" $s_i$ that only covers the weight inside $A_i$ ($1/3$).
- In $D_{\mathrm{rigid}}$, breaking the $1/3$ barrier requires a **global** repartitioning (simultaneously moving multiple vertices across parts) or a non-partition-anchored QK (such as $\{x_0, \dots\}$ where $x_0$ is buried behind $s_0 \to t_0$ in $A_0$).
- Consequently, a universal proof of Weighted LQK for $\vec{\chi}(D) = 3$ cannot proceed by lifting QKs of $H_i = D - N^+[A_i]$ from an arbitrary (or even locally rebalanced) 3-acyclic partition. Promising remaining directions for $\vec{\chi}(D) = 3$ are:
  1. Determining whether $F_4 = \{K(S) : S \text{ maximal acyclic}\}$ satisfies $\mathrm{val}(F_4) \ge 1/2$ for all $\vec{\chi}(D) = 3$ digraphs (despite failing for $\vec{\chi} \ge 4$ on $T_{36}$), or constructing a $\vec{\chi}=3$ counterexample to $F_4$;
  2. Directly exploiting the **weight-aware** 3-acyclic structure (e.g., choosing a partition that minimizes or re-weights the blockers $s_i$, or using full QK LP duality / KP-Expansion on the support of $f$).

---

## 6. Reproducible Artifacts (`scratch/sqk-lane-chi3/`)

- `verify_all_results.py`: Zero-dependency exact `Fraction` verifier for $\mathrm{Paley}_7$ ($F_1 = 2/5$), $D_0$ ($F_1 = F_2 = 1/3$, full $\mathcal{Q} \ge 2/3$), $D_{\mathrm{rigid}}$ ($H_i = \emptyset$, $0$ valid 1-shifts, $F_1 = F_2 = F_3 = F_{\text{iter-1-shift}} = 1/3$, full $\mathcal{Q} \ge 2/3$), $\mathrm{Paley}_7 + \{s\}$ ($K(S^*) \approx 3/7$), and 200 random checks of Multipartite Semicomplete Quadratic LQK.
- `test_chi3_families.cpp`, `benchmark_chi3_all.cpp`, `test_ker_deletion.cpp`, `probe_chi3_sa.cpp`, `probe_banks_chi3.cpp`, `check_t36_chi.py`, `test_bg_chi3.py`, `test_bg_chi3_3parts.py`: Exploratory C++ and Python probes.
