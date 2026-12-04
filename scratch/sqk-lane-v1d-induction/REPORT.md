# Vertex 1-Domination SQK (V1D-SQK) & Strong-Induction Boundary Strengthenings

## Executive Summary

We investigated **Vertex 1-Domination SQK (V1D-SQK)** and three natural strengthenings (`V1D-Out`, `V1D-2`, `V-Avoid`) across exhaustive enumerations, exact structured gadgets, aggressive simulated annealing ($n = 6..16$), and direct proof analysis.

| Variant | Statement ($\forall$ source-free $D$ of order $n$) | Status | Exact Minimum Order of Failure |
| :--- | :--- | :--- | :--- |
| **V1D-SQK** | $\forall v,\; \exists Q \in \mathcal{Q}(D),\; \lvert Q \rvert \le \lfloor n/2 \rfloor,\; v \in Q \cup N^+(Q)$ | **SURVIVES (0 failures)** | None found (exhaustive $n \le 5$ all, $n = 6$ ori; SA $n = 6..16$) |
| **V1D-Out** | $\forall v,\; \exists Q \in \mathcal{Q}(D),\; \lvert Q \rvert \le \lfloor n/2 \rfloor,\; v \in N^+(Q)$ | **REFUTED** | **$n = 4$** (SC oriented, 5 arcs; 0 fails for $n \le 3$) |
| **V1D-2** | $\forall u, v,\; \exists Q \in \mathcal{Q}(D),\; \lvert Q \rvert \le \lfloor n/2 \rfloor,\; \{u,v\} \subseteq Q \cup N^+(Q)$ | **REFUTED** | **$n = 5$** (SC oriented, 7 arcs; 0 fails for $n \le 4$) |
| **V-Avoid** | $\forall v,\; \exists Q \in \mathcal{Q}(D),\; \lvert Q \rvert \le \lfloor n/2 \rfloor,\; v \notin Q$ | **REFUTED** | **$n = 7$** (SC oriented, 11 arcs; 0 fails for $n \le 6$ all $2^{30}$) |

All exact counterexamples, infinite refutation families, structured gadgets, unconditional theorems, and 2-level Petal `Hd3_any` checks are independently verified in `scratch/sqk-lane-v1d-induction/verify_all.py` (all 4 suites pass).

---

## 1. Key Structural Discovery: V1D-SQK($n-1$) $\implies$ Full Integral SQK($n$) + Strict Even-Order Tightness

**Theorem 1 (Non-Essential Vertex Reduction).** Suppose V1D-SQK holds for all finite loopless source-free digraphs of order $n - 1$. Then every source-free digraph $D$ of order $n \ge 2$ satisfies Full Integral SQK ($\gamma_{QK}(D) \le \lfloor n/2 \rfloor$). Moreover, if $D$ is **not** a disjoint union of directed cycles, then

```math
\gamma_{QK}(D) \le \left\lfloor \frac{n - 1}{2} \right\rfloor.
```

*Proof.*
- **Case 1:** There exists $x \in V(D)$ such that $D - x$ is source-free (equivalently, every $y \in N^+_D(x)$ has $d^-_D(y) \ge 2$). Since $D$ is source-free, pick $v \in N^-_D(x) \subseteq V(D - x)$. By V1D-SQK on $(D - x, v)$, there exists $Q' \in \mathcal{Q}(D - x)$ with $\lvert Q' \rvert \le \lfloor (n-1)/2 \rfloor$ and $v \in Q' \cup N^+_{D-x}(Q')$. Since $x \notin Q'$, $Q'$ remains independent in $D$ regardless of $N^+_D(x)$. Every vertex in $V(D) \setminus \{x\}$ is 2-dominated by $Q'$ in $D - x$, and $x$ is 2-dominated via $v \to x$. Thus $Q' \in \mathcal{Q}(D)$ with $\lvert Q' \rvert \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$.
- **Case 2:** For every $x \in V(D)$, $D - x$ has a source $f(x)$, meaning $N^-_D(f(x)) = \{x\}$. Then $f: V(D) \to V(D)$ is injective on a finite set, hence bijective, so $d^-_D(y) = 1$ for all $y \in V(D)$. Thus $D$ is a disjoint union of directed cycles $\vec{C}_{k_1} \sqcup \dots \sqcup \vec{C}_{k_r}$ ($k_i \ge 2$), each having $\gamma_{QK}(\vec{C}_k) = \lceil k/3 \rceil \le \lfloor k/2 \rfloor$. $\blacksquare$

**Equivalence Corollary (Even-Order Tightness Test):**
- Because V1D-SQK is exhaustively verified for all $759{,}375$ source-free digraphs of order $5$, Theorem 1 immediately proves that every non-cycle-union source-free digraph of order $6$ satisfies $\gamma_{QK}(D) \le 2$.
- Conversely, **any** non-cycle-union source-free digraph $D$ of even order $2k$ with $\gamma_{QK}(D) = k$ immediately refutes V1D-SQK at order $2k - 1$ (delete any non-essential vertex $x$; then $(D - x, v)$ fails V1D-SQK for every $v \in N^-_D(x)$). Targeted SA over $n \in \{6, 8, 10, 12, 14, 16\}$ (both digons and oriented; `deep_probe.cpp`, seed `20261204`) found **0** non-cycle-union tight even digraphs.

---

## 2. Exact Refutations of `V1D-Out`, `V1D-2`, and `V-Avoid`

### 2.1 `V1D-Out` Refuted at $n = 4$ (Exact Minimum)
- **Exhaustive baseline:** 0 failures for $n \in \{2, 3\}$ (all digraphs, incl. digons). At $n = 4$, 120 general (24 oriented) failures out of 2,401 source-free digraphs.
- **Smallest SC oriented counterexample ($n = 4$, 5 arcs):** `out = [6, 8, 2, 1]`, arcs `0->1, 0->2, 1->3, 2->1, 3->0`.
- **Mechanism:** Vertex `1` is adjacent to every other vertex (`0->1, 2->1, 1->3`) yet $N^{++}[1] = \{1, 3, 0\}$ misses `2`. Hence `1` belongs to **no quasi-kernel of any size**, so vertex `3` (with $N^-(3) = \{1\}$) never lies in $N^+(Q)$ for any $Q \in \mathcal{Q}(D)$.

### 2.2 `V1D-2` Refuted at $n = 5$ (Exact Minimum) + Infinite SC Oriented Family
- **Exhaustive baseline:** 0 failures for $n \in \{2, 3, 4\}$ (all digraphs, incl. digons).
- **Smallest SC oriented counterexample ($n = 5$, 7 arcs):** `out = [2, 28, 1, 1, 1]`, arcs `0->1`, `1->{2,3,4}`, `{2,3,4}->0`.
- **Infinite SC oriented family ($n = k + 2$, $k \ge 3$):** Arcs `0->1`, `1->{2,...,k+1}`, `{2,...,k+1}->0`. The only QKs of size $\le \lfloor n/2 \rfloor$ are $\{0\}$ (1-dominating $\{0, 1\}$) and $\{1\}$ (1-dominating $\{1, 2, \dots, k+1\}$). Every QK 1-dominating $\{0, 2\}$ must be $\{2, \dots, k+1\}$ of size $k = n - 2$.
- **Inductive implication:** Because `V1D-2` fails, naive deletion of a sink $x \notin N^+(t)$ cannot preserve V1D-SQK for an unrelated target $t$ via a pair-1-domination hypothesis.

### 2.3 `V-Avoid` Refuted at $n = 7$ (Exact Minimum) + Infinite SC Oriented Family
- **Exhaustive baseline proving $n = 7$ is exact minimum:**
  - Exhaustive all digraphs (incl. digons) $n \le 5$: **0 failures** (`attack_v1d_and_vavoid.cpp`, 759,375 source-free digraphs at $n=5$).
  - Exhaustive all $2^{30}$ digraphs (incl. digons) of order $n = 6$ via exact $2^{20}$ reduction on $H = D - 5$ (`deep_probe.cpp`: 366 graphs $H$ with $\mathrm{bad}(H) \neq \emptyset$, 7,041 full $D$-checks): **0 failures**.
  - Exhaustive all $5{,}545{,}708$ oriented source-free digraphs of order $n = 6$ (`exhaustive_n6_ori.cpp`): **0 failures**.
- **Arc-minimal SC oriented counterexample ($n = 7$, 11 arcs):**
  `[(0,1), (1,2), (2,0), (2,4), (2,5), (2,6), (3,1), (4,1), (5,1), (6,1), (6,3)]` ($\gamma_{QK} = 1$ via $\{2\}$, yet every QK avoiding vertex `2` has size $\ge 4 > 3 = \lfloor 7/2 \rfloor$).
- **Arc-minimal general oriented counterexample ($n = 7$, 8 arcs):**
  `[(0,6), (1,0), (1,6), (5,1), (5,2), (5,3), (5,4), (6,5)]` ($\gamma_{QK} = 1$ via $\{5\}$, yet every QK avoiding vertex `5` has size $\ge 4 > 3$).
- **Infinite SC oriented family ($n = k + 4$, $k \ge 3$):** Vertices $\{0,1,2,3\} \cup \{4,\dots,k+3\}$ with arcs $0 \to 1 \to 2 \to 0$, $3 \to 1$, $(k+3) \to 3$, and $2 \to j \to 1$ for all $j \in \{4,\dots,k+3\}$.
  - *Proof:* $\{2\}$ is a QK of size $1$. For any $Q \in \mathcal{Q}(D)$ with $2 \notin Q$: if $1 \in Q$, then $1$ is adjacent to all other vertices so $Q = \{1\}$, which fails to 2-dominate $3$ (distance 3: $1 \to 2 \to (k+3) \to 3$); hence $1 \notin Q$. With $1, 2 \notin Q$, no vertex outside $\{4,\dots,k+3\}$ can 1- or 2-dominate any $j \in \{4,\dots,k+3\}$ (since $N^-(j)=\{2\}$ and $N^-(2)=\{1\}$), forcing $\{4,\dots,k+3\} \subseteq Q$. Finally, vertex $0$ is at distance $3$ from $\{4,\dots,k+3\}$, forcing $0 \in Q$, so $\lvert Q \rvert = k + 1$. Thus the deficit is $(k+1) - \lfloor (k+4)/2 \rfloor = \lceil k/2 \rceil - 1 \to \infty$.

---

## 3. Survival Evidence for V1D-SQK & Computational Coverage

V1D-SQK survived **every** test with **0 failures**:
1. **Exhaustive (all digraphs, incl. digons):** $n = 2$ (1), $n = 3$ (27), $n = 4$ (2,401), $n = 5$ (759,375) — **0 failures**.
2. **Exhaustive (all oriented source-free digraphs):** $n = 6$ (5,545,708 digraphs; `exhaustive_n6_ori.cpp`) — **0 failures**.
3. **Exact structured gadgets (`deep_probe.cpp` & `verify_all.py`):**
   - Directed cycles `C_3..C_9` (incl. `C_4, C_5, C_7`): all pass.
   - `Paley_7` ($n=7$), `Paley_7^+` (`Paley_7` + 1 leaf/vertex, $n=14$, and + 2 leaves/vertex, $n=21$): all pass.
   - Exact Lane 52 `SC_Bridge_Tk` ($k = 1, 2, 3, 4$, $n = 10, 13, 16, 19$): all pass V1D-SQK (and fail `V1D-Out`).
   - 2-level petals and non-independent-set cores (`C3_2level(2,2)` $n=21$, `SC_C3_2level_back` $n=15, 18$, `C5_adj_heavy` $n=14, 16$, `C6_2level_opp` $n=14, 16$): all pass.
4. **Simulated Annealing ($n = 6..16$, both WITH DIGONS and ORIENTED):**
   - `attack_v1d_and_vavoid.cpp` (seed `12345`, tight-seeded; restarts: 120 for $n \le 10$, 60 for $n \le 13$, 25 for $n \le 16$; steps: 500/250/120): **0 V1D failures** across all $n = 6..16$.
   - `deep_probe.cpp` (seed `20261204`, non-cycle-union tight-even hunt for $n \in \{6,8,10,12,14,16\}$; restarts: 150/80/40; steps: 500/300/150): **0 non-cycle-union tight even digraphs**.

---

## 4. Unconditional V1D-SQK Classes, Dual LP, & Minimum Counterexample Reductions

### 4.1 Unconditional Proofs of V1D-SQK
1. **Semicomplete digraphs ($n \ge 2$, digons allowed):** For any $t \in V(D)$, the induced subdigraph $D[N^-_D[t]]$ is nonempty and semicomplete, so it has a king $k \in N^-_D[t]$. Then $Q = \{k\}$ has size $1 \le \lfloor n/2 \rfloor$, 1-dominates $t$, 2-dominates $N^-_D[t]$, and 2-dominates every $u \notin N^-_D[t]$ (since $u \not\to t$ forces $t \to u$, giving $k \to u$ or $k \to t \to u$).
2. **Bipartite source-free digraphs:** In a bipartition $V = A \sqcup B$, source-freeness implies $N^+(A) = B$ and $N^+(B) = A$, so both $A$ and $B$ are out-kernels. The smaller side has size $\le \lfloor n/2 \rfloor$ and 1-dominates every vertex simultaneously.
3. **Vertex-transitive source-free digraphs satisfying SQK** (e.g. $\vec{C}_k$, `Paley_7`): any small QK $Q \neq \emptyset$ can be mapped by an automorphism to contain any target $t$.
4. **Closure under disjoint union:** $D_1 \sqcup D_2$ inherits V1D-SQK via $\lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor \le \lfloor (n_1+n_2)/2 \rfloor$.

### 4.2 Exact Dual LP & Small-QK WLQK
- For a fixed target $t$, the fractional relaxation $\min_{\mu \in \Delta(\mathcal{Q}_t(D))} \mathbb{E}[|Q|]$ over $\mathcal{Q}_t(D) = \{Q \in \mathcal{Q}(D) : t \in Q \cup N^+_D(Q)\}$ equals $\min_{Q \in \mathcal{Q}_t(D)} |Q|$ (zero integrality gap), so a fractional bound alone does not bypass integral V1D-SQK.
- By contrast, **Small-QK WLQK** ($\exists \mu \in \Delta(\mathcal{Q}_{\le \lfloor n/2 \rfloor}(D))$ with $\Pr[v \in Q \cup N^+(Q)] \ge 1/2$ for all $v$) strictly implies V1D-SQK, and holds with exact rational witnesses on $\vec{C}_5$ and all counterexamples to `V1D-Out` and `V1D-2` (`verify_all.py` Suite 4).

### 4.3 Minimum-Order V1D-SQK Counterexample Reductions
In a minimum-order counterexample $(D, t)$ to V1D-SQK:
1. **No non-essential out-neighbor of $t$:** For every $x \in N^+_D(t)$, $D - x$ must have a source (otherwise applying V1D-SQK to $(D - x, t)$ yields $Q' \in \mathcal{Q}(D - x)$ with $|Q'| \le \lfloor (n-1)/2 \rfloor$ and $t \in Q' \cup N^+(Q')$, which automatically 2-dominates $x$ via $t \to x$). In particular, $t$ has **no sink out-neighbors**.
2. **No king in $N^-_D[t]$:** Neither $t$ nor any $v \in N^-_D(t)$ is a king of $D$.
3. **$D$ itself satisfies Full Integral SQK** (immediately by Theorem 1).

---

## 5. Secondary Check (Target 3): `Hd3_any` on 2-Level Petals & Non-Independent-Set Cores

`Hd3_any` survived with **0 failures** on all tested multi-layer and non-independent-set core gadgets (`C3_2level(2,2)` $n=21$, `SC_C3_2level_back(k=3,4)` $n=15,18$, `C5_adj_heavy(k=3,4)` $n=14,16$, `C6_2level_opp(k=3,4)` $n=14,16$), all verified in `verify_all.py` Suite 3.
