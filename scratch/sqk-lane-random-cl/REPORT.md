# Lane Report: Canonical Randomized Chvátal–Lovász & Local-Exchange Markov Chains

## Executive Summary

We investigated whether **canonical randomized Chvátal–Lovász (CL)** constructions — uniform random-order CL (`CL-Classical`, `CL-2Dom`, `CL-MinPrune`, `CL-EndPrune`), $Q$-Last / Pruned-CL (Variants 2A–2C), degree-weighted / stationary-walk exponential-clock CL (Variant 2D), and local-exchange Markov chains on $\mathcal{Q}(D)$ — provide a universal proof engine for Full FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$) or Theorem 4 IS-Support Avoidance ($\forall$ IS $Q$, $\exists \mu \in \Delta(\mathcal{Q}(D))$ with $\max_{q \in Q} \Pr[q \in F] \le 1/2$).

**Bottom line:**
1. **ALL static/canonical randomized CL variants (uniform, 2-dom-checked, unwind-pruned, end-pruned, $Q$-Last, $D-Q$-completed, degree-weighted, and stationary-walk-weighted) are REFUTED** on explicit small oriented source-free witnesses (starting at $n = 4$ and $n = 5$), with asymptotic collapse families driving $\max_v \Pr[v \in F] \to 1$ and $\min_u \Pr[u \in N^+_H[F]] \to 0$.
2. **Positive Theorem (Unconditional Semicomplete Markov-Chain FSQK):** For every source-free **semicomplete** digraph $D$ (including all source-free tournaments, with or without digons), the canonical 1-line Markov chain `MC-InNbr-First-CL` (from $\{v\}$, pick $u \in N^-(v)$ uniformly, run CL with $u$ first) has **zero self-loops** ($P(v, v) = 0$), so every stationary distribution $\pi$ unconditionally satisfies $\pi(v) \le 1 - \pi(v) \implies \pi(v) \le 1/2$.
3. **Sharp Structural Barrier for Local-Exchange Markov Chains on General Digraphs ($n = 5$):** On general source-free digraphs where $|F| \ge 2$, both `MC-InNbr-First-CL` and the all-vertex eviction chain `M1` ($N^-(F)$-first + EndPrune) fail already at $n = 5$ on the oriented source-free digraph $W_5$ (exact stationary marginals $> 1/2$, e.g., $\Pr[0 \in F] = 2/3$ for `M1`), because transitions between overlapping QKs ($\{0, 1\} \leftrightarrow \{0, 3\}$) allow a shared vertex to persist across consecutive steps. Even on tournaments, `MC-InNbr-First-CL` does not guarantee WLQK ($\min_u \Pr_\pi[u \in N^+_T[k]] \approx 0.361 < 1/2$ on an 11-vertex tournament $T_{11}$).

All exact rational claims are verified in `verify_all.py` using exact `Fraction` arithmetic over all $n!$ permutations and exact rational linear algebra.

---

## 1. Target 1: Uniform Random-Order Chvátal–Lovász (`CL(D, pi)`)

### Validity Clarification
In standard recursive CL on $(D, \pi)$ with first pivot $v$ and $Q' = \mathrm{CL}(D - N^+_D[v], \pi)$:
- Skipping $v$ solely when $v \in N^{++}_D[Q']$ is **invalid** in general (if $v$ is at distance 2 from $Q'$, vertices in $N^+_D(v)$ can be at distance 3 from $Q'$).
- The four valid canonical variants are:
  1. **`CL-Classical`:** add $v$ iff $v \notin N^+_D(Q')$ (Chvátal–Lovász 1974).
  2. **`CL-2Dom`:** add $v$ iff $N^+_D[v] \not\subseteq N^{++}_D[Q']$.
  3. **`CL-MinPrune`:** `CL-Classical` + prune redundant vertices of $Q'$ on unwind whenever $v$ is added.
  4. **`CL-EndPrune`:** `CL-Classical` + full end-pruning to a minimal QK in reverse $\pi$-order.

### Exact Minimum Counterexamples ($n = 4$ oriented, source-free)
An exhaustive scan over all 122 oriented and 2,401 general 4-vertex source-free digraphs (`exp5_exhaustive_and_checks.cpp`, exact over all $4! = 24$ permutations) establishes **$n = 4$ as the exact minimum**:
- **$D_4^* = (1 \to 0 \to 2 \to 1, \; 2 \to 3 \to 1)$** (oriented, source-free, 4 vertices, 5 arcs): ALL FOUR variants give exact
  $$\Pr_{\pi \sim \mathrm{Unif}(S_4)}[0 \in F] = \frac{3}{4} > \frac{1}{2}.$$
- **Asymptotic Collapse Family ($T_k$ and $G_k$, $n = k + 2$):**
  - **$T_k = (0 \to 1 \to R_k \to 0)$**, where $R_k$ is a regular tournament on $k = 2m+1$ vertices ($T_k$ is a **source-free tournament** on $n = k+2$ vertices; every QK is a singleton, so no pruning rule can alter the output):
    - First pivot $c \in R_k$ (prob $\frac{k}{k+2}$) deletes $0$ and $N^+_{R_k}(c)$, leaving $1$ as the unique source $\implies F = \{1\}$.
    - First pivot $0$ (prob $\frac{1}{k+2}$) $\implies F = \{c^*\} \subset R_k$.
    - First pivot $1$ (prob $\frac{1}{k+2}$) $\implies F = \{0\}$.
    - Hence ALL FOUR variants give exact $\Pr_\pi[1 \in F] = \frac{k}{k+2} \to 1$ ($3/5$ at $k = 3, n = 5$).
  - **$G_k = (1 \to 0 \to E_k \to 1)$** (3-colorable, $\vec{\chi} = 2$, oriented, source-free, $n = k+2$): ALL FOUR variants give exact $\Pr_\pi[0 \in F] = \frac{k}{k+2} \to 1$.

---

## 2. Bonus Target 3: Does Uniform `CL(H, pi)` Satisfy Weighted LQK / $H^+$ Coverage?

**Question:** For every digraph $H$, does $\min_{u \in V(H)} \Pr_\pi[u \in N^+_H[\mathrm{CL}(H, \pi)]] \ge 1/2$ hold?

**Answer: NO — refuted for ALL FOUR uniform CL variants:**
- Exhaustive $n = 4$ scan: `CL-Classical` and `CL-2Dom` still satisfy $\ge 1/2$ on all 2,401 4-vertex source-free digraphs, while `CL-EndPrune` already fails on the 4-vertex oriented source-free digraph $D_4' = \{(1,0),(0,2),(0,3),(2,1),(3,2)\}$ with exact $\Pr[2 \in N^+[F]] = \mathbf{1/4 < 1/2}$.
- At **$n = 5$** (exact minimum for `CL-Classical` and `CL-2Dom`), on both $T_3$ and $G_3$, ALL FOUR variants give exact $\Pr_\pi[0 \in N^+_{T_3}[F]] = \mathbf{2/5 < 1/2}$, and asymptotically on $T_k, G_k$:
  $$\min_{u \in V(H)} \Pr_\pi[u \in N^+_H[\mathrm{CL}(H, \pi)]] = \frac{2}{k+2} \to 0.$$

---

## 3. Target 2: $Q$-Last, Pruned-CL, $D-Q$ Completion, and Weighted CL

| Variant | $\mathrm{Paley}_7^+$ ($n=14$) | $(K_{2,2,2,2,1}^*)^+$ ($n=18$) | Worst Explicit Counterexample | Exact Value |
| :--- | :---: | :---: | :--- | :---: |
| **2A (`CL-Qlast`)** | $4/7$ (FAIL) | $\approx 0.890$ (FAIL) | $T_k, Q=\{1\}$ | $\frac{k}{k+1} \to 1$ ($3/4$ at $n=5$) |
| **2B (`CL-Qlast` + prune-on-add-only)** | **$4/7$ (FAIL!)** | $0$ (PASS) | $\mathrm{Paley}_7^+$; $T_k, Q=\{1\}$ | $4/7$; $\frac{k}{k+1} \to 1$ |
| **2B-Fixed (`CL-Qlast` + full end-prune)** | **$3/7$ (PASS)** | $0$ (PASS) | $T_k, Q=\{1\}$; $G_k, Q=\{0\}$ | $\frac{k}{k+1} \to 1$ ($3/4$ at $n=5$) |
| **2C (`CL(D-Q)` + completion)** | $3/7$ (PASS) | $0$ (PASS) | $T_k^+, Q=\text{sinks}$ ($n=2k+4$) | $\frac{k}{k+2} \to 1$ ($3/5$ at $n=10$) |
| **2D (`InDeg` / `OutDeg` Exp-Clock CL)** | $3/7$ (PASS) | $0$ (PASS) | $T_k$ (both $\lambda=d^-$ and $\lambda=d^+$) | $\frac{k}{k+2} \to 1$ ($3/5$ at $n=5$) |
| **2D (`1/InDeg` Exp-Clock CL)** | $3/7$ (PASS) | $0$ (PASS) | $T_k$ | $\frac{2k^2}{3k^2+2k+1} \to 2/3$ |
| **2D (`StatIn-CL`, in-walk stationary)** | $\approx 0.443$ | $\approx 0.227$ | $T_7$ ($0.653$); SA $n=8$ ($0.991$) | $> 1/2$ |

### Subtle Algorithmic Discovery on Variant 2B ($\mathrm{Paley}_7^+$)
On $\mathrm{Paley}_7^+$, exact enumeration over all $7! = 5040$ permutations of $\mathrm{Paley}_7$ reveals that pruning $q \in Q' \cap Q$ **only when $v \in V \setminus Q$ is added on unwind** STILL yields exact $\Pr[q \in F] = 4/7 > 1/2$. Why? Because the first pivot $v \in \mathrm{Paley}_7$ is NEVER added (the subproblem king $z \in N^-(v)$ beats $v$), so when the 2-step bridges in $N^+(v)$ return at the root, no add-event occurs and the $q_j$'s ($j \in N^+(v)$) are never pruned. Switching to **full end-pruning (or pruning on every unwind)** immediately drops $\mathrm{Paley}_7^+$ to exact $3/7 < 1/2$, yet still fails on $T_k$ with $Q = \{1\}$ ($\frac{k}{k+1} \to 1$).

---

## 4. Local-Exchange Markov Chains on $\mathcal{Q}(D)$

### Positive Theorem: Unconditional Semicomplete Markov-Chain FSQK
**Theorem.** Let $D$ be any source-free semicomplete digraph (every pair of vertices has at least one arc; digons allowed). Define the Markov chain `MC-InNbr-First-CL` on $\mathcal{Q}(D)$: from state $F = \{v\}$, pick $u \in N^-_D(v)$ uniformly at random, sample a random permutation $\pi$ with $u$ first, and transition to $F' = \mathrm{CL}(D, \pi)$. Then every stationary distribution $\pi$ of this chain satisfies
$$\pi(v) \le \frac{1}{2} \quad \forall v \in V(D).$$

**Proof.** Since $D$ is semicomplete, every independent set (and hence every QK) is a singleton $\{v\}$. Because $D$ is source-free, $N^-_D(v) \neq \emptyset$. Putting $u \in N^-_D(v)$ first in $\pi$ deletes $N^+_D[u] \ni v$ at the root of CL, so $v \notin F'$, i.e., $P(v, v) = 0$ for all $v$. For any stationary distribution $\pi$,
$$\pi(v) = \sum_{w \neq v} \pi(w) P(w, v) \le \sum_{w \neq v} \pi(w) = 1 - \pi(v) \implies \pi(v) \le \frac{1}{2}. \quad \square$$

On $T_k$ ($k = 2m+1$), `MC-InNbr-First-CL` has exact stationary distribution $\pi(0) = \frac{1}{2m+3}$, $\pi(1) = \frac{m+1}{2m+3} < 1/2$, and $\pi(c) = \frac{m+1}{(2m+3)(2m+1)}$ for $c \in R_k$.

### Sharp Refutations on General Digraphs ($n = 5$) and Tournament WLQK ($n = 11$)
- **General Source-Free Digraphs ($W_5$, $n = 5$ oriented):** On $W_5 = \{(0,2),(2,1),(1,4),(4,0),(2,4),(1,3)\}$ (minimal QKs: $\{2\}$, $\{0,1\}$, $\{0,3\}$):
  - `MC-InNbr-First-CL` (with EndPrune) has exact stationary marginal $\Pr[0 \in F] = \mathbf{2/3 > 1/2}$ (`verify_all.py` PASS 6).
  - `M1` (from $F$, put $N^-(F)$ first, rest, $F$ last + EndPrune preferring $F$) has exact stationary distribution $\pi(\{2\}) = 1/3$, $\pi(\{0,1\}) = 4/9$, $\pi(\{0,3\}) = 2/9$, giving $\Pr[0 \in F] = \mathbf{2/3 > 1/2}$.
  - **Root cause:** When $|F| \ge 2$, transitions between overlapping QKs ($\{0,1\} \leftrightarrow \{0,3\}$) prevent the zero-self-loop bound from holding at the vertex level.
- **Tournament WLQK ($T_{11}$, $n = 11$):** On the 11-vertex tournament $T_{11}$ found by SA (`exp5_exhaustive_and_checks.cpp`), `MC-InNbr-First-CL` achieves $\min_u \Pr_\pi[u \in N^+_T[k]] \approx 0.361 < 1/2$, showing that even on tournaments, a zero-self-loop king chain does not substitute for the Bipartisan Set for WLQK / $T^+$.

---

## 5. Files & Verification Receipts
- `scratch/sqk-lane-random-cl/verify_all.py` — 7 exact `Fraction` verification suites (all passing).
- `scratch/sqk-lane-random-cl/exp1_cl_variants.cpp` — Target 1 & Bonus $H^+$ exact + SA scan.
- `scratch/sqk-lane-random-cl/exp2_target2_and_weighted.cpp` — Target 2A/2B & 7 degree-weighted/dynamic CL SA attacks.
- `scratch/sqk-lane-random-cl/exp3_markov_and_stationary.cpp` — `StatIn-CL` & `MC-InNbr-First-CL` benchmarks + SA.
- `scratch/sqk-lane-random-cl/exp4_mc_evict_all.cpp` — `M1/M2/M3` ($N^-(F)$-first eviction chains) benchmarks + SA.
- `scratch/sqk-lane-random-cl/exp5_exhaustive_and_checks.cpp` — Exhaustive $n=4$ scan (122 oriented + 2,401 general sf digraphs) + tournament WLQK SA.
