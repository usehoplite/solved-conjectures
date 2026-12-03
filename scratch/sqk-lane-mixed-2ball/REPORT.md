# Mixed Bounded-Degree 2-Ball Regime: $Q_S$-Extension Theorem and Unstepping Obstructions

**Target:** Resolve the sole surviving obstruction to breaking the $\alpha = 2/3$ exponent for Large Quasi-Kernels ($r_V(D) = \max_{Q \in \mathcal{Q}(D)} |N^+_D[Q]|$) identified by Lane 12 (`thr_025159739333479bab421cec84e5b71f`, findings `sc_37751f10aff03c4aaea4490010aa3a758700043126bf98d861a4be942612d37f` and `sc_2119b22ac9ae454545052b2b220b0a3efa0b7584dbafa37091b1a4a1b23e7c78`): mixed bounded-degree digraphs $V = B \sqcup S$ where $B = \{w : |N^{--}_D[w]| \ge K\}$ and $S = \{w : |N^{--}_D[w]| < K\}$ are both nonempty.

**Status:**
- **Proved (unconditional, written proof + numerical constant verification):** **Theorem A (Bounded-Neighborhood $Q_S$ Extension Theorem)**, which extends any independent set $Q_S \subseteq V$ to a full quasi-kernel $Q = Q_S \cup I$ of $D$ with $|N^+_D[Q]| = \Omega((\bar{d}/\Delta) n)$ whenever every vertex uncovered by $Q_S$ retains at least $K = 64 \Delta \ln(4n)$ vertices of its 2-step in-ball outside $N^{\pm}_D[Q_S]$.
- **Proved (analytic constructions + computational verification):** **Propositions B and C** ($G_{\mathrm{core}}(m)$ and $D_{\mathrm{trap}}(m)$), showing that black-box Chvátal–Lovász (CL) unstepping of either a sampled set $I$ or a fixed $Q_S \in \mathcal{Q}(D[S])$ can lose 100% of its coverage and collapse to $O(d) = O(n^{2/3})$, and that adaptive threshold tuning $K \in (4d, c n)$ does not eliminate the mixed partition.
- **Unresolved:** Breaking $\alpha = 2/3$ unconditionally in the full mixed $d$-regular regime remains **open**; the exact minimal surviving obstruction is strictly narrowed by Theorem A (Section 4). No Lean files were edited.

---

## 1. Theorem A: Bounded-Neighborhood $Q_S$ Extension Theorem

**Theorem A.** *Let $D = (V, A)$ be a finite loopless digraph on $n \ge 2$ vertices with maximum total degree $\Delta = \max_{v \in V} (d^+_D(v) + d^-_D(v)) \ge 1$, and set $K = 64 \Delta \ln(4n)$. Let $Q_S \subseteq V$ be an independent set in $D$, and define*

```math
W := V \setminus N^{\pm}_D[Q_S] = V \setminus \bigl(Q_S \cup N^+_D(Q_S) \cup N^-_D(Q_S)\bigr), \qquad U := V \setminus N^{++}_D[Q_S].
```

*If every $w \in U$ satisfies*

```math
|B_W(w)| := |N^{--}_D[w] \cap W| \ge K,
```

*then there exists an independent set $I \subseteq W$ such that $Q = Q_S \cup I$ is a quasi-kernel of $D$ and*

```math
|N^+_D[Q]| \ge |N^+_D[Q_S]| + \frac{13}{128 \Delta} \sum_{u \in W} |N^+_D(u) \setminus N^+_D[Q_S]| - \frac{3}{16}.
```

*In particular, $|N^+_D[Q]| \ge \max\bigl(|N^+_D[Q_S]|,\; \frac{13}{128 \Delta}\sum_{u \in W} d^+_D(u) - \frac{3}{16}\bigr)$.*

### Complete Proof

Let $G$ be the underlying undirected graph of $D$ restricted to $W$ (so $u \sim v$ iff $u \to v$ or $v \to u$ in $D$, and $\Delta(G) \le \Delta$). Sample $I_0 \subseteq W$ by including each $v \in W$ independently with probability $p = \frac{1}{8\Delta}$, and define the retained set

```math
I := \{ v \in I_0 : N_G(v) \cap I_0 = \emptyset \}.
```

**Step 1 (Deterministic independence and QK characterization).**
By definition of $I$, no two vertices of $I$ are adjacent in $D$. Since $I \subseteq W = V \setminus N^{\pm}_D[Q_S]$ and $Q_S$ is independent, $Q = Q_S \cup I$ is always an independent set in $D$. Every vertex in $V \setminus U = N^{++}_D[Q_S]$ is already 2-covered by $Q_S \subseteq Q$. Thus $Q$ is a quasi-kernel of $D$ whenever the event

```math
E_{\mathrm{good}} := \bigcap_{w \in U} \{ B_W(w) \cap I \neq \emptyset \}
```

holds (note that $u \in N^{--}_D[w] \cap I$ 2-covers $w$ in $D$ even if the intermediate vertex on a length-2 path $u \to y \to w$ lies in $N^{\pm}_D[Q_S]$).

**Step 2 (Failure probability via coupled sequential exposure).**
Fix $w \in U$ and write $B = B_W(w) \subseteq W$, so $|B| \ge K$. We bound $\Pr[B \cap I = \emptyset]$ by revealing the indicators $\{\mathbf{1}_{v \in I_0}\}_{v \in W}$ sequentially while maintaining a set $F \subseteq W$ of revealed vertices and a candidate set $A \subseteq B \setminus F$ with the invariant that **no vertex in $A$ is adjacent in $G$ to any vertex in $F \cap I_0$**.

Initialize $F = \emptyset$ and $A = B$. While $A \neq \emptyset$:
1. Pick the first vertex $u \in A$ (in any fixed order). Since $u \notin F$, $\mathbf{1}_{u \in I_0}$ is an unrevealed $\mathrm{Bernoulli}(p)$ variable. Reveal it, add $u$ to $F$, and remove $u$ from $A$.
2. If $u \notin I_0$, continue. ($F \cap I_0$ is unchanged, $|A|$ drops by $1$, invariant preserved.)
3. If $u \in I_0$ (a **hit**), by the invariant $N_G(u) \cap (F \cap I_0) = \emptyset$, so $N_G(u) \cap I_0 = (N_G(u) \setminus F) \cap I_0$. Reveal $\mathbf{1}_{v \in I_0}$ for all $v \in N_G(u) \setminus F$ (at most $\Delta$ fresh i.i.d. $\mathrm{Bernoulli}(p)$ variables).
   - If $Z_u := (N_G(u) \setminus F) \cap I_0 = \emptyset$, then $N_G(u) \cap I_0 = \emptyset$, so $u \in B \cap I$: **succeed and stop**.
   - Otherwise ($|Z_u| \ge 1$), add $N_G(u)$ to $F$ and remove $(N_G(u) \cup \bigcup_{v \in Z_u} N_G(v)) \cap A$ from $A$. This restores the invariant and removes at most $1 + \Delta + |Z_u|\Delta$ vertices from $A$ (including $u$).

Set $t = \lceil \ln(4n) \rceil$. Couple the process to: (i) an infinite i.i.d. $\mathrm{Bernoulli}(p)$ sequence $X_1, X_2, \dots$ supplying the Step-1 queries, and (ii) i.i.d. variables $Z_1^*, \dots, Z_t^* \sim \mathrm{Bin}(\Delta, p)$ obtained at each hit $i \le t$ by padding the $|N_G(u_i) \setminus F| \le \Delta$ fresh neighbor queries with $\Delta - |N_G(u_i) \setminus F|$ dummy i.i.d. $\mathrm{Bernoulli}(p)$ variables (and using fresh $\mathrm{Bin}(\Delta, p)$ dummies if fewer than $t$ hits occur). Then $|Z_{u_i}| \le Z_i^*$ pointwise whenever hit $i$ occurs.

If $B \cap I = \emptyset$, then the algorithm terminates with $A = \emptyset$ without succeeding, so at least one of three events holds:
- $E_1$: $Z_i^* \ge 1$ for all $i = 1, \dots, t$ (necessary for the first $t$ hits to all fail). Since $\Pr[Z_i^* \ge 1] = 1 - (1 - p)^\Delta \le p\Delta = 1/8$,

```math
\Pr[E_1] \le 8^{-t} \le (4n)^{-\ln 8} < \frac{1}{16 n^2}.
```

- $E_2$: $\sum_{i=1}^t Z_i^* \ge 2t$. Since $\sum_{i=1}^t Z_i^* \sim \mathrm{Bin}(t\Delta, p)$ has mean $\mu_Z = t/8$, the multiplicative Chernoff bound $\Pr[Z \ge a] \le (e \mu_Z / a)^a$ gives

```math
\Pr[E_2] \le \left(\frac{e}{16}\right)^{2t} < 8^{-t} < \frac{1}{16 n^2}.
```

- $E_3$: $E_1^c \cap E_2^c$ holds and $B \cap I = \emptyset$. Then the total number of hits is $h \le t - 1$ and $\sum_{i=1}^h |Z_{u_i}| \le \sum_{i=1}^t Z_i^* < 2t$. Across all $h$ hits, at most $h(1 + \Delta) + \Delta \sum_{i=1}^h |Z_{u_i}| \le (t-1)(1+\Delta) + 2t\Delta \le 4t\Delta$ vertices are removed from $A$ (using $\Delta \ge 1$). Since $|B| \ge K$, there must be at least $M := \lfloor K - 4t\Delta \rfloor$ non-hit steps, hence fewer than $t$ ones among the first $M$ queries $X_1, \dots, X_M$. For all $n \ge 2$, $\ln(4n) \ge \ln 8 > 2.079$, so $t \le \frac{3}{2} \ln(4n)$ and $\mu_3 = M p = 8 \ln(4n) - \frac{t}{2} \ge 7.25 \ln(4n)$ (with $t < \frac{1}{4} \mu_3$). By the Chernoff lower tail $\Pr[\mathrm{Bin}(M, p) < t] \le \exp(-\frac{1}{2}(1 - t/\mu_3)^2 \mu_3)$ with $\delta \ge 3/4$:

```math
\Pr[E_3] \le \exp\left(-\frac{9}{32} \cdot 7.25 \ln(4n)\right) = (4n)^{-2.039\dots} < \frac{1}{16 n^2}.
```

Summing gives $\Pr[B_W(w) \cap I = \emptyset] < \frac{3}{16 n^2}$ for every $w \in U$. By a union bound over $|U| \le n$,

```math
\Pr[E_{\mathrm{good}}^c] < \frac{3}{16 n}.
```

**Step 3 (Expected coverage via second-order Bonferroni).**
For each $v \in W$, $\Pr[v \in I] = p(1 - p)^{|N_G(v)|} \ge p(1 - p\Delta) = \frac{7}{8} p$. For any vertex $x \in V$, let $A_x = N^-_D(x) \cap W$ (so $|A_x| \le d^-_D(x) \le \Delta$). For distinct $u, v \in A_x$, $\Pr[u \in I \text{ and } v \in I] \le \Pr[u, v \in I_0] = p^2$. By Bonferroni's inequality,

```math
\Pr[x \in N^+_D(I)] \ge |A_x| \cdot \frac{7}{8} p - \binom{|A_x|}{2} p^2 \ge |A_x| p \left(\frac{7}{8} - \frac{\Delta p}{2}\right) = \frac{13}{16} p |A_x| = \frac{13}{128 \Delta} |N^-_D(x) \cap W|.
```

Summing over $x \in V \setminus N^+_D[Q_S]$ yields

```math
\mathbb{E}\bigl[|N^+_D(I) \setminus N^+_D[Q_S]|\bigr] \ge \frac{13}{128 \Delta} \sum_{u \in W} |N^+_D(u) \setminus N^+_D[Q_S]|.
```

Let $Z = |N^+_D[I] \setminus N^+_D[Q_S]| \in [0, n]$. Since $\Pr[E_{\mathrm{good}}] > 0$,

```math
\mathbb{E}[Z \mid E_{\mathrm{good}}] \ge \mathbb{E}[Z \cdot \mathbf{1}_{E_{\mathrm{good}}}] = \mathbb{E}[Z] - \mathbb{E}[Z \cdot \mathbf{1}_{E_{\mathrm{good}}^c}] \ge \mathbb{E}[Z] - n \cdot \frac{3}{16n} = \mathbb{E}[Z] - \frac{3}{16}.
```

Because $|N^+_D[Q_S]|$ is deterministic and $|N^+_D[Q_S \cup I]| = |N^+_D[Q_S]| + Z$, there exists an outcome $I \subseteq W$ in $E_{\mathrm{good}}$ achieving the claimed bound (and repeating Step 3 over all $x \in V$ gives $|N^+_D[Q]| \ge \frac{13}{128\Delta}\sum_{u \in W} d^+_D(u) - \frac{3}{16}$). $\square$

### Corollary (Mixed-Regime Dichotomy)

Partition $V = B_{2K} \sqcup S_{2K}$ at threshold $2K = 128 \Delta \ln(4n)$. For any quasi-kernel $Q_S \in \mathcal{Q}(D[S_{2K}])$, we have $U = V \setminus N^{++}_D[Q_S] \subseteq B_{2K}$. Therefore **either**:
1. $\min_{w \in U} |N^{--}_D[w] \cap W| \ge K$, in which case Theorem A produces a quasi-kernel $Q = Q_S \cup I$ of $D$ with $|N^+_D[Q]| = \Omega((\bar{d}/\Delta) n)$ (for $d$-regular digraphs, $\Omega(n)$), **or**
2. There exists $w \in U \subseteq B_{2K}$ such that $|N^{--}_D[w] \cap N^{\pm}_D[Q_S]| > K$.

---

## 2. Degree Audit and Exact $d$-Regular $T_3^{\mathrm{tour,reg}}(m, 2k)$

An audit of `scratch/sqk-lane-mixed-2ball/probe_mixed.py` and `verify_mixed_theorems.py` confirmed:
- `probe_mixed.make_T3_tour(m, d)` is **near-$d$-regular**, not exact $d$-regular: at $(m, d) = (6, 12), (10, 20), (12, 24)$, out-degrees lie in $[10, 12], [18, 20], [21, 24]$ and in-degrees in $[10, 12], [17, 20], [21, 24]$ (due to even-$d$ tournaments and random-matching collisions in $S \to Z$).
- `verify_mixed_theorems.make_D_trap(m)` is **bounded-degree** ($\Theta(d)$), not exact $d$-regular: at $m = 4, 5, 6$ ($B = m^2 = 16, 25, 36$), out-degrees lie in $[8, 19], [13, 29], [18, 41]$ and in-degrees in $[9, 16], [14, 25], [19, 36]$.
- `verify_mixed_theorems.make_G_core(m)` is **exact $d$-regular** ($n = m^3$, $d = m^2$, verified for $m = 5, 7, 9$).

To verify Lane 12's 3-layer family with exact regularity, `verify_all_mixed.py` implements `make_exact_regular_T3_tour(m, k)` on $n = 3m(2k+1)$ vertices ($m$ regular tournament blocks of size $B = 2k+1$ per layer, simple $k$-regular random-shift bipartite $S \to Z$, block-local circulant $k$-regular $Z_b \to Y_b \to S_b$). Every vertex has exact $d^+ = d^- = d = 2k$:

| Instance | $n$ | $n^{2/3}$ | $S_{\max}$ | $Z_{\min}$ | $Y_{\min}$ | Peeling $t$ (rem) | Peeling $\lvert N^+[Q]\rvert$ | $Q_S$ alone is QK($D$)? |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `T3_reg(6, 12)` | 234 | 38.0 | 36 | 82 | 49 | 32 (0) | 189 ($0.808n$) | False |
| `T3_reg(10, 20)` | 630 | 73.5 | 60 | 217 | 115 | 62 (0) | 462 ($0.733n$) | False |
| `T3_reg(12, 24)` | 900 | 93.2 | 72 | 311 | 153 | 78 (0) | 669 ($0.743n$) | True |

**Why peeling yields large coverage on $T_3^{\mathrm{tour}}$ (and why this is not a universal lower bound):**
In $T_3^{\mathrm{tour,reg}}(m, 2k)$, each of the $m$ blocks in $S, Z, Y$ is a tournament of size $2k+1$. Peeling empties the graph in $t = O(m \log d)$ steps, and the backward-DAG 1-kernel $Q$ retains $\Theta(m)$ vertices distributed across the $m$ blocks whose out-neighborhoods have small overlap, producing $|N^+[Q]| = \Theta(md) = \Theta(n)$ ($0.73n$–$0.81n$ empirically). However, backward-DAG unstepping of a peeling sequence has **no known universal coverage lower bound** preventing the retained vertices of $Q$ from collapsing into a shared-core container with $|N^+[Q]| = O(d) = O(n^{2/3})$. Observed $0.73n$–$0.81n$ coverage on $T_3^{\mathrm{tour,reg}}$ is family-specific evidence, not a general implication.

---

## 3. Propositions B and C: Container Tightness and Unstepping Collapse

### Proposition B (Exact $d$-Regular Container Tightness: $G_{\mathrm{core}}(m)$)
For every integer $m \ge 3$, define $G_{\mathrm{core}}(m)$ on $V = \mathbb{Z}_m \times \mathbb{Z}_m \times \mathbb{Z}_m$ ($n = m^3$, $d = m^2 = n^{2/3}$): each vertex $(b, r, c)$ has $m^2 - m$ **core arcs** to $((b+1)\bmod m, r', c')$ for all $r' \neq r$, and $m$ **private arcs** to $(b', r, (c+1)\bmod m \text{ if } b'=b \text{ else } c)$ for all $b' \in \mathbb{Z}_m$.
- $G_{\mathrm{core}}(m)$ is **exact $d$-regular** ($d^+ = d^- = m^2$) with $\min_{w \in V} |N^{--}[w]| = (1 - o(1)) n$ (verified: $0.912n, 0.915n, 0.925n$ at $m = 5, 7, 9$).
- Yet for **every** set $I \subseteq V$ of size $|I| \le m = n^{1/3}$, each $v = (b, r, c) \in I$ has an in-neighbor in $V_0 = \{0\} \times \mathbb{Z}_m \times \mathbb{Z}_m$, so there exists $Q_H \subseteq V_0$ of size $|Q_H| \le |I|$ with $I \subseteq N^+_D(Q_H)$ and

```math
|N^+_D[Q_H]| \le |Q_H| + |V_1| + |Q_H| \cdot m \le m + m^2 + m^2 = (2 + o(1)) d = O(n^{2/3}).
```

**Consequence for Idea 1(a) (sample $I$ first, then CL-unstep):** Even when $|N^{--}[w]| = \Omega(n)$ everywhere and $I$ is sampled at $p = n^{\varepsilon - 1}$ (for any $\varepsilon \le 1/3$), a black-box QK $Q_H$ of $H = D - N^+[I]$ can hit 100% of $I$ while having $|N^+[Q_H]| = O(n^{2/3})$.

### Proposition C (Bounded-Degree Mixed Unstepping Trap: $D_{\mathrm{trap}}(m)$)
For $m \ge 4$, $D_{\mathrm{trap}}(m)$ has $n = (m+2)m^2 \sim m^3$ vertices partitioned into $m$ tournament blocks $S_0, \dots, S_{m-1}$ of size $B = m^2$, an independent set $V_1$ of size $B$, and a core block $C$ of size $B$, with degrees $\delta^+ = \lfloor m^2/2 \rfloor$, $\Delta^+ = m^2 + m$, $\Delta^- = m^2$.
- **Wide threshold gap (rules out Idea 3):** $\max_{w \in S} |N^{--}[w]| \le \frac{7}{2} m^2 + O(m) = O(d)$, whereas $\min_{w \in C} |N^{--}[w]| \ge (m+1)m^2 - O(m^2) = \Omega(n)$ (verified: $0.82n, 0.85n, 0.87n$ at $m=4, 5, 6$). Hence **every** adaptive threshold $K \in (4d, c n)$ produces the same mixed partition $S \subseteq S_K$, $C \subseteq B_K$.
- **100% CL-unstepping collapse (rules out black-box Idea 1(b)):** The QK $Q_S = \{s_b(m+b) : 0 \le b < m\} \in \mathcal{Q}(D[S])$ has $|N^+_D[Q_S]| = \Omega(n)$ ($40, 70, 120$ at $m=4,5,6$), yet $Q_H = \{v_1(m+b) : 0 \le b < m\}$ is a valid QK of $H = D - N^+_D[Q_S]$ whose CL-unstepping $Q_{\mathrm{unstep}} = Q_H \cup (Q_S \setminus N^+_D(Q_H)) = Q_H$ destroys 100% of $Q_S$ and collapses coverage to $|N^+_D[Q_{\mathrm{unstep}}]| = 2m^2 + m = (2 + o(1))d = O(n^{2/3})$ ($36, 55, 78$ at $m=4,5,6$).
- **Non-obstruction to $r_V(D)$ itself:** $D_{\mathrm{trap}}(m)$ still admits a linear-size QK $Q_{\mathrm{big}} = Q_S \cup \{v_1(2m)\}$ with $|N^+_D[Q_{\mathrm{big}}]| \in [0.54n, 0.58n]$, and peeling-unstepping on $D_{\mathrm{trap}}(m)$ gave $0.79n$–$1.00n$ coverage in tested orders (because $V_1$ is an independent set, so all $m^2 - m$ vertices of $V_1$ enter the peeled QK).

---

## 4. Exact Minimal Surviving Obstruction to Breaking $\alpha = 2/3$

Combining Lane 11 (purely expanding), Lane 12 (purely non-expanding + peeling dichotomy), and **Theorem A**, the sole surviving obstruction to proving $r_V(D) \gg n^{2/3}$ for $d$-regular digraphs ($d = \Theta(n^{2/3})$) narrows to mixed $d$-regular digraphs $V = B_{2K} \sqcup S_{2K}$ ($K = 64 \Delta \ln(4n)$) satisfying **all three** conditions simultaneously:
1. **Persistent mixed partition:** Both $B_K$ and $S_K$ remain nonempty across the entire threshold window $K \in [64 \Delta \ln(4n),\; n^{1-\varepsilon}]$.
2. **Fast peeling cascade:** Single-vertex $N^+$-deletion peeling of $S_{2K}$ destroys $> |E(D)|/2$ arcs in $t = \tilde{O}(n/d) \ll n^{2/3}$ steps.
3. **Mandatory $Q_S$-to-$B_{2K}$ 2-ball interference:** For **every** quasi-kernel $Q_S$ of $D[S_{2K}]$, there exists an uncovered vertex $w \in B_{2K} \setminus N^{++}_D[Q_S]$ such that

```math
|N^{--}_D[w] \cap N^{\pm}_D[Q_S]| > K.
```

Condition (3) is the exact new barrier isolated by Theorem A: any future proof breaking $\alpha = 2/3$ via two-stage extension must either construct a $Q_S \in \mathcal{Q}(D[S_{2K}])$ avoiding heavy total-neighborhood overlap with $N^{--}_D[w]$ for all $w \in U$, or replace black-box CL-unstepping with a container-aware unstepping that avoids $G_{\mathrm{core}}$/$D_{\mathrm{trap}}$-style wipeout.

---

## 5. Reproducible Verification Commands

All scripts live in `scratch/sqk-lane-mixed-2ball/` and run with standard Python 3:

```bash
python3 scratch/sqk-lane-mixed-2ball/probe_mixed.py
python3 scratch/sqk-lane-mixed-2ball/verify_mixed_theorems.py
python3 scratch/sqk-lane-mixed-2ball/verify_all_mixed.py
```

Key verified outputs (all assertions passed, exit code 0):
- `verify_all_mixed.py`:
  - Exact $d$-regularity verified for `make_G_core(m)` ($m = 5, 7, 9$) and `make_exact_regular_T3_tour(m, k)` ($(m, d) = (6, 12), (10, 20), (12, 24)$).
  - Exact Theorem A probability bound $E_1 + E_2 + E_3 < 3/(16 n^2)$ verified numerically for all $n \in [2, 10^6]$ (maximum ratio $0.2926 < 1$).
- `verify_mixed_theorems.py`:
  - Verified $G_{\mathrm{core}}(m)$, $D_{\mathrm{trap}}(m)$ 100% CL-unstepping collapse, and 40/40 randomized mixed-digraph trials satisfying Theorem A's bound.
- `probe_mixed.py`:
  - Verified single-vertex peeling, QK peeling, and $Q_S$-alone QK status on near-$d$-regular $T_3^{\mathrm{tour}}(m, d)$ at $(6, 12), (10, 20), (12, 24)$.
