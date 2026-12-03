# Lane 15 Report: Mixed 2-Ball Obstruction Closure ($\alpha = 2/3$ Barrier)

## 1. Executive Summary

We audited Lane 14's sole surviving obstruction to unconditionally breaking the $\alpha = 2/3$ Large Quasi-Kernel (LQK) barrier for $d$-regular digraphs ($d = \Theta(n^{2/3})$), and analyzed all three proposed closure mechanisms (low-interference / randomized $Q_S$ selection, iterative $B_{\text{bad}}$-absorption, and $\alpha = 2/3 + \varepsilon$ probability/threshold trade-offs).

**Bottom line:** Breaking $\alpha = 2/3$ unconditionally remains open, because **all three** surviving obstruction conditions of Lane 14 are simultaneously realizable by an explicit exact $d$-regular oriented family, and **all three** proposed closure mechanisms are obstructed by explicit exact $d$-regular (or $\{d-1,d,d+1\}$-degree) families. On the positive side, we prove an unconditional **Iterative $B_{\text{bad}}$-Absorption Dichotomy (Theorem B)** that collapses the entire mixed 2-ball obstruction down to a single crisp structural condition: **asymmetric neighborhood collapse** ($|N^+_D[Q^{(T)}]| = O(n^{2/3})$ while $|N^-_D[Q^{(T)}]| = (1 - o(1)) n$).

### Summary of Verified Results

1. **Theorem B (Iterative $B_{\text{bad}}$-Absorption Dichotomy — proved unconditionally):**
   For any finite loopless digraph $D$ on $n \ge 2$ vertices with $\delta^+ \ge 1$ and $\Delta = \max_v (d^+(v) + d^-(v))$, running Iterative $B_{\text{bad}}$-Absorption from $S^{(0)} = S_{2K}$ ($K = 64 \Delta \ln(4n)$) always terminates in $T \le n$ steps with a valid quasi-kernel $Q = Q^{(T)} \cup I \in \mathcal{Q}(D)$ satisfying
   ```math
   r_V(D) \ge |N^+_D[Q]| \ge \max\!\left(|N^+_D[Q^{(T)}]|,\; \frac{13 \delta^+}{128 \Delta} |V \setminus N^{\pm}_D[Q^{(T)}]|\right) - \frac{3}{16}.
   ```
   For $d$-regular digraphs ($\Delta = 2d$), this yields $r_V(D) = \Omega(n)$ unless the terminal independent set $Q^{(T)} \in \mathcal{Q}(D[S^{(T)}])$ satisfies $|N^+_D[Q^{(T)}]| = o(n)$ AND $|N^-_D[Q^{(T)}]| = (1 - o(1)) n$ (hence $|Q^{(T)}| \ge (1 - o(1)) n/d$ with massive out-neighborhood overlap and almost disjoint in-neighborhoods).
2. **Construction 1 ($D_{\mathrm{obs}}(m, k)$ — exact $d$-regular oriented):**
   An explicit 6-layer exact $d$-regular ($d = 4k$, $n = m(16k - 1/2)$) **oriented** digraph (no loops, no 2-cycles) realizing **all three** of Lane 14's surviving obstruction conditions simultaneously:
   - Persistent partition $S_{2K} = S$ ($\max_S |N^{--}| = \frac{9}{4} d + 1$) vs $B_{2K} = V \setminus S$ ($\min_{B_{2K}} |N^{--}| = \Omega(n)$ across all $K \in (3d, c n)$);
   - Fast $N^+$-deletion peeling cascade ($2m = O(n/d)$ steps, destroying $> 54\%$ of all arcs);
   - Mandatory total-neighborhood interference for **every** $Q_S \in \mathcal{Q}(D[S_{2K}])$: $B \cap N^{++}_D[Q_S] = \emptyset$ and $\max_{w \in B} |N^{--}_D[w] \setminus N^{\pm}_D[Q_S]| = d + 1 \ll K$.
   Meanwhile, $r_V(D_{\mathrm{obs}}) \ge 0.60 n$ via the explicit QK $Q_S \cup X \cup V'_{\mathrm{rep}}$.
3. **Construction 2 ($D_{\mathrm{obs}}^+(m, k)$ — universal $Q_S$ interference):**
   A 7-layer loopless digraph ($d = 6k$, out-degree $d$ everywhere, in-degree $\in \{d-1, d, d+1\}$) realizing all three Lane 14 conditions and strengthening Condition (3) to **every independent set $Q_S \subseteq N^{--}_D[S_{2K}]$ that 2-covers $S_{2K}$** (not merely $Q_S \in \mathcal{Q}(D[S_{2K}])$), ruling out external, low-interference, and randomized $Q_S$ selection.
4. **Construction 3 ($D_{\mathrm{collapse}}(m)$ — exact $d$-regular Step-0 asymmetric collapse):**
   An explicit 3-layer exact $d$-regular ($d = m^2$, $n = m^3 + m^2 + m$) loopless digraph realizing the exact asymmetric-collapse boundary of Theorem B at **Step 0**:
   - Persistent partition $S_{2K} = Q^*$ ($\max |N^{--}| = 2d + 1$) vs $B_{2K} = A \cup R$ ($\min |N^{--}| \ge (1 - e^{-1} - o(1)) n$);
   - $Q^*$ is the **unique** QK of $D[S_{2K}]$, is already a QK of $D$ ($U_0 = \emptyset$, $B_{\text{bad}}^{(0)} = \emptyset$), and has $W_0 = V \setminus N^{\pm}_D[Q^*] = \emptyset$;
   - Both Theorem A and Iterative $B_{\text{bad}}$-Absorption terminate at Step 0 with $Q = Q^*$, giving $|N^+_D[Q^*]| = d + m = (1 + o(1)) n^{2/3}$, while true $r_V(D_{\mathrm{collapse}}(m)) \ge (1 - 1/m) n$ via $Q_{\mathrm{big}}$ (1 vertex per $R_i$).

---

## 2. Theorem B: Iterative $B_{\text{bad}}$-Absorption Dichotomy

Let $D = (V, A)$ be a finite loopless digraph on $n \ge 2$ vertices with $\delta^+ = \min_v d^+(v) \ge 1$, $\Delta^- = \max_v d^-(v)$, $\Delta = \max_v (d^+(v) + d^-(v))$, and $K = 64 \Delta \ln(4n)$.

**Algorithm (Iterative $B_{\text{bad}}$-Absorption):**
- Initialize $S^{(0)} = S_{2K} = \{w \in V : |N^{--}_D[w]| < 2K\}$.
- For $t = 0, 1, 2, \dots$:
  1. Choose any $Q^{(t)} \in \mathcal{Q}(D[S^{(t)}])$.
  2. Set $W_t = V \setminus N^{\pm}_D[Q^{(t)}]$, $U_t = V \setminus N^{++}_D[Q^{(t)}]$, and
     ```math
     B_{\text{bad}}^{(t)} = \{w \in U_t : |N^{--}_D[w] \cap W_t| < K\}.
     ```
  3. If $B_{\text{bad}}^{(t)} = \emptyset$, stop at $T = t$ and apply Lane 14's Theorem A to $Q^{(T)}$ to obtain a quasi-kernel $Q = Q^{(T)} \cup I \in \mathcal{Q}(D)$.
  4. Otherwise set $S^{(t+1)} = S^{(t)} \cup B_{\text{bad}}^{(t)}$ and continue.

**Theorem B.** *Iterative $B_{\text{bad}}$-Absorption always terminates in $T \le n$ steps with a quasi-kernel $Q = Q^{(T)} \cup I \in \mathcal{Q}(D)$ satisfying*
```math
r_V(D) \ge |N^+_D[Q]| \ge \max\!\left(|N^+_D[Q^{(T)}]|,\; \frac{13 \delta^+}{128 \Delta} |W_T|\right) - \frac{3}{16}.
```

*Proof.*
At each step $t$, since $Q^{(t)} \in \mathcal{Q}(D[S^{(t)}])$, we have $S^{(t)} \subseteq N^{++}_D[Q^{(t)}]$, so $B_{\text{bad}}^{(t)} \subseteq U_t \subseteq V \setminus S^{(t)}$. Thus $|S^{(t+1)}| > |S^{(t)}|$ whenever $B_{\text{bad}}^{(t)} \neq \emptyset$, forcing termination at some $T \le n$ with $B_{\text{bad}}^{(T)} = \emptyset$.

At termination, $\min_{w \in U_T} |N^{--}_D[w] \cap W_T| \ge K = 64 \Delta \ln(4n)$, so Lane 14's Theorem A applies to $Q^{(T)}$ and produces $I \subseteq W_T$ such that $Q = Q^{(T)} \cup I \in \mathcal{Q}(D)$ satisfies
```math
|N^+_D[Q]| \ge |N^+_D[Q^{(T)}]| + \frac{13}{128 \Delta} \sum_{u \in W_T} |N^+_D(u) \setminus N^+_D[Q^{(T)}]| - \frac{3}{16}.
```
Let $a = |N^+_D[Q^{(T)}]|$ and $b = |W_T|$. The number of arcs leaving $W_T$ is at least $\delta^+ b$, while the number of arcs entering $N^+_D[Q^{(T)}]$ from $W_T$ is at most $\Delta^- a$. Hence
```math
\sum_{u \in W_T} |N^+_D(u) \setminus N^+_D[Q^{(T)}]| \ge (\delta^+ b - \Delta^- a)_+.
```
Set $\gamma = \frac{13 \delta^+}{128 \Delta}$ and $\rho = \frac{\Delta^-}{\delta^+}$. Since $\Delta \ge \Delta^-$, we have $\gamma \rho = \frac{13 \Delta^-}{128 \Delta} \le \frac{13}{128} < 1$. Therefore:
- If $b \le \rho a$, then $a + \gamma(b - \rho a)_+ = a \ge \frac{b}{\rho} \ge \gamma b$, so $a + \gamma(b - \rho a)_+ \ge \max(a, \gamma b)$.
- If $b > \rho a$, then $a + \gamma(b - \rho a)_+ = \gamma b + (1 - \gamma \rho) a \ge \gamma b$, and also $a + \gamma(b - \rho a) > a$, so again $a + \gamma(b - \rho a)_+ \ge \max(a, \gamma b)$.

Hence $r_V(D) \ge |N^+_D[Q]| \ge \max(a, \gamma b) - \frac{3}{16}$. $\square$

**Corollary (Asymmetric Collapse Necessary Condition).** *If $D$ is $d$-regular ($\Delta = 2d$, $\gamma = \frac{13}{256}$) and $r_V(D) = o(n)$, then every termination of Iterative $B_{\text{bad}}$-Absorption satisfies $|N^+_D[Q^{(T)}]| \le r_V(D) = o(n)$ and $|N^-_D[Q^{(T)}]| \ge n - (1 + \frac{256}{13}) r_V(D) - 4 = (1 - o(1)) n$, forcing $|Q^{(T)}| \ge (1 - o(1)) n/d$.*

---

## 3. Explicit Constructions

### 3.1 Exact $d$-Regular Oriented $D_{\mathrm{obs}}(m, k)$ (All 3 Lane 14 Conditions)

Parameters: $m \ge 4$ divisible by $4$, $k \ge 2$, $d = 4k$, $n = m(16k - \frac{1}{2})$.
- $S = \bigsqcup_{i=1}^m S_i$, $|S_i| = 2k+1$: regular circulant tournament inside each $S_i$ ($d^+ = d^- = k$), complete $Y_i \to S_i$, $3k$-regular $S \to U$.
- $Y = \bigsqcup_{i=1}^m Y_i$, $|Y_i| = 3k$: complete $V'_i \to Y_i$, complete $Y_i \to S_i$, $(2k-1)$-regular $Y \to X$.
- $V' = \bigsqcup_{i=1}^m V'_i$, $|V'_i| = 4k$: $4k$-regular $U \to V'$, complete $V'_i \to Y_i$, $k$-regular $V' \to U$ (disjoint from reverses of $U \to V'$).
- $X, B$: $|X| = |B| = \frac{3}{4} m (2k-1)$, $4k$-regular $Y \to X$, $X \to B$, $B \to U$.
- $U$: $|U| = 4km$, receiving $16 k^2 m = 4k |U|$ arcs from $S, V', B$ and sending $4k$-regular arcs to $V'$.

All degrees are **exactly $d = 4k$** (in and out), with no loops and no 2-cycles. For every $q \in S_i$, $N^{--}_D[q] = S_i \cup Y_i \cup V'_i$ has size $9k + 1 = \frac{9}{4} d + 1$, whereas every vertex in $Y \cup V' \cup U \cup X \cup B$ has $|N^{--}_D[w]| = \Omega(n)$ (when $k \gg m$). Since $D[S]$ is a disjoint union of $m$ regular tournaments, every $Q_S \in \mathcal{Q}(D[S])$ picks 1 vertex per $S_i$, forcing $Y \subseteq N^-_D[Q_S]$, $B \cap N^{++}_D[Q_S] = \emptyset$, and $|N^{--}_D[w] \setminus N^{\pm}_D[Q_S]| = d + 1$ for all $w \in B$. Peeling $S$ takes exactly $2m$ steps ($< n/d$) and destroys $> 54\%$ of all arcs.

### 3.2 Nearly $d$-Regular $D_{\mathrm{obs}}^+(m, k)$ (Universal $Q_S$ Interference)

In $D_{\mathrm{obs}}(m, k)$, allowing $Q_S \subseteq V(D)$ outside $S$ (e.g., choosing $q_i \in Y_i$) lets $Q_S$ 2-cover $B$ and escape mandatory interference. To obstruct **every** independent set $Q_S \subseteq N^{--}_D[S_{2K}]$ that 2-covers $S_{2K}$, $D_{\mathrm{obs}}^+(m, k)$ ($d = 6k$, $m \ge 42$ divisible by $6$) splits $Y_i$ into $Y_i^{(1)}$ ($3k$) and $Y_i^{(2)}$ ($k$) with complete $Y_i^{(1)} \to S_i$, $Y_i^{(1)} \to Y_i^{(2)}$, $S_i \to Y_i^{(2)}$, $Y_i^{(2)} \to V'_i$, and $V'_i \to Y_i^{(1)}$, while $Y^{(2)} \to X \to B$ feeds $B$. Every vertex in $N^{--}_D[S_i] = S_i \cup Y_i^{(1)} \cup V'_i$ is adjacent to **all** of $Y_i^{(2)}$ and lies at distance $3$ from $B$. Hence for every independent $Q_S \subseteq N^{--}_D[S \cup Y^{(2)}]$ 2-covering $S \cup Y^{(2)}$, $Y^{(2)} \subseteq N^{\pm}_D[Q_S]$, $B \cap N^{++}_D[Q_S] = \emptyset$, and $|N^{--}_D[w] \setminus N^{\pm}_D[Q_S]| = d + 1$ for all $w \in B$.

### 3.3 Exact $d$-Regular $D_{\mathrm{collapse}}(m)$ (Step-0 Asymmetric Collapse)

Parameters: $m \ge 3$, $d = m^2$, $n = m^3 + m^2 + m$.
- $Q^* = \{q_1, \dots, q_m\}$, $A$ ($|A| = d$), $R = \bigsqcup_{i=1}^m R_i$ ($|R_i| = d$).
- Complete $Q^* \to A$, complete $R_i \to q_i$, internal $(d-m)$-regular circulant in each $R_i$, random regular $R \to A$ (out $m-1$, in $d-m$), and random regular $A \to R$ (out $d$, in $m$).

Exact $d$-regularity holds at every vertex. For every $q_i \in Q^*$, $N^{--}_D[q_i] = \{q_i\} \cup R_i \cup A$ has size $2d + 1$, whereas every $v \in A \cup R$ has $|N^{--}_D[v]| \ge (1 - e^{-1} - o(1)) n$. Thus $S_{2K} = Q^*$ across all $K \in (2d + 1, 0.5 n)$, $Q^*$ is the unique QK of $D[S_{2K}]$, and $U_0 = W_0 = \emptyset$, so both Theorem A and Iterative $B_{\text{bad}}$-Absorption terminate at Step 0 with $|N^+_D[Q^*]| = d + m = (1 + o(1)) n^{2/3}$ (while $Q_{\mathrm{big}}$ taking 1 vertex per $R_i$ gives $|N^+_D[Q_{\mathrm{big}}]| \ge (1 - 1/m) n$).

---

## 4. Analysis of $\alpha = 2/3 + \varepsilon$ Probability/Threshold Trade-offs

1. **Threshold tuning ($K = n^{1-\varepsilon}$):** In $D_{\mathrm{obs}}(m, k)$, $D_{\mathrm{obs}}^+(m, k)$, and $D_{\mathrm{collapse}}(m)$, the 2-ball gap is $(O(d), \Omega(n)) = (O(n^{2/3}), \Omega(n))$. Hence changing $K$ anywhere in $[64 \Delta \ln(4n), c n]$ leaves the partition $V = B_{2K} \sqcup S_{2K}$ identical.
2. **Sampling probability tuning ($p = n^{-\gamma}$):** Lowering $p$ below $1/(8\Delta)$ increases the 2-cover threshold $K = \Theta((\ln n)/p)$, which cannot help across a $(O(d), \Omega(n))$ gap. Raising $p$ above $1/\Delta$ collapses the isolated-vertex survival probability $(1-p)^\Delta \approx e^{-p\Delta}$.
3. **Sample-$I$-first + $Q_U$-unstepping at $K = n^{1-\varepsilon}$:** Although $I \cap N^{--}_D[w]$ has size $M = \Theta(n^{1/3-\varepsilon})$ and each vertex $q$ hits $\le 20 \ln n$ vertices of $I$, Lane 14's exact $d$-regular $G_{\mathrm{core}}(m)$ ($d = m^2$, $n = m^3$) still allows a set $Q_H \subseteq V_0$ of size $M$ to kill all $M$ vertices of $I \cap N^{--}_D[w]$ while keeping $|N^+_D[Q_H]| \le d + M m \le 2 d = O(n^{2/3})$.

---

## 5. Verification Receipts

All claims and constructions were verified by `python3 scratch/sqk-lane-mixed-closure/verify_all_closure.py` (exit code 0, 0 failures):
- **Theorem B algebraic inequality:** 0 failures across full $(\Delta, \Delta^-, \delta^+, a, b)$ parameter grid.
- **$D_{\mathrm{collapse}}(m)$** ($m = 4, 5, 6, 8$): exact $d$-regularity verified; $\max_{Q^*} |N^{--}| = 2d+1$; $\min_{A \cup R} |N^{--}| \in [0.671n, 0.714n]$; $U_0 = W_0 = \emptyset$; $|N^+[Q^*]| = d + m \in [1.031, 1.043] n^{2/3}$; $r_V(D) \ge |N^+[Q_{\mathrm{big}}]| \in [0.774n, 0.861n]$.
- **$D_{\mathrm{obs}}(m, k)$** ($(4,3), (8,5), (12,8)$): exact $d$-regular oriented verified; persistent gap $(2.28d, 0.204n)$; mandatory interference $\max_{w \in B} |N^{--}[w] \setminus N^{\pm}[Q_S]| = d + 1$ with $B \cap N^{++}[Q_S] = \emptyset$; $N^+$-peeling of $S$ takes $2m$ steps destroying $54.7\%$–$56.7\%$ of arcs; explicit QK achieves $0.607n$–$0.626n$.
- **$D_{\mathrm{obs}}^+(m, k)$** ($(42,2), (42,3), (48,3)$): out-deg $= d$, in-deg $\in \{d-1, d, d+1\}$ verified; persistent gap $(1.94d, 0.065n)$; universal interference for mixed $Q_S \subseteq N^{--}[S \cup Y^{(2)}]$ verified ($\max_{w \in B} |N^{--}[w] \setminus N^{\pm}[Q_S]| = d + 1$, $B \cap N^{++}[Q_S] = \emptyset$); $N^+$-peeling takes $m$ steps destroying $54.6\%$–$55.7\%$ of arcs.
