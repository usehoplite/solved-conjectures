# Reverse-Lifting Attack on the Asymmetric-Collapse Barrier ($\alpha = 2/3$ LQK)

## Executive Summary

We analyzed the **Reverse-Lifting Lemma** and **Iterated Theorem B + Reverse-Lifting** as an attack on Lane 16's Asymmetric-Collapse barrier ($|N^+_D[Q^{(T)}]| = o(n)$, $|N^-_D[Q^{(T)}]| = (1 - o(1)) n$) for breaking the $\alpha = 2/3$ Large Quasi-Kernel (LQK) threshold.

**Verdict:**
1. **Positive theorems (unconditional):**
   - **Exact Reverse-Lifting & Disjoint Surplus (Theorem 1):** For any independent set $Q^*$ in any finite loopless digraph $D$, setting $A = N^+_D[Q^*]$, $R = V \setminus A$, and $Q = Q_R \cup (Q^* \setminus N^+_D(Q_R))$ for any $Q_R \in \mathcal{Q}(D[R])$ yields $Q \in \mathcal{Q}(D)$ with **$Q^* \subseteq N^+_D[Q]$ always**, $N^+_D[Q] \supseteq N^+_{D[R]}[Q_R] \sqcup Q^*$, and full $D$-out-degree preservation $N^+_D[Q] \supseteq N^+_D[Q_R]$. In particular, Reverse-Lifting rescues Lane 16's $D_{\mathrm{collapse}}(m)$ to $\ge 0.81 n$ in **one step**.
   - **Degree-Loss Elimination in Iterated Subdigraphs (Theorem 2):** Deleting $B_{\mathrm{del}} = \bigcup_{j < i} A_j$ does **not** break Theorem B even if $\delta^+(D_i) = 0$. Plugging the arc-count bound $\sum_{u \in W_i} |N^+_{D_i}(u) \setminus A_i| \ge d(|W_i| - |B_{\mathrm{del}}| - |A_i|)$ directly into Lane 14's Theorem A (and even eliminating $|B_{\mathrm{del}}|$ via full-$D$-degree Reverse-Lifting $N^+_D[Q] \supseteq N^+_D[I]$) yields $r_V(D) \ge |A_i| + \frac{13}{256}(|W_i| - |A_i|) - \frac{3}{16}$ for $d$-regular digraphs.
   - **Iterated Surplus Bound (Theorem 3):** Iterating Reverse-Lifting $t$ times yields $N^+_D[Q^{(0)}] \supseteq N^+_{D_t}[Q^{(t)}] \sqcup \bigsqcup_{i=0}^{t-1} Q_i$. Under repeated asymmetric collapse, balancing $|A_i| \le \tau$ against $\sum_{i=0}^{t-1} |Q_i| = \Omega(n^2 / (\tau (\Delta^- + 1)))$ unconditionally recovers $r_V(D) = \Omega(n / \sqrt{\Delta^- + 1})$, beating $n^{2/3}$ whenever $d = o(n^{2/3})$ and hitting $\Theta(n^{2/3})$ at $d = \Theta(n^{2/3})$.
   - **Cross-Layer Sparsity Lemma (Theorem 4):** If $Q_i \subseteq S_{2K}(D_i)$ ($|N^{--}_{D_i}[q]| < 2K$), then for every $q \in Q_i$ and $j > i$, $|N^-_{D_j}(N^-_{D_i}(q) \cap Q_j)| < 2K \ll \Omega(n)$. Thus inter-layer arcs $Q_j \to Q_i$ cannot be globally complete while keeping $Q_i \subseteq S_{2K}(D_i)$.
2. **Refutation of Iterated Theorem B + Reverse-Lifting at $\alpha = 2/3$:**
   - We constructed and verified an explicit **exact $d$-regular oriented** (no loops, no 2-cycles) family **$D_{\mathrm{collapse}}^{\mathrm{iter}}(p, s)$** ($s = 6$, $m = 6p$, $t = 3p + 1$, $n = t(2m^2 + m) \sim 216 p^3$, $d = (t - 1)(2m + s) \sim 36 p^2 \sim n^{2/3}$) where:
     - At **every** step $i = 0, \dots, t - 1$, $Q_i \in \mathcal{Q}(D_i)$ has $|A_i| = (2 + o(1)) n^{2/3}$ and $W_i = \emptyset$ (total asymmetric collapse), emptying the entire graph in $t$ steps.
     - For all $i \le (1 - c) t$, $\max_{q \in Q_i} |N^{--}_{D_i}[q]| \le 6.5 d = O(d) \ll 2K$ while $\min_{v \in V(D_i) \setminus Q_i} |N^{--}_{D_i}[v]| \ge 0.52 |V(D_i)| = \Omega(n) \gg 2K$, forcing **$S_{2K}(D_i) = Q_i$ exactly** (unique QK of $D[S_{2K}(D_i)]$).
     - Reverse-Lifting $Q_{t-1}$ back through $D_{t-2}, \dots, D_0$ kills every $Q_i$ ($i < t - 1$) via super-column complete arcs $Q_j \cap S_r \to Q_i \cap S_r$, returning $Q^{(0)} = Q_{t-1}$ with $|N^+_D[Q^{(0)}]| = (2.34 + o(1)) n^{2/3}$.
     - True $r_V(D_{\mathrm{collapse}}^{\mathrm{iter}}) = \Omega(n)$ via both a $Y$-seeded QK ($0.882 n$ at $p = 3$) and a **Cross-Layer QK** picking from distinct layers $Q_r \cap S_r$ ($0.685 n$ at $p = 3$).

---

## 1. Theorem 1: Exact Reverse-Lifting Lemma & Refinements

**Theorem 1 (Reverse-Lifting with Exact Surplus & Full-$D$-Degree Preservation).**
Let $D = (V, E)$ be any finite loopless digraph, let $Q^* \subseteq V$ be any independent set in $D$, and set $A := N^+_D[Q^*]$ and $R := V \setminus A$. For any quasi-kernel $Q_R \in \mathcal{Q}(D[R])$, define

```math
Q := Q_R \cup \bigl(Q^* \setminus N^+_D(Q_R)\bigr).
```

Then:
1. $Q \in \mathcal{Q}(D)$.
2. **Exact coverage identity:**

```math
N^+_D[Q] = N^+_{D[R]}[Q_R] \;\sqcup\; \Bigl((N^+_D(Q_R) \cap A) \cup N^+_D\bigl[Q^* \setminus N^+_D(Q_R)\bigr]\Bigr).
```

3. **Universal disjoint surplus:** $Q^* \subseteq N^+_D[Q]$ always, so

```math
N^+_D[Q] \supseteq N^+_{D[R]}[Q_R] \sqcup Q^* \qquad\text{and}\qquad N^+_D[Q] \supseteq N^+_D[Q_R].
```

4. **Weighted form:** For any $f : V \to \mathbb{R}_{\ge 0}$, $f(N^+_D[Q]) \ge f(N^+_{D[R]}[Q_R]) + f(Q^*)$ and $f(N^+_D[Q]) \ge f(N^+_D[Q_R])$.

**Proof.**
- *Independence:* $Q_R$ and $Q^* \setminus N^+_D(Q_R)$ are each independent in $D$. No arc goes from $Q^*$ to $Q_R$ since $N^+_D(Q^*) \subseteq A = V \setminus R$ and $Q_R \subseteq R$. No arc goes from $Q_R$ to $Q^* \setminus N^+_D(Q_R)$ by definition.
- *2-domination:* Every $v \in R$ lies in $N^{++}_{D[R]}[Q_R] \subseteq N^{++}_D[Q]$. Every $q \in Q^* \setminus N^+_D(Q_R)$ lies in $Q$, so $N^+_D[q] \subseteq N^+_D[Q]$. Every $q \in Q^* \cap N^+_D(Q_R)$ has an in-neighbor $u \in Q_R \subseteq Q$, so $q \in N^+_D(Q)$ and $N^+_D(q) \subseteq N^{++}_D(Q)$. Since $A = \bigcup_{q \in Q^*} N^+_D[q]$, all of $A$ is 2-dominated by $Q$.
- *Surplus & Full-$D$-Degree:* Since $Q_R \subseteq Q$, we immediately have $N^+_D[Q_R] \subseteq N^+_D[Q]$ (preserving every $D$-out-neighbor of $Q_R$, including those in $A$). For any $q \in Q^*$, either $q \in N^+_D(Q_R) \subseteq N^+_D[Q]$ or $q \in Q^* \setminus N^+_D(Q_R) \subseteq Q \subseteq N^+_D[Q]$; hence $Q^* \subseteq N^+_D[Q]$. Disjointness of $R$ and $A \supseteq Q^*$ yields (2)--(4). $\square$

### One-Step Rescue of $D_{\mathrm{collapse}}(m)$, $D_{\mathrm{obs}}(m, k)$, and $D_{\mathrm{obs}}^+(m, k)$
- On $D_{\mathrm{collapse}}(m)$ ($d = m^2$, $n = m^3 + m^2 + m$), deleting $A_0 = N^+_D[Q^*] = Q^* \cup Y$ (size $m^2 + m$) leaves $R = \bigsqcup_{j=0}^{m-1} R_j$ (size $m^3$) where each $R_j$ is $(m^2 - m)$-regular. A single Reverse-Lifting step yields $|N^+_D[Q]| = 68/84$ ($0.810n$) at $m=4$, $130/155$ ($0.839n$) at $m=5$, and $222/258$ ($0.860n$) at $m=6$ (verified in `verify_reverse_lifting.py`).
- Similarly, on Lane 16's $D_{\mathrm{obs}}(m, k)$ and $D_{\mathrm{obs}}^+(m, k)$ (where $|N^+_D[Q_S]| = O(d) = o(n)$), deleting $A_0 = N^+_D[Q_S]$ leaves $R = V \setminus A_0$ of size $(1 - o(1)) n$ containing the dense/expanding block $B$, so Reverse-Lifting lifts any $\Omega(n)$-covering QK of $D[R]$ back to $D$ in one step.

---

## 2. Theorem 2 & Theorem 3: Iterated Theorem B + Reverse-Lifting

Let $D = D_0 \supset D_1 \supset \dots \supset D_t$ be formed by choosing independent sets $Q_i \subseteq V(D_i)$ and setting $A_i := N^+_{D_i}[Q_i]$, $D_{i+1} := D_i - A_i$, $B_{\mathrm{del}}^{(i)} := \bigcup_{j < i} A_j$.

### Theorem 2 (Eliminating $\delta^+(D_i)$ Degree Loss)
Let $D$ be $d$-regular ($\Delta = 2d$), and suppose at step $i$, Theorem B terminates on $D_i$ with $Q_i = Q_i^{(T)}$ and $W_i = V(D_i) \setminus N^{\pm}_{D_i}[Q_i]$. Then there exists $Q \in \mathcal{Q}(D)$ (obtained by Reverse-Lifting $Q_i \cup I$ back to $D_0$) satisfying:
1. *(Using Lane 14's Theorem A verbatim on $D_i$):* Since at most $d(|B_{\mathrm{del}}^{(i)}| + |A_i|)$ arcs can enter $B_{\mathrm{del}}^{(i)} \cup A_i$,

```math
\sum_{u \in W_i} |N^+_{D_i}(u) \setminus A_i| \ge d\bigl(|W_i| - |B_{\mathrm{del}}^{(i)}| - |A_i|\bigr),
```

so

```math
r_V(D) \ge |N^+_{D_i}[Q_i \cup I]| \ge |A_i| + \frac{13}{256}\bigl(|W_i| - |B_{\mathrm{del}}^{(i)}| - |A_i|\bigr) - \frac{3}{16}.
```

2. *(Using Full-$D$-Degree Reverse-Lifting $N^+_D[Q] \supseteq N^+_D[I]$):* Every $v \in V(D) \setminus A_i$ (including $v \in B_{\mathrm{del}}^{(i)}$) has $|N^-_D(v) \cap W_i| \le d \le \Delta$, so Theorem A's second-order Bonferroni expectation bound applies to all of $N^+_D(I) \setminus A_i$, removing $|B_{\mathrm{del}}^{(i)}|$ completely:

```math
r_V(D) \ge |N^+_D[Q]| \ge |A_i| + \frac{13}{256}\bigl(|W_i| - |A_i|\bigr) - \frac{3}{16}.
```

Thus, even if $\delta^+(D_i) = 0$, Theorem B + Reverse-Lifting still yields $r_V(D) = \Omega(n)$ unless step $i$ suffers asymmetric collapse $|A_i| = o(n)$ and $|W_i| = o(n)$ (hence $|N^-_{D_i}[Q_i]| = (1 - o(1)) |V(D_i)|$).

### Theorem 3 (Iterated Surplus Bound & Unconditional $n / \sqrt{\Delta^- + 1}$ Recovery)
By induction on Theorem 1 from $i = t - 1$ down to $0$, lifting any $Q^{(t)} \in \mathcal{Q}(D_t)$ yields $Q^{(0)} \in \mathcal{Q}(D)$ with

```math
N^+_D[Q^{(0)}] \supseteq N^+_{D_t}[Q^{(t)}] \;\sqcup\; \bigsqcup_{i=0}^{t-1} Q_i, \qquad r_V(D) \ge |N^+_{D_t}[Q^{(t)}]| + \sum_{i=0}^{t-1} |Q_i|.
```

If every step $i < t$ collapses with $|A_i| \le \tau$ and $|N^-_{D_i}[Q_i]| \ge (1 - \varepsilon)|V(D_i)|$ until $\sum_{i < t} |A_i| \ge n/2$, then $t \ge \lceil n/(2\tau) \rceil$ and $|Q_i| \ge \frac{(1 - \varepsilon) n}{2(\Delta^- + 1)}$ for each $i < t$, giving

```math
r_V(D) \ge \max\!\left(\tau,\; \frac{(1 - \varepsilon) n^2}{4 \tau (\Delta^- + 1)}\right) \ge \frac{\sqrt{1 - \varepsilon}}{2} \frac{n}{\sqrt{\Delta^- + 1}}.
```

For $d$-regular digraphs this beats $n^{2/3}$ for all $d = o(n^{2/3})$, and hits the exact $\alpha = 2/3$ barrier at $d = \Theta(n^{2/3})$.

---

## 3. Exact $d$-Regular Oriented Counterexample $D_{\mathrm{collapse}}^{\mathrm{iter}}(p, s)$

We prove that Iterated Theorem B + Reverse-Lifting **cannot** break $\alpha = 2/3$ by constructing an explicit exact $d$-regular oriented family realizing $t = \Theta(n^{1/3})$ consecutive collapses until the graph is emptied, while Reverse-Lifting collapses back to $O(n^{2/3})$.

### Construction ($p \ge 2$, $s = 6$)
Set $m = s p = 6p$, $t = m/2 + 1 = 3p + 1$, $b = 2m = 12p$, and $d = (t - 1)(2m + s) = 3p(12p + 6)$.
- **Vertices:** $V = \bigsqcup_{i=0}^{t-1} (Q_i \sqcup Y_i)$, with $|Q_i| = m$, $Y_i = \bigsqcup_{a=0}^{m-1} Y_{i, a}$, $|Y_{i, a}| = b = 2m$, $|Y_i| = 2m^2$, and

```math
n = t(2m^2 + m) = (3p + 1)(72p^2 + 6p) \sim 216 p^3, \qquad d \sim 36 p^2 \sim n^{2/3}.
```

- **Super-columns:** Partition columns $a \in \{0, \dots, m - 1\}$ into $p$ super-columns $S_r = \{r s, \dots, (r + 1) s - 1\}$ of $s = 6$ columns each. Designate $y^*_{i, a} \in Y_{i, a}$ as the hub of cell $(i, a)$.
- **Arcs (all oriented, zero loops, zero 2-cycles):**
  1. $Q_j \cap S_r \to Q_i \cap S_r$ ($j > i$): complete within each super-column ($i s$ out-arcs, $(t - 1 - i) s$ in-arcs).
  2. $Q_i \to Y_i$: each $q_{i, a} \in Q_i$ sends $d - i s$ out-arcs to $Y_i$, distributed round-robin across super-columns.
  3. $Y_{j, a} \to q_{i, a}$ ($j > i$): complete ($(t - 1 - i) b$ in-arcs to $q_{i, a}$).
  4. Global hubs $y^*_{\ell, c} \to q_{i, a}$ ($\ell < i$, all $c \in [m]$): complete ($i m$ in-arcs to $q_{i, a}$).
  5. Local column balancing: $m + s$ non-hub vertices of $Y_{\ell, a}$ ($\ell < i$) send arcs to $q_{i, a}$ ($i(m + s)$ in-arcs).
     *Exact in-degree of every $q_{i, a}$:* $(t - 1 - i)(b + s) + i(m + m + s) = (t - 1)(2m + s) = d$.
  6. Internal $Y \to Y$ arcs stay **strictly inside each super-column $S_r \cap Y$** (size $s t b \sim 6 m^2 > 4 d$), with $Y_i \cap S_r$ 1-dominating $Y_{>i} \cap S_r$ and each hub $y^*_{i, a}$ receiving $\Omega(d/s)$ in-arcs from $Y_{>i} \cap S_r$, completed to an exact oriented $d$-regular residual graph via greedy + 2-switches.

### Verified Behavior (`verify_reverse_lifting.py` & `audit_2balls_and_crosslayer.py`)

| Instance | $n$ | $d$ | $n^{2/3}$ | $\lvert A_i \rvert$ | $\max_{Q_i} \lvert N^{--}_{D_i} \rvert$ ($i=0$) | $\min_{Q_{>i}} \lvert N^{--}_{D_i} \rvert$ ($i=0$) | $\min_{\text{all } Y} \lvert N^{--}_{D_i} \rvert$ ($i=0$) | Reverse-Lift $\lvert N^+_D[Q^{(0)}] \rvert$ | True QK ($Y$-seed / Cross-Layer) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $p = 2, s = 6$ | 2100 | 180 | 164.0 | 300 ($1.83 n^{2/3}$) | 1114 ($6.19 d$) | 1947 ($0.927 n$) | 1449 ($0.690 n$) | 372 ($2.27 n^{2/3}$) | $0.215 n$ / $0.737 n$ |
| $p = 3, s = 6$ | 6660 | 378 | 354.0 | 666 ($1.88 n^{2/3}$) | 2431 ($6.43 d$) | 6220 ($0.934 n$) | 3740 ($0.562 n$) | 828 ($2.34 n^{2/3}$) | $0.882 n$ / $0.685 n$ |

- At every step $i = 0, \dots, t - 1$: $Q_i \in \mathcal{Q}(D_i)$, $|A_i| = 2m^2 + m = (2 + o(1)) n^{2/3}$, $W_i = \emptyset$, and for all $i \le (1 - c) t$, $S_{2K}(D_i) = Q_i$ **exactly** (since $\max_{Q_i} |N^{--}_{D_i}| \le 7 d \ll 2K$ while $\min_{V(D_i) \setminus Q_i} |N^{--}_{D_i}| = \Omega(n) \gg 2K$).
- Reverse-Lifting $Q_{t-1}$ back to $D_0$ kills every $Q_i$ ($i < t - 1$) and returns $Q^{(0)} = Q_{t-1}$ with $|N^+_D[Q^{(0)}]| = (2.34 + o(1)) n^{2/3}$.

---

## 4. Theorem 4: Cross-Layer Sparsity & Next Attack Direction

**Theorem 4 (Cross-Layer Sparsity under $S_{2K}$-Collapse).**
Suppose step $i$ of Iterated Theorem B has $Q_i \subseteq S_{2K}(D_i)$ (so $|N^{--}_{D_i}[q]| < 2K$ for all $q \in Q_i$). Then for every $q \in Q_i$ and every later layer $j > i$,

```math
\Bigl|N^-_{D_j}\bigl(N^-_{D_i}(q) \cap Q_j\bigr)\Bigr| \le |N^{--}_{D_i}[q]| < 2K.
```

In particular, since $|N^-_{D_j}(Q_j)| = (1 - o(1))|V(D_j)| = \Omega(n) \gg 2K$, no vertex $q \in Q_i$ can receive arcs from a globally covering subset of $Q_j$.

This explains why $D_{\mathrm{collapse}}^{\mathrm{iter}}(p, s)$ had to restrict $Q_j \to Q_i$ to super-columns: making $Q_j \to Q_i$ globally complete pushes $Q_i$ out of $S_{2K}(D_i)$ into $B_{2K}(D_i)$, causing Theorem A/B to win at Step 0. Consequently, $U = \bigcup_{i < t} Q_i$ is sparse between layers and admits a **Cross-Layer independent set** $Q_{\mathrm{cross}} = \{q_{r, r s} : 0 \le r < p\}$ covering $\Omega(n)$ vertices, which extends to a full QK covering $0.685 n$ at $p = 3$.

**Open frontier:** Turning the Cross-Layer Sparsity Lemma into an unconditional $\omega(n^{2/3})$ proof requires (a) handling $B_{\mathrm{bad}}$-absorbed vertices $Q_i \subseteq S_i^{(T)} \setminus S_{2K}(D_i)$, and (b) extending a cross-layer independent set $Q_{\mathrm{cross}} \subseteq \bigcup_{i < t} Q_i$ to a full QK of $D$ without Reverse-Lifting killing $Q_{\mathrm{cross}}$.
