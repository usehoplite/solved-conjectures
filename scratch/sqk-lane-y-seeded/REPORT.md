# $Y$-Seeded (Complement-Tower) Extension & Fused Obstruction at $\alpha = 2/3$

## Executive Summary

We investigate whether seeding a quasi-kernel in the complement $Y = V \setminus Q_{\mathrm{all}}$ of an iterated asymmetric-collapse tower $Q_{\mathrm{all}} = \bigcup_{i<t} Q_i$ breaks the $\alpha = 2/3$ Large Quasi-Kernel barrier on $d$-regular oriented digraphs ($d = \Theta(n^{2/3})$), or whether the Lane 14 ($G_{\mathrm{core}}$) and Lane 20 ($D_{\mathrm{XL-kill}}$) obstructions can be fused into a simultaneous obstruction.

We obtain **both a rigorous positive theorem and a simultaneous fused obstruction** that sharply isolate the remaining barrier:

1. **Positive Result — Theorem 1 (One-Sided $N^+$-Exclusion Extension) & Theorem 2 (No-Gap Barrier):**
   For any $d$-regular oriented digraph $D$ on $n$ vertices ($\Delta = 2d$) and threshold $K = 64 d \ln(4n)$, let $(T^*, R^*)$ be the terminal state of iterative **One-Sided $N^+$-Exclusion** (peeling any $v \notin T$ with $|N^{--}_D[v] \cap R| < K$ into $T$ and removing $N^+_D[v]$ from $R$). Then $D$ admits a valid quasi-kernel $Q = Q_U \cup I$ (with **zero unstepping loss**) satisfying

   ```math
   r_V(D) \ge |N^+_D[Q]| \ge \frac{27}{512} |R^*| - \frac{1}{8}.
   ```

   As an immediate consequence, **Theorem 1 breaks $D_{\mathrm{XL-kill}}(p)$** (which has a gap between $|N^{--}_D[Q_0]| = O(d)$ and $|N^{--}_D[Q_{\ge 1} \cup Y]| = \Omega(n)$, so peeling halts at $T^* = Q_0$, $|R^*| = (1 - o(1))n$). Any surviving $\alpha = 2/3$ obstruction to One-Sided $N^+$-Exclusion must have **no gap**: a cascading chain of 2-in-ball collapses driving $|R^*| = O(n^{2/3})$.

2. **Simultaneous Fused Obstruction — $D_{\mathrm{fuse}}(p) = D_{\mathrm{cascade}}(p) + G_{\mathrm{core}}(V_0)$:**
   We construct an explicit exact $d$-regular oriented digraph family $D_{\mathrm{fuse}}(p)$ with $n = 40p^3 + 8p^2$ and $d = 8p^2 \approx 0.684\, n^{2/3}$ (verified for $p = 2, 3, 4$) that **simultaneously defeats five attack families** at $\alpha = 2/3$:
   - **Step-by-step Theorem B asymmetric collapse:** Every $Q_i$ ($0 \le i < 2p$) is a valid quasi-kernel of $D_i = D - \bigcup_{j<i} N^+_D[Q_j]$ with $|A_i| \le 2.75d = O(n^{2/3})$ and $|N^-_{D_i}(Q_i)| / |D_i| \to 1 - o(1)$.
   - **Iterated Reverse-Lifting** along $Q_0, \dots, Q_{t-1}$: returns $Q_{t-1}$ with $|N^+_D[Q_{t-1}]| \le 5.62d = O(n^{2/3})$.
   - **ALL Cross-Layer QK Selection inside $Q_{\mathrm{all}}$:** Every independent set $I \subseteq Q_{\mathrm{all}}$ satisfies the analytic universal upper bound $|N^+_D[I]| \le 6d = 48p^2 = O(n^{2/3})$.
   - **Theorem 1 (Iterative One-Sided $N^+$-Exclusion) & Theorem 2 (No-Gap):** Cascades through all layers to $R^* = \varnothing$.
   - **Sample-$I_Y$-first + Black-Box CL-Unstepping:** An embedded independent killer core $V_0 \subset Y_1$ ($|V_0| = 4p^2$) receives **zero** in-arcs from $Y \setminus (Y_0 \cup V_0)$. For every sampled independent set $I_Y \subseteq Y \setminus (Y_0 \cup V_0)$ of size $\Theta(p)$, $V_0 \subseteq H = V \setminus N^+_D[I_Y]$ deterministically, and an explicit valid quasi-kernel $Q_H \subseteq V_0$ of $D[H]$ kills **100%** of $I_Y$, collapsing $|N^+_D[Q_{\mathrm{CL}}]|$ to $\approx 2.10d = O(n^{2/3})$.

3. **Sharp Separation — Why Model II ($U$-Only Repair) Escapes $D_{\mathrm{fuse}}(p)$:**
   Because $V_0$ must avoid $S_{2K}(D)$ (it has $|N^{--}_D[v]| \ge 0.74n$ for all $v \in V_0$), sampling $I_Y \subseteq Y$ at rate $1/(2d)$ puts $V_0 \subseteq N^{++}_D[I_Y]$ w.h.p., leaving $U \cap V_0 = \varnothing$ where $U = V \setminus N^{++}_D[I_Y]$. Consequently, **Model II ($U$-Only Repair)** and **Iterated $U$-Only Repair** escape $V_0$ and achieve $0.252n$–$0.462n$ coverage across $p = 2, 3, 4$ (while $V_0$ itself is a valid quasi-kernel of $D$ with $0.795n$–$0.893n$ coverage). Thus the remaining $\alpha = 2/3$ barrier is precisely whether **non-black-box $U$-only repair** (which avoids $H \setminus U = N^{++}_D[I_Y] \setminus N^+_D[I_Y]$) can be made to terminate without losing $\Omega(n)$ coverage to distance-2 unstepping cascades.

---

## 1. Structural Analysis of $Y$-Seeded Extension in a Collapsed Tower

Let $D = (V, A)$ be a $d$-regular oriented digraph on $n$ vertices with $d = \Theta(n^{2/3})$, and let $(Q_0, A_0), \dots, (Q_{t-1}, A_{t-1})$ be an iterated asymmetric-collapse tower with $Q_{\mathrm{all}} = \bigcup_{i<t} Q_i$, $|Q_{\mathrm{all}}| \le \tau$ ($\tau = n^{2/3 + \varepsilon}$), and $Y = V \setminus Q_{\mathrm{all}}$.

### 1.1 Applying Theorem B Inside $D[Y]$

- **Almost-$d$-regularity of $D[Y]$:** Since every $q \in Q_{\mathrm{all}}$ has $d^-_D(q) = d^+_D(q) = d$, the total number of arcs between $Y$ and $Q_{\mathrm{all}}$ in each direction is at most $d |Q_{\mathrm{all}}| \le d \tau$. Thus the average vertex $y \in Y$ has at most $d\tau / |Y| = O(n^{1/3+\varepsilon}) \ll d$ out-arcs to $Q_{\mathrm{all}}$ and at most $O(n^{1/3+\varepsilon}) \ll d$ in-arcs from $Q_{\mathrm{all}}$. By Markov's inequality, $(1 - o(1))|Y|$ vertices of $Y$ have both $d^+_{D[Y]}(y) = (1 - o(1))d$ and $d^-_{D[Y]}(y) = (1 - o(1))d$.
- **Nested collapse:** Applying Theorem B directly inside $D[Y]$ does not by itself avoid asymmetric collapse, because $D[Y]$ can contain its own small-2-in-ball layers (as in $D_{\mathrm{fuse}}(p)$) or a nested collapsed tower.
- **Complement confinement:** However, if *any* quasi-kernel $Q_Y \in \mathcal{Q}(D[Y])$ is constructed inside $D[Y]$, it already 2-dominates all of $Y$. Hence the uncovered set $U = V \setminus N^{++}_D[Q_Y]$ is strictly confined to the tower:

  ```math
  U \subseteq Q_{\mathrm{all}} \setminus N^{++}_D[Q_Y].
  ```

### 1.2 DAG Structure of $D[U]$, $Q_Y$-First vs. $Q_U$-First, and the Unstepping Bug

1. **Unique 1-kernel of $D[U]$:** At step $i$ of Iterated Theorem B, $Q_i \in \mathcal{Q}(D_i)$ is independent and $A_i = N^+_{D_i}[Q_i]$ is deleted before forming $D_{i+1}$. Therefore, for every $i < j$, there are zero arcs from $Q_i$ to $Q_j$. All arcs inside $Q_{\mathrm{all}}$ go strictly backward ($Q_j \to Q_i$ for $j > i$), so $D[Q_{\mathrm{all}}]$ — and hence $D[U]$ for every $U \subseteq Q_{\mathrm{all}}$ — is a **DAG**. Every DAG has a unique 1-kernel $Q_U \in \mathcal{K}(D[U]) \subseteq \mathcal{Q}(D[U])$, found greedily in reverse layer order $Q_{t-1}, \dots, Q_0$.
2. **Exact failure mode of 1-shot $Q_Y$-first extension:** Because $U = V \setminus N^{++}_D[Q_Y]$, there are zero arcs (and zero 2-paths) from $Q_Y$ into $U$. Thus the only arcs between $Q_U$ and $Q_Y$ go from $Q_U$ to $Q_Y$. Setting $Q := Q_U \cup (Q_Y \setminus N^+_D(Q_U))$ always produces an independent set that 2-dominates $U$, $Q_Y \cap N^+_D(Q_U)$, and $N^+_D(Q_Y \cap N^+_D(Q_U))$. **However**, if $q_y \in Q_Y \cap N^+_D(Q_U)$ is killed by $Q_U$, any vertex $w \in Y$ that was at distance $2$ from $q_y$ (and not 2-dominated by another vertex of $Q_Y \setminus N^+_D(Q_U)$ or $Q_U$) moves to distance $3$ from $Q_U$. This is the exact 1-step unstepping bug (observed in 1/10 trials of 1-shot Model II at $p = 3$ on $D_{\mathrm{fuse}}(p)$ and repaired by Iterated $U$-Only Repair).
3. **Why $Q_U$-first (Reverse-Lifting) does not bypass the barrier:** If $|N^+_D[Q_U]| \le \tau$, then $Q_U$ itself has $O(n^{2/3+\varepsilon})$ coverage. If $|N^+_D[Q_U]| > \tau$, then $Q_U$ is an independent set inside $Q_{\mathrm{all}}$ with large coverage — which is impossible whenever Cross-Layer QK Selection is defeated (as in $D_{\mathrm{XL-kill}}$ and $D_{\mathrm{fuse}}$, where every independent set $I \subseteq Q_{\mathrm{all}}$ has $|N^+_D[I]| \le 6d$).
4. **Effect of $Q_U$ on $N^+_D[I_Y]$ and the safe-set $Y_{\mathrm{safe}}$:**
   Restricting $I_Y$ to $Y_{\mathrm{safe}} = \{y \in Y : |N^-_D(y) \cap Q_{\mathrm{all}}| \le 2d\tau/n\}$ does **not** by itself prevent a general subset $Q_U \subseteq Q_{\mathrm{all}}$ from killing $I_Y$: if $|Q_U| = \Theta(n^{1/3})$, then $d|Q_U| = \Theta(n)$ arcs can still enter $Y_{\mathrm{safe}}$. On the other hand, if Cross-Layer QK Selection fails on $Q_{\mathrm{all}}$ (so $|N^+_D[I]| \le \tau$ for every independent $I \subseteq Q_{\mathrm{all}}$), then since $Q_U$ is independent in $Q_{\mathrm{all}}$, we automatically have $|N^+_D[Q_U]| \le \tau = o(n)$. This still exceeds $|I_Y| = \Theta(n/d) = \Theta(n^{1/3})$, so a naive worst-case bound cannot rule out $I_Y \subseteq N^+_D(Q_U)$, and a union bound over all independent subsets $Q_U \subseteq Q_{\mathrm{all}}$ fails because $\binom{\tau}{n^{1/3}}$ is too large.

---

## 2. Rigorous Positive Results: Theorems 1 & 2

### Theorem 1 (One-Sided $N^+$-Exclusion Extension)

Let $D = (V, A)$ be a $d$-regular oriented digraph on $n \ge 1$ vertices (so max total undirected degree is $\Delta = 2d$), and set

```math
K := 32 \Delta \ln(4n) = 64 d \ln(4n).
```

Run the **Iterative One-Sided $N^+$-Exclusion** peeling:
- Initialize $T_0 = \varnothing$, $R_0 = V$.
- While there exists $v \in V \setminus T_j$ with $|N^{--}_D[v] \cap R_j| < K$, set $T_{j+1} = T_j \cup \{v\}$ and $R_{j+1} = R_j \setminus N^+_D[v]$.

Let $(T^*, R^*)$ be the terminal state. Then $D$ has a valid quasi-kernel $Q$ with

```math
r_V(D) \ge |N^+_D[Q]| \ge \frac{27}{512} |R^*| - \frac{1}{8}.
```

#### Proof (2-Stage MIS Exposure — Valid for All $n \ge 1$)

By termination of the peeling loop:
1. **One-sided $N^+$-exclusion:** $N^+_D[T^*] \cap R^* = \varnothing$ (no arc from $T^*$ into $R^*$, and $T^* \cap R^* = \varnothing$).
2. **Large $R^*$-restricted 2-in-balls:** Every $v \in V \setminus T^*$ satisfies $|N^{--}_D[v] \cap R^*| \ge K$.

Sample $I_0 \subseteq R^*$ by including each $u \in R^*$ independently with probability $p := \frac{1}{8\Delta}$. Let $I \subseteq I_0$ be **any maximal independent set** of the underlying undirected graph of $D[I_0]$. Clearly $I \subseteq R^*$ is an independent set of $D$.

**Step 1: High-probability 2-domination of $V \setminus T^*$.**
Fix any $v \in V \setminus T^*$ and let $B := N^{--}_D[v] \cap R^*$, so $|B| \ge K$. Define

```math
B_{\mathrm{alive}} := B \setminus N^{\pm}_D(I_0 \setminus B).
```

We claim that $B \cap I = \varnothing \implies B_{\mathrm{alive}} \cap I_0 = \varnothing$ deterministically: indeed, if $x \in B_{\mathrm{alive}} \cap I_0$, then either $x \in I$ (giving $x \in B \cap I$) or, by maximality of $I$ in $I_0$, $x$ has a neighbor $y \in I \subseteq I_0$; since $x \in B_{\mathrm{alive}}$ has no neighbor in $I_0 \setminus B$, we must have $y \in B \cap I$.

Now expose $I_0 \setminus B$ first, then $I_0 \cap B$:
- *Stage 1 ($I_0 \setminus B$):* For each $u \in R^* \setminus B$, let $d_u := |N^{\pm}_D(u) \cap B| \le \Delta$. Then $|B \setminus B_{\mathrm{alive}}| \le \sum_{u \in R^* \setminus B} d_u \mathbf{1}[u \in I_0]$. Dividing by $\Delta$, the random variable $S := \sum_{u \in R^* \setminus B} \frac{d_u}{\Delta} \mathbf{1}[u \in I_0]$ is a sum of independent $[0, 1]$-valued random variables with

  ```math
  \mathbb{E}[S] = \frac{p}{\Delta} \sum_{u \in R^* \setminus B} d_u \le \frac{p}{\Delta} \cdot \Delta |B| = \frac{|B|}{8\Delta} =: M \ge 4 \ln(4n).
  ```

  By the multiplicative Chernoff bound for sums of independent $[0,1]$ random variables ($\Pr[S > 4M] \le (e^3 / 4^4)^M$),

  ```math
  \Pr\Bigl[|B \setminus B_{\mathrm{alive}}| > \frac{|B|}{2}\Bigr] \le \Pr[S > 4M] \le \Bigl(\frac{e^3}{256}\Bigr)^{4 \ln(4n)} \lt \frac{1}{16 n^2}.
  ```

- *Stage 2 ($I_0 \cap B$):* Conditioned on $|B_{\mathrm{alive}}| \ge |B|/2 \ge K/2$, since $I_0 \cap B$ is independent of $I_0 \setminus B$,

  ```math
  \Pr[B_{\mathrm{alive}} \cap I_0 = \varnothing \mid I_0 \setminus B] = (1 - p)^{|B_{\mathrm{alive}}|} \le \exp\Bigl(-\frac{p K}{2}\Bigr) = \exp(-2 \ln(4n)) = \frac{1}{16 n^2}.
  ```

Combining Stages 1 and 2 gives $\Pr[B \cap I = \varnothing] < \frac{1}{8n^2}$ for every $v \in V \setminus T^*$. By a union bound over $|V \setminus T^*| \le n$ vertices, the good event $\mathcal{E} := \{V \setminus T^* \subseteq N^{++}_D[I]\}$ holds with $\Pr[\neg\mathcal{E}] < \frac{1}{8n}$.

*(Audit note: An earlier draft used sequential exposure on isolated vertices of $I_0$, which had a gap when multiple hits shared a common neighbor. Switching to a maximal independent set $I \subseteq I_0$ and the 2-stage exposure above removes the gap completely, improves the constant from $64\Delta\ln(4n)$ to $32\Delta\ln(4n)$, and holds analytically for all $n \ge 1$.)*

**Step 2: Expected 1-out-coverage of $I$.**
Let $I_{\mathrm{iso}} := \{u \in I_0 : N^{\pm}_D(u) \cap I_0 = \varnothing\} \subseteq I$. For every $u \in R^*$, $\Pr[u \in I_{\mathrm{iso}}] \ge p(1-p)^\Delta \ge \frac{7}{64\Delta}$. For every $w \in V$ with $r_w := |N^-_D(w) \cap R^*| \le d = \Delta/2$, Bonferroni's inequality yields

```math
\Pr[w \in N^+_D[I]] \ge \Pr[N^-_D(w) \cap I_{\mathrm{iso}} \neq \varnothing] \ge \frac{7 r_w}{64\Delta} - \frac{r_w^2}{128\Delta^2} \ge \frac{27}{256} \frac{r_w}{\Delta}.
```

Summing over all $w \in V$ and using $\sum_{w \in V} r_w = \sum_{u \in R^*} d^+_D(u) = d |R^*|$ gives

```math
\mathbb{E}[|N^+_D[I]|] \ge \frac{27}{256 \cdot 2d} \cdot d |R^*| = \frac{27}{512} |R^*|.
```

Since $|N^+_D[I]| \le n$ always,

```math
\mathbb{E}[|N^+_D[I]| \cdot \mathbf{1}_{\mathcal{E}}] \ge \frac{27}{512}|R^*| - n \cdot \Pr[\neg\mathcal{E}] \ge \frac{27}{512}|R^*| - \frac{1}{8}.
```

Hence there exists an independent set $I \subseteq R^*$ satisfying both $V \setminus T^* \subseteq N^{++}_D[I]$ and $|N^+_D[I]| \ge \frac{27}{512}|R^*| - \frac{1}{8}$.

**Step 3: Zero-loss extension.**
Let $U := V \setminus N^{++}_D[I] \subseteq T^*$, and choose any $Q_U \in \mathcal{Q}(D[U])$. Because $U \cap N^{++}_D[I] = \varnothing$, there are zero arcs from $I$ to $Q_U$. Because $Q_U \subseteq U \subseteq T^*$ and $N^+_D[T^*] \cap R^* = \varnothing$, there are **zero arcs from $Q_U$ to $I$**. Therefore $Q := Q_U \cup I$ is a valid quasi-kernel of $D$ with $|N^+_D[Q]| \ge |N^+_D[I]| \ge \frac{27}{512}|R^*| - \frac{1}{8}$. $\square$

### Corollary (Theorem 2 — No-Gap Barrier)

If $D$ has a threshold $K \ge 64 d \ln(4n)$ such that the set $S_K = \{v \in V : |N^{--}_D[v]| < K\}$ satisfies $|N^{--}_D[w] \setminus N^+_D[S_K]| \ge K$ for all $w \in V \setminus S_K$ (a **2-in-ball gap**), then One-Sided $N^+$-Exclusion terminates in $1$ round at $T^* = S_K$, $R^* = V \setminus N^+_D[S_K]$, giving $r_V(D) = \Omega(n - |N^+_D[S_K]|)$.

In particular, on Lane 20's $D_{\mathrm{XL-kill}}(p)$ (verified in `probe_y_seeded_v2.py` at $p = 4$: $n = 1664$, $d = 128$), peeling halts after $1$ round at $|T^*| = |Q_0| = 16$ with $|R^*| = 1456 = 0.875n$, immediately proving $r_V = \Omega(n)$ without unstepping loss.

---

## 3. Fused Simultaneous Obstruction: $D_{\mathrm{fuse}}(p)$

To test whether $D_{\mathrm{XL-kill}}(p)$ and $G_{\mathrm{core}}(m)$ can be fused despite Theorem 1, we construct $D_{\mathrm{fuse}}(p) = D_{\mathrm{cascade}}(p) + G_{\mathrm{core}}(V_0)$ for integer $p \ge 2$:

- **Parameters:** $s = 4$, $t = 2p$, $d = 8p^2$, $|Q_{\mathrm{all}}| = 8p^2 = d$, $|Y_i| = 20p^2$, $|Y| = 40p^3$, $n = 40p^3 + 8p^2$, so $d / n^{2/3} \to 8 / 40^{2/3} \approx 0.684$.
- **Super-column tower $Q_{\mathrm{all}} = \bigsqcup_{i=0}^{t-1} \bigsqcup_{r=0}^{p-1} Q_{i,r}$:** Complete backward arcs $Q_{j,r} \to Q_{i,r}$ for $j > i$; each $q \in Q_{i,r}$ sends $5p$ (or $4.5p$ for $i=0$) private arcs to $Y_{i,r}$ and dumps all remaining out-arcs into $Y_{0,\mathrm{dump}} \subset Y_0$.
  - *Analytic universal Cross-Layer cap:* Any independent set $I \subseteq Q_{\mathrm{all}}$ intersects at most one layer per super-column $r$, so $|I| \le 4p$. Its out-neighborhood lies inside $Q_{\mathrm{all}} \cup Y_0$ plus at most $4p \cdot 5p = 20p^2$ private vertices in $Y_{\ge 1}$, giving

    ```math
    |N^+_D[I]| \le |Q_{\mathrm{all}}| + |Y_0| + 20p^2 = 8p^2 + 20p^2 + 20p^2 = 48p^2 = 6d
    ```

    for **every** independent set $I \subseteq Q_{\mathrm{all}}$.
- **Cascade bridges $P_k \subset Y_k$ ($|P_k| = 4p$):** $P_k \to Q_{>k}$ inside each super-column $r$. Each $P_{k,r}$ receives $1$ arc from each earlier $Y_{i,r}$ ($i < k$) so every $Q_i$ 2-dominates $P_k$, and all remaining in-arcs from $Y_k \setminus (P_k \cup V_0 \cup Y_{0,\mathrm{bridge}})$. This eliminates the 2-in-ball gap and causes One-Sided $N^+$-Exclusion to cascade all the way to $R^* = \varnothing$.
- **Embedded killer core $V_0 \subset Y_1 \setminus P_1$ ($|V_0| = 4p^2$, independent):**
  - Partition $Y_0 \setminus P_0$ into $Y_{0,\mathrm{bridge}}$ ($2p^2$), $Y_{0,\mathrm{relay}}$ ($4p^2$), $Y_{0,\mathrm{in}}$ ($6p^2$), $Y_{0,\mathrm{out}}$ ($4p^2$), and $Y_{0,\mathrm{extra}}$ ($4p^2 - 4p$).
  - **Zero in-arcs from $Y \setminus (Y_0 \cup V_0)$:** Every $v \in V_0$ receives $1$ in-arc from $Q_1$, $2p^2$ in-arcs from $Y_{0,\mathrm{relay}}$, and $6p^2 - 1$ in-arcs from $Y_{0,\mathrm{in}}$ (exact in-degree $d = 8p^2$). Consequently, for **every** independent set $I_Y \subseteq Y \setminus (Y_0 \cup V_0)$, we have $V_0 \cap N^+_D[I_Y] = \varnothing$ deterministically, so $V_0 \subseteq H := V \setminus N^+_D[I_Y]$.
  - **Universal killing & 2-domination of $H$:** Each $v \in V_0$ sends $10p - 6$ out-arcs into $Y \setminus (Y_0 \cup V_0)$ (assigning every $y \in Y \setminus (Y_0 \cup V_0)$ a unique killer $v(y) \in V_0$), connects to $100\%$ of $Y_{0,\mathrm{bridge}}$ (which 1-dominates $Q_{\mathrm{all}}$), participates in a balanced bipartite tournament with $Y_{0,\mathrm{relay}}$ (so $V_0 \to Y_{0,\mathrm{relay}} \to V_0$ 2-dominates all of $V_0$), and dumps its remaining out-arcs into $Y_{0,\mathrm{out}}$ (which 1-dominates $Y_{0,\mathrm{in}}$ and $Y \setminus Y_0$).
  - For any $I_Y \subseteq Y \setminus (Y_0 \cup V_0)$ of size $\Theta(p)$, $Q_{\mathrm{kill}} = \{v(y) : y \in I_Y\} \subseteq V_0$ extended by $O(1)$ vertices of $V_0$ forms a valid quasi-kernel $Q_H \in \mathcal{Q}(D[H])$ that kills **100%** of $I_Y$ and leaves $|N^+_D[Q_{\mathrm{CL}}]| = |N^+_D[Q_H]| \le |Y_0| + |Q_H| \cdot (10p - 6) = O(p^2) = O(d) = O(n^{2/3})$.

---

## 4. Reproducible Verification Results

All results below are reproduced by running:

```bash
python3 scratch/sqk-lane-y-seeded/verify_fusion_and_theorems.py
python3 scratch/sqk-lane-y-seeded/probe_y_seeded_v2.py
```

### 4.1 Theorem 1 Analytic Probability Bound Cross-Check
- Verified $E_1 + E_2 < \frac{1}{8n^2}$ analytically for all $n \ge 1$ and numerically for $n \in [1, 1000] \cup \{10^4, \dots, 10^9\}$ (maximum ratio $(E_1 + E_2) / (1/(8n^2)) = 0.500006$ at $n = 1$).

### 4.2 $D_{\mathrm{fuse}}(p)$ Verification Summary ($p = 2, 3, 4$)

| Check / Metric | $p = 2$ ($n = 352, d = 32$) | $p = 3$ ($n = 1152, d = 72$) | $p = 4$ ($n = 2688, d = 128$) |
| :--- | :--- | :--- | :--- |
| Exact $d$-regular oriented, $V_0$ indep., $0$ arcs $(Y\setminus(Y_0\cup V_0))\to V_0$ | Verified | Verified | Verified |
| Step-by-step valid QKs $Q_i \in \mathcal{Q}(D_i)$ ($0 \le i < 2p$) | 4/4 ($\max \lvert A_i\rvert = 2.75d$) | 6/6 ($\max \lvert A_i\rvert = 2.67d$) | 8/8 ($\max \lvert A_i\rvert = 2.62d$) |
| $\min_i \lvert N^-_{D_i}(Q_i)\rvert / \lvert D_i\rvert$ | $0.523$ | $0.594$ | $0.637$ |
| $\lvert N^{--}_D[Q_0]\rvert$ vs. $\min \lvert N^{--}_D[Y]\rvert$ vs. $\min \lvert N^{--}_D[V_0]\rvert$ | $235\text{–}238$ / $0.753n$ / $0.835n$ | $600\text{–}602$ / $0.782n$ / $0.791n$ | $1131\text{–}1132$ / $0.737n$ / $0.740n$ |
| One-Sided $N^+$-Exclusion terminal $\lvert R^*\rvert$ | $0$ (2 rounds) | $0$ (3 rounds) | $0$ (4 rounds) |
| Cross-Layer QK Selection $\max \lvert N^+_D[I]\rvert$ (analytic cap $6.00d$) | $5.50d$ (176) | $5.58d$ (402) | $5.47d$ (700) |
| Iterated Reverse-Lifting ($Q_0 \dots Q_{t-1} \to Q_{t-1}$) | $5.50d$ ($3.53\,n^{2/3}$) | $5.58d$ ($3.66\,n^{2/3}$) | $5.62d$ ($3.72\,n^{2/3}$) |
| Black-Box CL-Unstepping via $V_0$ (valid $Q_H$, kill %, final cov) | 15/15, 100%, $2.09d$ | 20/20, 100%, $2.12d$ | 18/18, 100%, $2.10d$ |
| Model II ($U$-Only Repair, 1-shot / Iterated) | 10/10 / 10/10 ($0.462n$) | 9/10 / 10/10 ($0.259n$) | 10/10 / 10/10 ($0.252n$) |
| $\lvert U \cap V_0\rvert$ in Model II | $1.7$ | $0.0$ | $0.0$ |
| True $r_V$ via $V_0$ itself (valid QK of $D$) | $0.795n$ (280) | $0.859n$ (990) | $0.893n$ (2400) |

### 4.3 $D_{\mathrm{XL-kill}}(p)$ vs. $D_{\mathrm{cascade}}(p)$ (`probe_y_seeded_v2.py`)
- At $p = 4$ ($n = 1664$, $d = 128$): `xl_kill` halts One-Sided $N^+$-Exclusion in 1 round at $|T^*| = 16$, $|R^*| = 1456 = 0.875n$ (broken by Theorem 1), whereas `cascade` collapses in 3 rounds to $|R^*| = 0$.

---

## 5. Scope, Limitations, and Next Direction

- **Scope:** Theorem 1 and Theorem 2 are proved analytically for all $d$-regular oriented digraphs and all $n \ge 1$. The $D_{\mathrm{fuse}}(p)$ verification establishes finite-instance exactness for $p = 2, 3, 4$ together with the analytic universal Cross-Layer cap $\le 6d$ and deterministic $V_0 \subseteq H$ property for all $p \ge 2$.
- **Context note:** The original Lane 14 (`scratch/sqk-lane-mixed-2ball/REPORT.md`) and Lane 20 (`scratch/sqk-lane-crosslayer/REPORT.md`) files were not present in this checkout; prior-lane parameters were reconstructed from shared swarm context. No Lean files were modified.
- **Exact remaining target at $\alpha = 2/3$:** $D_{\mathrm{fuse}}(p)$ rules out all black-box CL-unstepping, Cross-Layer QK selection, Reverse-Lifting, and One-Sided $N^+$-Exclusion strategies simultaneously, while **Model II ($U$-Only Repair)** escapes $V_0$ specifically because any large killer core $V_0 \notin S_{2K}(D)$ has $|N^{--}_D[V_0]| \gg d$ and is therefore 2-dominated by $I_Y$ w.h.p. The next proof attack should focus on **Iterated $U$-Only Repair** (bounding the distance-2 unstepping cascade when $Q_U \subseteq U = V \setminus N^{++}_D[I_Y]$ deletes vertices of $I_Y$) or constructing an obstruction that defeats Model II itself.
