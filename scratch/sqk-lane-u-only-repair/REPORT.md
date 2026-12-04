# Lane Report: Iterated $U$-Only Repair (Model II) at the $\alpha = 2/3$ Large Quasi-Kernel Barrier

## Executive Summary

We resolve both the **termination** and **$\alpha = 2/3$ coverage** questions for **Iterated $U$-Only Repair (Model II)** from Lane 22:

1. **Termination Dichotomy (Theorem 1):**
   - **Naive Iterated $U$-Only Repair** ($I_{k+1} = (I_k \setminus N^+_D(Q_k)) \cup Q_k$ with $U_k = V \setminus N^{++}_D[I_k]$, $Q_k \in \mathcal{Q}(D[U_k])$) **can cycle forever**: we exhibit explicit periodic orbits on $C_4$ (period 4), $C_7$ (period 7), and exact $d$-regular oriented blowups $C_4[E_d]$ ($n = 4d$, period 4).
   - **Frozen-Prefix $U$-Only Repair** (freezing $F_k$ and forbidding $Q_k$ from unstepping $F_k$) **fails** because vertices in $U_k \cap N^-_D(F_k)$ can have no in-neighbors in $U_k \setminus N^-_D(F_k)$ (already on $C_4$ at step 1: $F_1 = \{3\}$, $U_1 = \{2\}$, $2 \to 3$).
   - **Monotone Shrinking $U$-Only Repair (Variants C & D):** Setting $W^{(k)} = V \setminus N^{++}_D[I^{(k)}]$ and $I^{(k+1)} = I^{(k)} \setminus N^+_D(Q^{(k)})$ (Variant D, or $\setminus N^+_D(W^{(k)})$ in Variant C) is strictly decreasing in $I^{(k)} \subseteq I_0$, **always terminates in at most $|I_0| \le n$ steps**, and returns a valid quasi-kernel $Q = I^* \cup Q^*$ with zero unstepping loss ($|N^+_D[Q]| \ge |N^+_D[I^*]|$).

2. **Exact One-Step Zero-In-Conflict Identity & Why $U$-Only Repair Still Collapses (Theorem 2):**
   - By definition of $U_k = V \setminus N^{++}_D[I_k]$, there are **zero arcs from $I_k$ to $U_k$** ($I_k \cap N^-_D(U_k) = \emptyset$), so $I_{k+1} = (I_k \setminus N^+_D(Q_k)) \cup Q_k$ is always independent without deleting $N^-_D(Q_k)$.
   - Nevertheless, Iterated $U$-Only Repair is defeated at $\alpha = 2/3$ by a **2-Step Assassin Mechanism**: a tiny independent set $M_j \subseteq S_{2K}(D)$ ($|M_j| = O(n^{1/3})$, $|N^{--}_D[M_j]| = 2d + 1$) has massive out-neighborhood $|N^+_D(M_j)| = |Y| = (1 - o(1)) n$ (legally wiping out $I_0 \cap Y$ at Step 0 while temporarily raising coverage to $\Omega(n)$), followed at Step 1 by a small trap $A_j \subseteq U_1$ ($|A_j| = d$, $|N^+_D[A_j]| = O(n^{2/3})$) at distance 3 from $M_j$ with complete arcs $A_j \to M_j$ that wipes out $M_j$ and terminates at $O(n^{2/3})$.

3. **Explicit Exact $d$-Regular Oriented Obstruction $D_{\mathrm{U-kill}}^{++(k)}(d, m)$ (Theorem 3):**
   We construct an explicit, exact $d$-regular oriented family $D_{\mathrm{U-kill}}^{++(k)}(d, m)$ on $n = d m + k(3d + m + 1)$ vertices (zero loops, zero 2-cycles, no matching/flow needed) with $d = s^2$, $m = s$, $k = \lceil C \ln s \rceil$ ($d = (1 + o(1)) n^{2/3}$) that **simultaneously** defeats:
   - **Theorem 1 (Lane 22 One-Sided $N^+$-Exclusion):** $|R^*| = 0$ in 2–3 rounds.
   - **Naive Iterated $U$-Only Repair (Model II)** for **every** QK oracle $\mathcal{Q}(D[U_t])$, across **all** seeding models:
     - Random independent set $I_0 \subseteq V$ (or $I_0 \subseteq B_{2K}(D)$) at rate $p = c/d$: collapses in 2 steps to $|N^+_D[Q]| \le k(3d + m + 1) = O(n^{2/3} \ln n) = o(n^{2/3 + \varepsilon})$ with probability $1 - o(1)$ (and to exact $(2 + o(1)) n^{2/3}$ with constant probability $\ge e^{-2c} - o(1)$, or 100% deterministically for $I_0 \subseteq Y$, at $k = 1$).
     - **Random greedy MIS of $D[B_{2K}(D)]$:** collapses in 2 steps to $O(n^{2/3} \ln n)$ with probability $1 - (2/3 + o(1))^k = 1 - o(1)$ (30/30 = 100% at $d=600, m=50, k=10$, $n = 48{,}510$).
     - **Random greedy MIS of $D$:** wipes out $I_0 \cap Y$ w.h.p. and leaves at most $O(\ln n)$ surviving vertices of $\bigcup M_\ell$, capping coverage at $O(n^{2/3} \ln n)$.
   - **Monotone Shrinking $U$-Only Repair (Variants C & D)** (with adversarial QK on $W^{(1)}$) and **2-Stage / Reserve-Sample $U$-Only Repair** (since $M_j \to Y$ covers 100% of $Y$).
   - **2-In-Ball Sharpness:** $S_{2K}(D) = \bigcup_{j=1}^k M_j$ exclusively ($\max |N^{--}_D[M_j]| = 2d + 1$), while every vertex of $B_{2K}(D) = Y \cup \bigcup_j (A_j \cup S_j \cup C_j)$ has $|N^{--}_D[v]| = \Omega(n)$.
   - **Genuine Large QK Exists:** $Q_{\mathrm{big}} = M_0 \cup C_0 \cup \bigcup_{j=1}^{k-1} A_j \in \mathcal{Q}(D)$ achieves $|N^+_D[Q_{\mathrm{big}}]| \ge (1 - o(1)) n$.

---

## 1. Formalization & Termination Analysis (Theorem 1)

Let $D = (V, A)$ be a finite digraph on $n$ vertices. Starting from an independent set $I_0 \subseteq V$, consider four $U$-only repair procedures:

### 1.1 Naive Iterated $U$-Only Repair (Model II)
At step $k = 0, 1, \dots$:
1. $U_k := V \setminus N^{++}_D[I_k]$. If $U_k = \emptyset$, return $I_k$.
2. Pick $Q_k \in \mathcal{Q}(D[U_k])$.
3. Set $I_{k+1} := (I_k \setminus N^+_D(Q_k)) \cup Q_k$.

**Lemma 1 (Invariant Independence & Distance-2 Uncovering):**
1. For every $k \ge 0$, $I_k \cap N^-_D(U_k) = \emptyset$, so $I_{k+1}$ is always an independent set.
2. Every $x \in K_k := I_k \cap N^+_D(Q_k)$ satisfies $N^+_D[x] \subseteq N^{++}_D[Q_k] \subseteq N^{++}_D[I_{k+1}]$. Hence every vertex in $U_{k+1}$ must be at exact distance 2 from $K_k$ (and outside $N^{++}_D[(I_k \setminus K_k) \cup Q_k]$).

**Proposition 1 (Non-Termination / Cycling):**
Naive Iterated $U$-Only Repair can cycle forever, even on exact $d$-regular oriented digraphs:
- On $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$) with $I_0 = \{0\}$: $U_0 = \{3\} \Rightarrow I_1 = \{3\} \Rightarrow I_2 = \{2\} \Rightarrow I_3 = \{1\} \Rightarrow I_4 = \{0\}$ (period 4).
- On $C_{3r+1}$ with $I_0 = \{0, 3, \dots, 3(r-1)\}$: cycles with period $3r + 1$ (verified for $r = 2$, $C_7$).
- On the exact $d$-regular oriented blowup $C_4[E_d]$ ($V = V_0 \sqcup V_1 \sqcup V_2 \sqcup V_3$, $|V_i| = d$, complete $V_i \to V_{i+1 \bmod 4}$): from any nonempty $I_0 \subseteq V_0$, $U_0 = V_3 \Rightarrow I_1 = V_3 \Rightarrow I_2 = V_2 \Rightarrow I_3 = V_1 \Rightarrow I_4 = V_0 \Rightarrow I_5 = V_3$ (period 4; verified at $d = 10, n = 40$).

### 1.2 Frozen-Prefix $U$-Only Repair Fails
If we maintain a frozen set $F_k$ ($F_0 = \emptyset$) and forbid $Q_k \subseteq U_k$ from deleting vertices of $F_k$, then $Q_k$ must avoid $U_k \cap N^-_D(F_k)$. On $C_4$ with $I_0 = \{0\}$, Step 0 freezes $F_1 = \{3\}$ and empties $I_1 = \emptyset$, leaving $U_1 = \{2\}$ with $2 \to 3 \in F_1$; thus $U_1 \setminus N^-_D(F_1) = \emptyset$ and vertex $2$ cannot be 2-dominated without unstepping $F_1$.

### 1.3 Monotone Shrinking $U$-Only Repair (Variants C & D — Guaranteed Termination)
Set $I^{(0)} := I_0$. At step $k = 0, 1, \dots$:
1. $W^{(k)} := V \setminus N^{++}_D[I^{(k)}]$. Pick $Q^{(k)} \in \mathcal{Q}(D[W^{(k)}])$.
2. **Variant D (QK-guided):** If $I^{(k)} \cap N^+_D(Q^{(k)}) = \emptyset$, stop and return $Q := I^{(k)} \cup Q^{(k)}$. Otherwise set $I^{(k+1)} := I^{(k)} \setminus N^+_D(Q^{(k)})$.
3. **Variant C (conservative):** Replace $N^+_D(Q^{(k)})$ by $N^+_D(W^{(k)})$.

**Theorem 1 (Monotone Shrinking Termination & Validity):**
Both Variant C and Variant D terminate in at most $|I_0| \le n$ steps at a valid quasi-kernel $Q = I^* \cup Q^*$ of $D$ with zero unstepping loss ($|N^+_D[Q]| \ge |N^+_D[I^*]|$).

*Proof.* At each non-terminal step, $|I^{(k+1)}| < |I^{(k)}|$, so termination occurs in at most $|I_0|$ steps. At termination ($I^* = I^{(k)}$, $W^* = V \setminus N^{++}_D[I^*]$, $Q^* = Q^{(k)} \in \mathcal{Q}(D[W^*])$):
- Zero arcs $I^* \to Q^*$ because $Q^* \subseteq W^* = V \setminus N^{++}_D[I^*]$.
- Zero arcs $Q^* \to I^*$ by the stopping condition $I^* \cap N^+_D(Q^*) = \emptyset$.
- Hence $I^* \cup Q^*$ is independent, and $N^{++}_D[I^* \cup Q^*] \supseteq (V \setminus W^*) \cup W^* = V$. $\blacksquare$

---

## 2. Exact $d$-Regular Oriented Obstruction $D_{\mathrm{U-kill}}^{++(k)}(d, m)$

### 2.1 Construction
Fix integers $d, m, k$ satisfying $m \ge 2$, $2m + 1 \le d - 2$, $1 \le k < d/2$, and $y := d m > 2(d - 2k)$.
Define the vertex partition into a bulk $Y$ and $k$ disjoint 4-block gadgets $(A_j, M_j, S_j, C_j)$ ($j = 0, \dots, k-1$):
- $|Y| = y = d m$;
- $|A_j| = d$, $|M_j| = 2m + 1$, $|S_j| = d - m$, $|C_j| = d$ (all four are independent sets).
- Total vertices:
```math
n = d m + k(3d + m + 1).
```
Setting $d = s^2$, $m = s$, $k = \lceil C \ln s \rceil$ gives $n = (1 + o(1)) s^3$, $d = (1 + o(1)) n^{2/3}$, and total gadget size $k(3d + m + 1) = O(n^{2/3} \ln n)$.

**Arcs (exact $d$-regular, strictly oriented — zero block-level 2-cycles):**
1. **$Y \to Y$:** $(d - 2k)$-regular oriented circulant on $\mathbb{Z}_y$ (using $d - 2k$ distinct random offsets in $\{1, \dots, \lfloor (y-1)/2 \rfloor\}$ with random signs).
2. For each copy $j \in \{0, \dots, k-1\}$:
   - **$A_j \to M_j$:** Complete ($d \times (2m+1)$). Uses $2m+1$ out-arcs per $a \in A_j$; all $d$ in-arcs per $v \in M_j$.
   - **$A_j \to S_j$:** Rotating window of length $d - 2m - 1$: $A_j[i] \to S_j[(i+t) \bmod (d-m)]$ for $t = 0, \dots, d - 2m - 2$. Uses the remaining $d - 2m - 1$ out-arcs per $a \in A_j$; leaves total remaining in-degree $d(m+1)$ on $S_j$ (at least $m+1$ per vertex).
   - **$M_j \to S_j$:** $d$ arcs distributed so every $s \in S_j$ receives at least $1$ in-arc from $M_j$ (and each $v \in M_j$ sends $\lfloor d/(2m+1) \rfloor$ or $\lceil d/(2m+1) \rceil$ arcs to $S_j$).
   - **$Y \to S_j$:** $d m = |Y|$ arcs ($1$ out-arc per $y \in Y$), supplying the remaining $\ge m$ in-arcs to every $s \in S_j$.
   - **$M_j \to Y$:** Remaining $d(2m+1) - d = 2 d m = 2 |Y|$ out-arcs of $M_j$, distributed so every $y \in Y$ receives **exact 2** in-arcs from $M_j$.
   - **$S_j \to C_j$:** Complete ($(d - m) \times d$). Uses all $d$ out-arcs per $s \in S_j$; gives $d - m$ in-arcs per $c \in C_j$.
   - **$Y \to C_j$:** $d m = |Y|$ arcs ($1$ out-arc per $y \in Y$, $m$ in-arcs per $c \in C_j$).
   - **$C_j \to A_j$:** Complete ($d \times d$). Uses all $d$ out-arcs per $c \in C_j$ and all $d$ in-arcs per $a \in A_j$.

**Exact Degree & Orientation Check:**
- $d^+(a) = (2m+1) + (d-2m-1) = d$, $d^-(a) = |C_j| = d$ for all $a \in A_j$.
- $d^+(v) = d$, $d^-(v) = |A_j| = d$ for all $v \in M_j$.
- $d^+(s) = |C_j| = d$, $d^-(s) = d$ for all $s \in S_j$.
- $d^+(c) = |A_j| = d$, $d^-(c) = (d - m) + m = d$ for all $c \in C_j$.
- $d^+(y) = (d - 2k) + 2k = d$, $d^-(y) = (d - 2k) + 2k = d$ for all $y \in Y$.
- The inter-block arcs are $A_j \to M_j$, $A_j \to S_j$, $M_j \to S_j$, $M_j \to Y$, $Y \to S_j$, $Y \to C_j$, $S_j \to C_j$, $C_j \to A_j$. No pair of blocks has arcs in both directions, so $D_{\mathrm{U-kill}}^{++(k)}(d, m)$ is **automatically oriented** (zero 2-cycles).

### 2.2 Proof of Collapse Across All Models (Theorem 3)

1. **2-In-Ball Sharpness:**
   - For every $v \in M_j$: $N^-_D(v) = A_j$ and $N^-_D(A_j) = C_j$, so $|N^{--}_D[v]| = 2d + 1 < K$.
   - For every $s \in S_j$ and $c \in C_j$: each has $\ge m$ in-neighbors in $Y$, whose $(d - 2k)$-regular in-neighborhoods in the circulant $Y$ cover $\Omega(n)$ vertices. For $a \in A_j$, $N^-_D(a) = C_j$ and $N^-_D(C_j) \supseteq Y$, so $|N^{--}_D[a]| \ge |Y| = (1 - o(1)) n$.
   - Thus $S_{2K}(D) = \bigcup_{j=0}^{k-1} M_j$ exclusively, and $B_{2K}(D) = Y \cup \bigcup_{j=0}^{k-1} (A_j \cup S_j \cup C_j)$.

2. **Defeats Lane 22 Theorem 1 ($|R^*| = 0$):**
   - Round 1 peels every $v \in \bigcup_j M_j$ (since $|N^{--}_D[v]| = 2d + 1 < K$) and deletes $N^+_D[\bigcup_j M_j] = Y \cup \bigcup_j (M_j \cup S_j)$ from $R$.
   - The remaining $R \subseteq \bigcup_j (A_j \cup C_j)$ has size $2kd < K$, so Round 2 peels the rest and $|R^*| = 0$.

3. **2-Step Collapse of Naive Iterated $U$-Only Repair (for EVERY QK oracle $\mathcal{Q}(D[U_t])$):**
   Define the set of assassin-triggered copies
   ```math
   J := \{j \in \{0, \dots, k-1\} : I_0 \cap (A_j \cup M_j \cup C_j) = \emptyset\}.
   ```
   - **Step 0:** For every $j \in J$, $N^{--}_D[M_j] = M_j \cup A_j \cup C_j$ is disjoint from $I_0$, so $M_j \subseteq U_0$. Meanwhile, w.h.p. $I_0 \cap Y$ 2-dominates $Y$, $S_j$, $C_j$, and $A_j$ (via $Y \to C_j \to A_j$), so $U_0 = \bigcup_{j \in J} M_j$ is an independent set and its **unique** QK is $Q_0 = \bigcup_{j \in J} M_j$. Since $J \neq \emptyset$:
     - $M_j \to Y$ covers 100% of $Y$, killing **100% of $I_0 \cap Y$**;
     - $M_j \to S_j$ covers 100% of $S_j$, killing **100% of $I_0 \cap S_j$** for all $j \in J$.
     - Hence $I_1 = \bigl(\bigcup_{j \in J} M_j\bigr) \cup I_1^{\mathrm{rem}}$ where $I_1^{\mathrm{rem}} \subseteq \bigcup_{\ell \notin J} (A_\ell \cup M_\ell \cup S_\ell \cup C_\ell)$.
   - **Step 1:** For every $j \in J$, $M_j$ is at distance 3 from $A_j$ ($M_j \to Y \to C_j \to A_j$ and $M_j \to S_j \to C_j \to A_j$), and no other copy has arcs into $A_j$, so $A_j \subseteq U_1$. Since $U_1 \cap (A_j \cup M_j \cup S_j \cup C_j) = A_j$ is independent, **every** $Q_1 \in \mathcal{Q}(D[U_1])$ contains $\bigcup_{j \in J} A_j$. Because $A_j \to M_j$ is complete, $Q_1$ kills **100% of $\bigcup_{j \in J} M_j$**.
   - **Termination at Step 2:** $I_2$ contains $A_{j^*}$ for $j^* \in J$, which 2-dominates $Y$ (via $A_{j^*} \to M_{j^*} \to Y$) and all of copy $j^*$ (via $A_{j^*} \to M_{j^*} \cup S_{j^*}$ and $A_{j^*} \to S_{j^*} \to C_{j^*}$). For $\ell \notin J$, $I_0 \cap (A_\ell \cup C_\ell)$ already 2-dominates copy $\ell$. Thus $U_2 = \emptyset$ and
     ```math
     |N^+_D[I_2]| \le k(3d + m + 1) + d \cdot \Bigl|I_0 \cap \bigcup_{\ell \notin J} M_\ell\Bigr|.
     ```
   - **Probability bounds across seeding models ($d = s^2$, $m = s$, $k = \lceil C \ln s \rceil$):**
     - **$I_0 \subseteq V$ (or $B_{2K}$) at rate $p = c/d$:** Each copy has $|A_j \cup M_j \cup C_j| = 2d + 2m + 1$, so $\Pr[j \in J] \ge (1 - c/d)^{2d + 2m + 1} = e^{-2c} - o(1)$, and $\Pr[I_0 \cap \bigcup M_\ell \neq \emptyset] \le O(km/d) = O(\frac{\ln s}{s}) = o(1)$. Thus with probability $1 - (1 - e^{-2c} + o(1))^k - o(1) = 1 - o(1)$, $|N^+_D[I_2]| \le k(3d + m + 1) = O(n^{2/3} \ln n)$. At $k = 1$, collapses to exact $(2 + o(1)) n^{2/3}$ with probability $\ge e^{-2c} - o(1)$ (and 100% deterministically if $I_0 \subseteq Y$).
     - **Random greedy MIS of $D[B_{2K}(D)]$:** $I_0 \cap \bigcup M_\ell = \emptyset$ identically. In each copy $j$, $A_j \to S_j \to C_j \to A_j$ is a near-complete blowup of $C_3$, and each $s \in S_j$ has only $\approx m$ in-neighbors in $Y$ (expected intersection with $I_0 \cap Y$ is $O(\frac{m \ln d}{d}) = o(1)$). Hence $S_j$ wins copy $j$ (blocking 100% of $C_j$ and $A_j$) with probability $\frac{1}{3} - o(1)$ independently across copies, so $\Pr[J \neq \emptyset] = 1 - (2/3 + o(1))^k = 1 - o(1)$, giving $|N^+_D[I_2]| \le k(3d + m + 1) = O(n^{2/3} \ln n)$.
     - **Random greedy MIS of $D$:** Same $S_j$-win event gives $\Pr[J \neq \emptyset] = 1 - (2/3 + o(1))^k = 1 - o(1)$, wiping out 100% of $I_0 \cap Y$. In $C_\ell$-winning copies, each $v \in M_\ell$ has $d - O(d/m)$ out-neighbors in $Y$ and survives into $I_0$ with probability $\approx (2d)^{-1/2} = \Theta(1/s)$, so $\mathbb{E}[|I_0 \cap \bigcup M_\ell|] = O(k m / \sqrt{d}) = O(\ln s)$, still capping total coverage at $O(d \ln n) = O(n^{2/3} \ln n)$.

4. **Defeats Monotone Shrinking (Variants C & D) & Reserve-Sample $U$-Only Repair:**
   - In Variant D, $Q^{(0)} = \bigcup_{j \in J} M_j$ wipes out $I_0 \cap Y$ and $I_0 \cap S_j$; then $Q^{(1)} = \bigcup_{j \in J} A_j \in \mathcal{Q}(D[W^{(1)}])$ has zero arcs to $I^{(1)} \subseteq \bigcup_{\ell \notin J} (A_\ell \cup C_\ell)$, terminating immediately with coverage $\le k(3d + m + 1) = O(n^{2/3} \ln n)$.
   - Any reserve sample $I_{\mathrm{res}} \subseteq Y$ is equally wiped out by $M_j \to Y$ (which covers 100% of $Y$).

---

## 3. Experimental Verification

### 3.1 Cycling & Medium-Scale Python Verification (`verify_u_only_repair.py`)
All assertions pass with zero failures:
- **Cycling:** $C_4$ ($n=4, d=1$) cycles with period 4; $C_7$ ($n=7, d=1$) cycles with period 7; exact $10$-regular oriented $C_4[E_{10}]$ ($n=40$) cycles with period 4.
- **2-In-Ball Sharpness on $D_{\mathrm{U-kill}}^{++(k)}(d, m)$:** Across $(d,m,k) = (32,8,4), (48,10,5), (64,12,6), (80,14,6)$, $\max |N^{--}_D[M]| = 2d + 1$ ($2.01d$–$2.03d$), while $\min |N^{--}_D[S]| \ge 0.83 |Y|$, $\min |N^{--}_D[C]| \ge 1.23 |Y|$, $\min |N^{--}_D[A]| \ge 1.13 |Y|$, $\min |N^{--}_D[Y]| \ge 1.47 |Y|$.
- **Theorem 1:** Collapses to $|R^*| = 0$ in 3 rounds on all four sizes ($K = 3d$).

### 3.2 Large-Scale C++ Verification (`verify_large_scaling.cpp`, up to $n = 48{,}510$)

| Config $(d, m, k)$ | $n$ | Gadget $/ n$ | $\lvert N^+[Q^*] \rvert / n$ | `p=0.5/d (V)` col. (avg) | `p=1.0/d (V)` col. (avg) | `p=1.0/d (Y)` col. (avg, steps) | `MIS(B_2K)` col. (avg) |
|---|---:|---:|---:|---|---|---|---|
| $(100, 40, 1)$ | 4,341 | 0.079 | 0.056 | 14/30 (0.177n) | 11/30 (0.293n) | **30/30** (0.056n, 2.0) | 1/30 (0.894n) |
| $(200, 80, 4)$ | 18,724 | 0.145 | 0.103 | 28/30 (0.108n) | 25/30 (0.148n) | **30/30** (0.103n, 2.0) | 0/30 (0.925n) |
| $(320, 120, 5)$ | 43,805 | 0.123 | 0.087 | **30/30** (0.082n) | 26/30 (0.125n) | **30/30** (0.087n, 2.0) | 3/30 (0.853n) |
| $(400, 100, 6)$ | 47,806 | 0.163 | 0.113 | **30/30** (0.107n) | **30/30** (0.103n) | **30/30** (0.113n, 2.0) | 22/30 (0.329n) |
| $(600, 50, 10)$ | 48,510 | 0.382 | 0.250 | — | **30/30** (0.248n) | — | **30/30** (0.255n) |

*(Every configuration verified exact $d$-regular, zero loops, zero 2-cycles, $Q^* = \bigcup A_j$ valid QK, and all returned $Q$ valid QKs. On $(400, 100, 6)$ and $(600, 50, 10)$, $m/d \le 0.25$ puts `MIS(B_2K)` firmly in the asymptotic collapse regime, reaching 30/30 = 100%.)*

---

## 4. Structural Takeaway: What Escapes $D_{\mathrm{U-kill}}^{++(k)}$?

Why did Iterated $U$-Only Repair fail on $D_{\mathrm{U-kill}}^{++(k)}$ even though $Q_{\mathrm{big}} = M_0 \cup C_0 \cup \bigcup_{j \ge 1} A_j$ achieves $|N^+_D[Q_{\mathrm{big}}]| = (1 - o(1)) n$?

At Step 1, $I_1$ contains the assassin $M_0$ (which already covers **all of $Y$**), and the uncovered set is $U_1 = A_0$. Because $A_0 \to M_0$ is complete, **any** repair that restricts itself to picking vertices inside $U_1 = A_0$ is forced to kill $M_0$. The **only** way to preserve $M_0$'s $\Omega(n)$ coverage is to dominate $U_1 = A_0$ from **outside $U_1$** — specifically from $C_0 \subseteq N^-_D(U_1) \setminus N^\pm_D[M_0]$, which is **already 2-dominated by $M_0$** (via $M_0 \to Y \to C_0$) and therefore invisible to $U_1$.

This pinpoints the next natural mechanism to test against the $\alpha = 2/3$ barrier: **Non-Local / In-Neighbor-Cover Repair** (when an intermediate independent set $I_1$ has $|N^+_D[I_1]| = \Omega(n)$ and $U_1$ kills $I_1$, attempt to dominate $U_1$ using vertices in $N^-_D(U_1) \setminus N^\pm_D[I_1]$, i.e., **pre-domination of $U_1$ from outside $U_1$**).

---

## 5. Reproducible Checks

- `python3 scratch/sqk-lane-u-only-repair/verify_u_only_repair.py`
- `g++ -O3 -std=c++17 scratch/sqk-lane-u-only-repair/verify_large_scaling.cpp -o /tmp/verify_large_scaling && /tmp/verify_large_scaling`
