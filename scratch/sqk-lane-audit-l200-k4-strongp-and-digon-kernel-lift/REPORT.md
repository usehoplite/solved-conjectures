# SQK Lane 202: Independent Audit of Lane 200, Resolution of $|K| = 4$ Strong $P$, and Generalized Digon+1-Triangle $\mathrm{JSS}$ Lift

## Executive Summary

| Target | Result | Verdict / Status |
| :--- | :--- | :--- |
| **1.1** Lane 200 Generalized Digon-Kernel JSS Lift | Theorem **TRUE**, with **2 Precision Catches** (missing explicit $D - K$ source-free hypothesis; $\theta_k = \max(0, \frac{1/2 - r_k}{q_k})$ can exceed $1$ or divide by $0$ when $\lvert N^-(k) \rvert \ge 2$). Repaired via $\theta_k = 0$ if $q_k = 0$, else $\min(1, \frac{1/2 - r_k}{q_k})$. | **TRUE (Repaired)** — 150/150 exact `Fraction` lifts |
| **1.2** Lane 200 $\mathrm{DMK}(H)$ $\|K\| = 7$ Threshold, 4v Classification, & $n=8, 12$ KS Witnesses | $\Delta^+(H) \ge n - 3 \implies \text{Weak-2-IS-Cover}(H)$ airtight; exhaustive $n \le 6$ C++17 certification reproduced (17,829,888 digraphs, 0 fails); 4v classification (214 kernel-less = 208 pure-$C_3$ + 6 $S_4^*$; 470 non-1-OKP) & $n=8, 12$ KS witnesses verified. | **100% AIRTIGHT** |
| **2.1** Universal $\|K\| = 4$ Strong $P$ | **REFUTED** (exact minimum kernel size for Strong $P$ failure is **$|K| = 4$**, sharpening $\mathrm{DMK}(P_7)$ at $|K| = 7$!). Exact irredundant witnesses: $D_{14}$ ($n=14$, gen, 56 QKs, 0 SP) & $D_{18}^{\text{ori,SC}}$ ($n=18$, **oriented, SC**, 79 QKs, 0 SP). Both satisfy $\mathrm{JSS}$ constructively! | **REFUTED** (Exact threshold $|K| = 4$) |
| **2.2** Pairwise-Disjoint $\|K\| = 4$ Dichotomy | **Proved $(m-1)$-Extension Obstruction & 3-Kernel Extension Theorem** $\implies$ **Complete Closure of Subcase B2** (when no vertex of any $A_j$ forms a complete one-way 3-cycle with two other blocks, sealing all $\lvert A_i \rvert = 1$ / $S_4^*$ configs via 3+1 Pure Kernel-Splitting). **Refuted Subcase B1** (with 3-block cycle): $D_{10}^{\text{disj,ori}}$ refutes pairwise-disjoint KS (0 KS pairs); $D_{17}^{\text{disj,ori}}$ refutes pairwise-disjoint Strong $P$ (0 SP pairs; JSS holds). | **B2 PROVED / B1 REFUTED** |
| **3.1–3.2** Generalized Digon + 1-Triangle JSS Lift & Minimal CE Elimination | **NEW Theorem**: $\mathrm{JSS}(D-K) \implies \mathrm{JSS}(D)$ whenever $K$ is independent, $D-K$ is source-free, and for each $k \in K$, $B_k := N^+_D(k) \setminus N^-_D(k)$ satisfies $\lvert B_k \rvert \le 1$ and $B_k \subseteq N^-_{D-K}(N^-_D(k))$ (sharp at $\lvert B_k \rvert = 2$). Eliminates all fully-reciprocated vertices and oriented $d^+(k)=1$ triangle vertices (with $D-k$ source-free) from minimal $\mathrm{JSS}$ counterexamples! | **PROVED** — 150/150 exact `Fraction` lifts |

---

## Conventions & Definitions

- All digraphs $D = (V, A)$ are finite and loopless; digons ($u \leftrightarrow v$) and sinks ($d^+(v) = 0$) are permitted unless stated otherwise.
- $N^+_D(v) = \{u : v \to u\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, $N^-_D(v) = \{u : u \to v\}$, $N^{++}_D[Q] = Q \cup N^+_D(Q) \cup N^+_D(N^+_D(Q))$.
- **Source-free**: $N^-_D(v) \neq \emptyset$ for all $v \in V$.
- **Out-kernel**: an independent set $K \subseteq V$ with $N^+_D[K] = V$. **Irredundant out-kernel**: no proper subset of $K$ is an out-kernel.
- **Quasi-kernel (QK)**: an independent set $Q \subseteq V$ with $N^{++}_D[Q] = V$; $\mathcal{QK}(D)$ denotes the family of all QKs of $D$.
- **Strong $P(D)$**: $\exists Q_1, Q_2 \in \mathcal{QK}(D)$ with $Q_1 \cap Q_2 = \emptyset$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$.
- **$\mathrm{JSS}(D)$ ($\mathrm{JointStrongSim}(D)$)**: $\exists$ probability distribution $\mu$ on $\mathcal{QK}(D)$ such that for every $v \in V(D)$, $\Pr_{Q \sim \mu}[v \in Q] \le 1/2$ and $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$.
- **Pure Kernel-Splitting** (with respect to out-kernel $K$): $\exists Q_1, Q_2 \in \mathcal{QK}(D)$ with $(Q_1 \cap K) \cap (Q_2 \cap K) = \emptyset$ and $(Q_1 \cap K) \cup (Q_2 \cap K) = K$. By the General Kernel-Splitting Lemma, Pure Kernel-Splitting $\implies$ Strong $P(D) \implies \mathrm{JSS}(D)$.
- Bitmask encoding: `adj[u]` has bit `v` set iff $u \to v$.

---

## Target 1: Independent Audit of Lane 200 (`sc_a551d39285b20306af6fb702b689d0a855da498277990d3eebb0b890057cbf8b`)

### 1.1 Generalized Digon-Kernel JSS Lift Theorem — **TRUE with 2 Precision Catches (Repaired)**

**Lane 200 Claim:** For any finite loopless source-free digraph $D$ with an independent set $K$ satisfying $N^+_D(k) \subseteq N^-_D(k)$ for all $k \in K$, $\mathrm{JSS}(D - K) \implies \mathrm{JSS}(D)$ via $\theta_k = \max(0, \frac{1/2 - r_k}{q_k}) \in [0, 1]$.

**Audit Findings:**
1. **Precision Catch #1 (Explicit $D - K$ Source-Free Hypothesis):** Even when $D$ is source-free and $N^+_D(k) \subseteq N^-_D(k)$ for all $k \in K$, $D - K$ need **not** be source-free: any $u \in V \setminus K$ with $N^-_D(u) \subseteq K$ becomes a source in $D - K$ (witnesses: the 2-vertex digon $K_2$ with $K = \{1\}$; and the 5-vertex digraph `[2, 5, 9, 16, 4]` with $K = \{0\}$, where $N^+(0) = \{1\} \subseteq N^-(0) = \{1, 2\}$ and $1$ is a source of $D - 0$). Because any source $s$ belongs to every QK with probability $1 > 1/2$, $\mathrm{JSS}(D - K)$ is false whenever $D - K$ has a source. Thus the implication $\mathrm{JSS}(D - K) \implies \mathrm{JSS}(D)$ is vacuously true there, but inductive application **requires** $D - K$ to be source-free as an explicit hypothesis.
2. **Precision Catch #2 (Formula Bug in $\theta_k$ for $\lvert N^-_D(k) \rvert \ge 2$):** Let $D' = D - K$ and $\mu'$ be a $\mathrm{JSS}(D')$ distribution. For $k \in K$ with $A_k := N^-_D(k) \subseteq V(D')$, partition $\mathcal{QK}(D')$ into:
   - $E_0(k): Q' \cap A_k \neq \emptyset$ (probability $p_k$),
   - $E_1(k): Q' \cap A_k = \emptyset$ and $N^+_{D'}(Q') \cap A_k \neq \emptyset$ (probability $q_k$),
   - $E_2(k): N^+_{D'}[Q'] \cap A_k = \emptyset$ (probability $r_k$).
   Picking any $a \in A_k \neq \emptyset$, $r_k \le \Pr_{\mu'}[a \notin N^+_{D'}[Q']] \le 1/2$, so $\frac{1/2 - r_k}{q_k} \ge 0$ always (making $\max(0, \cdot)$ redundant). However, when $\lvert A_k \rvert \ge 2$, we can have **$p_k > 1/2$**, forcing $r_k + q_k = 1 - p_k < 1/2$:
   - **Exceeds $1$:** On $D' = C_3$ ($0 \to 1 \to 2 \to 0$) with $\mu' = (1/3, 1/3, 1/3)$ and $A_k = \{0, 1\}$, $N^+(k) = \{0\}$, we get $p_k = 2/3, q_k = 1/3, r_k = 0$, so Lane 200's formula yields $\frac{1/2 - 0}{1/3} = \mathbf{3/2 > 1} \notin [0, 1]$.
   - **Division by zero:** On $D' = C_3$ with $A_k = \{0, 1, 2\}$, $N^+(k) = \emptyset$ (a sink), we get $p_k = 1, q_k = 0, r_k = 0$, so $\frac{1/2 - r_k}{q_k}$ divides by $0$.
3. **Exact Repair:** Set
```math
\theta_k := \begin{cases} 0 & \text{if } q_k = 0, \\ \min\!\left(1,\ \dfrac{1/2 - r_k}{q_k}\right) & \text{if } q_k > 0. \end{cases}
```
   Since $r_k \le 1/2$, $\theta_k \in [0, 1]$ always. When $q_k = 0$, $p_k + r_k = 1 \ge 1/2$, so $\Pr[k \in Q] = r_k \le 1/2$ and $\Pr[k \in N^+_D[Q]] = p_k + r_k = 1 \ge 1/2$. When $q_k > 0$, $\Pr[k \in Q] = r_k + \min(q_k, 1/2 - r_k) = \min(r_k + q_k, 1/2) \le 1/2$ and $\Pr[k \in N^+_D[Q]] = p_k + \min(r_k + q_k, 1/2) = \min(1, p_k + 1/2) \ge 1/2$. All edge cases (sinks in $K$, overlapping $A_k$, multiple $Q' \cap A_k$ intersections, non-SC $D'$) hold unconditionally. Verified on **150/150** exact `Fraction` lifts in `verify_all.py` Suite 1 (including 65 sinks, 155 vertices with $p_k > 1/2$, 145 with $q_k = 0$, and 80 non-SC bases).

### 1.2 Exact $\mathrm{DMK}(H)$ Threshold ($|K| = 7$), 4-Vertex Classification, & KS Witnesses — **100% AIRTIGHT**

1. **$\Delta^+(H) \ge n - 3 \implies \text{Weak-2-IS-Cover}(H)$:** Let $v \in V(H)$ have $d^+_H(v) \ge n - 3$, and set $R := V(H) \setminus N^+_H[v]$, so $\lvert R \rvert \le 2$. Take $I_1 = \{v\}$. If $R = \emptyset$, take $I_2 = \emptyset$; if $R = \{x\}$, take $I_2 = \{x\}$; if $R = \{x, y\}$, take $I_2 = \{x, y\}$ if $x, y$ are non-adjacent, $I_2 = \{x\}$ if $x \to y$, or $I_2 = \{y\}$ if $y \to x$. In all cases (arbitrary digons, sinks, sources, disconnected $H$), $I_1, I_2$ are disjoint independent sets with $N^+_H[I_1] \cup N^+_H[I_2] = V(H)$.
2. **Exhaustive $n \le 6$ Certification (`exh_dmk_n6.cpp`):** Independently compiled and run in 0.96s:
   - $n = 4$ (all $4{,}096$): $214$ kernel-less, **0** Weak-2-IS-Cover failures.
   - $n = 5$ (all $1{,}048{,}576$): $66{,}892$ kernel-less, **0** Weak-2-IS-Cover failures.
   - $n = 6$, $\Delta^+ \le 2$ (all $16{,}777{,}216$): $1{,}670{,}502$ kernel-less, **0** Weak-2-IS-Cover failures.
   - $n = 7$: $\mathrm{DMK}(P_7)$ has $57$ QKs and **0** Strong $P$ pairs. Thus $|K| = 7$ is the exact minimum kernel size for $\mathrm{DMK}(H)$ to refute Strong $P$.
3. **4-Vertex Classification:** Across all $4{,}096$ labeled loopless 4-vertex digraphs, exactly **214** are kernel-less (**208** containing an induced pure $C_3$ and **6** labeled copies of $S_4^* = C_4 \cup \{0 \leftrightarrow 2, 1 \leftrightarrow 3\}$). (Precision note: **470** are non-1-OKP, comprising the 214 kernel-less digraphs plus 256 kernel-bearing digraphs containing an induced pure $C_3$.)
4. **Lane 200 $|K| = 4$ KS Refutation Witnesses:** Independently verified in `verify_all.py` Suite 2:
   - $n = 8$ general `[16, 32, 64, 128, 41, 202, 28, 8]`: source-free, irredundant $|K| = 4$, 13 QKs, 0 KS pairs, 12 SP pairs.
   - $n = 12$ oriented `[160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]`: source-free, oriented, irredundant $|K| = 4$, 11 QKs, 0 KS pairs, 11 SP pairs.

---

## Target 2: Resolution of Universal $|K| = 4$ Strong $P$ & Pairwise-Disjoint Dichotomy

Let $D$ be a finite loopless source-free digraph with out-kernel $K = \{k_1, k_2, k_3, k_4\}$ and $A_i = N^-_D(k_i) \subseteq V \setminus K$ ($A_i \neq \emptyset$). If any QK $Q$ avoids $K$, then $(K, Q)$ is a Strong $P$ pair; thus assume **($\star$) no QK of $D$ is disjoint from $K$**. By Kernel-Perfect Chvátal–Lovász (KP-CL), no transversal $H \subseteq V \setminus K$ hitting all four $A_i$'s can be 1-OKP.

### 2.1 Case A (Overlapping $A_i$): Overlap Star Theorem & **Refutation of Universal $|K| = 4$ Strong $P$**

**Theorem 2.1 (Overlap Graph Star Dichotomy).** *Under ($\star$), define the overlap graph $G_{\text{ov}}$ on $\{1, 2, 3, 4\}$ with edge $ij$ iff $A_i \cap A_j \neq \emptyset$. If $G_{\text{ov}}$ has at least one edge, then $G_{\text{ov}}$ must be a star $K_{1, r}$ ($r \in \{1, 2, 3\}$) with a unique hub $k_1$, no triple overlap exists, and for any $B_2 := A_1 \cap A_2 \neq \emptyset$, the blocks $B_2, A_3, A_4$ form a complete one-way 3-cycle $B_2 \Rightarrow A_3 \Rightarrow A_4 \Rightarrow B_2$ (up to swapping $k_3, k_4$).*

*Proof.* If $a \in A_i \cap A_j \cap A_\ell$, then $\{a, a_m\}$ ($a_m \in A_m$) hits all four $A$'s and has size $\le 2$ (1-OKP), contradicting ($\star$). If $a \in A_i \cap A_j$ and $b \in A_\ell \cap A_m$ (a matching of size 2 in $G_{\text{ov}}$), then $\{a, b\}$ hits all four $A$'s and has size $\le 2$ (1-OKP), contradicting ($\star$). The only nonempty 4-vertex graphs without a matching of size 2 are stars $K_{1, r}$ ($r \in \{1, 2, 3\}$) and the triangle $K_3 + K_1$. Suppose $K_3 + K_1$ occurs: $x \in A_1 \cap A_2$, $y \in A_2 \cap A_3$, $z \in A_1 \cap A_3$, $a_4 \in A_4$ (4 distinct vertices). Each of $\{x, y, a_4\}$, $\{x, z, a_4\}$, $\{y, z, a_4\}$ hits all four $A$'s and must induce a pure $C_3$. WLOG $x \to y \to a_4 \to x$; then $a_4 \to x$ forces $a_4 \to x \to z \to a_4$, giving both $y \to a_4$ and $z \to a_4$, so $\{y, z, a_4\}$ cannot be a pure $C_3$, contradiction. Thus $G_{\text{ov}} \cong K_{1, r}$. For $B_2 = A_1 \cap A_2 \neq \emptyset$, every triple $(b, a_3, a_4) \in B_2 \times A_3 \times A_4$ hits all four $A$'s and induces a pure $C_3$, which by the Uniform Cyclic Direction Lemma forces a single cyclic orientation $B_2 \Rightarrow A_3 \Rightarrow A_4 \Rightarrow B_2$. $\square$

**Why Strong $P$ Fails at $|K| = 4$ (Exact Global Minimum Kernel Size = 4):**
In Case A, the overlap hub $k_1$ can have $A_1 \supseteq A_2 \cup A_3 \cup A_4$, preventing $k_1$ from belonging to **any** QK other than $K$ itself. Consequently, any Strong $P$ pair $(Q_1, Q_2)$ must have $k_1 \notin Q_1 \cup Q_2$, forcing $Q_1 \cap P_1$ and $Q_2 \cap P_1$ to form a Weak-2-IS-Cover of the hub's private out-neighborhood $P_1 := N^+_D(k_1) \setminus N^+_D[K \setminus \{k_1\}]$. Placing the Paley tournament $P_7$ inside $P_1$ destroys Strong $P$ while preserving $\mathrm{JSS}$:

- **Witness $D_{14}$ ($n = 14$, general, source-free, irredundant $|K| = 4$):**
  - $K = \{0, 1, 2, 3\}$; digons $1 \leftrightarrow 4, 2 \leftrightarrow 5, 3 \leftrightarrow 6$; pure $C_3$ $4 \to 5 \to 6 \to 4$; $\{4, 5, 6\} \to 0$; $0 \to \{7, \dots, 13\}$ where $\{7, \dots, 13\}$ induces $P_7$.
  - Exact check (`verify_all.py` Suite 3): **56 QKs, 0 Strong $P$ pairs** (only QK containing $0$ is $K$; 0 QKs avoid $K$).
  - **Exact $\mathrm{JSS}(D_{14})$ certificate:** Uniform ($1/21$ each) over the 21 QKs $\{3, 4, p\}, \{1, 5, p\}, \{2, 6, p\}$ ($p \in \{7, \dots, 13\}$) yields $\max_v \Pr[v \in Q] = 1/3 \le 1/2$ and $\min_v \Pr[v \in N^+[Q]] = 4/7 \ge 1/2$.
- **Witness $D_{18}^{\text{ori,SC}}$ ($n = 18$, ORIENTED, STRONGLY CONNECTED, source-free, irredundant $|K| = 4$):**
  - Delete sink $9$ from Lane 200's $n = 12$ oriented witness (yielding 11 vertices $0..10$), attach $P_7$ on $\{11, \dots, 17\}$ with $0 \to \{11, \dots, 17\}$, and add the single bridge arc $11 \to 10$ for strong connectivity.
  - Exact check (`verify_all.py` Suite 3): oriented, strongly connected, source-free, irredundant $|K| = 4$, **79 QKs, 0 Strong $P$ pairs**.
  - **Exact $\mathrm{JSS}(D_{18}^{\text{ori,SC}})$ certificate:** Uniform ($1/14$ each) over $\{1, 2, 4, p\}$ and $\{3, 6, p\}$ ($p \in \{11, \dots, 17\}$) yields $\max_v \Pr[v \in Q] = 1/2$ and $\min_v \Pr[v \in N^+[Q]] = 1/2$.

Combined with Lane 197's Universal $|K| \le 3$ Strong $P$ Theorem, this proves that **$|K| = 4$ is the EXACT minimum kernel size** for Strong $P$ counterexamples (even among strongly connected oriented digraphs), sharpening $\mathrm{DMK}(P_7)$ from $|K| = 7$ down to $|K| = 4$.

### 2.2 Case B (Pairwise-Disjoint $A_1, A_2, A_3, A_4$): Subcase B2 Closure & Refutation of Subcase B1

**Lemma 2.2 ($(m-1)$-Extension Obstruction Lemma).** *Let $K = \{k_1, \dots, k_m\}$ be an out-kernel of source-free $D$ with pairwise-disjoint $A_i = N^-_D(k_i)$. Fix $i$ and set $S = K \setminus \{k_i\}$. If NO QK $Q$ of $D$ satisfies $Q \cap K = S$, then:*
1. *$A_i \subseteq N^+_D(S)$, and*
2. *there exists $u_i \in \bigcup_{j \neq i} A_j$ such that $u_i \notin N^{++}_D[S]$ (in particular, $N^-_D(u_i) \cap K = \{k_i\}$ and $N^-_D(u_i) \cap N^+_D(S) = \emptyset$).*

*Proof.* If some $a_i \in A_i \setminus N^+_D(S)$, then since $A_i$ is disjoint from $\bigcup_{j \neq i} A_j$, $Q := S \cup \{a_i\}$ is independent and $N^{++}_D[Q] \supseteq N^+_D[S] \cup N^+_D[k_i] = V(D)$ (as $a_i \to k_i$), so $Q$ is a QK with $Q \cap K = S$. Thus $A_i \subseteq N^+_D(S)$, whence $k_i \in N^{++}_D[S]$. Let $U := V(D) \setminus N^{++}_D[S]$. Every $u \in U$ satisfies $u \notin N^+_D[S]$ and $u \neq k_i$, so $N^-_D(u) \cap K = \{k_i\}$ and $u \notin A_i$. If $U \cap \bigcup_{j \neq i} A_j = \emptyset$, then $U$ is completely non-adjacent to $S$, so for any QK $Q_U$ of $D[U]$ (by Chvátal–Lovász), $S \cup Q_U$ is a QK of $D$ with $(S \cup Q_U) \cap K = S$. Hence some $u_i \in U \cap \bigcup_{j \neq i} A_j$ must exist. $\square$

**Theorem 2.3 (3-Kernel Extension & Subcase B2 Closure).** *Let $D$ be source-free with out-kernel $K = \{k_1, k_2, k_3, k_4\}$, pairwise-disjoint $A_1, A_2, A_3, A_4$, and ($\star$).*
1. *If NO QK $Q_{-i}$ with $Q_{-i} \cap K = K \setminus \{k_i\}$ exists for any $i \in \{1, 2, 3, 4\}$, then up to relabeling $K$, there exists a vertex $u_1 \in A_2$ forming a complete one-way 3-cycle $\{u_1\} \Rightarrow A_3 \Rightarrow A_4 \Rightarrow \{u_1\}$ (or reverse) with all of $A_3 \times A_4$.*
2. *Consequently, whenever no vertex $v \in A_j$ forms a complete one-way 3-cycle with two other blocks $A_\ell, A_m$ (in particular, all $\lvert A_i \rvert = 1$ Subcase B2 configurations, including all $S_4^*$ instances), $D$ admits a Pure 3+1 Kernel-Splitting pair $(Q_{-i}, Q^{(i)})$, hence Strong $P(D)$ and $\mathrm{JSS}(D)$.*

*Proof.* (1) Suppose no $Q_{-i}$ exists for any $i \in \{1, 2, 3, 4\}$. By Lemma 2.2, for each $i$ we get $A_i \subseteq N^+_D(K \setminus \{k_i\})$ and $u_i \in A_{f(i)}$ ($f(i) \neq i$) with $N^-_D(u_i) \cap K = \{k_i\}$ and $u_i \notin N^{++}_D[K \setminus \{k_i\}]$. Since $N^-_D(u_i) \cap K = \{k_i\}$, $u_1, u_2, u_3, u_4$ are distinct, and for all $r \neq s$, $u_r \in N^+_D(k_r) \subseteq N^+_D(K \setminus \{k_s\})$ implies $u_r \not\to u_s$. Thus $\{u_1, u_2, u_3, u_4\}$ is an **independent set of size 4**. Let $I = \{f(1), f(2), f(3), f(4)\}$; since $f(i) \neq i$, $\lvert I \rvert \ge 2$.
- **$\lvert I \rvert = 4$:** $\{u_1, u_2, u_3, u_4\}$ is an edgeless 4-transversal (1-OKP), contradicting ($\star$).
- **$\lvert I \rvert = 3$:** Picking $a_m \in A_m$ for the missing block $m \notin I$ yields a 4-transversal with an independent set of size 3, which cannot be $S_4^*$ or contain a pure $C_3$, hence 1-OKP, contradicting ($\star$).
- **$\lvert I \rvert = 2$ (WLOG $I = \{1, 2\}$, so $u_1 \in A_2$, $u_2 \in A_1$, $u_3, u_4 \in A_1 \cup A_2$):** Pick any $a_3 \in A_3, a_4 \in A_4$. Note $a_3 \not\to u_3$ and $a_4 \not\to u_4$ (as $A_3 \subseteq N^+_D(K \setminus \{k_3\})$ and $A_4 \subseteq N^+_D(K \setminus \{k_4\})$).
  - *Balanced split ($u_3 \in A_1, u_4 \in A_2$):* Any transversal $\{x, y, a_3, a_4\}$ with $x \in \{u_2, u_3\}, y \in \{u_1, u_4\}$ has $x, y$ non-adjacent, so at least one of $\{x, a_3, a_4\}$ or $\{y, a_3, a_4\}$ must be a pure $C_3$. If $\{u_3, a_3, a_4\}$ is a pure $C_3$, $a_3 \not\to u_3$ forces $u_3 \to a_3 \to a_4 \to u_3$ (one-way $a_3 \to a_4$); if $\{u_4, a_3, a_4\}$ is a pure $C_3$, $a_4 \not\to u_4$ forces $u_4 \to a_4 \to a_3 \to u_4$ (one-way $a_4 \to a_3$). Thus at most one of $\{u_3, a_3, a_4\}$ and $\{u_4, a_3, a_4\}$ is a pure $C_3$.
    - If neither is a pure $C_3$: $\{u_3, u_4, a_3, a_4\}$ is 1-OKP, contradiction.
    - If $\{u_3, a_3, a_4\}$ is $u_3 \to a_3 \to a_4 \to u_3$ and $\{u_4, a_3, a_4\}$ is not: $a_4 \to u_3 \implies N^-_D(a_4) \cap K = \{k_3\} \implies a_4 \not\to u_2$. Since $a_3 \to a_4$ (one-way) and $a_4 \not\to u_2$, $\{u_2, a_3, a_4\}$ is not a pure $C_3$, so $\{u_2, u_4, a_3, a_4\}$ is 1-OKP, contradiction.
    - If $\{u_4, a_3, a_4\}$ is $u_4 \to a_4 \to a_3 \to u_4$ and $\{u_3, a_3, a_4\}$ is not: symmetrically, $a_3 \to u_4 \implies N^-_D(a_3) \cap K = \{k_4\} \implies a_3 \not\to u_1$, so $\{u_3, u_1, a_3, a_4\}$ is 1-OKP, contradiction.
  - *Unbalanced split (WLOG $u_3, u_4 \in A_1$):* As above, $\{u_3, a_3, a_4\}$ and $\{u_4, a_3, a_4\}$ cannot both be pure $C_3$'s (opposite directions on $a_3, a_4$). Picking the one that is not a pure $C_3$ together with $u_1 \in A_2$ forces $\{u_1, a_3, a_4\}$ to be a pure $C_3$ for **every** $(a_3, a_4) \in A_3 \times A_4$; by the Uniform Cyclic Direction Lemma, $\{u_1\} \Rightarrow A_3 \Rightarrow A_4 \Rightarrow \{u_1\}$ (or reverse).

(2) Under the hypothesis of (2), (1) gives some $Q_{-i}$ with $Q_{-i} \cap K = K \setminus \{k_i\}$, and no three blocks form a complete one-way 3-cycle, so KP-CL on a non-$C_3$ 3-transversal in $\prod_{j \neq i} A_j$ yields $Q^{(i)}$ with $Q^{(i)} \cap K = \{k_i\}$. Then $(Q_{-i}, Q^{(i)})$ is a Pure 3+1 Kernel-Splitting pair. Verified on **300/300** $S_4^*$ pairwise-disjoint no-$K$-QK digraphs in `verify_all.py` Suite 3. $\square$

**Refutation of Subcase B1 (Pairwise-Disjoint $A_i$ WITH a 3-Block One-Way Cycle):**
Applying Lemma 2.2 to block $Q_{-0}, Q_{-1}, Q_{-2}$ simultaneously on $A_0 \Rightarrow A_1 \Rightarrow A_2 \Rightarrow A_0$ yields two exact **oriented, pairwise-disjoint $A_i$, irredundant $|K| = 4$** counterexamples:
- **Witness $D_{10}^{\text{disj,ori}}$** (`[128, 320, 528, 96, 33, 66, 20, 8, 8, 8]`, $n = 10$): oriented, source-free, pairwise-disjoint $A_0 = \{4\}, A_1 = \{5\}, A_2 = \{6\}, A_3 = \{7, 8, 9\}$, irredundant $|K| = 4$, **12 QKs, 0 Pure Kernel-Splitting pairs**, 10 Strong $P$ pairs! (Refutes the pairwise-disjoint KS conjecture that survived 4.58M SA trials in Lane 200, and beats Lane 200's $n = 12$ oriented KS witness!)
- **Witness $D_{17}^{\text{disj,ori}}$** ($D_{10}^{\text{disj,ori}}$ + $P_7$ on $\{10, \dots, 16\}$ as private out-neighbors of $k_3 = 3$, $n = 17$): oriented, source-free, pairwise-disjoint $A_i$, irredundant $|K| = 4$, **87 QKs, 0 Strong $P$ pairs**! (Refutes Strong $P$ even for oriented pairwise-disjoint $|K| = 4$!) Yet $\mathrm{JSS}(D_{17}^{\text{disj,ori}})$ holds constructively ($\max_v \Pr[v \in Q] = 1/2$, $\min_v \Pr[v \in N^+[Q]] = 1/2$).

---

## Target 3: Generalized Digon + 1-Triangle Independent-Set $\mathrm{JSS}$ Lift

### 3.1 Main Lifting Theorem

**Theorem 3.1 (Generalized Digon + 1-Triangle Independent-Set $\mathrm{JSS}$ Lift).** *Let $D$ be a finite loopless source-free digraph and $K \subseteq V(D)$ an independent set such that $D' := D - K$ is source-free. For each $k \in K$, let $A_k := N^-_D(k) \subseteq V(D')$ and $B_k := N^+_D(k) \setminus N^-_D(k) \subseteq V(D')$ (the one-way out-neighbors of $k$). Suppose that for every $k \in K$:*
```math
\lvert B_k \rvert \le 1 \qquad \text{and} \qquad B_k \subseteq N^-_{D'}(A_k)
```
*(equivalently, every out-arc of $k$ is a digon except at most one one-way out-arc $k \to b_k$ closing a directed 3-cycle $k \to b_k \to a_k \to k$ with some $a_k \in A_k$). Then $\mathrm{JSS}(D - K) \implies \mathrm{JSS}(D)$.*

*Proof.* Let $\mu'$ be a $\mathrm{JSS}(D')$ distribution on $\mathcal{QK}(D')$. For each $k \in K$, partition $\mathcal{QK}(D')$ into four disjoint events:
1. $E_0(k): Q' \cap A_k \neq \emptyset$ (probability $p_k$): set $k \notin Q$; $k \in N^+_D(Q') \subseteq N^+_D[Q]$.
2. $E_{\text{block}}(k): Q' \cap A_k = \emptyset$ and $Q' \cap B_k \neq \emptyset$ (probability $b_k$): set $k \notin Q$. Because $B_k \subseteq N^-_{D'}(A_k)$, $Q' \cap B_k \neq \emptyset \implies N^+_{D'}(Q') \cap A_k \neq \emptyset$, so $k \in N^{++}_D[Q'] \subseteq N^{++}_D[Q]$ is already 2-reached!
3. $E_1^{\text{free}}(k): Q' \cap (A_k \cup B_k) = \emptyset$ and $N^+_{D'}(Q') \cap A_k \neq \emptyset$ (probability $q_k^{\text{free}}$): $k$ is non-adjacent to $Q'$ and already 2-reached; include $k \in Q$ with probability $\theta_k \in [0, 1]$.
4. $E_2(k): N^+_{D'}[Q'] \cap A_k = \emptyset$ (probability $r_k$): because $B_k \subseteq N^-_{D'}(A_k)$, $E_2(k)$ implies $Q' \cap B_k = \emptyset$, so $k$ is non-adjacent to $Q'$; include $k \in Q$ with probability $1$.

Since $K$ is independent, every realized $Q = Q' \cup S$ ($S \subseteq K$) is an independent QK of $D$. For $v \in V(D')$, $\Pr[v \in Q] = \Pr_{\mu'}[v \in Q'] \le 1/2$ and $\Pr[v \in N^+_D[Q]] \ge \Pr_{\mu'}[v \in N^+_{D'}[Q']] \ge 1/2$. For $k \in K$, we have $p_k + b_k + q_k^{\text{free}} + r_k = 1$, $r_k \le 1 - \Pr_{\mu'}[a \in N^+_{D'}[Q']] \le 1/2$ (for any $a \in A_k \neq \emptyset$), and **since $\lvert B_k \rvert \le 1$**:
```math
b_k \le \Pr_{\mu'}[Q' \cap B_k \neq \emptyset] \le \frac{1}{2}.
```
Set $\theta_k := 0$ if $q_k^{\text{free}} = 0$, else $\theta_k := \min\!\left(1,\ \frac{1/2 - r_k}{q_k^{\text{free}}}\right) \in [0, 1]$. Then:
- $\Pr[k \in Q] = r_k + \theta_k q_k^{\text{free}} = \min(r_k + q_k^{\text{free}}, 1/2) \le 1/2$, and
- $\Pr[k \in N^+_D[Q]] = p_k + r_k + \theta_k q_k^{\text{free}} = \min(p_k + r_k + q_k^{\text{free}}, p_k + 1/2) = \min(1 - b_k, p_k + 1/2) \ge 1/2$.
Thus $\mu$ certifies $\mathrm{JSS}(D)$. $\square$

**Sharpness at $\lvert B_k \rvert = 2$:** On $D' = C_3 \cup \{0 \to 2\}$ with $\mu' = (1/3, 1/3, 1/3)$ on $\{0\}, \{1\}, \{2\}$, $A_k = \{2\}$, $B_k = \{0, 1\} \subseteq N^-_{D'}(2)$ gives $b_k = 2/3 > 1/2$, so $\max_{\theta_k} \Pr[k \in N^+_D[Q]] = 1 - b_k = 1/3 < 1/2$.

Verified constructively in exact `Fraction` arithmetic on **150/150** digraphs in `verify_all.py` Suite 4 (50 purely oriented with $d^+(k) = 1$ triangle vertices + 100 mixed digon+triangle).

### 3.2 Minimal $\mathrm{JSS}$ Counterexample Elimination Corollaries

Setting $K = \{k\}$ in Theorem 3.1 immediately yields two non-modular structural eliminations for minimal $\mathrm{JSS}$ counterexamples:
1. **Fully-Reciprocated Vertex Elimination:** No minimal counterexample $D$ to $\mathrm{JSS}$ can contain a vertex $k$ with $N^+_D(k) \subseteq N^-_D(k)$ such that $D - k$ is source-free. Equivalently, every fully-reciprocated vertex $k$ in a minimal $\mathrm{JSS}$ counterexample must have a private digon neighbor $u$ with $N^-_D(u) = \{k\}$ and $u \to k$. In particular, if $\delta^-(D) \ge 2$, **no** fully-reciprocated vertex can exist in $D$.
2. **Oriented $d^+(k) = 1$ Triangle-Vertex Elimination:** No minimal oriented $\mathrm{JSS}$ counterexample $D$ can contain a vertex $k$ with $d^+_D(k) \le 1$, $D - k$ source-free, and $N^+_D(k) \subseteq N^-_D(N^-_D(k))$ (i.e., $k$ is either a sink or has unique out-neighbor $b$ on a directed 3-cycle $k \to b \to a \to k$).

---

## Verification Artifacts

- `verify_all.py`: Self-contained exact integer/`Fraction` verification of all 4 suites (exit 0).
- `exh_dmk_n6.cpp`: Exhaustive C++17 verifier for $n = 4, 5$ (all) and $n = 6$ ($\Delta^+ \le 2$, $16{,}777{,}216$ digraphs) Weak-2-IS-Cover.
