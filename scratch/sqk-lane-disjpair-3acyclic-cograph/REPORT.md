# SQK Lane 129: Disjoint-Pair `StrongSim(C)` Refutation, 3-OKP / 3-Acyclic Two-Disjoint-QK Theorem, and Complete-Join / Depth >= 3 Cograph Analysis

## Executive Summary

Building on Lane 124's (`sc_1c850ee6d8a2c1cf1d90251752b6b94b9053914d437b18f3f163c83b31df4c8d`) audited Universal Hereditary SCC Reduction (Lane 122 Theorem A) and Disjoint-Pair `StrongSim(C)` proposal, Lane 129 delivers:

1. **Sharp Unconditional Refutation of Universal Disjoint-Pair `StrongSim(C)` on Strongly Connected Digraphs (Target 1 — BOTH Digons & Oriented, AND 3-Acyclic!):**
   - **Theorem 1A (Digon SC Refutation, $n = 14$):** $P_7^{\leftrightarrow}$ is a 14-vertex **strongly connected**, **3-acyclic**, $\Delta^- = \Delta^+ = 4$ digraph with 57 quasi-kernels and **zero disjoint quasi-kernel pairs** ($\beta_{\mathrm{DP}}(P_7^{\leftrightarrow}) = 0$), while $\beta_{\mathrm{strong}}(P_7^{\leftrightarrow}) = 4/7$.
   - **Theorem 1B (Oriented SC Refutation, $n = 15$):** $P_7^{\mathrm{ori}}$ is a 15-vertex **oriented (digon-free)**, **strongly connected**, **3-acyclic** digraph with 56 quasi-kernels and **zero disjoint quasi-kernel pairs** ($\beta_{\mathrm{DP}}(P_7^{\mathrm{ori}}) = 0$), while $\beta_{\mathrm{strong}}(P_7^{\mathrm{ori}}) = 4/7$.
   - **Corollary 1C (Arbitrary Complete-Join Refutation, $n = 15$):** $P_7^{\leftrightarrow} \bowtie \{x\}$ (with $x \to 0$ and all other vertices $\to x$) is a 15-vertex strongly connected complete join with 57 quasi-kernels and **zero disjoint quasi-kernel pairs** ($\beta_{\mathrm{DP}} = 0$).
   - **Finite Boundary (not proof):** 106,394 exact-LP SA evaluations on general SC digraphs ($n = 4 \dots 11$, oriented & digons) found **0 failures** ($\min \beta_{\mathrm{DP}} = 1/2$), explaining why Lane 124's $n \le 10$ SA did not hit the $n = 14, 15$ barriers.

2. **New Unconditional Theorem for 3-OKP / 3-Acyclic Digraphs + $\Delta^- \le 3$ Frontier (Target 2):**
   - **Theorem 2 (Case-1 3-OKP / 3-Acyclic Two Disjoint Quasi-Kernels, arbitrary digons & sinks):** Every finite loopless source-free digraph $D = A_1 \sqcup A_2 \sqcup A_3$ with $D[A_1], D[A_2], D[A_3]$ all out-kernel-perfect (OKP), $H := D[A_1 \sqcup A_2]$ source-free, and $A_3 \subseteq N^+_D(H)$ admits **two disjoint quasi-kernels** $(Q_1^*, Q_2^{**})$ (constructible in $O(n^2)$ for 3-acyclic), hence $|Q| \le \lfloor n/2 \rfloor$. This strictly generalizes Lane 109 Theorem 1 from independent $I$ to arbitrary OKP / acyclic $A_3$. Verified on 50,000/50,000 C++17 instances (digons, sinks, non-independent $A_3$) and 400/400 exact Python instances.
   - **Sharp Refutations of Partition-Locked 3-Acyclic Families:** Fixed-partition 6-permutation LP fails on $P_7$ (exact upper bound $1/3 < 1/2$); the 3-Part Kernel-Plus-2-OKP Lift family fails on 328/1,500 random SC 3-acyclic digraphs (min value $0$).
   - **SC $\Delta^- \le 3$ Empirical Frontier (not proof):** Because $P_7$ is 3-in-regular, $P_7$ cannot embed as a proper induced subdigraph of any SC $\Delta^- \le 3$ digraph, blocking both $P_7^{\leftrightarrow}$ ($\Delta^- = 4$) and $P_7^{\mathrm{ori}}$ ($\Delta^- = 7$). Across 40,000+ SA evaluations on SC $\Delta^- \le 3$ ($n = 4 \dots 12$, oriented & digons), **0 failures** occurred for Disjoint-Pair `StrongSim`, and across 10,000 random + 34,627 SA evaluations ($n = 4 \dots 13$), **100%** of tested SC $\Delta^- \le 3$ digraphs other than $P_7$ admitted a **2-Disjoint-QK $N^+$-Cover** (even though non-2-OKP oriented SC $\Delta^- \le 3$ digraphs exist at $n = 8$).

3. **New Complete-Join / Out-Kernel `StrongSim` Theorems & Sharp Depth-3 Cograph Obstruction (Target 3):**
   - **Theorem 3 (Complete-Join $U_2$-Lifting Lemma, arbitrary digons & orientations):** For any complete join $C = V_1 \bowtie V_2$ and any $Q_1 \in \mathcal{Q}(D_1)$ with $S_1 = N^+_{D_1}[Q_1]$ and $U_2 = V_2 \setminus N^+_C(S_1)$, either $U_2 = \emptyset$ and $Q_1 \in \mathcal{Q}(C)$, or $U_2 \neq \emptyset$ and every $Q_2 \in \mathcal{Q}(C[U_2])$ satisfies $Q_2 \in \mathcal{Q}(C)$ and $S_1 \subseteq N^+_C(Q_2)$. Verified on 8,868/8,868 C++17 and 317/317 Python checks.
   - **Theorem 4 (Out-Kernel + Disjoint-QK `StrongSim` Theorem, 2 lines):** Any digraph $C$ with an out-kernel $K$ ($N^+_C[K] = V(C)$) and at least one disjoint QK $Q_2 \in \mathcal{Q}(C)$ satisfies `StrongSim(C)` via $\lambda = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$. Combined with Lane 122 Theorem A, this closes `StrongSim(D)` and arbitrary-sink Full Integral SQK for all source-free digraphs whose non-trivial SCCs each admit an out-kernel and a disjoint QK (including any complete join $V_1 \bowtie V_2$ with an out-kernel $K \subseteq V_1$ and $\mathcal{Q}_2 \neq \emptyset$).
   - **Sharp Depth-3 Cograph Obstruction ($C_7^{\mathrm{canon}}$, $n = 7$):** Even when using the canonical co-component decomposition $C = H_1 \bowtie \dots \bowtie H_k$ and including all $U$-lifted QKs $\mathcal{L}_{\mathrm{canon}}(C)$, `StrongSim` fails on the 7-vertex oriented depth-3 SC cograph $C_7^{\mathrm{canon}}$ ($\beta_{\mathcal{L}_{\mathrm{canon}}} = 2/5 < 1/2$, exact dual $w = (0,0,0,0,0,1,1)$, $c = (0,0,2,0,1,0,0)$), while full `StrongSim` holds with $\beta_{\mathrm{strong}} = 2/3$ via the pairwise-disjoint triple $\{\{0,1\}, \{2,3\}, \{4,5\}\}$ (where $\{4,5\}$ is a 2-path QK using $4 \to 1 \to 2$).
   - **SC Cograph Finite Evidence (not proof):** 0/3,039 Disjoint-Pair `StrongSim` failures on SC cographs ($n = 5 \dots 11$), and 2,905/2,905 cross-side Disjoint-Pair passes whenever both sides of the join contain a QK of $C$ (0 SA failures).

---

## Section 1: Target 1 — Sharp Refutation of Universal Disjoint-Pair `StrongSim(C)` on Strongly Connected Digraphs

Let $P_7$ be the Paley tournament on $\mathbb{Z}_7 = \{0, 1, 2, 3, 4, 5, 6\}$ with arc $u \to v \iff (v - u) \bmod 7 \in \{1, 2, 4\}$. Recall that $P_7$ is a doubly regular tournament: every vertex $u$ has $d^+_{P_7}(u) = d^-_{P_7}(u) = 3$, and every pair of distinct vertices $u_1, u_2 \in \mathbb{Z}_7$ has a unique common in-neighbor $w \in N^-_{P_7}(u_1) \cap N^-_{P_7}(u_2)$.

### Theorem 1A (Digon Strongly Connected 3-Acyclic Refutation, $n = 14$)
Define $P_7^{\leftrightarrow}$ on $V = \{0, \dots, 6\} \sqcup \{z_0, \dots, z_6\}$ ($z_i := 7 + i$) by taking $P_7$ on $\{0, \dots, 6\}$ and adding the digon $i \leftrightarrow z_i$ for each $i \in \mathbb{Z}_7$. Then:
1. $P_7^{\leftrightarrow}$ is strongly connected, 3-acyclic, and has $\Delta^- = \Delta^+ = 4$.
2. $P_7^{\leftrightarrow}$ has 57 quasi-kernels and **zero disjoint quasi-kernel pairs**, so $\beta_{\mathrm{DP}}(P_7^{\leftrightarrow}) = 0$.
3. $\beta_{\mathrm{strong}}(P_7^{\leftrightarrow}) = 4/7 > 1/2$.

**Proof.**
1. Since $P_7$ is strongly connected and each $z_i$ has a digon $i \leftrightarrow z_i$, $P_7^{\leftrightarrow}$ is strongly connected, and $\Delta^- = \Delta^+ = 3 + 1 = 4$. The partition
   $$A_0 = \{0, 1, 2, z_6\},\qquad A_1 = \{3, 4, 5, z_0, z_1, z_2\},\qquad A_2 = \{6, z_3, z_4, z_5\}$$
   has each $P_7^{\leftrightarrow}[A_j]$ acyclic (each $A_j \cap P_7$ is a transitive tournament or singleton, and no $z_i$ shares a part with $i$), so $\vec{\chi}(P_7^{\leftrightarrow}) \le 3$.
2. Let $Q \in \mathcal{Q}(P_7^{\leftrightarrow})$. Since $P_7$ is a tournament, $|Q \cap P_7| \le 1$.
   - *Case 1: $Q \cap P_7 = \emptyset$.* Then $Q \subseteq Z := \{z_0, \dots, z_6\}$. For each $i \in \mathbb{Z}_7$, the only in-neighbor of $z_i$ is $i$, and the only in-neighbor of $i$ in $Z$ is $z_i$. Hence $i \in N^+(Q) \iff z_i \in Q$, so $Q$ 2-dominates $z_i$ only if $z_i \in Q$. Thus $Q = Z$ is the unique QK in Case 1.
   - *Case 2: $Q \cap P_7 = \{u\}$.* Independence forces $z_u \notin Q$. For every $w \in N^-_{P_7}(u)$, the unique in-neighbor of $z_w$ is $w$, and $w \notin N^+_{P_7}[u]$; since $Q \cap P_7 = \{u\}$, no vertex of $Q$ has an arc to $w$ unless $z_w \in Q$. Thus $z_w$ is 2-dominated by $Q$ only if $z_w \in Q$. Therefore
     $$Q \supseteq Q_u := \{u\} \cup \{z_w : w \in N^-_{P_7}(u)\}.$$
     (Conversely, $Q_u \cup S$ is a valid QK for any $S \subseteq \{z_v : v \in N^+_{P_7}(u)\}$, giving $7 \cdot 2^3 = 56$ QKs in Case 2 and $1 + 56 = 57$ total.)
   - Now let $Q_1, Q_2 \in \mathcal{Q}(P_7^{\leftrightarrow})$. If either is $Z$, it intersects every QK since every Case-2 QK contains 3 vertices of $Z$. If $Q_1 \cap P_7 = \{u_1\}$ and $Q_2 \cap P_7 = \{u_2\}$ with $u_1 \neq u_2$, then by double regularity of $P_7$ there exists $w \in N^-_{P_7}(u_1) \cap N^-_{P_7}(u_2)$, whence $z_w \in Q_1 \cap Q_2 \neq \emptyset$. Thus $\mathcal{P}_{\mathrm{disj}}(P_7^{\leftrightarrow}) = \emptyset$ and $\beta_{\mathrm{DP}}(P_7^{\leftrightarrow}) = 0$.
3. Placing weight $1/7$ on each of the 7 minimal QKs $Q_u$ ($u \in \mathbb{Z}_7$) gives $\Pr[v \in N^+[Q]] \ge 4/7$ and $\Pr[v \notin Q] \ge 4/7$ for all $v \in V$. Conversely, setting $w_v = c_v = 0$ for $v \in P_7$ and $w_{z_i} = c_{z_i} = 1$ for $z_i \in Z$ ($\sum (w + c) = 14$) yields $w(N^+[Q]) + c(V \setminus Q) = 7$ for $Q = Z$ and $4 + k + (4 - k) = 8$ for any Case-2 QK with $k \in \{0, 1, 2, 3\}$ extra leaves, proving $\beta_{\mathrm{strong}}(P_7^{\leftrightarrow}) \le 8/14 = 4/7$. $\blacksquare$

### Theorem 1B (Oriented Strongly Connected 3-Acyclic Refutation, $n = 15$)
Define $P_7^{\mathrm{ori}}$ on $V = \{0, \dots, 6\} \sqcup \{z_0, \dots, z_6\} \sqcup \{x\}$ ($x := 14$) by taking $P_7$ on $\{0, \dots, 6\}$, adding arcs $i \to z_i$ and $z_i \to x$ for all $i \in \mathbb{Z}_7$, and adding the single back-arc $x \to 0$. Then:
1. $P_7^{\mathrm{ori}}$ is **oriented** (digon-free), **strongly connected**, and **3-acyclic**.
2. $P_7^{\mathrm{ori}}$ has 56 quasi-kernels and **zero disjoint quasi-kernel pairs**, so $\beta_{\mathrm{DP}}(P_7^{\mathrm{ori}}) = 0$.
3. $\beta_{\mathrm{strong}}(P_7^{\mathrm{ori}}) = 4/7 > 1/2$.

**Proof.**
1. Orientation and strong connectivity are immediate ($i \to z_i \to x \to 0$ and $P_7$ is strongly connected). The partition
   $$B_0 = \{0, 1, 2, z_6\},\qquad B_1 = \{3, 4, 5, x\},\qquad B_2 = \{6, z_0, z_1, z_2, z_3, z_4, z_5\}$$
   is 3-acyclic (no arcs connect $x$ to $\{3,4,5\}$, $z_6$ to $\{0,1,2\}$, or $6$ to $\{z_0, \dots, z_5\}$).
2. Let $Q \in \mathcal{Q}(P_7^{\mathrm{ori}})$.
   - If $x \in Q$, then independence forbids $0 \in Q$ and $Z \cap Q = \emptyset$. Since $|Q \cap P_7| \le 1$, either $Q = \{x\}$ (which fails to 2-dominate $z_1, \dots, z_6$) or $Q = \{x, u\}$ for some $u \in P_7 \setminus \{0\}$. In the latter case, $N^+[Q] \cap P_7 = \{0\} \cup N^+_{P_7}[u]$ has size at most $5$, leaving at least two vertices $w \in N^-_{P_7}(u) \setminus \{0\}$ outside $N^+[Q]$; since $w$ is the unique in-neighbor of $z_w$ and $z_w \notin Q$, $z_w$ is not 2-dominated by $Q$. Hence $x \notin Q$.
   - If $Q \cap P_7 = \emptyset$, then $Q \subseteq Z$; since $N^+(Q) \cap P_7 = \emptyset$, no vertex of $P_7 \setminus \{0\}$ is 2-dominated by $Q$ (the only 2-path from $Z$ to $P_7$ is $z_i \to x \to 0$). Contradiction.
   - Therefore every $Q \in \mathcal{Q}(P_7^{\mathrm{ori}})$ has $Q \cap P_7 = \{u\}$ for a unique $u \in \mathbb{Z}_7$ and $x \notin Q$. As in Theorem 1A, every $w \in N^-_{P_7}(u)$ has $w \notin N^+[Q]$, forcing $z_w \in Q$, so $Q \supseteq Q_u = \{u\} \cup \{z_w : w \in N^-_{P_7}(u)\}$ (giving $7 \cdot 2^3 = 56$ QKs). By double regularity of $P_7$, any two QKs intersect in some $z_w$ (or $u$). Thus $\mathcal{P}_{\mathrm{disj}}(P_7^{\mathrm{ori}}) = \emptyset$ and $\beta_{\mathrm{DP}}(P_7^{\mathrm{ori}}) = 0$.
3. The same primal distribution ($\frac{1}{7}\sum_{u=0}^6 \delta_{Q_u}$) and dual certificate ($w_v = c_v = \mathbf{1}_{v \in Z}$) prove $\beta_{\mathrm{strong}}(P_7^{\mathrm{ori}}) = 4/7$. $\blacksquare$

### Corollary 1C (Arbitrary Complete-Join Refutation, $n = 15$)
Form $P_7^{\leftrightarrow} \bowtie \{x\}$ on $15$ vertices by adding vertex $x = 14$ with $x \to 0$ and $v \to x$ for all $v \in \{1, \dots, 13\}$. Then $P_7^{\leftrightarrow} \bowtie \{x\}$ is a strongly connected complete join in which $\{x\}$ fails to 2-dominate $z_3, z_5, z_6$ (hence $\mathcal{Q}_2 = \emptyset$), and its QK family is identical to $\mathcal{Q}(P_7^{\leftrightarrow})$ (57 QKs, 0 disjoint pairs, $\beta_{\mathrm{DP}} = 0$). $\blacksquare$

---

## Section 2: Target 2 — Unconditional Case-1 3-OKP / 3-Acyclic Two Disjoint Quasi-Kernels & $\Delta^- \le 3$ Frontier

### Theorem 2 (Unconditional Case-1 3-OKP / 3-Acyclic Two Disjoint Quasi-Kernels)
Let $D = (V, E)$ be any finite loopless source-free digraph (arbitrary digons and arbitrary sinks allowed) admitting a partition
$$V(D) = A_1 \sqcup A_2 \sqcup A_3$$
such that:
1. $D[A_1]$, $D[A_2]$, and $D[A_3]$ are all out-kernel-perfect (OKP) — in particular, any 3-acyclic partition;
2. $H := D[A_1 \sqcup A_2]$ is source-free; and
3. every vertex of $A_3$ has at least one in-neighbor in $H$ (i.e., $A_3 \subseteq N^+_D(H)$).

Then $D$ admits two disjoint quasi-kernels $Q_1^*, Q_2^{**} \in \mathcal{Q}(D)$ ($Q_1^* \cap Q_2^{**} = \emptyset$), and hence an integral small quasi-kernel of size $|Q| \le \lfloor |V(D)| / 2 \rfloor$. (When $A_3 = I$ is independent, condition (3) holds automatically from source-freeness of $D$, so Theorem 2 strictly generalizes Lane 109 Theorem 1.)

**Proof.**
**Step 1 (OKP-Shift inside $H$).** Set
$$X := A_2 \setminus N^+_H(A_1), \qquad \tilde{A}_1 := A_1 \cup X, \qquad \tilde{A}_2 := A_2 \setminus X.$$
Since there are no arcs from $A_1$ to $X$, $\tilde{A}_1$ is OKP: for any $S \subseteq \tilde{A}_1$, choosing $K_X = \mathrm{OK}(D[S \cap X])$ and $K_1 = \mathrm{OK}(D[(S \cap A_1) \setminus N^+_D(K_X)])$ yields an out-kernel $K_X \cup K_1$ of $D[S]$. Clearly $\tilde{A}_2 \subseteq A_2$ is OKP, and by definition $\tilde{A}_2 \subseteq N^+_H(A_1) \subseteq N^+_H(\tilde{A}_1)$. Define
$$U := \tilde{A}_1 \setminus N^+_H(\tilde{A}_2).$$

**Step 2 (Construct $Q_1^*$).** Since $D[A_3]$, $D[\tilde{A}_1]$, and $D[\tilde{A}_2]$ are OKP, define sequentially:
$$R_1^{\mathrm{set}} := A_3 \setminus N^+_D(U \cup \tilde{A}_2), \qquad R_1 := \mathrm{OK}(D[R_1^{\mathrm{set}}]),$$
$$K_U^* := \mathrm{OK}\big(D[U \setminus N^+_D(R_1)]\big), \qquad K_2^* := \mathrm{OK}\big(D[\tilde{A}_2 \setminus N^+_D(R_1 \cup K_U^*)]\big),$$
$$Q_1^* := R_1 \cup K_U^* \cup K_2^*.$$
- *Independence of $Q_1^*$:* Each of $R_1, K_U^*, K_2^*$ is independent. There are no arcs from $U \cup \tilde{A}_2$ to $R_1$ (by definition of $R_1^{\mathrm{set}}$), no arcs from $R_1$ to $K_U^*$, no arcs from $R_1 \cup K_U^*$ to $K_2^*$, and no arcs from $\tilde{A}_2$ to $U$ (by definition of $U$). Thus $Q_1^*$ is independent.
- *2-Domination by $Q_1^*$:* By construction, $Q_1^*$ **1-dominates** $R_1^{\mathrm{set}} \cup U \cup \tilde{A}_2$. Every vertex in $\tilde{A}_1 \setminus U$ has an in-neighbor in $\tilde{A}_2 \subseteq N^+_D[Q_1^*]$, and every vertex in $A_3 \setminus R_1^{\mathrm{set}}$ has an in-neighbor in $U \cup \tilde{A}_2 \subseteq N^+_D[Q_1^*]$. Hence $Q_1^* \in \mathcal{Q}(D)$.

**Step 3 (Construct $Q_2^{**}$).** Set
$$B_1 := \tilde{A}_1 \setminus K_U^*, \qquad Y_0 := \tilde{A}_2 \setminus N^+_H(B_1).$$
Since $\tilde{A}_2 \subseteq N^+_H(\tilde{A}_1)$, every $y \in Y_0$ has an in-neighbor in $\tilde{A}_1 \setminus B_1 = K_U^*$, so $Y_0 \subseteq N^+_H(K_U^*)$; by definition of $K_2^*$, this gives $Y_0 \cap K_2^* = \emptyset$. Now define sequentially:
$$R_2^{\mathrm{set}} := (A_3 \setminus R_1) \setminus N^+_D(Y_0 \cup B_1), \qquad R_2^{**} := \mathrm{OK}(D[R_2^{\mathrm{set}}]),$$
$$K_{Y_0}^{**} := \mathrm{OK}\big(D[Y_0 \setminus N^+_D(R_2^{**})]\big), \qquad K_{B_1}^{**} := \mathrm{OK}\big(D[B_1 \setminus N^+_D(R_2^{**} \cup K_{Y_0}^{**})]\big),$$
$$Q_2^{**} := R_2^{**} \cup K_{Y_0}^{**} \cup K_{B_1}^{**}.$$
- *Disjointness:* $R_2^{**} \subseteq A_3 \setminus R_1$, $K_{Y_0}^{**} \subseteq Y_0 \subseteq \tilde{A}_2 \setminus K_2^*$, and $K_{B_1}^{**} \subseteq B_1 = \tilde{A}_1 \setminus K_U^*$; since $A_3, \tilde{A}_2, \tilde{A}_1$ are pairwise disjoint, $Q_1^* \cap Q_2^{**} = \emptyset$.
- *Independence of $Q_2^{**}$:* Each of $R_2^{**}, K_{Y_0}^{**}, K_{B_1}^{**}$ is independent. There are no arcs from $Y_0 \cup B_1$ to $R_2^{**}$, no arcs from $R_2^{**}$ to $K_{Y_0}^{**}$, no arcs from $R_2^{**} \cup K_{Y_0}^{**}$ to $K_{B_1}^{**}$, and no arcs from $B_1$ to $Y_0$ (by definition of $Y_0$). Thus $Q_2^{**}$ is independent.
- *2-Domination by $Q_2^{**}$:* By construction, $Q_2^{**}$ **1-dominates** $R_2^{\mathrm{set}} \cup Y_0 \cup B_1$. Check all remaining vertices:
  1. Every $v \in \tilde{A}_2 \setminus Y_0$ has an in-neighbor in $B_1 \subseteq N^+_D[Q_2^{**}]$, hence is 2-dominated.
  2. Every $v \in K_U^* \subseteq U = \tilde{A}_1 \setminus N^+_H(\tilde{A}_2)$ has no in-neighbor in $\tilde{A}_2$ and no in-neighbor in $K_U^*$ (independent). Since $H$ is source-free, $v$ has an in-neighbor in $\tilde{A}_1 \setminus K_U^* = B_1 \subseteq N^+_D[Q_2^{**}]$, hence is 2-dominated.
  3. Every $v \in (A_3 \setminus R_1) \setminus R_2^{\mathrm{set}}$ has an in-neighbor in $Y_0 \cup B_1 \subseteq N^+_D[Q_2^{**}]$, hence is 2-dominated.
  4. Every $v \in R_1 \subseteq R_1^{\mathrm{set}} = A_3 \setminus N^+_D(U \cup \tilde{A}_2)$ has no in-neighbor in $U \cup \tilde{A}_2$. By hypothesis (3), $v$ has an in-neighbor in $V(H) = \tilde{A}_1 \sqcup \tilde{A}_2$, which must therefore lie in $\tilde{A}_1 \setminus U \subseteq \tilde{A}_1 \setminus K_U^* = B_1 \subseteq N^+_D[Q_2^{**}]$! Hence $v$ is 2-dominated.

Thus $Q_1^*, Q_2^{**} \in \mathcal{Q}(D)$ are disjoint, and $\min(|Q_1^*|, |Q_2^{**}|) \le \lfloor |V(D)|/2 \rfloor$. $\blacksquare$

### Sharp Refutations of Partition-Locked 3-Acyclic `StrongSim` Families & $\Delta^- \le 3$ Evidence
- **6-Permutation LP on $P_7$:** For the 3-acyclic partition $A_0 = \{0,1,2\}, A_1 = \{3,4,5\}, A_2 = \{6\}$ of $P_7$, the 6 canonical out-kernel QKs collapse to the 3 singletons $\{0\}, \{3\}, \{6\}$. Under $w = (0, 0, 1, 0, 0, 1, 1)$ (on $\{2, 5, 6\}$) and $c = 0$, each of $\{0\}, \{3\}, \{6\}$ covers at most 1 of $\{2, 5, 6\}$, proving $\beta_{6\text{-perm}}(P_7) \le 1/3 < 1/2$.
- **3-Part Kernel-Plus-2-OKP Lift:** Testing $\bigcup_{i=1}^3 \{Q' \cup (K_i \setminus N^+_C(Q')) : Q' \in \mathcal{Q}(C - N^+_C[K_i])\}$ on 1,500 random SC 3-acyclic digraphs ($n = 5 \dots 10$) yielded **328 failures** (min value $0$).
- **SC $\Delta^- \le 3$ Frontier (Finite Search, not proof):**
  - 40,000+ SA evaluations on SC $\Delta^- \le 3$ ($n = 4 \dots 12$, oriented & digons): **0 failures** for Disjoint-Pair `StrongSim(C)` ($\min \beta_{\mathrm{DP}} = 1/2$).
  - 10,000 random + 34,627 SA evaluations on SC $\Delta^- \le 3$ ($n = 4 \dots 13$, oriented & digons): **0 failures** for **2-Disjoint-QK $N^+$-Cover** (other than $P_7$), even though non-2-OKP oriented SC $\Delta^- \le 3$ digraphs exist at $n = 8$.

---

## Section 3: Target 3 — Complete-Join Lifting, Out-Kernel `StrongSim`, and Depth >= 3 Cographs

### Theorem 3 (Complete-Join $U_2$-Lifting Lemma)
Let $C = V_1 \bowtie V_2$ be any complete join of two nonempty digraphs $D_1 = C[V_1]$ and $D_2 = C[V_2]$ (arbitrary orientations and digons). For any $Q_1 \in \mathcal{Q}(D_1)$, let
$$S_1 := N^+_{D_1}[Q_1] \subseteq V_1, \qquad B_2 := N^+_C(S_1) \cap V_2, \qquad U_2 := V_2 \setminus B_2.$$
1. If $U_2 = \emptyset$, then $Q_1 \in \mathcal{Q}(C)$.
2. If $U_2 \neq \emptyset$, then for every $Q_2 \in \mathcal{Q}(C[U_2])$, we have $Q_2 \in \mathcal{Q}(C)$ and $S_1 \subseteq N^+_C(Q_2)$.

**Proof.**
1. If $U_2 = \emptyset$, then $V_2 = B_2 = N^+_C(S_1) \cap V_2$, so every vertex of $V_2$ has an in-neighbor in $S_1 = N^+_{D_1}[Q_1]$ and is 2-dominated by $Q_1$; since $Q_1 \in \mathcal{Q}(D_1)$ is independent and 2-dominates $V_1$, $Q_1 \in \mathcal{Q}(C)$.
2. Suppose $U_2 \neq \emptyset$ and $Q_2 \in \mathcal{Q}(C[U_2])$. Clearly $Q_2 \neq \emptyset$ is independent in $C$ and 2-dominates $U_2$. For any $v \in U_2$ and $x \in S_1$, there is no arc $x \to v$ (since $v \notin B_2 = N^+_C(S_1) \cap V_2$); because $C = V_1 \bowtie V_2$ is a complete join, we must have $v \to x$. Hence every vertex of $Q_2$ 1-dominates all of $S_1$, giving $S_1 \subseteq N^+_C(Q_2)$. Consequently:
   - every $y \in V_1 \setminus S_1$ has an in-neighbor in $S_1$ (since $Q_1 \in \mathcal{Q}(D_1)$), so $Q_2$ 2-dominates $V_1$;
   - every $z \in B_2 = N^+_C(S_1) \cap V_2$ has an in-neighbor in $S_1$, so $Q_2$ 2-dominates $B_2$.
   Thus $Q_2 \in \mathcal{Q}(C)$. $\blacksquare$

### Theorem 4 (Out-Kernel + Disjoint-QK `StrongSim` Theorem)
Let $C$ be any finite loopless digraph admitting an out-kernel $K \in \mathcal{Q}(C)$ ($N^+_C[K] = V(C)$) and at least one quasi-kernel $Q_2 \in \mathcal{Q}(C)$ with $K \cap Q_2 = \emptyset$. Then $C$ unconditionally satisfies `StrongSim(C)` via $\lambda := \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$.

**Proof.** For every $v \in V(C)$: (i) since $N^+_C[K] = V(C)$, $\Pr_\lambda[v \in N^+_C[Q]] \ge \frac{1}{2} \mathbf{1}_{v \in N^+_C[K]} = \frac{1}{2}$; (ii) since $K \cap Q_2 = \emptyset$, $v$ belongs to at most one of $K, Q_2$, so $\Pr_\lambda[v \in Q] \le \frac{1}{2}$. $\blacksquare$

**Corollary 4A:** Combined with Lane 122 Theorem A, every source-free digraph whose non-trivial SCCs each admit an out-kernel and a disjoint QK (in particular, any complete join $V_1 \bowtie V_2$ having an out-kernel $K \subseteq V_1$ and $\mathcal{Q}_2 \neq \emptyset$) satisfies `StrongSim(D)` and arbitrary-sink Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$. $\blacksquare$

### Sharp Depth-3 SC Cograph Obstruction ($C_7^{\mathrm{canon}}$, $n = 7$)
Let $C_7^{\mathrm{canon}}$ be the 7-vertex oriented depth-3 SC cograph with canonical co-components $H_1 = \{0, 1\}$ (independent) and $H_2 = \{2\} \sqcup \{3, 4, 5, 6\}$, and arc set:
$$\{(0,3), (0,5), (1,2), (1,5), (1,6), (2,0), (3,1), (3,4), (3,6), (4,0), (4,1), (5,3), (6,0), (6,5)\}.$$
- The canonical co-component $U$-lifted family $\mathcal{L}_{\mathrm{canon}}(C_7^{\mathrm{canon}})$ consists of the 5 QKs $\{\{2,3\}, \{2,4,5\}, \{2,4,6\}, \{2,5\}, \{4\}\}$.
- Under exact `Fraction` dual weights $w = (0, 0, 0, 0, 0, 1, 1)$ and $c = (0, 0, 2, 0, 1, 0, 0)$ ($\sum (w + c) = 5$), every $Q \in \mathcal{L}_{\mathrm{canon}}$ satisfies $w(N^+[Q]) + c(V \setminus Q) \le 2$, proving $\beta_{\mathcal{L}_{\mathrm{canon}}}(C_7^{\mathrm{canon}}) = 2/5 < 1/2$.
- Yet full `StrongSim` holds with $\beta_{\mathrm{strong}}(C_7^{\mathrm{canon}}) = 2/3$ via $\frac{1}{3}\delta_{\{0,1\}} + \frac{1}{3}\delta_{\{2,3\}} + \frac{1}{3}\delta_{\{4,5\}}$, where $\{4, 5\}$ is a 2-path QK of $C_7^{\mathrm{canon}}$ (not a QK of $H_2$, nor $U$-lifted from $H_1$, using $4 \to 1 \to 2$).
- **Finite Cograph Evidence (not proof):** 0/3,039 SC cographs ($n = 5 \dots 11$) failed Disjoint-Pair `StrongSim`, and 2,905/2,905 passed cross-side Disjoint-Pair `StrongSim` whenever $\mathcal{Q}_1, \mathcal{Q}_2 \neq \emptyset$ (0 SA failures).

---

## Section 4: Verification Artifacts

All artifacts reside strictly under `scratch/sqk-lane-disjpair-3acyclic-cograph/` (zero tracked repository file modifications):
- `verify_all.py`: Exact integer/`Fraction` verification of all 4 suites (exit code 0).
- `sa_disjpair_sc.cpp`: 106,394-eval SA + $P_7^+$ back-arc tests for Target 1.
- `probe_target1_2.cpp`: Oriented $P_7$-gadget discovery ($P_7^{\mathrm{ori}}$), 40,000+ SA on SC $\Delta^- \le 3$, and 6-perm LP on $P_7$.
- `probe_cograph_d3.cpp`, `probe_cograph_struct.cpp`, `probe_cograph_and_3acyc.cpp`, `probe_cograph_and_3acyc_lifts.cpp`, `probe_cograph_and_d3_deep.cpp`, `probe_d3_2okp_and_3acyc.cpp`, `probe_d3_2cover_and_cograph.cpp`, `probe_lifted_join.cpp`, `probe_canon_cograph_and_d3.cpp`, `probe_ha_sa.cpp`, `probe_indep_join.cpp`, `test_3okp_thm.cpp`, `stress_thm2_and_extract_c7.cpp`: C++17 search, stress-test, and witness extraction sources.
