# SQK Lane 191: Independent Audit of Lane 186, General $\mathrm{HDLottery}$ Theory & Refutations, and Kernel-Bearing Digraphs

## Executive Summary

| Target | Outcome | Exact Witness / Certificate |
|---|---|---|
| **Target 1: Audit of Lane 186 (`thr_847d77214b794809a2971148f1a24dfd`)** | **100% AIRTIGHT** (with 2 precision clarifications) | Thm 2.1 (5 edge cases + 40 arb-digon), Thm 2.2 & Cor 2.3 (20 compositions + non-QT extended semicomplete $K_2[I_2,I_2]$), Thm 2.4 (20 certs + 6v SC $C_3+K_3$), Thm 2.5 ($P_7$ exact Farkas minimax $= 1/3 < 1/2$). |
| **Target 2: General $\mathrm{HDLottery}$** | **Modular Composition & Iterated Closure PROVED; Strong $P \implies \mathrm{HDLottery}$, Universality, and Sink-Deletion REFUTED** | Minimum SC CE **$D_4$** ($n=4$, oriented, SC, Strong $P$, exact Farkas minimax $= 1/3 < 1/2$); sink-deletion CE **$T_4+(2\to z)$** ($n=5$, minimax $= 1/3$); $D_{10}$ ($n=10$, oriented, SC, bound $\le 7/15$); Open-Strong-$P \implies \mathrm{HDLottery}$; $P_7$ tight $1/2$, $C_{11}(1,2,4)$ ($17/22$), $\mathrm{Cayley}(\mathbb{Z}_{21},S_{21})$ ($11/21$). |
| **Target 3: Kernel-Bearing Digraphs** | **Chvátal-Lovász Repair & Kernel-Bearing Strong $P$ REFUTED; $\mathrm{DMK}(H)$ $\mathrm{JointStrongSim}$ Closure PROVED** | CL-repair CE **$D_{\mathrm{CL5}}$** ($n=5$, oriented, SC); Kernel-bearing non-Strong-$P$ **$D_{14} = \mathrm{DMK}(P_7)$** ($n=14$, SC, out-kernel $K$, **57 QKs, 0 disjoint QK pairs**, yet $\mathrm{JointStrongSim}$ with $3/7, 4/7$); $\mathrm{DMK}(H)$ closure proved unconditionally via Randomized $E_2$-Lift on $K$. |

All exact integer / `fractions.Fraction` verifications pass in `verify_all.py` (`exit 0`).

---

## Target 1: Independent Audit of Lane 186 (`thr_847d77214b794809a2971148f1a24dfd`)

### 1.1. Theorem 2.1 (Half-Diagonal Semicomplete Lottery) — AIRTIGHT

**Statement.** Every finite loopless source-free semicomplete digraph $S$ ($k = |V(S)| \ge 2$, arbitrary digons) admits $p \in \Delta(\mathrm{Kings}(S))$ such that for every $j \in V(S)$:
$$p_j \le \frac{1}{2} \qquad \text{and} \qquad \frac{1}{2} p_j + \sum_{i \in N^-_S(j)} p_i \ge \frac{1}{2}.$$

**Independent First-Principles Proof (all edge cases checked):**
1. **Universal out-neighbor case (covers $k = 2$ digon and universal kings with digons):** If some $u \in V(S)$ satisfies $u \to x$ for all $x \ne u$, then since $S$ is source-free, $u$ has at least one in-neighbor $v \in N^-_S(u)$ (forming a digon $u \leftrightarrow v$). Since $v \to u \to x$ for all $x \ne u$, both $u, v \in \mathrm{Kings}(S)$. Setting $p = \frac{1}{2}\delta_u + \frac{1}{2}\delta_v$ satisfies $p_i \le 1/2$ and $(p^T M)_j \ge 3/4$ for $j \in \{u,v\}$ and $\ge p_u = 1/2$ for $j \notin \{u,v\}$.
2. **General case (no universal out-neighbor):** Define $M \in \mathbb{Q}^{V \times V}$ by $M_{i,i} = 1/2$, $M_{i,j} = 1$ if $i \to j$, and $M_{i,j} = 0$ otherwise. Because $S$ is semicomplete, $M + M^T \ge J$ entrywise (equality on single arcs and diagonal, $2 > 1$ on digons). Thus $A = M - \frac{1}{2}J$ satisfies $A + A^T \ge 0$, so $q^T A q \ge 0$ for all $q \in \Delta(V)$. By von Neumann's minimax theorem, there exists $p \in \Delta(V)$ with $(p^T M)_j \ge 1/2$ for all $j \in V(S)$.
3. **Dominance shift onto $\mathrm{Kings}(S)$:** If $u \in \mathrm{supp}(p) \setminus \mathrm{Kings}(S)$, pick $x \in V(S)$ not $2$-reached by $u$. Since $S$ is semicomplete, $x \to u$ and $x \to w$ for every $w \in N^+_S(u)$, so $N^+_S[u] \subseteq N^+_S(x)$. Entrywise, row $x$ of $M$ dominates row $u$ ($M_{x,u} = 1 > 1/2 = M_{u,u}$, $M_{x,x} = 1/2 > 0 = M_{u,x}$, $M_{x,w} = 1 = M_{u,w}$ for $w \in N^+(u)$, and $M_{u,z} = 0 \le M_{x,z}$ elsewhere). Shifting $p_u$ onto $p_x$ preserves $p^T M \ge 1/2$ and strictly increases $\sum_i p_i d^+_S(i)$ (since $d^+_S(x) \ge d^+_S(u) + 1$), terminating at $p \in \Delta(\mathrm{Kings}(S))$.
4. **Automatic $p_i \le 1/2$ bound:** If any $u^*$ had $p_{u^*} > 1/2$, then since $u^*$ is not a universal out-neighbor, there exists $y \ne u^*$ with $u^* \not\to y$. Then $(p^T M)_y = \frac{1}{2}p_y + \sum_{i \in N^-(y)} p_i \le 1 - p_{u^*} < 1/2$, contradiction.

**Verification:** Exact `Fraction` construction verified on $K_2$ digon, $C_3$, universal king with digons ($n=5$), non-SC semicomplete $C_3 \to K_2$, Paley $P_7$ (exact tight $\frac{1}{2}\cdot\frac{1}{7} + \frac{3}{7} = \frac{1}{2}$), and 40 random arbitrary-digon source-free semicomplete digraphs ($k=2..8$).

### 1.2. Theorem 2.2 (Semicomplete Composition Closure) & Corollary 2.3 (Quasi-Transitive & Extended Semicomplete Digraphs) — AIRTIGHT (+2 Precision Clarifications)

1. **Precision Clarification 1 (Exact fibre hypothesis):** Theorem 2.2 only requires each nonempty fibre $H_i$ to satisfy **Plain $\mathrm{Sim}(H_i)$** ($\exists \nu_i \in \Delta(\mathcal{QK}(H_i))$ with $\Pr[v \in N^+_{H_i}[Q_i]] \ge 1/2$ for all $v \in V(H_i)$, with **no** upper bound on $\Pr[v \in Q_i]$). This is essential because fibres $H_i$ may contain sources $s$ (for which every QK of $H_i$ contains $s$, so $\Pr[s \in Q_i] = 1$, which satisfies $\mathrm{Sim}(H_i)$ with margin $1 \ge 1/2$ while failing $\mathrm{JointStrongSim}(H_i)$). When lifted to $D = S[H_1,\dots,H_k]$ via $Q = \bigcup_{i \in Q_S} Q_i$:
   - $\Pr[v \in Q] = p_j \Pr[v \in Q_j] \le p_j \le 1/2$ (no bound on $\Pr[v \in Q_j]$ needed!).
   - $\Pr[v \in N^+_D[Q]] \ge p_j \Pr[v \in N^+_{H_j}[Q_j]] + q_j \ge \frac{1}{2} p_j + q_j \ge 1/2$.
2. **Precision Clarification 2 (Extended semicomplete vs. quasi-transitive):** Extended semicomplete digraphs $S[I_1,\dots,I_k]$ with digons in $S$ are **not** a subclass of quasi-transitive digraphs (e.g., $K_2[I_2, I_2]$ has $0 \to 2 \to 1$ with no arc between $0, 1 \in I_0$). Both classes are sealed unconditionally:
   - **All source-free extended semicomplete digraphs:** $k \ge 2$, $S$ must be source-free semicomplete, and each empty fibre $I_i$ trivially satisfies $\mathrm{Sim}(I_i)$ via $Q_i = V(I_i)$.
   - **All source-free quasi-transitive digraphs:** By strong induction on $|V(D)|$: (a) Source-Peeling for $\mathrm{Sim}$ reduces any source-bearing quasi-transitive $H$ to the induced quasi-transitive subdigraph $H - N^+_H[S_0]$; (b) for strongly connected quasi-transitive $D$ ($n \ge 2$), Bang-Jensen–Huang (1995) decomposes $D = S[H_1,\dots,H_k]$ with $S$ strongly connected semicomplete ($k \ge 2$) and $|V(H_i)| < n$, yielding $\mathrm{JointStrongSim}(D)$ via Theorem 2.1 + Theorem 2.2; (c) for non-SC source-free quasi-transitive $D$, Lane 177 Cor 2.3 reduces $\mathrm{JointStrongSim}(D)$ to its strongly connected components.

### 1.3. Theorem 2.4 (Kernel + Sub-Kernel Strong $P$ & Kernel-Boost) & Theorem 2.5 (3-OKP 6-Perm Backward-Lift Refutation) — AIRTIGHT

- **Theorem 2.4:** If $D$ is finite loopless source-free with out-kernel $K$ and $H = D - K$ has out-kernel $K'$, then $K \cap K' = \emptyset$, $N^+_D[K] = V(D)$, and $K' \in \mathcal{QK}(D)$ (every $k \in K$ has an in-neighbor $u \in H$ since $D$ is source-free and $K$ is independent, and $u \in N^+_H[K']$, so $K'$ 2-reaches $k$). Verified on 20 diverse instances plus the 6-vertex SC $C_3 + K_3$ (0 QKs disjoint from $K$, Strong $P$ via $(\{0,5\}, \{1,3\})$).
- **Theorem 2.5:** On $P_7$ with 3-acyclic partition $\{0,1,2\} \sqcup \{3,4,5\} \sqcup \{6\}$, all 6 permutations produce valid QKs whose distinct set is $\{\{2\}, \{5\}, \{6\}\}$. Vertices $\{1, 4, 5\}$ are each covered by at most one of these 3 QKs ($1 \in N^+[\{6\}]$, $4 \in N^+[\{2\}]$, $5 \in N^+[\{5\}]$), giving an exact Farkas dual with $y(1)=y(4)=y(5)=1/3$ certifying $\mathrm{JointStrongSim}$ minimax $= 1/3 < 1/2$.

---

## Target 2: General $\mathrm{HDLottery}$ Theory, Modular Composition, and Exact Refutations

Recall that a finite loopless source-free digraph $S$ satisfies **$\mathrm{HDLottery}(S)$** if $\exists \mu_S \in \Delta(\mathcal{QK}(S))$ such that for all $j \in V(S)$:
$$\Pr_{Q \sim \mu_S}[j \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \frac{1}{2}\Pr_{Q \sim \mu_S}[j \in Q] + \Pr_{Q \sim \mu_S}[j \in N^+_S(Q)] \ge \frac{1}{2}.$$

### 2.1. Proved Positive Theorems

1. **Theorem 2.A (General $\mathrm{HDLottery}$ Modular Composition Closure for $\mathrm{JointStrongSim}$):**
   If $S$ satisfies $\mathrm{HDLottery}(S)$ and every nonempty fibre $H_i$ ($i \in V(S)$) satisfies **Plain $\mathrm{Sim}(H_i)$** (allowing sources, sinks, digons, disconnected components, singletons), then $D = S[H_1,\dots,H_k]$ satisfies **$\mathrm{JointStrongSim}(D)$**.
   *Proof:* Sample $Q_S \sim \mu_S$ and independently $Q_i \sim \nu_i$ for each $i \in Q_S$, and set $Q = \bigcup_{i \in Q_S} Q_i$. Since every $Q_i \ne \emptyset$ and $Q_S \in \mathcal{QK}(S)$, $Q \in \mathcal{QK}(D)$. Because $Q_S$ is independent in loopless $S$, the events $\{j \in Q_S\}$ and $\{j \in N^+_S(Q_S)\}$ are disjoint. For every $v \in V(H_j)$:
   $$\Pr[v \in Q] = p_j \Pr[v \in Q_j] \le p_j \le \frac{1}{2}, \qquad \Pr[v \in N^+_D[Q]] \ge p_j \Pr[v \in N^+_{H_j}[Q_j]] + q_j \ge \frac{1}{2} p_j + q_j \ge \frac{1}{2}. \quad \square$$

2. **Theorem 2.B (Iterated $\mathrm{HDLottery}$ Modular Composition Closure):**
   If $S$ satisfies $\mathrm{HDLottery}(S)$ and every fibre $H_i$ satisfies $\mathrm{HDLottery}(H_i)$, then $S[H_1,\dots,H_k]$ ALSO satisfies $\mathrm{HDLottery}$ (with $\Pr[v \in Q] \le 1/4$ and $\frac{1}{2}\Pr[v \in Q] + \Pr[v \in N^+_D(Q)] = q_j + p_j(\frac{1}{2}\Pr[v \in Q_j] + \Pr[v \in N^+_{H_j}(Q_j)]) \ge q_j + \frac{1}{2} p_j \ge 1/2$).

3. **Theorem 2.C (Open-Strong-$P \implies \mathrm{HDLottery}$):**
   If $S$ admits disjoint $Q_1, Q_2 \in \mathcal{QK}(S)$ with **$N^+_S(Q_1) \cup N^+_S(Q_2) = V(S)$** (strict open out-neighborhood union — e.g. two disjoint out-kernels, all source-free bipartite digraphs, all even cycles), then $\mu_S = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ satisfies $\mathrm{HDLottery}(S)$ (since $\Pr[j \in N^+_S(Q)] \ge 1/2$ for all $j$).

### 2.2. Exact Refutations (Separating $\mathrm{HDLottery}$ from Strong $P$ and $\mathrm{JointStrongSim}$)

1. **Refutation of "Strong $P(D) \implies \mathrm{HDLottery}(D)$" & Minimum SC Counterexample $D_4$ ($n = 4$):**
   - **Bug in the naive 3-line claim:** $N^+[Q_1] \cup N^+[Q_2] = V$ does **not** force $j \in Q_1 \implies j \in N^+(Q_2)$, because $j \in Q_1 \subseteq N^+[Q_1]$ already satisfies the union even when $Q_2$ only $2$-reaches $j$.
   - **Minimum SC Witness $D_4$:** $V = \{0,1,2,3\}$, $A = \{(0,1), (0,3), (1,2), (2,0), (3,1)\}$ (oriented, strongly connected, 2-acyclic, $\Delta^\pm = 2$).
   - **Strong $P(D_4)$ holds** via $Q_1 = \{0\}, Q_2 = \{2, 3\}$ ($Q_1 \cap Q_2 = \emptyset$, $N^+[Q_1] \cup N^+[Q_2] = V$).
   - **All QKs of $D_4$:** $\{0\}$, $\{2\}$, $\{2, 3\}$. Vertex $1$ belongs to **0** QKs (since $d(1,3) = 3$ and $3 \to 1$, $0 \to 3$, $0 \to 1$).
   - Because $N^-(2) = \{1\}$, $\Pr[2 \in N^+(Q)] = 0$ for every $\mu \in \Delta(\mathcal{QK}(D_4))$.
   - **Exact Farkas dual:** Weight $1/3$ on $(1 - \mathbf{1}[2 \in Q])$ and weight $2/3$ on $(\frac{1}{2}\mathbf{1}[2 \in Q] + \mathbf{1}[2 \in N^+(Q)])$ evaluates to **$1/3 < 1/2$** on every QK! (Equivalently, under $\Pr[2 \in Q] \le 1/2$, $\frac{1}{2}\Pr[2 \in Q] + \Pr[2 \in N^+(Q)] \le \mathbf{1/4 < 1/2}$.)
   - Since every SC digraph on $n \le 3$ is semicomplete (hence satisfies $\mathrm{HDLottery}$ by Thm 2.1), **$n = 4$ is the exact minimum SC order**.

2. **Refutation of $\mathrm{HDLottery}$ Sink-Deletion / Non-Module Sink-SCC Closure:**
   - Attach a single sink $z = 4$ to the non-king vertex $2$ of the 4-vertex SC tournament $T_4$ ($0 \to 1 \to 2 \to 3 \to 0, 0 \to 2, 1 \to 3$). While $T_4$ satisfies $\mathrm{HDLottery}(T_4)$, in $T_4 + (2 \to z)$ vertex $2$ belongs to 0 QKs, so $\Pr[z \in N^+(Q)] = 0$ and the exact Farkas minimax is **$1/3 < 1/2$**.
   - Similarly, attaching 5 private vertices $z_u$ ($u \to z_u \to (u+1)\bmod 5$) to the regular tournament $T_5$ yields an oriented, strongly connected, sink-free $D_{10}$ ($n=10$) where $\sum_{u=0}^4 \Pr[u \in Q] \le 1$ forces exact Farkas upper bound $\mathbf{7/15 < 1/2}$ (and max HD coverage $\le 9/20$ under $\Pr[z_u \in Q] \le 1/2$).

3. **Positive Benchmarks & Bounded Search:**
   - $P_7$: exact tight $\mathrm{HDLottery}$ value $= 1/2$.
   - $C_{11}(1,2,4)$: exact $\mathrm{HDLottery}$ value $= 17/22 > 1/2$ (uniform over 11 cyclic shifts of a 3-QK with $|N^+(Q)| = 7$).
   - $\mathrm{Cayley}(\mathbb{Z}_{21}, \{1,2,4,8,16,11\})$: exact $\mathrm{HDLottery}$ value $= 11/21 > 1/2$.
   - Bounded C++17 search (`probe_hd_and_kernels.cpp`, 150,000 random SC trials across $n = 4..10$) found 2,318 $\mathrm{HDLottery}$ counterexamples across all $n \ge 4$, **100% of which satisfied Strong $P$**.

---

## Target 3: Kernel-Bearing Source-Free Digraphs

### 3.1. Exact Refutation of Chvátal-Lovász Repair ($D_{\mathrm{CL5}}$, $n = 5$, oriented, SC)

For a source-free digraph $D$ with out-kernel $K$ and $H = D - K$, given $Q_2 \in \mathcal{QK}(H)$, the Chvátal-Lovász repair $Q' = K_{\mathrm{unc}}(Q_2) \cup (Q_2 \setminus N^+_D(K_{\mathrm{unc}}(Q_2)))$ is always independent, **but need not be a QK of $D$** because dropping $r \in Q_2 \cap N^+_D(K_{\mathrm{unc}})$ pushes vertices in $N^{++}_H(r)$ to distance $3$.

- **Witness $D_{\mathrm{CL5}}$:** $V = \{0,1,2,3,4\}$, $H = C_3$ ($0\to 1\to 2\to 0$), $K = \{3, 4\}$, arcs $(3,0), (4,1), (4,2), (2,3), (0,4)$.
- $D_{\mathrm{CL5}}$ is oriented, strongly connected, and $K = \{3, 4\}$ is an out-kernel.
- For $Q_2 = \{0\} \in \mathcal{QK}(H)$, $K_{\mathrm{unc}}(\{0\}) = \{3\}$ (since $0 \to 1 \to 2 \to 3$ has distance $3$).
- Dropping $N^+_D(\{3\}) \cap \{0\} = \{0\}$ yields $Q' = \{3\}$, which **fails to 2-reach vertex $2$** (distance $3$).

### 3.2. Exact Refutation of "Kernel-Bearing SC $\implies$ Strong $P$" ($D_{14} = \mathrm{DMK}(P_7)$)

For any finite loopless digraph $H$, define its **Digon-Matching Kernel Extension** $\mathrm{DMK}(H)$ on $V(H) \sqcup K$ ($K = \{k_v : v \in V(H)\}$) by adding the digons $v \leftrightarrow k_v$ for all $v \in V(H)$ and no other arcs incident to $K$.

**Theorem 3.A (Exact Strong-$P$ Equivalence for Kernel-Less $H$).**
If $H$ has no out-kernel, then $\mathrm{DMK}(H)$ is source-free (strongly connected iff $H$ is SC), $K$ is an out-kernel of $\mathrm{DMK}(H)$, and:
$$\mathrm{DMK}(H) \text{ has two disjoint QKs} \iff \mathrm{DMK}(H) \text{ satisfies Strong } P \iff H \text{ satisfies Strong } P(H).$$

- **Explicit Counterexample $D_{14} = \mathrm{DMK}(P_7)$:** Strongly connected, $n = 14$, out-kernel $K = \{7,\dots,13\}$, **57 QKs**, and **0 pairs of disjoint QKs** (refuting Strong $P$ and even two-disjoint-QKs for kernel-bearing SC digraphs!).
- **Yet $D_{14}$ satisfies $\mathrm{JointStrongSim}(D_{14})$:** Uniform distribution on the 7 minimal QKs $Q_u = \{u\} \cup \{7 + j : j \in N^-_{P_7}(u)\}$ gives $\Pr[v \in Q] \le 3/7$ and $\Pr[v \in N^+[Q]] \ge 4/7$ for all $v \in V(D_{14})$.
- Bounded C++17 search (`probe_hd_and_kernels.cpp` + `probe_ori_kernel_sp.cpp`) tested **182,364** random kernel-bearing SC digraphs ($n = 6..14$, including 63,261 oriented $H = P_7$ instances with 14,913 having 0 QKs disjoint from $K$) and found **0** random non-Strong-$P$ instances — explaining why random search missed the exact matching structure of $D_{14}$. Whether every **oriented** (digon-free) kernel-bearing SC digraph satisfies Strong $P$ remains open.

### 3.3. Proved Positive Theorem: $\mathrm{DMK}(H)$ Closure for $\mathrm{JointStrongSim}$

**Theorem 3.B (Digon-Matching Kernel Extension Closure).**
If $H$ satisfies $\mathrm{JointStrongSim}(H)$, then $\mathrm{DMK}(H)$ satisfies $\mathrm{JointStrongSim}(\mathrm{DMK}(H))$ (even when $\mathrm{DMK}(H)$ has 0 pairs of disjoint QKs, as in $D_{14}$).

*Proof (Randomized $E_2$-Lift on $K$):* Let $\nu \in \Delta(\mathcal{QK}(H))$ witness $\mathrm{JointStrongSim}(H)$ with $a_v = \Pr[v \in Q_H] \le 1/2$, $b_v = \Pr[v \in N^+_H(Q_H)]$, and $c_v = 1 - a_v - b_v \le 1/2$. Given $Q_H \sim \nu$, independently for each $v \in V(H)$: exclude $k_v$ if $v \in Q_H$; include $k_v$ with probability $1$ if $v \notin N^+_H[Q_H]$; and if $v \in N^+_H(Q_H)$, include $k_v$ with probability $\theta_v = 1$ when $c_v + b_v \le 1/2$ and $\theta_v = (\frac{1}{2} - c_v)/b_v \in [0, 1]$ when $c_v + b_v > 1/2$. Every resulting $Q$ is a valid QK of $\mathrm{DMK}(H)$; every $v \in V(H)$ retains $\Pr[v \in Q] = a_v \le 1/2$ and $\Pr[v \in N^+[Q]] \ge a_v + b_v \ge 1/2$; and every $k_v \in K$ has $\Pr[k_v \in Q] = \min(c_v + b_v, 1/2) \le 1/2$ and $\Pr[k_v \in N^+[Q]] = a_v + \min(c_v + b_v, 1/2) \ge 1/2$. $\square$

Verified with exact `Fraction` distributions in `verify_all.py` on $H \in \{C_3, T_4, D_4, C_5, P_7\}$.
