# SQK Lane 192: Independent Audit of Lane 191, Modular Prime Reduction for $\mathrm{StrongSim}$ & $\mathrm{JointStrongSim}$, and Oriented Kernel-Bearing Strong $P$

All claims below are independently derived from first principles and verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (3/3 suites passing, exit 0), supplemented by C++ search artifacts in `probe_l192.cpp`. No tracked repository or Lean files were modified.

---

## 1. Independent Audit of Lane 191 (`sc_65f11f37c18fd03bb43184e827c8812e4a3c2fee5b87e0745b27fe9d5427f697`)

### 1.1 Verdict Summary

| Lane 191 Claim | Audit Verdict | Precision Notes |
|---|---|---|
| General $\mathrm{HDLottery}$ Modular Composition (Plain-$\mathrm{Sim}$ fibres $\implies \mathrm{JointStrongSim}$) | **AIRTIGHT** | Verified for arbitrary digons and source-bearing/disconnected fibres. |
| Iterated $\mathrm{HDLottery}$ Modular Composition Closure | **AIRTIGHT** | Independence of $Q_S$ ensures $N^-_S(j) \cap Q_S = \emptyset$ even with digons. |
| Open-Strong-$P \implies \mathrm{HDLottery}$ | **AIRTIGHT** | $\mu_S = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ gives $\Pr[j \in Q] \le \frac{1}{2}$, $\Pr[j \in N^+(Q)] \ge \frac{1}{2}$. |
| Refutation of Strong $P \implies \mathrm{HDLottery}$ ($D_4$, $n=4$) | **AIRTIGHT** | Exact Farkas minimax $= 1/3 < 1/2$; max HD under $\Pr \le 1/2$ is $1/4$. |
| Refutation of $\mathrm{HDLottery}$ sink-deletion ($T_4 + (2 \to z)$, $n=5$) | **AIRTIGHT** | $T_4$ satisfies $\mathrm{HDLottery}$ ($1/2$); $T_4+(2\to z)$ has minimax $= 1/3 < 1/2$. |
| Refutation of Chvátal-Lovász repair ($D_{\mathrm{CL5}}$, $n=5$, oriented, SC) | **AIRTIGHT** | Repairing $Q_2 = \{0\}$ yields $Q' = \{3\}$, missing vertex $2$ at distance $3$. |
| Refutation of Kernel-Bearing SC $\implies$ Strong $P$ ($D_{14} = \mathrm{DMK}(P_7)$) | **AIRTIGHT** | Exact 57 QKs, 0 disjoint QK pairs, $\mathrm{JointStrongSim}$ with $3/7$ and $4/7$. |
| $\mathrm{DMK}(H)$ $\mathrm{JointStrongSim}$ Closure (Randomized $E_2$-Lift) | **AIRTIGHT (+1 clarification)** | Coin probability on $k_v$ ($v \in N^+_H(Q_H)$) must be vertex-dependent $\theta_v = \frac{\frac{1}{2}-r_v}{q_v} \in [0, 1]$, not uniform $1/2$ (which fails at $(p_v, q_v, r_v) = (0, \frac{1}{2}, \frac{1}{2})$ giving $3/4 > 1/2$). |
| $\mathrm{Strong}\,P(\mathrm{DMK}(H)) \iff \mathrm{Strong}\,P(H)$ for kernel-less $H$ | **PRECISION CATCH** | Exact characterization is $\mathrm{Strong}\,P(\mathrm{DMK}(H)) \iff \text{Weak-2-IS-Cover}(H)$ (two disjoint *independent sets* $A_1, A_2$ with $N^+_H[A_1] \cup N^+_H[A_2] = V(H)$, not necessarily QKs). Coincides with $\mathrm{Strong}\,P(H)$ for all kernel-less semicomplete digraphs (including $P_7$), so $D_{14} = \mathrm{DMK}(P_7)$ is unaffected. |

### 1.2 Key Proof & Audit Details

- **General $\mathrm{HDLottery}$ Modular Composition & Iterated Closure:** Let $S$ satisfy $\mathrm{HDLottery}(S)$ via $\mu_S \in \Delta(\mathcal{QK}(S))$, and let each nonempty fibre $H_j$ ($j \in V(S)$) satisfy Plain $\mathrm{Sim}(H_j)$ via $\nu_j \in \Delta(\mathcal{QK}(H_j))$. Drawing $Q_S \sim \mu_S$ and independently $Q_j \sim \nu_j$ for $j \in Q_S$ produces $Q = \bigcup_{j \in Q_S} Q_j \in \mathcal{QK}(S[H_1, \dots, H_k])$ (even with digons, sinks, sources, or disconnected components in $H_j$). Since $\{j \in Q_S\}$ and $\{j \in N^+_S(Q_S)\}$ are disjoint by independence of $Q_S$, for every $x \in V(H_j)$:
  - $\Pr[x \in Q] = \Pr[j \in Q_S] \cdot \Pr[x \in Q_j] \le \frac{1}{2}$ (valid even when $x$ is a source of $H_j$ with $\Pr[x \in Q_j] = 1$),
  - $\Pr[x \in N^+_D[Q]] = \Pr[j \in Q_S]\cdot\Pr[x \in N^+_{H_j}[Q_j]] + \Pr[j \in N^+_S(Q_S)] \ge \frac{1}{2}\Pr[j \in Q_S] + \Pr[j \in N^+_S(Q_S)] \ge \frac{1}{2}$.
  If each $H_j$ further satisfies $\mathrm{HDLottery}(H_j)$, then $\Pr[x \in Q] \le \frac{1}{4}$ and $\frac{1}{2}\Pr[x \in Q] + \Pr[x \in N^+_D(Q)] = \Pr[j \in Q_S](\frac{1}{2}\Pr[x \in Q_j] + \Pr[x \in N^+_{H_j}(Q_j)]) + \Pr[j \in N^+_S(Q_S)] \ge \frac{1}{2}$ (using $N^-_S(j) \cap Q_S = \emptyset$ to avoid double-counting).
- **$\mathrm{DMK}(H)$ Precision Catch & Semicomplete Equivalence:** In $\mathrm{DMK}(H)$ (adding an independent copy $K = \{k_v : v \in V(H)\}$ with digons $v \leftrightarrow k_v$), a subset $Q \subseteq V(\mathrm{DMK}(H))$ with $A = Q \cap V(H) \ne \emptyset$ is a QK of $\mathrm{DMK}(H)$ if and only if $A$ is a nonempty **independent set** of $H$ (not necessarily a QK of $H$) and $\{k_v : v \notin N^+_H[A]\} \subseteq Q \cap K \subseteq \{k_v : v \notin A\}$. Hence for kernel-less $H$, $\mathrm{Strong}\,P(\mathrm{DMK}(H)) \iff$ two disjoint QKs in $\mathrm{DMK}(H) \iff$ $\exists$ disjoint independent sets $A_1, A_2 \subseteq V(H)$ with $N^+_H[A_1] \cup N^+_H[A_2] = V(H)$ ($\text{Weak-2-IS-Cover}(H)$). For kernel-less semicomplete digraphs (including $P_7$), any non-king $u$ has a vertex $w$ beating $N^+_H[u]$; $w$ cannot equal $v$ (else $N^+_H[v] = V(H)$, contradicting kernel-lessness), so iterating $u \mapsto w$ strictly increases $|N^+_H[u]|$ until both vertices are kings, proving $\text{Weak-2-IS-Cover}(H) \iff \mathrm{Strong}\,P(H)$ on kernel-less semicomplete digraphs.
- **$\mathrm{DMK}(H)$ Randomized $E_2$-Lift Clarification:** Given $\mu_H$ witnessing $\mathrm{JointStrongSim}(H)$ with $p_v = \Pr[v \in Q_H] \le \frac{1}{2}$, $q_v = \Pr[v \in N^+_H(Q_H)]$, and $r_v = \Pr[v \notin N^+_H[Q_H]] \le \frac{1}{2}$, include $k_v \in Q$ deterministically when $v \notin N^+_H[Q_H]$, never when $v \in Q_H$, and independently with probability $\theta_v = \frac{\frac{1}{2} - r_v}{q_v} \in [0, 1]$ when $v \in N^+_H(Q_H)$ (for $q_v > 0$; when $q_v = 0$, $p_v = r_v = \frac{1}{2}$ already). Since $K$ is independent, per-vertex independent coins never conflict and yield $\Pr[k_v \in Q] = \frac{1}{2}$ and $\Pr[k_v \in N^+[Q]] = \frac{1}{2} + p_v \ge \frac{1}{2}$.

---

## 2. Modular Prime Reduction for $\mathrm{StrongSim}$ and $\mathrm{JointStrongSim}$

### 2.1 Resolution of the $D_4[v_2 \leftarrow H]$ Test Case

Contrary to the initial heuristic that $D_4[v_2 \leftarrow P_7]$ might refute $\mathrm{JointStrongSim}$ (because $D_4$ fails $\mathrm{HDLottery}$ at $v_2$), **$D_4[v_2 \leftarrow H]$ satisfies $\mathrm{JointStrongSim}$ for every tested fibre $H$** (including $C_3$, $C_5$, $P_7$, and even source-bearing $\{s\} \sqcup P_7$). The structural reason is that $\{2\}$ *alone* (without vertex $3$) is a QK of $D_4$ ($2 \to 0 \to \{1, 3\}$), so the substituted module $M$ does **not** inherit the $\Pr[Q \cap M \ne \emptyset] \le \frac{1}{2}$ constraint; instead, putting weight on $\{m\}$ and $\{3, m\}$ (with weight $0$ on $\{0\}$) achieves $\Pr[Q \cap M \ne \emptyset] = 1$ while keeping $\Pr[m \in Q] \le \frac{1}{7} \le \frac{1}{2}$ and $\Pr[3 \in Q] \le \frac{1}{2}$.

| Digraph $D_4[v_2 \leftarrow H]$ | Order $N$ | $\lvert\mathcal{QK}\rvert$ | Exact $t^*_{\mathrm{JSS}}$ | Exact $t^*_{\mathrm{JSS\text{-}sym}}$ | Exact $t^*_{\mathrm{JointSim}}$ | Exact $t^*_{\mathrm{StrongSim}}$ | Exact $t^*_{\mathrm{PlainSim}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $D_4[v_2 \leftarrow C_3]$ | 6 | 7 | $3/5$ | $4/7$ | $2/3$ | $3/4$ | $2/3$ |
| $D_4[v_2 \leftarrow C_5]$ | 8 | 16 | $2/3$ | $8/13$ | $4/5$ | $3/4$ | $4/5$ |
| $D_4[v_2 \leftarrow P_7]$ | 10 | 15 | $6/11$ | $8/15$ | $4/7$ | $7/8$ | $4/7$ |
| $D_4[v_2 \leftarrow I_2]$ | 5 | 5 | $1/2$ | $1/2$ | $5/6$ | $3/5$ | $1$ |
| $D_4[v_2 \leftarrow K_2^{\leftrightarrow}]$ | 5 | 5 | $3/4$ | $2/3$ | $1$ | $2/3$ | $1$ |
| $D_4[v_2 \leftarrow K_2^{\to}]$ | 5 | 4 | $1/2$ | $1/2$ | $3/4$ | $2/3$ | $1$ |
| $D_4[v_2 \leftarrow (\{s\} \sqcup C_3)]$ | 7 | 11 | $1/2$ | $1/2$ | $2/3$ | $3/4$ | $2/3$ |
| $D_4[v_2 \leftarrow (\{s\} \sqcup P_7)]$ | 11 | 23 | $1/2$ | $1/2$ | $4/7$ | $7/8$ | $4/7$ |

### 2.2 Theorem 2.1 (Unconditional Modular Prime Reduction for $\mathrm{StrongSim} \iff \mathrm{WSQK}$)

**Theorem 2.1.** *Let $D$ be a finite loopless source-free digraph with a nontrivial module $M \subsetneq V(D)$ ($2 \le |M| < |V(D)|$), and let $S = D/M$ be the quotient with contracted vertex $v_M$. If $S$ satisfies $\mathrm{StrongSim}(S)$, then $D$ satisfies $\mathrm{StrongSim}(D)$ (for **any** nonempty induced subdigraph $H = D[M]$, regardless of sources, sinks, digons, or disconnectedness).*

**Proof.** Let $\mu_S \in \Delta(\mathcal{QK}(S))$ witness $\mathrm{StrongSim}(S)$ ($\Pr[u \in Q_S] \le \frac{1}{2}$ for all $u \in V(S)$), and pick **any** single QK $Q_H \in \mathcal{QK}(H)$ (exists by Chvátal-Lovász). Draw $Q_S \sim \mu_S$; if $v_M \notin Q_S$ output $Q_S$, and if $v_M \in Q_S$ output $(Q_S \setminus \{v_M\}) \cup Q_H$. Every output is a valid QK of $D$ (independence is preserved by the module property, and $Q_H \ne \emptyset$ 2-reaches $M$ internally and $V(S) \setminus \{v_M\}$ identically to $v_M$). For $u \notin M$, $\Pr[u \in Q] = \Pr[u \in Q_S] \le \frac{1}{2}$; for $m \in M$, $\Pr[m \in Q] = \Pr[v_M \in Q_S] \cdot \mathbf{1}[m \in Q_H] \le \frac{1}{2}$. $\square$

**Corollary 2.1.** *Every vertex-minimal counterexample to $\mathrm{StrongSim}$ (equivalently $\mathrm{WSQK}$) is **strongly connected, sink-free, and modular-prime** (contains no nontrivial module $2 \le |M| < n$).*

### 2.3 Theorem 2.2 (Kernel-Fibre Modular Closure for $\mathrm{JointStrongSim}$)

**Theorem 2.2.** *Let $D = S[v_M \leftarrow H]$ where $S = D/M$ satisfies $\mathrm{JointStrongSim}(S)$ and $H = D[M]$ possesses an **out-kernel** $K_H$ (an independent set with $N^+_H[K_H] = V(H)$). Then $D$ satisfies $\mathrm{JointStrongSim}(D)$.*

**Proof.** Using the same single-set lift as Theorem 2.1 with $Q_H = K_H$, every $u \notin M$ has identical marginals to $\mu_S$, while every $m \in M$ satisfies $\Pr[m \in Q] \le \Pr[v_M \in Q_S] \le \frac{1}{2}$ and $\Pr[m \in N^+_D[Q]] = \Pr[v_M \in Q_S] \cdot 1 + \Pr[v_M \in N^+_S(Q_S)] = \Pr[v_M \in N^+_S[Q_S]] \ge \frac{1}{2}$. $\square$

**Corollary 2.2.** *Every vertex-minimal counterexample to $\mathrm{JointStrongSim}$ has **no** module of size $2$ (simultaneously ruling out False Twins $I_2$, True Twins $K_2^{\leftrightarrow}$, and Arc-Twins $K_2^{\to}$), **no** acyclic module, **no** bipartite or kernel-bearing module of any size, and **no** module of size $3$ except possibly $C_3$.*

### 2.4 Theorem 2.3 (Single-Vertex Relaxed $\mathrm{HDLottery}_{-v}(S)$ and Exact Tournament-Module Equivalence)

For a source-free digraph $S$ and a vertex $v \in V(S)$, define **$\mathrm{HDLottery}_{-v}(S)$** to hold if there exists $\mu_S \in \Delta(\mathcal{QK}(S))$ such that:
- for all $u \in V(S) \setminus \{v\}$: $\Pr[u \in Q_S] \le \frac{1}{2}$ and $\Pr[u \in N^+_S[Q_S]] \ge \frac{1}{2}$;
- for $v$: $\frac{1}{2}\Pr[v \in Q_S] + \Pr[v \in N^+_S(Q_S)] \ge \frac{1}{2}$ (dropping the upper bound $\Pr[v \in Q_S] \le \frac{1}{2}$).

**Theorem 2.3.**
1. *(Source-Free Module Closure)* If $\mathrm{HDLottery}_{-v}(S)$ holds and $H$ is any source-free digraph satisfying $\mathrm{JointStrongSim}(H)$, then $S[v \leftarrow H]$ satisfies $\mathrm{JointStrongSim}(S[v \leftarrow H])$ (since $\Pr[m \in Q] = \Pr[v \in Q_S]\cdot\Pr[m \in Q_H] \le 1 \cdot \frac{1}{2} = \frac{1}{2}$).
2. *(Exact Tournament-Module Equivalence)* $\mathrm{HDLottery}_{-v}(S)$ holds **if and only if** $\mathrm{JointStrongSim}(S[v \leftarrow T_{2k+1}])$ holds for every regular all-king tournament $T_{2k+1}$ ($k \ge 1$). *(Proof: every QK of $S[v \leftarrow T_{2k+1}]$ either avoids $M$ or replaces $v$ by a singleton $\{m\}$ covering $\frac{k+1}{2k+1}$ of $M$; symmetrizing over $\mathrm{Aut}(T_{2k+1})$ and letting $k \to \infty$ by compactness of $\Delta(\mathcal{QK}(S))$ gives the exact equivalence.)*
3. *(Empirical Status)* Unlike full $\mathrm{HDLottery}(S)$ (which fails on $D_4$ and $T_4+(2\to z)$ with minimax $1/3$), $\mathrm{HDLottery}_{-v}(S)$ holds with exact value $\ge 1/2$ on every vertex of $D_4$ ($3/4, 1, 1/2, 3/4$), $T_4+(2\to z)$ ($3/4, 3/4, 1, 3/4, 1/2$), and $\mathrm{DMK}(P_7)$ ($1, 5/8$), and had **0 counterexamples across 8,264 source-free digraphs** ($n = 5..10$, oriented and with digons, under SA descent in `probe_l192.cpp`; all SA extremals certified exact $= 1/2$ in `verify_all.py`).

---

## 3. Oriented Kernel-Bearing Strong $P$ & Structural Obstruction Analysis

**Lemma 3.1 (Oriented Kernel 2-Step Source-Free Lemma).** *Let $D$ be any finite loopless **oriented** source-free digraph with an out-kernel $K$. Define the 2-step digraph $D^{(2)}[K]$ on $K$ with arc $k_1 \Rightarrow k_2$ iff $k_1 \ne k_2$ and $\exists x \in V(D) \setminus K$ such that $k_1 \to x \to k_2$. Then $D^{(2)}[K]$ is **source-free**.*

**Proof.** Every $k \in K$ has $d^-_D(k) \ge 1$, so there exists $x \in V(D) \setminus K$ (as $K$ is independent) with $x \to k$. Since $K$ is an out-kernel, there exists $k' \in K$ with $k' \to x$. Because $D$ is oriented (no digons), $k' \ne k$, hence $k' \Rightarrow k$ in $D^{(2)}[K]$. $\square$

**Contrast with $\mathrm{DMK}(P_7)$:** In $D_{14} = \mathrm{DMK}(P_7)$, the digons $v \leftrightarrow k_v$ make $D^{(2)}[K]$ **edgeless** (every $k \in K$ is a source in $D^{(2)}[K]$), which forces $K$ to be the unique QK contained in $K$ and blocks all disjoint QK pairs. In every oriented analogue (e.g., all 6 circulant shifts $i \to k_{(i+s)\bmod 7}$ on $P_7 + K_7$ at $n=14$, and $P_7 + K_3$ with $D^{(2)}[K] = C_3$ at $n=10$), Lemma 3.1 creates 2-step arcs inside $K$, enabling a proper subset $Q_1 \subsetneq K$ to pair disjointly with a mixed QK $Q_2$ (e.g., on `OriK_shift(s=1)`, $Q_1 = \{k_1, k_3, k_5, k_6\}$ and $Q_2 = \{5, k_0, k_2, k_4\}$ form an exact Strong $P$ pair). Across **6,453** random oriented SC kernel-bearing digraphs ($n = 7..14$ in `probe_l192.cpp`) plus all structured $P_7$-based oriented analogues, **0 counterexamples** to Oriented Kernel-Bearing SC $\implies$ Strong $P$ were found.
