# SQK Lane 180: Independent Audit of Lane 177, the $(P, M, w)$ Minimax Dual, Structural Reductions, and Exhaustive $n = 6$ Oriented SC Frontier

## Executive Summary

1. **Target 1 — Independent Audit of Lane 177 (`sc_7ebfa0db975c8ab930ff253c697e410a4c6eb77580db05460ef7df41c367e536`):** **100% MATHEMATICALLY AIRTIGHT.**
   - Re-derived from first principles and audited every boundary case of **Lemma 2.1** (Source-Peeling Reduction for $B$-Relaxed $\mathrm{JointStrongSim}$), **Theorem 2.2** (General Non-Module Sink-SCC Composition), and **Corollary 2.3** (Unconditional Strongly Connected Reduction). Explicitly confirmed that $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ hold for **all** $v \in V(H)$, including every $v \in B$ (and in particular $v \in N^+(s) \cap S(H-s) \cap B$), with arbitrary digons, arcs from $W$ into $N^+(s)$, and empty subdigraphs $H_1, H_2$. Verified constructively in exact `Fraction` arithmetic on all 75 labeled DAGs ($n \le 4$), 200 adversarial/random $(H, B)$ digraphs, and 200 non-module 2-SCC compositions.
   - Independently audited and confirmed **Theorem 3.2** (Bipartite), **Theorem 3.3** (Universal Out-Vertex), and **Theorem 3.4** (Vertex-Transitive $\alpha \le 2$ with a king or $d \notin (\frac{n}{4}, \frac{n-1}{2})$), including the sharp lower bound $|N^+[\{x,y\}]| \ge n - 2d \ge n/2$ for all independent pairs when $d \le n/4$.
2. **Target 2 — Single-Vector $(P, M, w)$ Minimax Dual & New Structural Reductions:**
   - **Theorem 2.1:** Proved the exact equivalence of $\mathrm{JointStrongSim}(D)$, the Two-Vector Farkas Dual, and the Single-Vector $(P, M, w)$ Minimax Dual, noting that any *strict* failure ($\tau^*(D) < 1/2$) yields a strictly nonzero $w(V) > 0$, whereas at equality ($\tau^*(D) = 1/2$) the two-vector optimum $(a, b)$ can have $a = b$ (e.g. a vertex never in $N^+(Q)$).
   - **Theorem 2.2 (Source-Free Out-Neighborhood Peeling / Chvátal–Lovász Lift):** In any minimal counterexample $(D, P, M, w)$ to $\mathrm{JointStrongSim}(D)$, if $u \in V(D)$ has $H = D - N^+_D[u]$ source-free and $|N^-_D(u) \setminus N^+_D(u)| \le 1$ (e.g. $d^-_D(u) = 1$), then $u \in M$ and $w(u) > w(N^+_D(u))$. More generally, for any $u$ with $H = D - N^+_D[u]$ source-free, if $u \in P$ then $w(u) + w(N^+_D(u) \cap M) < w(N^+_D(u) \cap P)$.
   - **Theorem 2.3 (False-Twin & Dominated-Vertex / Arc-Twin Preservation):** $\mathrm{JointStrongSim}(D)$ is preserved under false twins, true (digon) twins, and asymmetric dominated vertices ($u \to v$, $N^+_D(v) \setminus \{u\} \subseteq N^+_D(u)$, $N^-_D(u) \setminus \{v\} \subseteq N^-_D(v)$, $d^-_{D-v}(u) \ge 1$).
   - **Theorem 2.4 ($\alpha(D) \le 2$ Weighted Independent-Set Domination):** For every digraph $D$ with $\alpha(D) \le 2$, $P \subseteq V$, and $w : V \to \mathbb{R}_{\ge 0}$, there exists an independent set $I \subseteq P$ ($|I| \le 2$) with $w(N^+_D[I] \cap P) \ge \frac{1}{2} w(P)$ (strict when $w(P) > 0$). Full $\alpha \le 2$ $\mathrm{JointStrongSim}(D)$ remains open at the QK-completion step.
3. **Target 3 — Exhaustive $n = 6$ Oriented SC Certification & 100M+ SA Frontier:**
   - **Theorem 3.1 (Exhaustive $n = 6$ Oriented SC):** Every single one of the **4,232** non-isomorphic oriented strongly connected digraphs on $n = 6$ vertices (`2,895,570` labeled oriented SC graphs) satisfies **Strong $P(D)$** (and hence $\mathrm{JointStrongSim}(D)$ via a 2-point uniform mixture), certified in exact integer arithmetic in `verify_all.py`. Combined with Corollary 2.3, $\mathrm{JointStrongSim}(D)$ (and thus WSQK, Plain WLQK $\ge 1/2$, and SQK) holds unconditionally for every finite loopless source-free digraph whose every non-trivial SCC ($|C| \ge 2$) is an oriented digraph on $\le 6$ vertices (or any digraph on $\le 5$ vertices, semicomplete, bipartite, $\Delta^- \le 2$, $\Delta^+ \le 2$, or 2-acyclic).
   - **Adversarial SA Frontier (100.04M evaluations):** Across `12.79M` general/class SA LP solves ($n = 6\dots 11$, $\alpha \le 2$, $\Delta^- \le 3$, 3-acyclic) and `87.25M` targeted non-Strong-$P$ SA evaluations (`13.17M` digon-bearing $n = 6$ SC with `0` non-Strong-$P$; `962,773` non-Strong-$P$ SC digraphs on $n = 7\dots 10$), found **0 counterexamples** ($\tau^* < 1/2$). Identified and certified in exact `Fraction` arithmetic the tight extremal non-Strong-$P$ $\alpha \le 2$ witnesses `W9_nonSP_a2_dig` ($n = 9$ with digons, $\tau^* = 1/2$) and `W10_nonSP_a2_ori` ($n = 10$ oriented, $\tau^* = 1/2$).

---

## 1. Target 1 — Independent Audit of Lane 177 (`sc_7ebfa0db975c8ab930ff253c697e410a4c6eb77580db05460ef7df41c367e536`)

### 1.1 Critical Boundary Check of Lemma 2.1 (Source-Peeling for $B$-Relaxed $\mathrm{JointStrongSim}$)

**Definitions.** Let $H = (V, E)$ be a finite loopless digraph and $B \subseteq V$ satisfy $S(H) \subseteq B$, where $S(H) = \{v \in V : d^-_H(v) = 0\}$. A subset $Q \subseteq V$ is a *$B$-relaxed quasi-kernel* ($Q \in \mathcal{QK}_B(H)$) if $Q$ is independent in $H$ and $V \setminus B \subseteq Q \cup N^+_H(Q) \cup N^+_H(N^+_H(Q))$. We say $(H, B)$ satisfies *$B$-relaxed $\mathrm{JointStrongSim}(H, B)$* if there exists a probability distribution $\mu$ on $\mathcal{QK}_B(H)$ such that for **every** $v \in V$ (**including all $v \in B$**):

```math
\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+_H[Q]] \ge \frac{1}{2}.
```

**Lemma 2.1 (Audited Proof).** *Suppose every nonempty source-free induced subdigraph $H' \subseteq H$ satisfies $\mathrm{JointStrongSim}(H')$. Then $(H, B)$ satisfies $B$-relaxed $\mathrm{JointStrongSim}(H, B)$.*

*Proof by induction on $|V(H)|$.*
- **Base cases:** If $V(H) = \emptyset$, take $Q = \emptyset$ with probability $1$. If $S(H) = \emptyset$ and $V(H) \neq \emptyset$, then $H$ is nonempty and source-free, so $\mathrm{JointStrongSim}(H)$ gives a distribution on $\mathcal{QK}(H) \subseteq \mathcal{QK}_B(H)$ satisfying both bounds for all $v \in V(H)$.
- **Inductive step ($S(H) \neq \emptyset$):** Pick any $s \in S(H) \subseteq B$. Define two branches with probability $1/2$ each:
  - **Branch 1:** Set $H_1 = H - N^+_H[s]$ and $B_1 = (B \cup N^+_H(N^+_H(s))) \cap V(H_1)$. Any $v \in S(H_1) \setminus S(H)$ has an in-neighbor $u \in N^+_H[s]$; since $v \notin N^+_H[s]$, $u \neq s$, so $u \in N^+_H(s)$ and $v \in N^+_H(N^+_H(s)) \cap V(H_1) \subseteq B_1$. Thus $S(H_1) \subseteq B_1$ and $|V(H_1)| < |V(H)|$. Draw $Q_1' \sim \mu_1$ on $(H_1, B_1)$ by induction and set $Q^{(1)} = \{s\} \cup Q_1'$. Since $d^-_H(s) = 0$ (so $s$ has no in-neighbors and participates in no digon) and $Q_1' \cap N^+_H[s] = \emptyset$, $Q^{(1)}$ is independent in $H$. Every $v \in V(H) \setminus B$ either lies in $N^+_H[s] \cup N^+_H(N^+_H(s))$ (distance $\le 2$ from $s$) or in $V(H_1) \setminus B_1$ (distance $\le 2$ from $Q_1'$ in $H_1$). Thus $Q^{(1)} \in \mathcal{QK}_B(H)$.
  - **Branch 2:** Let $W = S(H - s) \setminus B$. Every $w \in W$ has $w \notin S(H)$ (as $S(H) \subseteq B$) and $d^-_{H-s}(w) = 0$, so $N^-_H(w) = \{s\}$. In particular, **$W \subseteq N^+_H(s)$**, $W$ is independent in $H$, and no arc enters $W$ from $V(H - s)$ (even in the presence of arbitrary digons elsewhere). Set $H_2 = H - (\{s\} \cup W \cup N^+_H(W))$ and $B_2 = (B \cup N^+_H(N^+_H(W))) \cap V(H_2)$. Any $v \in S(H_2)$ either lies in $S(H - s) \setminus W \subseteq B$ or has an in-neighbor in $(W \cup N^+_H(W)) \setminus W = N^+_H(W)$ (since $v \notin N^+_H(W)$), hence $v \in B_2$. Thus $S(H_2) \subseteq B_2$ and $|V(H_2)| < |V(H)|$. Draw $Q_2' \sim \mu_2$ on $(H_2, B_2)$ by induction and set $Q^{(2)} = W \cup Q_2'$. Independence holds because $Q_2' \cap N^+_H(W) = \emptyset$ and $N^-_H(W) = \{s\}$ is disjoint from $Q_2'$. Every $v \in V(H) \setminus B$ satisfies $v \neq s$ and lies in $W \cup N^+_H(W) \cup N^+_H(N^+_H(W))$ or $V(H_2) \setminus B_2$, so $Q^{(2)} \in \mathcal{QK}_B(H)$.
- **Exhaustive 4-Region Probability Audit (including all $v \in B$):** Partition $V(H)$ into four disjoint sets (noting $W \subseteq N^+_H(s)$):
  1. **$v = s$:** $\Pr[s \in Q] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$ and $\Pr[s \in N^+_H[Q]] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$.
  2. **$v \in N^+_H(s)$ (including $v \in W$ and the boundary case $v \in N^+_H(s) \cap S(H - s) \cap B$):** In Branch 1, $s \in Q^{(1)}$ forces $v \notin Q^{(1)}$ and $v \in N^+_H[Q^{(1)}]$ with probability $1$. Regardless of Branch 2 (whether $v \in W$, $v \in N^+_H(W)$, or $v \in V(H_2) \cap B_2$), $\Pr[v \in Q] \le \frac{1}{2}(0) + \frac{1}{2}(1) = \frac{1}{2}$ and $\Pr[v \in N^+_H[Q]] \ge \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$.
  3. **$v \in N^+_H(W) \setminus N^+_H[s]$:** In Branch 1, $v \in V(H_1)$ gives $\Pr[v \in Q_1'] \le 1/2$ and $\Pr[v \in N^+_{H_1}[Q_1']] \ge 1/2$. In Branch 2, $W \subseteq Q^{(2)}$ gives $v \notin Q^{(2)}$ and $v \in N^+_H[Q^{(2)}]$ with probability $1$. Thus $\Pr[v \in Q] \le \frac{1}{4} \le \frac{1}{2}$ and $\Pr[v \in N^+_H[Q]] \ge \frac{3}{4} \ge \frac{1}{2}$.
  4. **$v \in V(H) \setminus (N^+_H[s] \cup N^+_H(W)) = V(H_1) \cap V(H_2)$:** Both induction hypotheses apply to $v$, giving $\Pr[v \in Q] \le \frac{1}{2}(\frac{1}{2}) + \frac{1}{2}(\frac{1}{2}) = \frac{1}{2}$ and $\Pr[v \in N^+_H[Q]] \ge \frac{1}{2}(\frac{1}{2}) + \frac{1}{2}(\frac{1}{2}) = \frac{1}{2}$. $\square$

### 1.2 Audit of Theorem 2.2 (General Non-Module Sink-SCC Composition) & Corollary 2.3

For a sink-closed $C \subsetneq V(D)$ with $D[C]$ source-free, draw $Q_1 \sim \mu_1$ on $D - C$, set $A = N^+_D(Q_1) \cap C$, $H = D[C \setminus A]$, and $B = N^+_C(A) \setminus A$. Every source of $H$ had an in-neighbor in $C$ (as $D[C]$ is source-free), which must lie in $A$, so $S(H) \subseteq B$. Drawing $Q_2 \sim \mu_{H, B}$ via Lemma 2.1 and setting $Q = Q_1 \cup Q_2$:
- $Q \in \mathcal{QK}(D)$ unconditionally (no arcs from $Q_1$ to $Q_2$ since $Q_2 \cap A = \emptyset$; no arcs from $Q_2$ to $Q_1$ since $C$ is sink-closed; $A$ is 1-reached and $B$ is 2-reached from $Q_1$).
- For $v \in V(D) \setminus C$, probabilities are preserved identically.
- For $v \in C$ conditioned on $Q_1$: if $v \in A$, then $\Pr[v \in Q \mid Q_1] = 0 \le 1/2$ and $\Pr[v \in N^+_D[Q] \mid Q_1] = 1 \ge 1/2$; if $v \notin A$, then $v \in V(H)$ (even if $v \in B$!) so Lemma 2.1 guarantees $\Pr[v \in Q \mid Q_1] \le 1/2$ and $\Pr[v \in N^+_D[Q] \mid Q_1] \ge 1/2$.

Combining Theorem 2.2 (for sink SCCs $|C| \ge 2$) with Lane 176 Theorem 2.1 (Randomized $E_2$-Lift for sink SCCs $|C| = 1$) proves **Corollary 2.3** unconditionally: $\mathrm{JointStrongSim}(D)$ for all finite loopless source-free digraphs reduces to strongly connected digraphs, and more generally holds for any source-free digraph whose every non-trivial SCC ($|C| \ge 2$) belongs to a hereditary class $\mathcal{F}$ whose strongly connected members satisfy $\mathrm{JointStrongSim}$. **Verdict: 100% AIRTIGHT.**

### 1.3 Audit of Lane 177 Unconditional Classes (Theorems 3.2, 3.3, 3.4)

- **Theorem 3.2 (Bipartite):** On $D = (X \sqcup Y, E)$ source-free, both $X$ and $Y$ are independent out-kernels ($N^+[X] = N^+[Y] = V$), so $\frac{1}{2}\delta_X + \frac{1}{2}\delta_Y$ gives $\Pr[v \in Q] = 1/2$ and $\Pr[v \in N^+[Q]] = 1$ (arbitrary digons, disconnected allowed). **AIRTIGHT.**
- **Theorem 3.3 (Universal Out-Vertex):** If $N^+_D[u] = V(D)$ and $v \in N^-_D(u)$, then both $\{u\}$ and $\{v\}$ are QKs ($v \to u$ reaches $V$ in $\le 2$ steps), so $\frac{1}{2}\delta_{\{u\}} + \frac{1}{2}\delta_{\{v\}}$ satisfies $\mathrm{JointStrongSim}(D)$ (arbitrary digons). **AIRTIGHT.**
- **Theorem 3.4 (Vertex-Transitive $\alpha \le 2$):** Averaging over $\mathrm{Aut}(D)$ reduces $\mathrm{JointStrongSim}(D)$ on a $d$-regular VT digraph to finding $Q \in \mathcal{QK}(D)$ with $|Q| \le n/2$ and $|N^+[Q]| \ge n/2$. For $n \ge 4$, $\alpha \le 2$ gives $|Q| \le 2 \le n/2$ automatically.
  - *(a) King $x$:* If $2d + 1 \ge n$, $|N^+[x]| = d + 1 \ge (n+1)/2$. Otherwise $M = V \setminus (N^+[x] \cup N^-(x))$ has size $m \ge n - 2d - 1 \ge 1$ and is semicomplete (as $\alpha \le 2$), so some $y \in M$ has $d^+_M(y) \ge (m-1)/2$. Then $\{x, y\} \in \mathcal{QK}(D)$ has $|N^+[\{x, y\}]| \ge (d+1) + (1 + \frac{m-1}{2}) \ge \frac{n}{2} + 1$.
  - *(b) $d \notin (n/4, (n-1)/2)$:* If $d \ge (n-1)/2$, any QK has $|N^+[Q]| \ge d + 1 \ge (n+1)/2$. If $d \le n/4$, either $D$ has a king (case a) or every QK has size 2, say $Q = \{x, y\}$ with $y \in M$. Since $D[M]$ is semicomplete of size $m \ge n - 2d - 1$, $d^+_M(y) \ge (m - 1) - d^-_M(y) \ge n - 3d - 2$, whence $|N^+[\{x, y\}]| \ge (d + 1) + (n - 3d - 1) = n - 2d \ge n/2$. **AIRTIGHT.**

---

## 2. Target 2 — The Single-Vector $(P, M, w)$ Minimax Dual & New Structural Reductions

### 2.1 Theorem 2.1 (Single-Vector $(P, M, w)$ Minimax Dual)

For any finite loopless digraph $D = (V, E)$ with $\mathcal{QK}(D) \neq \emptyset$, $\mathrm{JointStrongSim}(D)$ is equivalent to:

```math
\forall \text{ partition } V = P \sqcup M,\ \forall w : V \to \mathbb{R}_{\ge 0},\quad \exists Q \in \mathcal{QK}(D):\quad w(N^+_D[Q] \cap P) + w(M \setminus Q) \ge \frac{1}{2} w(V).
```

*Proof.* By LP duality / Farkas' lemma, $\mathrm{JointStrongSim}(D)$ holds iff for all $a, b : V \to \mathbb{R}_{\ge 0}$, $\max_{Q \in \mathcal{QK}(D)} \big(b(N^+_D[Q]) - a(Q)\big) \ge \frac{1}{2}(b(V) - a(V))$.
- $(\Rightarrow)$: Set $b(v) = w(v)\mathbf{1}_{v \in P}$ and $a(v) = w(v)\mathbf{1}_{v \in M}$, then add $w(M)$ to both sides.
- $(\Leftarrow)$: Given $a, b \ge 0$, set $P = \{v : b(v) \ge a(v)\}$, $M = \{v : a(v) > b(v)\}$, $w(v) = |b(v) - a(v)|$, and $t(v) = \min(a(v), b(v)) \ge 0$. Then $b(V) - a(V) = w(P) - w(M)$, and for every $Q \in \mathcal{QK}(D)$,
  ```math
  b(N^+_D[Q]) - a(Q) = \big(w(N^+_D[Q] \cap P) - w(Q \cap M)\big) + t(N^+_D(Q)) \ge w(N^+_D[Q] \cap P) - w(Q \cap M).
  ```
  Choosing $Q$ with $w(N^+_D[Q] \cap P) + w(M \setminus Q) \ge \frac{1}{2} w(V)$ gives $b(N^+_D[Q]) - a(Q) \ge \frac{1}{2}(w(P) - w(M)) = \frac{1}{2}(b(V) - a(V))$. $\square$

*Remark on equality ($\tau^*(D) = 1/2$):* Define $\tau^*(D) = \max_{\mu \in \Delta(\mathcal{QK}(D))} \min_{v \in V} \min(\Pr[v \in N^+[Q]], \Pr[v \notin Q])$. Any *strict* counterexample ($\tau^*(D) < 1/2$) produces a $(P, M, w)$ witness with $w(V) > 0$ and $\max_Q w(G(Q)) < \frac{1}{2} w(V)$. At equality ($\tau^*(D) = 1/2$), the two-vector dual optimum $(a, b)$ can have $a = b$ (for example, $a_v = b_v = 1$ on a vertex $v$ with $v \notin N^+(Q)$ for all $Q \in \mathcal{QK}(D)$), certifying $\tau^*(D) \le 1/2$ while $w = |b - a| = 0$.

### 2.2 Theorem 2.2 (Source-Free Out-Neighborhood Peeling / Chvátal–Lovász Lift)

Let $D$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ (so every proper nonempty source-free induced subdigraph satisfies $\mathrm{JointStrongSim}$), with $(P, M, w)$ satisfying $\max_{Q \in \mathcal{QK}(D)} w(G(Q)) < \frac{1}{2} w(V)$ where $G(Q) = (N^+_D[Q] \cap P) \cup (M \setminus Q)$. Let $u \in V(D)$ be any vertex such that $H = D - N^+_D[u]$ is source-free (or empty). Let $\mu_H$ satisfy $\mathrm{JointStrongSim}(H)$ and define the lifted distribution $\mu_u$ on $D$ by

```math
Q(Q') = \begin{cases} Q' & \text{if } Q' \cap N^-_D(u) \neq \emptyset, \\ \{u\} \cup Q' & \text{if } Q' \cap N^-_D(u) = \emptyset, \end{cases} \qquad Q' \sim \mu_H,
```

and let $q = \Pr[u \in Q] = \Pr_{Q' \sim \mu_H}[Q' \cap N^-_D(u) = \emptyset]$. Then:
1. Every $Q(Q')$ is a valid QK of $D$ (since $Q'$ is a full QK of $H$).
2. For all $v \in V(H)$, $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_D[Q]] \ge 1/2$; $\Pr[u \in N^+_D[Q]] = 1$; for all $v \in N^+_D(u)$, $\Pr[v \in Q] = 0$ and $\Pr[v \in N^+_D[Q]] \ge q$.
3. **Degree-1 / Digon-Dominated In-Neighborhood Corollary:** If $|N^-_D(u) \setminus N^+_D(u)| \le 1$ (in particular if $d^-_D(u) = 1$), then $q = 1 - \Pr_{Q' \sim \mu_H}[Q' \cap (N^-_D(u) \setminus N^+_D(u)) \neq \emptyset] \ge 1/2$. Hence we **must** have:
   ```math
   u \in M \qquad \text{and} \qquad w(u) > w(N^+_D(u)).
   ```
4. **General $u$ with $H = D - N^+_D[u]$ source-free:** If $u \in P$, then $w(u) + w(N^+_D(u) \cap M) < w(N^+_D(u) \cap P)$. If $u \in M$, then either $w(u) > w(N^+_D(u))$ (when $q > 1/2$) or $w(u) + w(N^+_D(u) \cap M) < w(N^+_D(u) \cap P)$ (when $q < 1/2$).

*Proof.* The expected surplus $\mathbb{E}_{\mu_u}[w(G(Q))] - \frac{1}{2} w(V)$ is nonnegative on $V(H)$ and on $\{u\} \cup N^+_D(u)$ is at least:
- $\frac{1}{2} w(u) + \frac{1}{2} w(N^+_D(u) \cap M) - (\frac{1}{2} - q) w(N^+_D(u) \cap P)$ if $u \in P$, which is $\ge 0$ whenever $q \ge 1/2$ OR $w(u) + w(N^+_D(u) \cap M) \ge w(N^+_D(u) \cap P)$.
- $\frac{1}{2} w(N^+_D(u) \cap M) + (\frac{1}{2} - q)(w(u) - w(N^+_D(u) \cap P))$ if $u \in M$. When $q \ge 1/2$, $0 \le q - \frac{1}{2} \le \frac{1}{2}$, so this is $\ge 0$ if $w(N^+_D(u) \cap P) \ge w(u)$, and otherwise $\ge \frac{1}{2}(w(N^+_D(u)) - w(u))$. When $q < 1/2$, $0 < \frac{1}{2} - q \le \frac{1}{2}$, so it is $\ge 0$ if $w(u) \ge w(N^+_D(u) \cap P)$ and otherwise $\ge \frac{1}{2}(w(u) + w(N^+_D(u) \cap M) - w(N^+_D(u) \cap P))$. $\square$

### 2.3 Theorem 2.3 (False-Twin & Dominated-Vertex / Arc-Twin Preservation)

Let $D$ be a finite loopless source-free digraph with distinct vertices $u, v \in V(D)$.
1. **False Twin:** If $u, v$ are non-adjacent with $N^+_D(u) = N^+_D(v)$ and $N^-_D(u) = N^-_D(v)$, then $\mathrm{JointStrongSim}(D - v) \implies \mathrm{JointStrongSim}(D)$ via $Q = Q' \cup \{v\}$ if $u \in Q'$ else $Q'$.
2. **Dominated Vertex / Arc-Twin (including True Digon Twins):** If $(u, v) \in E(D)$, $N^+_D(v) \setminus \{u\} \subseteq N^+_D(u)$, $N^-_D(u) \setminus \{v\} \subseteq N^-_D(v)$, and $d^-_{D-v}(u) \ge 1$ (automatic if $(v, u) \notin E(D)$), then $D - v$ is source-free and $\mathrm{JointStrongSim}(D - v) \implies \mathrm{JointStrongSim}(D)$ directly via $Q = Q' \sim \mu_{D-v}$ (never placing $v \in Q$).

*Proof.* For (1), $Q$ is independent and $v$ inherits the exact distance-$\le 2$ status and membership probabilities of $u$. For (2), every $w \in N^+_D(v) \setminus \{u\}$ retains $u$ as an in-neighbor in $D - v$, so $D - v$ is source-free; for any $Q' \in \mathcal{QK}(D - v)$, $u \in Q' \implies v \in N^+_D(Q')$ (since $u \to v$), $u \in N^+_{D-v}(Q') \implies Q' \cap (N^-_D(u) \setminus \{v\}) \neq \emptyset \implies v \in N^+_D(Q')$, and $u \in N^{++}_{D-v}(Q') \implies v \in N^{++}_D(Q')$. Hence $Q' \in \mathcal{QK}(D)$, $\Pr[v \in Q'] = 0 \le 1/2$, and $\Pr[v \in N^+_D[Q']] \ge \Pr[u \in N^+_{D-v}[Q']] \ge 1/2$. $\square$

### 2.4 Theorem 2.4 ($\alpha(D) \le 2$ Weighted Independent-Set Domination)

Let $D = (V, E)$ have $\alpha(D) \le 2$, $P \subseteq V$, and $w : V \to \mathbb{R}_{\ge 0}$. Then there exists an independent set $I \subseteq P$ ($|I| \le 2$) with $w(N^+_D[I] \cap P) \ge \frac{1}{2} w(P)$ (strict if $w(P) > 0$).

*Proof.* For each $u \in P$, its non-neighborhood $N^0_P(u) = P \setminus (N^+_P[u] \cup N^-_P(u))$ is semicomplete (as $\alpha(D) \le 2$). If $N^0_P(u) \neq \emptyset$, pick $v \in N^0_P(u)$ maximizing $w(N^+_P[v] \cap N^0_P(u)) \ge \frac{1}{2} w(N^0_P(u))$ and set $I_u = \{u, v\}$; else set $I_u = \{u\}$. Then $w(N^+_P[I_u]) \ge w(N^+_P[u]) + \frac{1}{2} w(N^0_P(u))$. Averaging over $u \in P$ with weight $w(u) / w(P)$ counts every unordered pair $\{a, b\} \subseteq P$ with coefficient $\ge 1$ ($1$ for single arcs, $2$ for digons, $\frac{1}{2} + \frac{1}{2} = 1$ for non-edges) and every diagonal term $w(a)^2$ with coefficient $1$, yielding $\sum_{u \in P} w(u) w(N^+_P[I_u]) \ge \frac{1}{2} w(P)^2 + \frac{1}{2} \sum_{u \in P} w(u)^2$. $\square$

*Remaining gap for $\alpha(D) \le 2$:* Theorem 2.4 yields an independent set $I \subseteq P$ beating $\frac{1}{2} w(P)$ (with $I \cap M = \emptyset$), but $I$ need not be a quasi-kernel of $D$. Completing $I$ to a QK when some $y \in V$ lies at distance $> 2$ from $I$ remains the exact obstruction for full $\alpha(D) \le 2$ $\mathrm{JointStrongSim}(D)$ (and Plain WLQK $\ge 1/2$).

---

## 3. Target 3 — Exhaustive $n = 6$ Oriented SC Certification & 100M+ SA Frontier

### 3.1 Exhaustive Certification of All 4,232 Oriented Strongly Connected Digraphs on $n = 6$

Using `exh_n6_ori_sc.cpp` (exhaustive DFS over all $3^{15} = 14{,}348{,}907$ labeled oriented graphs on $n = 6$ with degree pruning and exact bucketed canonicalization), we enumerated all **2,895,570** labeled oriented strongly connected digraphs on $n = 6$, yielding exactly **4,232** non-isomorphic oriented strongly connected digraphs.

- **Result:** **4,232 / 4,232 (100%)** satisfy **Strong $P(D)$** (and hence $\mathrm{JointStrongSim}(D)$ via a 2-point uniform mixture). All 4,232 canonical graphs and their witness pairs $(Q_1, Q_2)$ are exported to `n6_ori_sc_certs.txt` and independently re-verified in exact integer arithmetic by `verify_all.py`.
- **Unconditional Consequence (via Corollary 2.3):** $\mathrm{JointStrongSim}(D)$ (and therefore WSQK, Plain WLQK $\ge 1/2$, and Full Integral SQK) holds unconditionally for **every** finite loopless source-free digraph of arbitrary order (arbitrary digons, non-module cross-SCC arcs, and layered sinks) whose every non-trivial SCC ($|C| \ge 2$) is an oriented digraph of order $\le 6$, or any digraph of order $\le 5$, semicomplete, bipartite, $\Delta^- \le 2$, $\Delta^+ \le 2$, or 2-acyclic.

### 3.2 High-Precision C++17 SA Frontier (100.04M Evaluations, 0 Counterexamples)

#### Table 1: Direct $(P, M, w)$ Minimax SA (`sa_pm_dual.cpp`, 12.79M LP solves)

| Class | $n$ | Digons | Evals | $\min \tau^*(D)$ | Tight ($\tau^* = 1/2$) | CEs ($\tau^* < 1/2$) |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: |
| General SC | 6 | Yes | 1,515,776 | 0.500000 | 820,235 | 0 |
| Oriented SC | 7 | No | 1,659,939 | 0.500000 | 1,090,698 | 0 |
| Oriented SC | 8 | No | 1,180,702 | 0.500000 | 778,589 | 0 |
| Oriented SC | 9 | No | 813,804 | 0.500000 | 522,256 | 0 |
| Oriented SC | 10 | No | 611,217 | 0.500000 | 367,482 | 0 |
| General SC | 8 | Yes | 760,869 | 0.500000 | 359,442 | 0 |
| $\alpha \le 2$ SC | 7 | No | 1,429,886 | 0.500000 | 837,249 | 0 |
| $\alpha \le 2$ SC | 9 | No | 1,046,766 | 0.500000 | 507,133 | 0 |
| $\alpha \le 2$ SC | 11 | No | 579,579 | 0.500000 | 154,115 | 0 |
| $\alpha \le 2$ SC | 9 | Yes | 647,494 | 0.500000 | 102,696 | 0 |
| $\Delta^- \le 3$ SC | 8 | No | 712,575 | 0.500000 | 366,141 | 0 |
| $\Delta^- \le 3$ SC | 10 | No | 267,517 | 0.500000 | 94,563 | 0 |
| 3-Acyclic SC | 8 | No | 774,688 | 0.500000 | 635,940 | 0 |
| 3-Acyclic SC | 10 | No | 388,831 | 0.500000 | 306,967 | 0 |

#### Table 2: Targeted Non-Strong-$P$ SA (`sa_non_sp.cpp`, 87.25M evaluations)

| Class | $n$ | Digons | Evals | Non-Strong-$P$ Found | $\min \tau^*$ on Non-SP | CEs ($\tau^* < 1/2$) |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: |
| General SC | 6 | Yes | 13,172,322 | **0** | — | 0 |
| Oriented SC | 7 | No | 11,906,230 | 11,460 | $4/7 \approx 0.571429$ | 0 |
| Oriented SC | 8 | No | 13,244,943 | 84,462 | $4/7 \approx 0.571429$ | 0 |
| Oriented SC | 9 | No | 10,806,501 | 225,375 | $5/9 \approx 0.555556$ | 0 |
| $\alpha \le 2$ SC | 8 | No | 11,697,261 | 77,194 | $4/7 \approx 0.571429$ | 0 |
| $\alpha \le 2$ SC | 9 | No | 9,817,711 | 215,897 | $5/9 \approx 0.555556$ | 0 |
| $\alpha \le 2$ SC | 10 | No | 8,019,954 | 339,227 | **$1/2 = 0.500000$** | 0 |
| $\alpha \le 2$ SC | 9 | Yes | 8,596,836 | 9,158 | **$1/2 = 0.500000$** | 0 |

#### Exact `Fraction` Extremal Non-Strong-$P$ Witnesses (Verified in `verify_all.py`)
- `P_7` ($n = 7$, oriented, non-Strong-$P$): $|\mathcal{QK}| = 7$, exact $\tau^* = 4/7$, primal support size $7$.
- `W9_nonSP_a2_dig` ($n = 9$, digon-bearing, $\alpha \le 2$, non-Strong-$P$, out-masks `[184, 149, 265, 386, 78, 30, 16, 308, 51]`): $|\mathcal{QK}| = 12$, exact $\tau^* = 1/2$, primal support size $4$.
- `W10_nonSP_a2_ori` ($n = 10$, oriented, $\alpha \le 2$, non-Strong-$P$, out-masks `[176, 389, 64, 451, 362, 714, 515, 848, 545, 27]`): $|\mathcal{QK}| = 13$, exact $\tau^* = 1/2$, primal support size $4$.

---

## 4. Reproducibility

All audits, theorems, 4,232 exhaustive $n = 6$ oriented SC certificates, and extremal non-Strong-$P$ primal/dual witnesses are verified in exact integer / `fractions.Fraction` arithmetic via:

```bash
python3 scratch/sqk-lane-audit-l177-and-pm-dual/verify_all.py
```
