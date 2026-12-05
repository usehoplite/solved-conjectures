# SQK Lane 197 — Independent Audit of Lane 194, Universal $|K| \le 3$ Kernel Theorem, and Broad $\mathrm{HDLottery}_{-v}$ Closures

**Workspace:** `scratch/sqk-lane-audit-l194-outstar-cl-k3-and-hdlottery-minus-v/` (no tracked repository or Lean files modified).
**Source-access disclosure:** Lane 194's `scratch/` directory resides in an isolated thread workspace; every theorem, edge case, and closure below was independently re-derived and proved from first principles, and verified with exact integer / `fractions.Fraction` arithmetic in `verify_all.py`.

---

## Executive Summary

| Target | Result | Verdict / Status |
| :--- | :--- | :--- |
| **1.1** Lane 194 Thm 3.1 (Out-Star Chvátal–Lovász) | Proved from first principles (all digons, sinks, sources, disconnected); generalized to **Kernel-Perfect CL Lemma** | **100% AIRTIGHT** (1,500/1,500 + 500/500 exact checks) |
| **1.2** Lane 194 Thm 3.2 (Universal $\|K\| \le 2$ Kernel Theorem) | Proved from first principles AND **UPGRADED**: $\mathrm{HDLottery}_{-v}(D)$ holds for **ALL $v \in V(D)$** even with **arbitrary digons** (not only oriented $\|K\|=2$) | **100% AIRTIGHT + UPGRADED** (1,000/1,000 exact `Fraction`) |
| **1.3** $\mathrm{HDLottery}_{-v}(S)$ Unconditional Closures | $v \in Z_0(S)$ ($\iff \mathrm{JointStrongSim}$), $\|K\|=1$, Bipartite (full $\mathrm{HDLottery}$), **1-OKP** (new via $C_{2k+1}$ blow-up), all $\|K\| \le 2$; **2-OKP precision catch** on $D_4$ at $v=3$ (disjoint QK pairs give $\le 1/4 < 1/2$; overlapping pair $(\{1,3\},\{3\})$ needed) | **AIRTIGHT + 1 PRECISION CATCH** |
| **2** Universal $\|K\| = 3$ Kernel Theorem | **PROVED UNCONDITIONALLY** (arbitrary digons, sinks, non-SC): every source-free digraph with out-kernel $\|K\| \le 3$ satisfies **Strong $P(D)$** (disjoint $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V$), **$\mathrm{JointStrongSim}(D)$**, **$\mathrm{HDLottery}_{-v}(D)$ for all $v \notin K$**, and **$\mathrm{HDLottery}_{-v}(D)$ for all $v \in K$** whenever no QK is disjoint from $K$ | **PROVED** (2,000/2,000 constructive exact `Fraction`; 0/30,000 C++17 SA fails) |
| **3** Broad $\mathrm{HDLottery}_{-v}(S)$ Closures | **PROVED:** Full $\mathrm{HDLottery}(S)$ for all source-free **Semicomplete**, **Extended Semicomplete**, and **Quasi-Transitive** digraphs (arbitrary digons); $\mathrm{HDLottery}_{-v}(S)$ for all **1-OKP** digraphs (all $v$) and all **$\alpha(S) \le 2, \|V \setminus K(S)\| \le 2$** at every king $v \in K(S)$ (and $v \in Z_0(S)$) via Blow-Up Equivalence | **PROVED** (0/2,090 Strong-$P$ + 0/814 $Z_0$-in + 0/1,369 2-OKP + 0/620 $\alpha \le 2$ fails) |

---

## Definitions & Conventions

Let $D = (V, A)$ be a finite loopless digraph (digons, sinks, and non-strongly-connected digraphs allowed unless stated otherwise).
- $N^+_D(v) = \{u \in V : (v, u) \in A\}$, $N^-_D(v) = \{u \in V : (u, v) \in A\}$, $N^+_D[S] = S \cup \bigcup_{s \in S} N^+_D(s)$.
- $D$ is **source-free** if $N^-_D(v) \neq \emptyset$ for all $v \in V$.
- A **quasi-kernel** $Q \in \mathcal{QK}(D)$ is an independent set such that $V = Q \cup N^+_D(Q) \cup N^+_D(N^+_D(Q))$.
- An **out-kernel** $K$ is an independent set with $N^+_D[K] = V$. A digraph $H$ is **out-kernel-perfect (1-OKP)** if every induced subdigraph of $H$ has an out-kernel. A digraph $D$ is **2-OKP** if $V(D) = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ both 1-OKP.
- **Strong $P(D)$:** $\exists Q_1, Q_2 \in \mathcal{QK}(D)$ with $Q_1 \cap Q_2 = \emptyset$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V$ (strictly stronger than **2-Disjoint-QKs**, which omits the full-coverage condition).
- **$\mathrm{JointStrongSim}(D)$ (JSS):** $\exists \mu \in \Delta(\mathcal{QK}(D))$ such that $\forall u \in V$, $\Pr_\mu[u \in Q] \le \frac{1}{2}$ and $\Pr_\mu[u \in N^+_D[Q]] \ge \frac{1}{2}$.
- **$\mathrm{HDLottery}(S)$:** $\exists \mu \in \Delta(\mathcal{QK}(S))$ such that $\forall u \in V(S)$, $\Pr_\mu[u \in Q] \le \frac{1}{2}$ and $\frac{1}{2}\Pr_\mu[u \in Q] + \Pr_\mu[u \in N^+_S(Q)] \ge \frac{1}{2}$.
- **$\mathrm{HDLottery}_{-v}(S)$:** $\exists \mu \in \Delta(\mathcal{QK}(S))$ such that:
  1. $\forall u \in V(S) \setminus \{v\}$: $\Pr_\mu[u \in Q] \le \frac{1}{2}$ and $\Pr_\mu[u \in N^+_S[Q]] \ge \frac{1}{2}$;
  2. At $v$: $\frac{1}{2}\Pr_\mu[v \in Q] + \Pr_\mu[v \in N^+_S(Q)] \ge \frac{1}{2}$ (note $\Pr_\mu[v \in Q]$ is unconstrained in $[0, 1]$).
- $Z_0(S) := \{v \in V(S) : \forall Q \in \mathcal{QK}(S),\ v \notin Q\}$.

---

## Target 1: Independent Audit of Lane 194

### 1.1 Theorem 3.1 (Out-Star Chvátal–Lovász Lemma) — **100% AIRTIGHT**

**Theorem 1.1 (Out-Star Chvátal–Lovász).** *For every finite loopless digraph $D = (V, A)$ (digons, sinks, sources, disconnected allowed), every $a_1 \in V$, and every independent set $B \subseteq N^+_D(a_1)$ (possibly empty), there exists $Q \in \mathcal{QK}(D)$ disjoint from $F := (N^+_D(a_1) \cup N^+_D(B)) \setminus (\{a_1\} \cup B)$.*

**Proof.** Let $S_0 := \{a_1\} \cup B$ and $R := V \setminus (S_0 \cup F) = V \setminus (N^+_D[a_1] \cup N^+_D[B])$. By Chvátal–Lovász (1974), $D[R]$ has a quasi-kernel $Q_R \in \mathcal{QK}(D[R])$ ($Q_R = \emptyset$ if $R = \emptyset$). Since $R \cap (N^+_D(a_1) \cup N^+_D(B)) = \emptyset$, there are **no arcs from $S_0$ to $Q_R$**.
- **Case 1 ($a_1 \notin N^+_D(Q_R)$):** Set $Q := Q_R \cup \{a_1\}$. Since there are no arcs between $a_1$ and $Q_R$, $Q$ is independent. Every $x \in R$ is 2-reached by $Q_R$; $a_1 \in Q$; every $x \in N^+_D(a_1)$ (including $B$) is at distance $1$ from $a_1$; and every $x \in N^+_D(B)$ is at distance $\le 2$ from $a_1$ via $a_1 \to b \to x$. Since $Q \subseteq R \cup \{a_1\}$, $Q \cap F = \emptyset$.
- **Case 2 ($a_1 \in N^+_D(Q_R)$):** Set $B' := B \setminus N^+_D(Q_R)$ and $Q := Q_R \cup B'$. Since $B$ is independent, there are no arcs from $B'$ to $Q_R$ (as $Q_R \subseteq R$), and no arcs from $Q_R$ to $B'$ (by definition of $B'$), $Q$ is independent. Every $x \in R$ is 2-reached by $Q_R$; $a_1 \in N^+_D(Q_R)$ is at distance $1$, so all of $N^+_D(a_1)$ is at distance $\le 2$ from $Q_R$; and for every $x \in N^+_D(B)$ with $b \to x$ ($b \in B$), either $b \in B' \subseteq Q$ (distance $1$) or $b \in N^+_D(Q_R)$ (distance $\le 2$). Since $Q \subseteq R \cup B$, $Q \cap F = \emptyset$. $\blacksquare$

**Edge-case audit:** Digons $a_1 \leftrightarrow b$ ($b \in B$) place $a_1 \in N^+_D(B)$, which is explicitly excluded from $F$, and neither Case 1 ($Q \cap B = \emptyset$) nor Case 2 ($a_1 \notin Q$) places both endpoints in $Q$. Digons between $B$ and $N^+_D(B)$ do not affect $Q$ since $Q_R \subseteq R$ is disjoint from $N^+_D(B)$. Empty $B$, sinks, sources, and disconnected components are all handled without modification. Verified constructively on **1,500/1,500** random and adversarial instances (`verify_all.py`, Suite 1.1).

---

### 1.2 Theorem 3.2 (Universal $|K| \le 2$ Kernel Theorem) — **100% AIRTIGHT + UPGRADED TO ARBITRARY DIGONS**

**Theorem 1.2 (Universal $|K| \le 2$ Kernel Theorem — Upgraded).** *Let $D = (V, A)$ be any finite loopless source-free digraph (arbitrary digons, sinks, non-SC allowed) with an out-kernel $K$ of size $|K| \le 2$. Then:*
1. *There exists $Q_2 \in \mathcal{QK}(D)$ disjoint from $K$, hence Strong $P(D)$ and $\mathrm{JointStrongSim}(D)$ hold via $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$.*
2. *$\mathrm{HDLottery}_{-v}(D)$ holds for **EVERY** $v \in V(D)$ — unconditionally, including digon-bearing $|K| = 2$ digraphs (upgrading Lane 194's oriented-only $|K|=2$ clause).*

**Proof.**
- **Part 1 (Disjoint $Q_2$ from $K$):** Since $D$ is source-free and $K$ is independent, every $k \in K$ has $N^-_D(k) \neq \emptyset$ and $N^-_D(k) \subseteq V \setminus K$.
  - If $|K| = 1$ ($K = \{k_1\}$), pick $a_1 \in N^-_D(k_1)$ and apply Theorem 1.1 with $B = \emptyset$ to obtain $Q_2$ disjoint from $N^+_D(a_1) \ni k_1$.
  - If $|K| = 2$ ($K = \{k_1, k_2\}$), pick $a_1 \in N^-_D(k_1)$ and $a_2 \in N^-_D(k_2)$. Since $|H| \le 2$ for $H = \{a_1, a_2\}$, $D[H]$ is out-kernel-perfect (either $a_1 = a_2$, or $a_1 \to a_2$, or $a_2 \to a_1$, or $\{a_1, a_2\}$ is independent). Applying Theorem 2.1 (Kernel-Perfect CL Lemma below; or Theorem 1.1 when $a_1 = a_2$ or $a_1 \to a_2$ / $a_2 \to a_1$, and plain CL on independent $\{a_1, a_2\}$) yields $Q_2 \in \mathcal{QK}(D)$ disjoint from $N^+_D(H) \setminus H \supseteq \{k_1, k_2\} = K$.
  - Since $K$ is an out-kernel and $Q_2 \cap K = \emptyset$, $(K, Q_2)$ certifies Strong $P(D)$ and $\frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ certifies $\mathrm{JointStrongSim}(D)$.
- **Part 2 ($\mathrm{HDLottery}_{-v}(D)$ for ALL $v \in V(D)$):**
  - If $v \notin K$: since $K$ is an out-kernel, $v \in N^+_D(K)$, so $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ gives $\Pr[v \in N^+(Q)] \ge \frac{1}{2}$ and satisfies $\mathrm{HDLottery}_{-v}(D)$.
  - If $|K| = 1$ and $v = k_1$: $\mu = \delta_{\{k_1\}}$ gives $\frac{1}{2}(1) + 0 = \frac{1}{2}$ at $k_1$, and for all $u \neq k_1$, $\Pr[u \in Q] = 0 \le \frac{1}{2}$ and $\Pr[u \in N^+[Q]] = 1 \ge \frac{1}{2}$.
  - If $|K| = 2$ and $v \in K$, WLOG $v = k_1$: pick any $a_2 \in N^-_D(k_2)$ (so $a_2 \notin K$ and $a_2 \to k_2$). Set $R := V \setminus (N^+_D[k_1] \cup N^+_D[a_2])$ (so $k_1, k_2, a_2 \notin R$), and let $Q_R \in \mathcal{QK}(D[R])$. There are no arcs from $\{k_1, a_2\}$ to $Q_R$. Consider the three exhaustive cases for the relation between $k_1$ and $a_2$:
    1. **$k_1 \to a_2$** (allowing a digon $a_2 \to k_1$):
       - If $k_1 \notin N^+_D(Q_R)$, set $Q' := Q_R \cup \{k_1\}$. Independent; 2-reaches $R$, $N^+_D[k_1]$ (dist $\le 1$), and $N^+_D(a_2)$ (dist $\le 2$ via $k_1 \to a_2$, covering $k_2$). Here $Q' \cap K = \{k_1\}$.
       - If $k_1 \in N^+_D(Q_R)$, set $Q' := Q_R \cup (\{a_2\} \setminus N^+_D(Q_R))$. Independent; 2-reaches $R$, $N^+_D[k_1]$ (dist $\le 2$), and $N^+_D[a_2]$ (dist $\le 2$). Here $Q' \cap K = \emptyset$ and $k_1 \in N^+_D(Q')$.
    2. **$k_1 \not\to a_2$ and $a_2 \to k_1$:**
       - If $a_2 \notin N^+_D(Q_R)$, set $Q' := Q_R \cup \{a_2\}$. Independent; 2-reaches $R$, $N^+_D[a_2]$ (dist $\le 1$, covering $k_1, k_2$), and $N^+_D(k_1)$ (dist $\le 2$ via $a_2 \to k_1$). Here $Q' \cap K = \emptyset$ and $k_1 \in N^+_D(Q')$.
       - If $a_2 \in N^+_D(Q_R)$ and $k_1 \in N^+_D(Q_R)$, set $Q' := Q_R$. Independent; 2-reaches $R, N^+_D[k_1], N^+_D[a_2]$. Here $Q' \cap K = \emptyset$ and $k_1 \in N^+_D(Q')$.
       - If $a_2 \in N^+_D(Q_R)$ and $k_1 \notin N^+_D(Q_R)$, set $Q' := Q_R \cup \{k_1\}$. Independent; 2-reaches $R$, $N^+_D[k_1]$ (dist $\le 1$), and $N^+_D[a_2]$ (dist $\le 2$ via $Q_R \to a_2$). Here $Q' \cap K = \{k_1\}$.
    3. **$k_1 \not\to a_2$ and $a_2 \not\to k_1$ ($\{k_1, a_2\}$ independent):**
       - Set $Q' := Q_R \cup (\{k_1, a_2\} \setminus N^+_D(Q_R))$. Independent; 2-reaches $R$, $N^+_D[k_1]$, and $N^+_D[a_2]$. Here $k_2 \notin Q'$, and either $k_1 \in Q'$ or $k_1 \in N^+_D(Q')$.
    In every case, $Q' \in \mathcal{QK}(D)$ has $k_2 \notin Q'$ and $k_1 \in N^+_D[Q']$. Therefore $\mu := \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q'}$ satisfies:
    - For $u \neq k_1$: $\Pr[u \in Q] \le \frac{1}{2}$ (as $k_2 \notin Q'$ and $u \notin K$ for $u \neq k_1, k_2$) and $\Pr[u \in N^+[Q]] \ge \frac{1}{2}$ (as $K$ is an out-kernel).
    - At $k_1$: either $k_1 \in Q'$ ($\Pr[k_1 \in Q] = 1 \implies \frac{1}{2}(1) + 0 = \frac{1}{2}$) or $k_1 \in N^+_D(Q')$ ($\frac{1}{2}(\frac{1}{2}) + \frac{1}{2} = \frac{3}{4} \ge \frac{1}{2}$). $\blacksquare$

Verified constructively in exact `Fraction` arithmetic on **1,000/1,000** instances (100 $|K|=1$, 450 oriented $|K|=2$, 450 digon-bearing $|K|=2$; Suite 1.2).

---

### 1.3 $\mathrm{HDLottery}_{-v}(S)$ Unconditional Closures & 2-OKP Precision Catch

- **$v \in Z_0(S)$ ($\iff \mathrm{JointStrongSim}(S)$):** **AIRTIGHT.** For any $\mu \in \Delta(\mathcal{QK}(S))$, $\Pr_\mu[v \in Q] = 0 \le \frac{1}{2}$, so $\Pr_\mu[v \in N^+_S[Q]] = \Pr_\mu[v \in N^+_S(Q)] = \frac{1}{2}\Pr_\mu[v \in Q] + \Pr_\mu[v \in N^+_S(Q)]$. The linear constraints are identical.
- **$|K| = 1$ and $|K| = 2$ (oriented & digon):** **AIRTIGHT + UPGRADED** (proved in Theorem 1.2 above).
- **Bipartite digraphs ($V = A \sqcup B$, both independent):** **AIRTIGHT.** Since $S$ is source-free, $A$ and $B$ are disjoint out-kernels, so $\mu = \frac{1}{2}\delta_A + \frac{1}{2}\delta_B$ certifies **full $\mathrm{HDLottery}(S)$** with value $\frac{3}{4} \ge \frac{1}{2}$ at every vertex.
- **1-OKP (Kernel-Perfect) digraphs (strictly generalizing bipartite):** **PROVED** in Target 3 (Corollary 3.2) via Blow-Up Equivalence ($S[v \leftarrow C_{2k+1}(1,\dots,k)]$ is 2-OKP).
- **Precision Catch on General 2-OKP:** General 2-OKP digraphs ($V = V_1 \sqcup V_2$ with $D[V_i]$ 1-OKP) satisfy Strong $P(S)$, **but Strong $P(S)$ alone does NOT certify $\mathrm{HDLottery}_{-v}(S)$** when $v \in Q_1 \setminus N^+_S(Q_2)$. Explicitly, the 4-vertex oriented SC 2-OKP digraph $D_4$ ($0 \to 1, 0 \to 2, 1 \to 2, 2 \to 3, 3 \to 0$; 2-OKP partition $V_1=\{0,1\}, V_2=\{2,3\}$) has $\mathcal{QK}(D_4) = \{\{0\}, \{1,3\}, \{3\}\}$ and $N^-(3) = \{2\} \subseteq Z_0(D_4)$. Every disjoint QK pair gives $\le \frac{1}{4} < \frac{1}{2}$ at $v = 3$, whereas the **overlapping** pair $\frac{1}{2}\delta_{\{1,3\}} + \frac{1}{2}\delta_{\{3\}}$ certifies exact $\mathrm{HDLottery}_{-3}(D_4) = \frac{1}{2}$. Empirically, **1,369/1,369** random 2-OKP digraphs pass $\mathrm{HDLottery}_{-v}(S)$, leaving a direct universal proof for general 2-OKP (beyond 1-OKP) as a clean open subproblem.

---

## Target 2: Kernel-Perfect Chvátal–Lovász & Universal $|K| = 3$ Kernel Theorem

### 2.1 Kernel-Perfect Chvátal–Lovász Lemma

**Theorem 2.1 (Kernel-Perfect Chvátal–Lovász Lemma).** *Let $D = (V, A)$ be ANY finite loopless digraph (digons, sinks, sources, disconnected allowed) and let $H \subseteq V$ be any subset whose induced subdigraph $D[H]$ is **out-kernel-perfect** (1-OKP). Then there exists $Q \in \mathcal{QK}(D)$ such that:*
1. $Q \cap (N^+_D(H) \setminus H) = \emptyset$, and
2. $H \subseteq N^+_D[Q]$.

**Proof.** Let $F := N^+_D(H) \setminus H$ and $R := V \setminus (H \cup F) = V \setminus N^+_D[H]$. Let $Q_R \in \mathcal{QK}(D[R])$ by Chvátal–Lovász. Since $R \cap N^+_D[H] = \emptyset$, there are no arcs from $H$ to $Q_R$. Set $H' := H \setminus N^+_D(Q_R)$. Since $D[H]$ is 1-OKP, $D[H']$ has an out-kernel $K_{H'}$ ($K_{H'} = \emptyset$ if $H' = \emptyset$). Define $Q := Q_R \cup K_{H'}$.
- **Independence:** $Q_R$ and $K_{H'}$ are independent; no arcs from $K_{H'} \subseteq H$ to $Q_R \subseteq R$; no arcs from $Q_R$ to $K_{H'} \subseteq H' = H \setminus N^+_D(Q_R)$.
- **Coverage of $H$ and 2-reachability:** Every $h \in H \setminus H'$ lies in $N^+_D(Q_R) \subseteq N^+_D[Q]$, and every $h \in H'$ lies in $N^+_D[K_{H'}] \subseteq N^+_D[Q]$, so $H \subseteq N^+_D[Q]$. Consequently every $x \in N^+_D(H)$ is at distance $\le 2$ from $Q$, and every $x \in R$ is 2-reached by $Q_R \subseteq Q$. Since $V = R \cup H \cup N^+_D(H)$, $Q \in \mathcal{QK}(D)$.
- **Avoidance:** $Q \subseteq R \cup H$, which is disjoint from $F = N^+_D(H) \setminus H$. $\blacksquare$

*(Note: Theorem 2.1 strictly generalizes both classical Chvátal–Lovász [$H$ independent] and Theorem 1.1 [$H = \{a_1\} \cup B$, which is 1-OKP because every subset of $H$ containing $a_1$ has out-kernel $\{a_1\}$, and every subset of $B$ is independent].)*

**Lemma 2.2 (3-Vertex 1-OKP Classification).** *Of the $2^6 = 64$ labeled loopless digraphs on $3$ vertices, $62$ are 1-OKP; the ONLY $2$ non-1-OKP 3-vertex digraphs are the two orientations of the pure directed 3-cycle $C_3$ (no digons).*
*(Verified exhaustively in Suite 2.1.)*

---

### 2.2 Universal $|K| \le 3$ Kernel Theorem (Arbitrary Digons, Sinks, Non-SC)

**Theorem 2.3 (Universal $|K| \le 3$ Kernel Theorem).** *Every finite loopless source-free digraph $D = (V, A)$ (arbitrary digons, sinks, non-SC allowed) with an out-kernel $K$ of size $|K| \le 3$ satisfies:*
1. **Strong $P(D)$:** *there exist two disjoint quasi-kernels $Q_1, Q_2 \in \mathcal{QK}(D)$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V$;*
2. **$\mathrm{JointStrongSim}(D)$** *and* **$\mathrm{HDLottery}_{-v}(D)$ for all $v \notin K$** *(via $\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$);*
3. *Furthermore, whenever $D$ has NO quasi-kernel disjoint from $K$, $\mathrm{HDLottery}_{-v}(D)$ holds for **ALL** $v \in V(D)$ (including $v \in K$).*

**Proof.** The case $|K| \le 2$ is Theorem 1.2. Let $K = \{k_1, k_2, k_3\}$ be an independent out-kernel of $D$.
- **Case 1:** There exists $Q_2 \in \mathcal{QK}(D)$ with $Q_2 \cap K = \emptyset$. Set $Q_1 := K$. Then $Q_1 \cap Q_2 = \emptyset$, $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq N^+_D[K] = V$, and for every $v \notin K$, $v \in N^+_D(K)$ so $\frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ certifies $\mathrm{JointStrongSim}(D)$ and $\mathrm{HDLottery}_{-v}(D)$.
- **Case 2:** Every $Q \in \mathcal{QK}(D)$ intersects $K$. For $i \in \{1, 2, 3\}$ (indices mod $3$), let $A_i := N^-_D(k_i)$. Since $D$ is source-free and $K$ is independent, each $A_i$ is nonempty and $A_i \subseteq V \setminus K$.
  - **Step 2.1 (Forced Complete One-Way $C_3$ Blow-Up on $A_1, A_2, A_3$):** For any $a_1 \in A_1, a_2 \in A_2, a_3 \in A_3$, set $H := \{a_1, a_2, a_3\} \subseteq V \setminus K$. Since $K \subseteq N^+_D(H) \setminus H$, Theorem 2.1 implies $D[H]$ cannot be 1-OKP (otherwise there would exist $Q \in \mathcal{QK}(D)$ disjoint from $K$). By Lemma 2.2, $a_1, a_2, a_3$ are pairwise distinct and $D[\{a_1, a_2, a_3\}] \cong C_3$. Thus $A_1, A_2, A_3$ are pairwise disjoint. Fixing $(a_1^0, a_2^0, a_3^0) \in A_1 \times A_2 \times A_3$ and relabeling WLOG so $a_1^0 \to a_2^0 \to a_3^0 \to a_1^0$, applying the $C_3$ condition first to $(a_1, a_2^0, a_3^0)$, $(a_1^0, a_2, a_3^0)$, $(a_1^0, a_2^0, a_3)$ and then to $(a_1^0, a_2, a_3)$, $(a_1, a_2^0, a_3)$, $(a_1, a_2, a_3^0)$ yields the complete one-way 3-cycle:
    $$A_1 \Rightarrow A_2 \Rightarrow A_3 \Rightarrow A_1 \quad (\text{no reverse arcs between distinct } A_i, A_j).$$
  - **Step 2.2 (Singleton-$K$ Quasi-Kernels $Q^{(\ell)}$):** For each $\ell \in \{1, 2, 3\}$, pick $a_{\ell+1} \in A_{\ell+1}$ and $a_{\ell+2} \in A_{\ell+2}$. Since $|\{a_{\ell+1}, a_{\ell+2}\}| = 2$, $D[\{a_{\ell+1}, a_{\ell+2}\}]$ is 1-OKP. Theorem 2.1 gives $Q^{(\ell)} \in \mathcal{QK}(D)$ disjoint from $\{k_{\ell+1}, k_{\ell+2}\}$. By Case 2, $Q^{(\ell)} \cap K = \{k_\ell\}$.
    *(Immediate consequence for Claim 3: for every $k_\ell \in K$, $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q^{(\ell)}}$ has $\Pr[k_\ell \in Q] = 1 \implies \frac{1}{2}$ at $k_\ell$, and $\Pr[u \in Q] \le \frac{1}{2}, \Pr[u \in N^+[Q]] \ge \frac{1}{2}$ for all $u \neq k_\ell$, certifying $\mathrm{HDLottery}_{-k_\ell}(D)$!)*
  - **Step 2.3 (Kernel-Splitting Construction of $Q_1$ Disjoint from $Q^{(\ell)}$):**
    - **Subcase 2.3a:** There exist $i \in \{1, 2, 3\}$ and $a_i \in A_i$ with $a_i \in N^+_D(\{k_i, k_{i+1}\})$. By cyclic relabeling, assume $a_1 \in A_1 \cap N^+_D(\{k_1, k_2\})$, and pick any $a_3 \in A_3$. Set
      $$R := V \setminus \big(N^+_D[\{k_1, k_2\}] \cup N^+_D[a_1] \cup N^+_D[a_3]\big), \qquad Q_R \in \mathcal{QK}(D[R]).$$
      Since $A_1 \subseteq N^+_D(a_3)$ and $A_2 \subseteq N^+_D(a_1)$, we have $A_1 \cap R = A_2 \cap R = \emptyset$, so there are **no arcs from $Q_R$ to $\{k_1, k_2\}$**. Since $R \cap N^+_D[\{k_1, k_2\}] = \emptyset$, there are **no arcs from $\{k_1, k_2\}$ to $Q_R$**. Also $k_3 \in N^+_D(a_3) \implies k_3 \notin R$.
      - If $a_3 \in N^+_D(\{k_1, k_2\} \cup Q_R)$, set $Q_1 := Q_R \cup \{k_1, k_2\}$.
      - Otherwise ($a_3 \notin N^+_D(\{k_1, k_2\} \cup Q_R)$), set $Q_1 := Q_R \cup \{k_1, k_2, a_3\}$ (independent since $a_3 \in A_3$ has no arcs to $\{k_1, k_2\}$ and $R \cap N^+_D[a_3] = \emptyset$).
      In both branches, $Q_1$ is independent and 2-reaches $R$ (via $Q_R$), $N^+_D[\{k_1, k_2\}]$ (dist $\le 1$), $N^+_D[a_1]$ (dist $\le 2$ from $\{k_1, k_2\}$ since $a_1 \in N^+_D(\{k_1, k_2\})$), and $N^+_D[a_3]$ (dist $\le 2$ if $a_3 \in N^+_D(Q_1)$, dist $\le 1$ if $a_3 \in Q_1$). Thus $Q_1 \in \mathcal{QK}(D)$ with $\{k_1, k_2\} \subseteq Q_1$.
      Set $Q_2 := Q^{(3)}$ (which has $Q_2 \cap K = \{k_3\}$). Check $Q_1 \cap Q_2 = \emptyset$:
      - $k_1, k_2 \notin Q_2$;
      - $a_3 \notin Q_2$ because $a_3 \to k_3 \in Q_2$ and $Q_2$ is independent;
      - Every $x \in Q_R \subseteq R$ satisfies $x \notin N^+_D[\{k_1, k_2\}]$ and $x \neq k_3$, so since $K$ is an out-kernel, $k_3 \to x$, hence $x \notin Q_2$ (independence of $Q_2$)!
      Finally, $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq N^+_D[\{k_1, k_2\}] \cup N^+_D[k_3] = V$, and for every $v \notin K$, $v \in N^+_D(K) \subseteq N^+_D(Q_1) \cup N^+_D(Q_2)$, so $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ certifies Strong $P(D)$, $\mathrm{JointStrongSim}(D)$, and $\mathrm{HDLottery}_{-v}(D)$ for all $v \notin K$.
    - **Subcase 2.3b:** For all $i \in \{1, 2, 3\}$ and all $a_i \in A_i$, $a_i \notin N^+_D(\{k_i, k_{i+1}\})$. Since $K$ is an out-kernel, $k_{i+2} \to A_i$ for all $i$; in particular $k_1 \to A_2$ and $k_2 \to A_3$. Pick $a_2 \in A_2, a_3 \in A_3$, set
      $$R := V \setminus \big(N^+_D[\{k_1, k_2\}] \cup N^+_D[a_2] \cup N^+_D[a_3]\big), \qquad Q_R \in \mathcal{QK}(D[R]), \qquad Q_1 := Q_R \cup \{k_1, k_2\}.$$
      Since $A_1 \subseteq N^+_D(a_3)$ and $A_2 \subseteq N^+_D(k_1)$, $A_1 \cap R = A_2 \cap R = \emptyset$, so $Q_1$ is independent. $Q_1$ 2-reaches $R$ (via $Q_R$), $N^+_D[\{k_1, k_2\}]$ (dist $\le 1$), $N^+_D[a_2]$ (dist $\le 2$ via $k_1 \to a_2$), and $N^+_D[a_3]$ (dist $\le 2$ via $k_2 \to a_3$). Disjointness $Q_1 \cap Q^{(3)} = \emptyset$ and full coverage $N^+_D[Q_1] \cup N^+_D[Q^{(3)}] = V$ follow identically to Subcase 2.3a. $\blacksquare$

**Verification:**
- C++17 search (`sa_k3`, `probe_k3_jss_and_t3`): **0 Strong $P$ failures and 0 JSS failures** across 30,000 random oriented/digon $|K|=3$ digraphs ($n=5 \dots 12$) and **0/2,937** failures on adversarial `no_disj_K` $|K|=3$ digraphs; **0/3,000** $\mathrm{HDLottery}_{-k}$ failures for $k \in K$.
- Constructive exact `Fraction` verifier (`verify_all.py`, Suite 2.3): **2,000/2,000 PASS** (998 Case 1, 751 Subcase 2.3a, 251 Subcase 2.3b).

---

## Target 3: Broad Universal Closures for $\mathrm{HDLottery}_{-v}(S)$

### 3.1 Master Blow-Up Equivalence (Self-Contained Proof)

**Theorem 3.1 (Blow-Up Equivalence; cf. Lane 192 Thm 2.3).** *For any finite loopless source-free digraph $S$ and $v \in V(S)$, letting $T_{2k+1} := C_{2k+1}(1, 2, \dots, k)$ denote the regular cyclic tournament on $2k+1$ vertices:*
$$\mathrm{HDLottery}_{-v}(S) \iff \forall k \ge 1,\ \mathrm{JointStrongSim}\big(S[v \leftarrow T_{2k+1}]\big).$$

**Proof.** Let $D_k := S[v \leftarrow T_{2k+1}]$.
- ($\Rightarrow$) Given $\mu \in \Delta(\mathcal{QK}(S))$ certifying $\mathrm{HDLottery}_{-v}(S)$, lift each $Q \in \mathcal{QK}(S)$ by keeping $Q$ if $v \notin Q$ and replacing $v$ by a uniformly random $x \in T_{2k+1}$ if $v \in Q$ (valid QK since every $x \in T_{2k+1}$ is a king of $T_{2k+1}$). For $u \neq v$, the marginals are unchanged; for $x \in T_{2k+1}$, $\Pr[x \in Q'] = \frac{1}{2k+1}\Pr_\mu[v \in Q] \le \frac{1}{3} \le \frac{1}{2}$ and $\Pr[x \in N^+_{D_k}[Q']] = \frac{k+1}{2k+1}\Pr_\mu[v \in Q] + \Pr_\mu[v \in N^+_S(Q)] \ge \frac{1}{2}\Pr_\mu[v \in Q] + \Pr_\mu[v \in N^+_S(Q)] \ge \frac{1}{2}$.
- ($\Leftarrow$) Given $\nu_k \in \Delta(\mathcal{QK}(D_k))$ certifying $\mathrm{JointStrongSim}(D_k)$, project each $Q' \in \mathcal{QK}(D_k)$ to $\pi(Q') \in \mathcal{QK}(S)$ (setting $v \in \pi(Q') \iff Q' \cap T_{2k+1} \neq \emptyset$; note $|Q' \cap T_{2k+1}| \le 1$ since $\alpha(T_{2k+1}) = 1$). Let $\mu_k := \pi_* \nu_k$. For $u \neq v$, $\Pr_{\mu_k}[u \in Q] \le \frac{1}{2}$ and $\Pr_{\mu_k}[u \in N^+_S[Q]] \ge \frac{1}{2}$. Averaging $\Pr_{\nu_k}[x \in N^+_{D_k}[Q']] \ge \frac{1}{2}$ over $x \in T_{2k+1}$ yields $\frac{k+1}{2k+1}\Pr_{\mu_k}[v \in Q] + \Pr_{\mu_k}[v \in N^+_S(Q)] \ge \frac{1}{2}$. By compactness of $\Delta(\mathcal{QK}(S))$, any limit point $\mu$ of $(\mu_k)_{k \ge 1}$ certifies $\mathrm{HDLottery}_{-v}(S)$. $\blacksquare$

### 3.2 Unconditional Universal Closures

**Corollary 3.2 (ALL 1-OKP / Kernel-Perfect Digraphs).** *Every finite loopless source-free 1-OKP digraph $S$ (including all bipartite, symmetric/bidirected, odd-directed-cycle-free, and $C_{2m+1}^{\leftrightarrow}$ digraphs) satisfies $\mathrm{HDLottery}_{-v}(S)$ for EVERY $v \in V(S)$.*
- **Proof.** Partition $T_{2k+1} = C_{2k+1}(1, \dots, k)$ into two transitive tournaments $A = \{0, \dots, k\}$ and $B = \{k+1, \dots, 2k\}$. In $D_k = S[v \leftarrow T_{2k+1}]$, set $W_1 := (V(S) \setminus \{v\}) \cup A$ and $W_2 := B$. Since 1-OKP is closed under lexicographic substitution (for any induced subdigraph, substitute out-kernels of the fibres into an out-kernel of the quotient) and $A, B$ are acyclic (1-OKP), $D_k[W_1]$ and $D_k[W_2]$ are both 1-OKP. Thus $D_k$ is source-free **2-OKP**, hence satisfies Strong $P(D_k)$ and $\mathrm{JointStrongSim}(D_k)$ for all $k \ge 1$. Apply Theorem 3.1. $\blacksquare$

**Theorem 3.3 (ALL Semicomplete, Extended Semicomplete, and Quasi-Transitive Digraphs — Arbitrary Digons).** *Every finite loopless source-free semicomplete, extended semicomplete, or quasi-transitive digraph $S$ satisfies **FULL $\mathrm{HDLottery}(S)$**, and hence $\mathrm{HDLottery}_{-v}(S)$ for EVERY $v \in V(S)$.*
- **Proof.**
  1. *Semicomplete:* Define $M_{u, w} := \frac{1}{2}\mathbf{1}[u = w] + \mathbf{1}[u \to w]$. Since $S$ is semicomplete, $M_{u, w} + M_{w, u} \ge 1$ for all $u, w$, so by von Neumann minimax there exists $p \in \Delta(V(S))$ with $\sum_u p(u) M_{u, w} \ge \frac{1}{2}$ for all $w$. If some $u$ with $p(u) > 0$ is not a king, pick $w$ at distance $\ge 3$ from $u$; then $N^+_S[u] \subseteq N^+_S(w)$, so $M_{w, z} \ge M_{u, z}$ for all $z$ and $d^+(w) > d^+(u)$. Shifting $p(u)$ onto $w$ preserves $\ge \frac{1}{2}$ and strictly increases $\sum_x p(x) d^+(x)$, terminating with $\mathrm{supp}(p) \subseteq \mathrm{Kings}(S)$. If $p(w) > \frac{1}{2}$ for some $w$, then every $z \neq w$ must satisfy $w \to z$ (otherwise at $z$, $\sum_u p(u) M_{u, z} \le 1 - p(w) < \frac{1}{2}$); since $S$ is source-free, pick $a \in N^-_S(w)$ (forming a digon $a \leftrightarrow w$, so $a$ is also a king), and replace $p$ by $\frac{1}{2}\delta_{\{w\}} + \frac{1}{2}\delta_{\{a\}}$.
  2. *Extended Semicomplete & Quasi-Transitive:* By Bang-Jensen–Huang (1995), every non-strong quasi-transitive digraph has a unique source SCC $C$ with $C \Rightarrow (S - C)$ (so any $\mathrm{HDLottery}(C)$ is a full $\mathrm{HDLottery}(S)$), and every strong quasi-transitive digraph ($|V| \ge 2$) decomposes as $S = T[H_1, \dots, H_m]$ with $T$ strong semicomplete ($m \ge 2$) and each $H_i$ a singleton, independent set, or non-strong quasi-transitive digraph. Lifting $\mathrm{HDLottery}(T)$ with $\delta_{H_i}$ on independent fibres and $\mathrm{HDLottery}(H_i)$ on source-free fibres preserves both $\Pr[x \in Q] \le \frac{1}{2}$ and $\frac{1}{2}\Pr[x \in Q] + \Pr[x \in N^+(Q)] \ge \frac{1}{2}$ at every $x \in H_i$. $\blacksquare$

**Corollary 3.4 ($\alpha(S) \le 2$ with $|V \setminus K(S)| \le 2$ at Every King $v \in K(S)$).** *Let $S$ be any finite loopless source-free digraph with $\alpha(S) \le 2$ and $|V(S) \setminus K(S)| \le 2$ (where $K(S)$ is the set of kings of $S$). Then $\mathrm{HDLottery}_{-v}(S)$ holds for every king $v \in K(S)$ and every $v \in Z_0(S)$ (in particular, for ALL $v \in V(S)$ when $K(S) = V(S)$).*
- **Proof.** For $v \in K(S)$ and any $k \ge 1$, $D_k := S[v \leftarrow T_{2k+1}]$ satisfies $\alpha(D_k) = \alpha(S) \le 2$ (as $\alpha(T_{2k+1}) = 1$), every king $u \in K(S) \setminus \{v\}$ remains a king of $D_k$, and every $x \in T_{2k+1}$ is a king of $D_k$ (reaches $T_{2k+1}$ in $\le 2$ steps and $V(S) \setminus \{v\}$ in $\le 2$ steps since $v \in K(S)$). Thus $|V(D_k) \setminus K(D_k)| = |V(S) \setminus K(S)| \le 2$, so $D_k$ satisfies $\mathrm{JointStrongSim}(D_k)$ for all $k \ge 1$ (by Lane 193's Zero-Induction Closure of $|V \setminus K| \le 2$). Theorem 3.1 yields $\mathrm{HDLottery}_{-v}(S)$. For $v \in Z_0(S)$, $\mathrm{HDLottery}_{-v}(S) \iff \mathrm{JointStrongSim}(S)$ also holds by Lane 193. $\blacksquare$

### 3.3 Empirical Frontier Checks (Strong $P$, $Z_0$-In-Neighborhood, $\alpha \le 2$)
- **Strong $P(S) \stackrel{?}{\implies} \mathrm{HDLottery}_{-v}(S)$:** 0/2,090 random Strong-$P$ digraphs ($n = 4 \dots 9$) and **0/814** targeted adversarial Strong-$P$ digraphs with $N^-(v) \subseteq Z_0(S)$ failed $\mathrm{HDLottery}_{-v}(S)$.
- **$\alpha(S) \le 2, |V \setminus K(S)| \le 2$ at non-kings $v \in B \setminus Z_0(S)$:** 0/620 MWU failures and **40/40** exact `Fraction` all-vertex LP certifications (Suite 3.3). Note that FULL $\mathrm{HDLottery}(S)$ already fails at $|B| = 1$ (e.g., $n = 4$, `adj = [8, 1, 10, 6]`), confirming the strict separation between $\mathrm{HDLottery}(S)$ and $\mathrm{HDLottery}_{-v}(S)$.
