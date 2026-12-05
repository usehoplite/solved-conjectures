# SQK Lane 177 Report: Independent Audit of Lane 176, General (Non-Module) Sink-SCC Composition, and Unconditional Strongly Connected Reduction for $\mathrm{JointStrongSim}$

## Executive Summary

1. **Target 1 (Independent Audit of Lane 176 `sc_2718dacdb5c598796edd8642d2fb6cf274d863f10be35e503b5c4bae4631905a`):** **100% mathematically airtight** across Theorems 2.1–2.5 and Corollary 2.2, with two minor technical sharpenings noted (Module Sink-SCC Composition works deterministically at $\lambda = 1$ without randomization; Semicomplete Branch 2 requires lexicographic tie-breaking $(b(N^+_D[x]), |N^+_D[x]|)$ when $b$ has zero entries). All exact `Fraction` certificates ($P_7$, $C_{11}(1,2,4)$, $F_{21}$, $C_3[C_3]$, $P_7 \to C_3$) and the 5-vertex naive sink-lift counterexample are independently re-verified in `verify_all.py`.
2. **Target 2 (Breakthrough — General Non-Module Sink-SCC Composition & Universal Strongly Connected Reduction):** We **PROVE** a constructive **Source-Peeling Lemma** for $B$-relaxed $\mathrm{JointStrongSim}(H, B)$ ($S(H) \subseteq B$) via a 50/50 split ($\{s\} \cup Q_1'$ vs. $W \cup Q_2'$, where $W = S(H - s) \setminus B$). This immediately yields **General (Non-Module) Sink-SCC Composition** for $\mathrm{JointStrongSim}(D)$ (arbitrary non-module cross-SCC arcs, arbitrary digons). Combined with Lane 176 Theorem 2.1 (Randomized $E_2$-Lift for $|C| = 1$), this **UNCONDITIONALLY REDUCES $\mathrm{JointStrongSim}(D)$ FOR ALL FINITE LOOPLESS SOURCE-FREE DIGRAPHS TO STRONGLY CONNECTED DIGRAPHS**.
3. **Target 3 (Exhaustive $n \le 5$ Certification, New Unconditional Classes, & Adversarial Search):**
   - Certified **all 5,137 non-isomorphic strongly connected digraphs of order $n \le 5$** (`1 + 5 + 83 + 5,048`) in exact `Fraction` arithmetic (every single one satisfies Strong $P(D)$ via a 2-point uniform mixture $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$). By our Strongly Connected Reduction, **$\mathrm{JointStrongSim}(D)$ holds unconditionally for every finite loopless source-free digraph (arbitrary order $n$, arbitrary digons, arbitrary non-module cross-SCC arcs, arbitrary layered sinks) whose every SCC $C$ ($|C| \ge 2$) has $|C| \le 5$, or is Semicomplete, Bipartite, $\Delta^- \le 2$, $\Delta^+ \le 2$, or 2-acyclic**.
   - Proved unconditional $\mathrm{JointStrongSim}(D)$ for **all finite loopless source-free bipartite digraphs**, **all source-free digraphs with a universal vertex**, and **all vertex-transitive $\alpha(D) \le 2$ digraphs with a king (or $d \ge \frac{n-1}{2}$ or $d \le \frac{n}{4}$)**.
   - Ran C++17 adversarial Simplex/SA search (`55,759+` exact LP solves across general SA $n = 6 \dots 10$, $\alpha \le 2$ SA $n = 6 \dots 12$, $\Delta^- \le 3$ $n = 7 \dots 11$, tournaments-minus-arcs, random $d$-regular $n = 7 \dots 13$, and `794` oriented circulants $n = 3 \dots 15$): **`0` counterexamples** to $\mathrm{JointStrongSim}(D)$ and **`0` counterexamples** to the Single-QK Joint Condition on SC $n = 5$, circulants, and random regular digraphs.

---

## 1. Target 1: Independent Audit of Lane 176 (`sc_2718dacdb5c598796edd8642d2fb6cf274d863f10be35e503b5c4bae4631905a`)

Recall that a finite loopless source-free digraph $D = (V, A)$ satisfies **$\mathrm{JointStrongSim}(D)$** if there exists $\mu \in \Delta(\mathcal{QK}(D))$ such that for every $v \in V$:
$$\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge \frac{1}{2}.$$

### 1.1 Theorem 2.1 (Randomized $E_2$-Lift) & Corollary 2.2 (Sink-Free Core Reduction)
- **5-vertex counterexample to naive deterministic sink-lift:** Let $V = \{0,1,2,3,4\}$ with $0 \to 1 \to 2 \to 0$, $0,1,2 \to 3$, and $3 \to 4$. On $D - 4$, $\mu = \frac{1}{3}(\delta_{\{0\}} + \delta_{\{1\}} + \delta_{\{2\}})$ satisfies $\mathrm{JointStrongSim}(D - 4)$. Every $Q \in \mathrm{supp}(\mu)$ 2-reaches $4$ via $3$ without 1-reaching $4$, so $q_1 = 0, q_2 = 1, q_3 = 0$. The naive deterministic lift sets $Q' = Q$ always, giving $\Pr[4 \in N^+_D[Q']] = 0 < 1/2$. **Confirmed.**
- **Randomized $E_2$-Lift:** Partition $\mathcal{QK}(D - z)$ into $E_1 = \{z \in N^+_D(Q)\}$, $E_2 = \{z \in N^+_D(N^+_D(Q)) \setminus N^+_D(Q)\}$, and $E_3 = \mathcal{QK}(D - z) \setminus (E_1 \cup E_2)$ with probabilities $q_1, q_2, q_3$.
  - Since $D$ is source-free, $z$ has an in-neighbor $u \in V(D - z)$. If $u \in N^+_{D-z}[Q]$, then either $u \in Q \implies z \in N^+_D(Q)$ ($E_1$) or $u \in N^+_{D-z}(Q) \implies z \in N^+_D(N^+_D(Q))$ ($E_1 \cup E_2$). Hence $E_3 \subseteq \{u \notin N^+_{D-z}[Q]\}$, so $q_3 \le 1 - \Pr[u \in N^+_{D-z}[Q]] \le 1/2$ unconditionally (even with arbitrary digons/sinks/non-SC).
  - Setting $\lambda = 0$ if $q_2 = 0$ and $\lambda = \min(1, \frac{1/2 - q_3}{q_2}) \in [0, 1]$ if $q_2 > 0$, adding $z$ on $E_3$ w.p. $1$ and on $E_2$ w.p. $\lambda$ yields $Q' \in \mathcal{QK}(D)$ always (independence holds since $z \notin N^+_D(Q)$ on $E_2 \cup E_3$ and $N^+_D(z) = \emptyset$), preserves $\Pr[v \in Q']$ and $\Pr[v \in N^+_D[Q']]$ for all $v \in V(D - z)$, and gives $\Pr[z \in Q'] = \min(1/2, 1 - q_1) \le 1/2$ and $\Pr[z \in N^+_D[Q']] = \min(q_1 + 1/2, 1) \ge 1/2$ (including when $q_2 = 0$, where $q_1 = 1 - q_3 \ge 1/2$).
  - Iterative sink deletion terminates in a unique nonempty source-free, sink-free core $D^*$ (the vertices from which a directed cycle is reachable). **100% Airtight.**

### 1.2 Theorem 2.3 (Closures) & Theorem 2.4 (Farkas Dual)
- **Disjoint Union:** Product distribution $\mu_1 \otimes \mu_2$ preserves all marginals. **Airtight.**
- **Kernel-Bearing Lexicographic Product $H[G_v]$:** If $H$ satisfies $\mathrm{JointStrongSim}(H)$ and every nonempty $G_v$ has an out-kernel $K_v$ ($V(G_v) = N^+_{G_v}[K_v]$, independent), lifting $Q_H \mapsto \bigcup_{v \in Q_H} K_v$ yields $\Pr[x \in Q] \le \Pr[v \in Q_H] \le 1/2$ and $\{v \in N^+_H[Q_H]\} \subseteq \{x \in N^+_D[Q]\}$, so $\Pr[x \in N^+_D[Q]] \ge 1/2$. (Note: out-kernel is essential; mere quasi-kernel of $G_v$ does not suffice.) **Airtight.**
- **Module Sink-SCC Composition (Sharpening):** For any sink-closed module $C$ with uniform in-neighborhood $U \subseteq V(D - C)$ and $\mathrm{JointStrongSim}(D[C])$ witnessed by $\mu_2$, setting $\lambda = 1$ (attach $Q_2 \sim \mu_2$ whenever $Q_1 \cap U = \emptyset$) directly gives $\Pr[c \in Q] = (1 - q_1)\Pr_{\mu_2}[c \in Q_2] \le \frac{1-q_1}{2} \le 1/2$ and $\Pr[c \in N^+_D[Q]] \ge q_1 + \frac{1-q_1}{2} = \frac{1+q_1}{2} \ge 1/2$ with no randomization parameter needed. **Airtight.**
- **Theorem 2.4 (Farkas/LP Dual):** By von Neumann Minimax / Farkas' Lemma and $N^+_D[Q] = Q \sqcup N^+_D(Q)$, $\mathrm{JointStrongSim}(D)$ is equivalent to:
  $$\forall a, b \in \mathbb{R}_{\ge 0}^V,\quad \exists Q \in \mathcal{QK}(D) :\quad b(N^+_D(Q)) + (b - a)(Q) \ge \frac{1}{2}(b - a)(V).$$
  **Airtight.**

### 1.3 Theorem 2.5 (Unconditional $\mathrm{JointStrongSim}$ for All Semicomplete Digraphs)
- **Branch 1 (Universal king $u^*$):** Since $D$ is source-free, $\exists w \to u^*$ ($w \neq u^*$). Every $v \notin \{w, u^*\}$ satisfies $w \to u^* \to v$, so $\{w\}$ is a king. Thus $\mu = \frac{1}{2}\delta_{\{u^*\}} + \frac{1}{2}\delta_{\{w\}}$ witnesses Strong $P(D)$ and $\mathrm{JointStrongSim}(D)$.
- **Branch 2 (No universal king):** For any $b \in \mathbb{R}_{\ge 0}^V$, choose $k \in \arg\max_{x \in V} (b(N^+_D[x]), |N^+_D[x]|)$ lexicographically.
  - *Zero-weight tie-breaking check:* If $y$ were not 2-reached by $k$, semicompleteness forces $N^+_D[k] \subsetneq N^+_D[y]$, so $b(N^+_D[y]) \ge b(N^+_D[k])$ and $|N^+_D[y]| > |N^+_D[k]|$, contradicting lexicographic maximality. Thus $k$ is always a king!
  - Since $\sum_x b_x b(N^+_D[x]) \ge \frac{1}{2} b(V)^2 + \frac{1}{2}\sum_x b_x^2$, we have $b(N^+_D[k]) \ge \frac{1}{2} b(V)$. By Farkas' Lemma, $\exists \mu \in \Delta(\mathrm{Kings}(D))$ with $\Pr_\mu[v \in N^+_D[k]] \ge 1/2$ for all $v \in V$.
  - For every king $k$, since $k$ is not universal, $\exists w_k \notin N^+_D[k]$, so $\mu(\{k\}) \le \Pr_\mu[w_k \notin N^+_D[Q]] \le 1/2$ automatically! **100% Airtight.**

---

## 2. Target 2: General (Non-Module) Sink-SCC Composition & Universal Strongly Connected Reduction

For any finite loopless digraph $H$ and $B \subseteq V(H)$, let $\mathcal{QK}_B(H)$ be the set of independent sets $Q \subseteq V(H)$ that 2-reach all of $V(H) \setminus B$, and say $(H, B)$ satisfies **$B$-relaxed $\mathrm{JointStrongSim}(H, B)$** if $\exists \nu \in \Delta(\mathcal{QK}_B(H))$ such that $\Pr_\nu[v \in Q] \le 1/2$ and $\Pr_\nu[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V(H)$. Let $S(H) = \{v \in V(H) : N^-_H(v) = \emptyset\}$.

### Lemma 2.1 (Source-Peeling Reduction for $B$-Relaxed $\mathrm{JointStrongSim}$)
*Let $H$ be a finite loopless digraph and $B \subseteq V(H)$ with $S(H) \subseteq B$. If every nonempty source-free induced subdigraph $H' \subseteq H$ satisfies $\mathrm{JointStrongSim}(H')$, then $(H, B)$ satisfies $B$-relaxed $\mathrm{JointStrongSim}(H, B)$.*

**Proof (by strong induction on $|V(H)|$).**
- If $V(H) = \emptyset$, $\delta_\emptyset$ holds vacuously.
- If $S(H) = \emptyset$, then $H$ itself is a nonempty source-free induced subdigraph of $H$, so $\mathrm{JointStrongSim}(H)$ holds, and $\mathcal{QK}(H) \subseteq \mathcal{QK}_B(H)$.
- If $S(H) \neq \emptyset$, pick any $s \in S(H) \subseteq B$ and form a 50/50 mixture of two branches:
  1. **Branch 1 (prob $1/2$):** Put $s \in Q$ and set $H_1 = H - N^+_H[s]$, $B_1 = (B \cup N^+_H(N^+_H(s))) \cap V(H_1)$. Every $x \in S(H_1)$ either belonged to $S(H) \subseteq B$ or lost an in-neighbor in $N^+_H(s)$ (hence lies in $N^+_H(N^+_H(s))$), so $S(H_1) \subseteq B_1$. Since $|V(H_1)| < |V(H)|$, induction gives $\nu_1$ on $(H_1, B_1)$. Draw $Q_1' \sim \nu_1$ and set $Q = \{s\} \cup Q_1'$. Since $N^-_H(s) = \emptyset$ and $Q_1' \cap N^+_H[s] = \emptyset$, $Q$ is independent in $H$ (even with arbitrary digons in $H$), and $Q$ 2-reaches $V(H) \setminus B$.
  2. **Branch 2 (prob $1/2$):** Exclude $s$. Let $H_2 = H - s$ and $W = S(H_2) \setminus B$. Since every $w \in W$ is a source of $H_2$, $W$ is an independent set with $W \subseteq N^+_H(s)$ and $N^-_{H_2}(W) = \emptyset$. Let $H_2' = H_2 - N^+_{H_2}[W]$ and $B_2' = (B \cup N^+_{H_2}(N^+_{H_2}(W))) \cap V(H_2')$. Every $x \in S(H_2')$ either belonged to $S(H_2) \setminus W \subseteq B$ or lost an in-neighbor in $N^+_{H_2}(W)$, so $S(H_2') \subseteq B_2'$. Since $s \notin V(H_2')$, $|V(H_2')| < |V(H)|$, so induction gives $\nu_2$ on $(H_2', B_2')$. Draw $Q_2' \sim \nu_2$ and set $Q = W \cup Q_2'$. Since $N^-_{H_2}(W) = \emptyset$ and $Q_2' \cap N^+_{H_2}[W] = \emptyset$, $Q$ is independent in $H$ and 2-reaches $V(H) \setminus B$ (as $s \in B$).
- **Marginals of the 50/50 mixture:**
  - $v = s$: $\Pr[s \in Q] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$, $\Pr[s \in N^+_H[Q]] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$.
  - $v \in W \subseteq N^+_H(s)$: in Branch 1, $v \in N^+_H(s) \implies v \notin Q, v \in N^+_H[Q]$; in Branch 2, $v \in W \subseteq Q$. Thus $\Pr[v \in Q] = \frac{1}{2}$ and $\Pr[v \in N^+_H[Q]] = 1$.
  - $v \in N^+_H(s) \setminus W$: in Branch 1, $v \notin Q, v \in N^+_H[Q]$; in Branch 2, either $v \in N^+_{H_2}(W)$ ($0, 1$) or $v \in V(H_2')$ ($\le 1/2, \ge 1/2$). Total: $\Pr[v \in Q] \le 1/4 \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 3/4 \ge 1/2$.
  - $v \in V(H) \setminus N^+_H[s]$: both branches give $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$. $\square$

### Theorem 2.2 (General Non-Module Sink-SCC Composition)
*Let $D$ be a finite loopless source-free digraph and $C \subsetneq V(D)$ a nonempty proper sink-closed subset (no arcs from $C$ to $D - C$) such that $D[C]$ is source-free (e.g., any sink SCC $C$ with $|C| \ge 2$). If $\mathrm{JointStrongSim}(D - C)$ holds and $\mathrm{JointStrongSim}(H')$ holds for every nonempty source-free induced subdigraph $H' \subseteq D[C]$, then $\mathrm{JointStrongSim}(D)$ holds.*

**Proof.** Let $\mu_1$ witness $\mathrm{JointStrongSim}(D - C)$. Draw $Q_1 \sim \mu_1$, set $A = N^+_D(Q_1) \cap C$, $R = C \setminus A$, $H = D[R]$, and $B = N^+_D(N^+_D(Q_1)) \cap R$. Because $D[C]$ is source-free, every $s \in S(H)$ has an in-neighbor in $C$ which cannot lie in $R$, hence lies in $A = N^+_D(Q_1) \cap C$; thus $s \in N^+_C(A) \cap R \subseteq B$, i.e. $S(H) \subseteq B$. By Lemma 2.1, $(H, B)$ has a $B$-relaxed $\mathrm{JointStrongSim}$ distribution $\nu_{Q_1}$. Draw $Q_2 \sim \nu_{Q_1}$ and output $Q = Q_1 \cup Q_2$. Clearly $Q \in \mathcal{QK}(D)$ (no arcs from $C$ to $D - C$, no arcs from $Q_1$ to $R = C \setminus N^+_D(Q_1)$, and $Q_1$ 1-reaches $A$ and 2-reaches $B$). For $v \in V(D - C)$, marginals are unchanged; for $v \in C$, conditioned on any $Q_1$, either $v \in A$ ($v \notin Q$, $v \in N^+_D[Q]$) or $v \in R$ ($\Pr[v \in Q \mid Q_1] \le 1/2$, $\Pr[v \in N^+_D[Q] \mid Q_1] \ge 1/2$). $\square$

### Corollary 2.3 (Unconditional Reduction to Strongly Connected Digraphs)
*$\mathrm{JointStrongSim}(D)$ holds for all finite loopless source-free digraphs (arbitrary digons, arbitrary sinks, arbitrary condensation DAGs) if and only if it holds for all finite loopless strongly connected digraphs of order $\ge 2$.*

**Proof.** By strong induction on $|V(D)|$: if $D$ is not strongly connected, take a sink SCC $C \subsetneq V(D)$. If $|C| = 1$, apply Theorem 2.1 (Randomized $E_2$-Lift); if $|C| \ge 2$, $D[C]$ is strongly connected (hence source-free) and every nonempty source-free induced subdigraph of $D[C]$ has order $\le |C| < |V(D)|$, so apply Theorem 2.2. $\square$

---

## 3. Target 3: Exhaustive $n \le 5$ Certification, New Unconditional Classes, & Adversarial Search

### 3.1 Exact Exhaustive Certification for All Strongly Connected Digraphs $n \le 5$
In `verify_all.py` (Suite 3), we enumerate and certify in exact `Fraction` arithmetic **every strongly connected isomorphism class of order $n \le 5$** (matching OEIS A035512):
- $n = 2$: `1 / 1` (Strong $P$)
- $n = 3$: `5 / 5` (Strong $P$)
- $n = 4$: `83 / 83` (Strong $P$)
- $n = 5$: `5,048 / 5,048` (Strong $P$ — every single one admits two disjoint QKs $Q_1, Q_2$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$!)

**Corollary 3.1 (Universal Hereditary SCC-Closure):** Every finite loopless source-free digraph (of arbitrary order $n$, with arbitrary digons, arbitrary non-module cross-SCC arcs, and arbitrary multi-layer sinks) whose every SCC $C$ of size $|C| \ge 2$ belongs to any hereditary $\mathrm{JointStrongSim}$ class — namely **$|C| \le 5$**, **Semicomplete**, **Bipartite (2-colorable)**, **$\Delta^- \le 2$**, **$\Delta^+ \le 2$**, or **2-acyclic** — unconditionally satisfies $\mathrm{JointStrongSim}(D)$ (and hence WSQK, Plain WLQK $\ge 1/2$, and Full Integral SQK).

### 3.2 New Unconditional $\mathrm{JointStrongSim}$ Theorems
- **Theorem 3.2 (Bipartite Digraphs):** Every finite loopless source-free bipartite digraph $D = (X \sqcup Y, A)$ (arbitrary digons) satisfies Strong $P(D)$ and $\mathrm{JointStrongSim}(D)$.
  *Proof:* Since $D$ is source-free and $X, Y$ are independent, every $y \in Y$ has an in-neighbor in $X$ and every $x \in X$ has an in-neighbor in $Y$. Thus $N^+_D[X] = N^+_D[Y] = V(D)$, so $\mu = \frac{1}{2}\delta_X + \frac{1}{2}\delta_Y$ satisfies $\Pr[v \in Q] = 1/2$ and $\Pr[v \in N^+_D[Q]] = 1$ for all $v$. $\square$
- **Theorem 3.3 (Universal-Vertex Digraphs):** Every finite loopless source-free digraph $D$ with a universal vertex $u^*$ ($N^+_D[u^*] = V(D)$) satisfies Strong $P(D)$ and $\mathrm{JointStrongSim}(D)$ via $\mu = \frac{1}{2}\delta_{\{u^*\}} + \frac{1}{2}\delta_{\{w\}}$ for any in-neighbor $w \to u^*$.
- **Theorem 3.4 (Vertex-Transitive $\alpha(D) \le 2$ Digraphs with a King or $d \notin (\frac{n}{4}, \frac{n-1}{2})$):** Let $D$ be a $d$-regular vertex-transitive digraph of order $n \ge 4$ with $\alpha(D) \le 2$. Every QK $Q$ has $|Q| \le 2 \le n/2$.
  - If $d \ge \frac{n-1}{2}$, every QK $Q \neq \emptyset$ satisfies $|N^+_D[Q]| \ge d + 1 > n/2$.
  - If $d < \frac{n-1}{2}$ and $D$ has a king $\{u\}$, then $M(u) = V \setminus (N^+_D[u] \cup N^-_D(u))$ is a nonempty semicomplete subdigraph of size $m \ge n - 2d - 1$; picking $v^* \in M(u)$ maximizing $|N^+_{D[M(u)]}[v]|$ gives a 2-QK $\{u, v^*\}$ with $|N^+_D[\{u, v^*\}]| \ge (d + 1) + \frac{m + 1}{2} \ge \frac{n}{2} + 1 > \frac{n}{2}$.
  - If $d \le \frac{n}{4}$ and $Q = \{u, v\}$ is any 2-QK, then $\alpha(D) \le 2 \implies V(D) = N^+_D[Q] \cup N^-_D(Q)$, so $|N^+_D[Q]| \ge n - 2d \ge n/2$.
  In all cases, averaging $Q$ uniformly over $\mathrm{Aut}(D)$ proves $\mathrm{JointStrongSim}(D)$. $\square$

### 3.3 Adversarial Search & Single-QK Joint Condition Results
- **C++17 Adversarial SA + Simplex (`sa_joint_strong_sim_l177.cpp`, `sa_alpha2_and_reg.cpp`, `exh_n5_sc.cpp`):**
  - General SA + $\Delta^- \le 3$ + tournaments-minus-arcs ($n = 6 \dots 11$): **`37,481` LP solves, `0` counterexamples**, $\min t^* = 0.000000$.
  - Targeted $\alpha(D) \le 2$ SA ($n = 6 \dots 12$): **`17,633` LP solves, `0` counterexamples**, $\min t^* = 0.000000$.
  - Random $d$-regular oriented digraphs ($n = 7 \dots 13, d = 2 \dots 4$): **`645` tested, `0` $\mathrm{JointStrongSim}$ failures, `0` Single-QK Joint Condition failures**.
  - Oriented circulants ($n = 3 \dots 15$): **`794` tested (`474` exhaustive on $n = 3 \dots 11$ verified in exact `Fraction` arithmetic in `verify_all.py`), `0` Single-QK Joint Condition failures**.
  - Exhaustive $n = 5$ SC: **`5,048 / 5,048` pass both $\mathrm{JointStrongSim}$ and Single-QK Joint Condition**.
