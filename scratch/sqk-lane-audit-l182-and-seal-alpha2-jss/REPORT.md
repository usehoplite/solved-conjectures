# SQK Lane 184: Independent Audit of Lane 182, $\alpha(D) \le 2$ $\mathrm{JointStrongSim}$ Closure, and Domination/Peeling Generalizations

**Lane:** 184 (`thr_545ad464e93c4c22bcd555a55fd4d5a6`)  
**Directory:** `scratch/sqk-lane-audit-l182-and-seal-alpha2-jss/`  
**Verifier:** `python3 scratch/sqk-lane-audit-l182-and-seal-alpha2-jss/verify_all.py` (100% exact integer / `fractions.Fraction` arithmetic; 3/3 suites PASS)

---

## Executive Summary

| Target | Item | Verdict / Status | Exact Verification |
|---|---|---|---|
| **1.1** | Generalized In-Dominated Vertex Preservation (Lane 182) | **100% AIRTIGHT** (all edge cases: digons, sinks, $w=u$, non-SC) | 120 exact `Fraction` lifts + 2 necessity witnesses |
| **1.2** | Sharpened CL-Lift & Adjacent Peeling Coupling ($U_{\mathrm{peel}}$ independent) | **100% AIRTIGHT** (both dual & explicit primal mixture, one-way + digon) | 40 one-way + 40 digon exact `Fraction` mixtures |
| **1.3** | Source-Allowing $S(H)$-Relaxed JSS & All-In-Digon Peeling ($U_{\mathrm{dig}}$ independent) | **100% AIRTIGHT** (constructive 50/50 recursive proof) | 166 source-bearing digraphs + 40 $U_{\mathrm{dig}}$ 50/50 lifts |
| **1.4** | Exact $B$-Relaxed Obstruction (5-vertex SC witness) | **100% AIRTIGHT** | Explicit 5v SC witness verified |
| **1.5** | Diameter-$\le 2$ / All-King $\alpha(D) \le 2$ $\mathrm{JointStrongSim}(D)$ | **100% AIRTIGHT** (arbitrary digons & zero weights) | 100 Weighted IS Domination + $n=7$ non-SP $\mathrm{diam}=2$ (`max_y = 4/7`) |
| **1.6** | Exhaustive $n=6$ All-SC Certification (45 lossless min-outdeg orbits) | **100% AIRTIGHT** (independently reproduced in 0.84s) | 10,510,414 SC checked, 0 non-SP; OEIS A035512 (5, 83, 5048) & 4,232 ori SC |
| **2.1** | **NEW:** Complete Closure of $\alpha(D) = 1$ (All Semicomplete Digraphs, Arbitrary Digons) | **PROVED UNCONDITIONALLY** (6-line proof via Gen-In-Dom + $\mathrm{diam} \le 2$) | 100 semicomplete digraphs + $n=8$ non-SP $\mathrm{diam}=3$ tournament (`max_y = 4/7`) |
| **2.2** | **NEW:** Two Disjoint QKs & Unconditional WSQK for ALL $\alpha(D) \le 2$ | **PROVED UNCONDITIONALLY** (3-line proof; forces $w(P) > 0$ in any JSS Farkas witness) | 85/85 source-free $\alpha \le 2$ instances verified |
| **2.3** | $\alpha(D) \le 2$, $\mathrm{diam}(D) \ge 3$ Case A/B Decomposition & Obstruction | **OPEN OBSTRUCTION PINPOINTED** (tightest $n=7,8,9$ witnesses have `max_y = 1/2`) | Exact `Fraction` LP on $n=7,8,9$ witnesses |
| **3.1** | **NEW:** Generalized Non-Adjacent In-Domination (Asymmetric False Twin Preservation) | **PROVED UNCONDITIONALLY** (strictly generalizes False Twins) | 60 exact `Fraction` lifts (49 strictly asymmetric) |
| **3.2** | **NEW:** Extended $\lvert R(u) \rvert = 1$ Source-Allowing Peeling ($U^*_{\mathrm{peel}}$ independent) & In-Degree 1 Trichotomy | **PROVED UNCONDITIONALLY** (drops $H_u$ source-free when $\mathrm{dist}_D(w, S(H_u)) \le 2$) | 40 source-bearing instances + $C_5+(0\to 5)$ 2-step counterexample |

---

## Preliminaries & Farkas Minimax Characterization

Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons $u \leftrightarrow v$ allowed). For $Q \subseteq V$, let $N^+(Q) = \{v \in V : \exists q \in Q,\; q \to v\}$, $N^+[Q] = Q \cup N^+(Q)$, and $N^{+2}[Q] = N^+[Q] \cup N^+(N^+(Q))$. An independent set $Q \subseteq V$ is a **quasi-kernel (QK)** of $D$ if $N^{+2}[Q] = V$.

- $\mathrm{JointStrongSim}(D)$ (JSS): there exists a probability distribution $\mu$ over QKs of $D$ such that for every $v \in V$,
  $$\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+[Q]] \ge \frac{1}{2}.$$
- **Strong-$P(D)$:** there exist two disjoint QKs $Q_1, Q_2$ of $D$ with $N^+[Q_1] \cup N^+[Q_2] = V$. Clearly $\mathrm{Strong}\text{-}P(D) \implies \mathrm{JointStrongSim}(D)$ via $\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$.
- **Single-Vector $(P, M, w)$ Farkas Duality:** $\mathrm{JointStrongSim}(D)$ fails if and only if there exist disjoint sets $P, M \subseteq V$ and nonnegative weights $w : V \to \mathbb{R}_{\ge 0}$ with $w(P \cup M) > 0$ such that for every QK $Q$ of $D$,
  $$\Phi(Q) := w(N^+[Q] \cap P) + w(M \setminus Q) < \frac{1}{2} w(P \cup M),$$
  equivalently
  $$w(N^+[Q] \cap P) - w(Q \cap M) < \frac{1}{2}\big(w(P) - w(M)\big).$$

---

## Target 1: Independent Audit of Lane 182 (`sc_f61108b1571c136cc49c2efac041d09d49c4608f18bf0b7a262e4165030426f9`)

### 1.1 Generalized In-Dominated Vertex Preservation — **AIRTIGHT**

**Theorem 1.1.** *Let $D = (V, A)$ be a finite loopless digraph with $u \to v \in A$, $N^-_D(u) \setminus \{v\} \subseteq N^-_D(v)$, and $D - v$ source-free. Then $\mathrm{JointStrongSim}(D - v) \implies \mathrm{JointStrongSim}(D)$ (and $\mathrm{Strong}\text{-}P(D - v) \implies \mathrm{Strong}\text{-}P(D)$).*

**Proof & Edge-Case Audit.** Let $\mu$ be a $\mathrm{JointStrongSim}(D - v)$ distribution on QKs of $D - v$. Keep the exact same distribution $\mu$ on $D$:
1. *Independence:* Every $Q \in \mathrm{supp}(\mu)$ satisfies $Q \subseteq V(D - v)$ and is independent in $D - v$, hence independent in $D$.
2. *2-reachability:* Every $x \in V(D - v)$ is 2-reached by $Q$ in $D - v \subseteq D$. For $v$, since $Q$ 2-reaches $u$ in $D - v$:
   - If $u \in Q$, then $u \to v$ 1-reaches $v$ in $D$.
   - If $w \in Q$ with $w \to u$, then $w \neq v$, so $w \in N^-_D(u) \setminus \{v\} \subseteq N^-_D(v)$, hence $w \to v$ 1-reaches $v$.
   - If $q \in Q$ and $w \in V(D - v)$ with $q \to w \to u$, then $w \neq v$ (and $w \neq u$ since $D$ is loopless), so $w \in N^-_D(u) \setminus \{v\} \subseteq N^-_D(v)$, hence $q \to w \to v$ 2-reaches $v$.
3. *Marginals:* For $x \in V(D - v)$, both bounds are unchanged. For $v$, $\Pr[v \in Q] = 0 \le \frac{1}{2}$, and the first two cases above give $u \in N^+_{D - v}[Q] \implies v \in N^+_D(Q) \subseteq N^+_D[Q]$, so $\Pr[v \in N^+_D[Q]] \ge \Pr[u \in N^+_{D - v}[Q]] \ge \frac{1}{2}$.
4. *Edge cases:* Digons $u \leftrightarrow v$ are harmless since $v \notin V(D - v)$ and $N^-(u) \setminus \{v\}$ excludes $v$. Sinks ($d^+_D(v) = 0$) and non-SC digraphs require no modification. Necessity of $N^-(u) \setminus \{v\} \subseteq N^-(v)$ is witnessed by $C_3 + (0 \to 3)$ (where $\{1\}$ is a QK of $C_3$ but not of $D$); necessity of $D - v$ being source-free for direct lifting is witnessed by the 5-vertex digraph $0 \to \{1, 3\},\; 1 \to 2,\; 2 \to \{0, 3\},\; 3 \to 4,\; 4 \to \{0, 3\}$ (where $4$ is a source of $D - 3$, $\{1\}$ is a $4$-relaxed QK of $D - 3$, and $\mathrm{dist}_D(1, 4) = 3$). $\blacksquare$

### 1.2 Sharpened CL-Lift & Adjacent Peeling Coupling — **AIRTIGHT**

For $u \in V(D)$, let $H_u := D - N^+[u]$ and $R(u) := N^-(u) \setminus N^+(u) \subseteq V(H_u)$. When $H_u$ is source-free and admits a $\mathrm{JointStrongSim}(H_u)$ distribution $\mu_u$, the CL-lift maps $Q_2 \sim \mu_u$ to $\tilde{Q}(Q_2) = Q_2 \cup \{u\}$ if $Q_2 \cap R(u) = \emptyset$, and $\tilde{Q}(Q_2) = Q_2$ otherwise. Let $\tilde{\mu}_u$ be the pushforward distribution and $q_u := \Pr_{\mu_u}[Q_2 \cap R(u) = \emptyset]$.

**Theorem 1.2.** *Let $D$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ with Farkas witness $(P, M, w)$. Define $U_{\mathrm{peel}}(D) := \{u \in V(D) : H_u \text{ source-free and } \exists \text{ JSS } \mu_u \text{ on } H_u \text{ with } q_u \ge \frac{1}{2}\}$.*
1. *(Sharpened CL-Lift):* For every $u \in U_{\mathrm{peel}}(D)$, we have $q_u > \frac{1}{2}$, $u \in M$, and
   $$w(u) > w(N^+(u)) + w(R(u) \cap M).$$
2. *(Adjacent Peeling Coupling):* $U_{\mathrm{peel}}(D)$ is an **independent set** in $D$ (ruling out both one-way arcs and digons). Constructively, if $r \to u$ with $r, u \in U_{\mathrm{peel}}(D)$ (one-way or digon), then the explicit primal mixture
   $$\mu := \frac{1}{2 q_u} \tilde{\mu}_u + \left(1 - \frac{1}{2 q_u}\right) \tilde{\mu}_r$$
   satisfies $\mathrm{JointStrongSim}(D)$.

**Proof.**
1. Under $\tilde{\mu}_u$, every $v \in V(H_u)$ satisfies $\Pr[v \in N^+[\tilde{Q}]] \ge \frac{1}{2}$ and $\Pr[v \in \tilde{Q}] \le \frac{1}{2}$; moreover, for $v \in R(u)$, $v \in Q_2 \implies Q_2 \cap R(u) \neq \emptyset$, so $\Pr[v \in \tilde{Q}] \le \min(\frac{1}{2}, 1 - q_u)$, giving $\frac{1}{2} - \Pr[v \in \tilde{Q}] \ge q_u - \frac{1}{2}$. For $v \in N^+(u)$, $\Pr[v \in \tilde{Q}] = 0$ and $\Pr[v \in N^+[\tilde{Q}]] \ge q_u$. For $u$, $\Pr[u \in \tilde{Q}] = q_u$ and $\Pr[u \in N^+[\tilde{Q}]] = 1$. If $q_u = \frac{1}{2}$, $\tilde{\mu}_u$ already witnesses $\mathrm{JointStrongSim}(D)$. Thus $q_u > \frac{1}{2}$, and $\mathbb{E}_{\tilde{\mu}_u}[\Phi(\tilde{Q})] - \frac{1}{2}w(P \cup M) < 0$ forces $u \in M$ and
   $$\Big(q_u - \frac{1}{2}\Big)\big(w(N^+(u) \cap P) + w(R(u) \cap M) - w(u)\big) + \frac{1}{2}w(N^+(u) \cap M) < 0.$$
   Dividing by $q_u - \frac{1}{2} \in (0, \frac{1}{2}]$ (using $\frac{1/2}{q_u - 1/2} \ge 1$) yields $w(u) > w(N^+(u)) + w(R(u) \cap M)$.
2. Let $\lambda = \frac{1}{2 q_u} \in [\frac{1}{2}, 1]$ and $r \to u$ (one-way or digon). Under $\mu = \lambda \tilde{\mu}_u + (1 - \lambda) \tilde{\mu}_r$:
   - $\Pr_\mu[u \in Q] = \lambda q_u + (1 - \lambda)\cdot 0 = \frac{1}{2}$ (since $u \in N^+(r)$).
   - $\Pr_\mu[r \in Q]$: if $r \leftrightarrow u$, then $r \in N^+(u)$ gives $(1 - \lambda) q_r \le 1 - \frac{1}{2q_u} \le \frac{1}{2}$; if $r \to u$ is one-way, then $r \in R(u)$ gives $\Pr_{\tilde{\mu}_u}[r \in Q] \le 1 - q_u$, hence
     $$\Pr_\mu[r \in Q] \le \frac{1 - q_u}{2 q_u} + \left(1 - \frac{1}{2 q_u}\right)\cdot 1 = \frac{1}{2}.$$
   - For every $v \notin \{u, r\}$, $\Pr_\mu[v \in Q] \le \frac{1}{2}$ since both $\tilde{\mu}_u, \tilde{\mu}_r$ have $\Pr[v \in Q] \le \frac{1}{2}$.
   - For every $v \in V(D)$, both $\tilde{\mu}_u$ and $\tilde{\mu}_r$ satisfy $\Pr[v \in N^+[Q]] \ge \min(\frac{1}{2}, q_u, q_r) \ge \frac{1}{2}$. $\blacksquare$

### 1.3 Source-Allowing $S(H)$-Relaxed JSS & All-In-Digon Peeling — **AIRTIGHT**

**Lemma 1.3 ($S(H)$-Relaxed $\mathrm{JointStrongSim}$ for Source-Containing Digraphs).** *Suppose every source-free digraph of order $\le |V(H)|$ satisfies $\mathrm{JointStrongSim}$. Then every finite loopless digraph $H$ (with source set $S(H) = \{v \in V(H) : d^-_H(v) = 0\}$) admits a distribution $\mu$ over $S(H)$-relaxed QKs of $H$ (independent sets $Q \subseteq V(H)$ that 2-reach $V(H) \setminus S(H)$) such that $\Pr[v \in Q] \le \frac{1}{2}$ and $\Pr[v \in N^+_H[Q]] \ge \frac{1}{2}$ for every $v \in V(H)$.*

**Proof (Constructive Induction on $|V(H)|$).** If $V(H) = \emptyset$, take $\delta_\emptyset$; if $S(H) = \emptyset$, apply the hypothesis to $H$. Otherwise, let $S = S(H) \neq \emptyset$:
- Let $H_1 := H - N^+_H[S]$ (strictly smaller than $H$). By induction, $H_1$ has an $S(H_1)$-relaxed JSS distribution $\mu_1$. For $Q_1 \sim \mu_1$, $Q^{(1)} := S \cup Q_1$ is an **actual QK of $H$** (since $S$ is independent with no in-neighbors in $H$, 1-reaches $N^+_H[S]$, and 2-reaches $S(H_1)$ because every $x \in S(H_1)$ has an in-neighbor in $N^+_H(S)$).
- Let $H_2 := H - S$, $T := S(H_2) \subseteq N^+_H(S)$, and $H_3 := H_2 - N^+_{H_2}[T]$. By induction, $H_3$ has an $S(H_3)$-relaxed JSS distribution $\mu_3$. For $Q_3 \sim \mu_3$, $Q^{(2)} := T \cup Q_3$ is an **actual QK of $H_2$** (hence an $S(H)$-relaxed QK of $H$).
- Set $\mu := \frac{1}{2}\tilde{\mu}_1 + \frac{1}{2}\tilde{\mu}_2$. Check every $v \in V(H)$:
  - $v \in S$: $\Pr[v \in Q] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$ and $\Pr[v \in N^+[Q]] = \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$.
  - $v \in T$: $\Pr[v \in Q] = \frac{1}{2}(0) + \frac{1}{2}(1) = \frac{1}{2}$ and $\Pr[v \in N^+[Q]] = \frac{1}{2}(1) + \frac{1}{2}(1) = 1$.
  - $v \in N^+_{H_2}(T)$: $\Pr[v \in Q] \le \frac{1}{2}(\frac{1}{2}) + 0 = \frac{1}{4}$ and $\Pr[v \in N^+[Q]] \ge \frac{1}{2}(\frac{1}{2}) + \frac{1}{2}(1) = \frac{3}{4}$.
  - $v \in V(H_3)$: in both halves $\Pr[v \in Q] \le \frac{1}{2}$ and $\Pr[v \in N^+[Q]] \ge \frac{1}{2}$. $\blacksquare$

**Corollary 1.3 (All-In-Digon Peeling).** *In any minimal counterexample $D$ to $\mathrm{JointStrongSim}(D)$, let $U_{\mathrm{dig}}(D) := \{u \in V(D) : N^-(u) \subseteq N^+(u)\}$. Then for every $u \in U_{\mathrm{dig}}(D)$, $u \in M$ and $w(u) > w(N^+(u))$ (without requiring $H_u$ to be source-free). Hence $U_{\mathrm{dig}}(D)$ is an independent set, and any digon $u \leftrightarrow v$ in $U_{\mathrm{dig}}(D)$ lifts via $\mu = \frac{1}{2}\tilde{\mu}_u + \frac{1}{2}\tilde{\mu}_v$ to $\mathrm{JointStrongSim}(D)$.*

**Proof.** Since $u \in U_{\mathrm{dig}}(D)$, $R(u) = \emptyset$. By Lemma 1.3 on $H_u$ (order $\le |V(D)| - 2$), $H_u$ has an $S(H_u)$-relaxed JSS distribution $\mu_u$. Lifting $Q_2 \mapsto Q_2 \cup \{u\}$ always produces a valid QK of $D$ (since $R(u) = \emptyset$ and $u$ 2-reaches $S(H_u)$ as $D$ is source-free). The rest follows identically to Theorem 1.2 with $q_u = 1$. $\blacksquare$

### 1.4 Exact $B$-Relaxed Obstruction — **AIRTIGHT**

When $R(u) \neq \emptyset$ and $S(H_u) \neq \emptyset$, lifting an $S(H_u)$-relaxed QK $Q_2$ with $Q_2 \cap R(u) \neq \emptyset$ leaves $Q_2$ 1-reaching $u$ and 2-reaching $N^+(u) \cup (V(H_u) \setminus S(H_u))$. The exact uncovered set is $U(Q_2) = \{s \in S(H_u) \setminus Q_2 : N^-(s) \cap N^+(Q_2) = \emptyset\}$. On the 5-vertex SC digraph $0 \to 1 \to 2 \to 3 \to 0,\; 3 \to 4 \to 1$, taking $u = 0$ gives $H_0 = \{2, 3, 4\}$, $S(H_0) = \{2\}$, $R(0) = \{3\}$, and $Q_2 = \{3\}$ is an $S(H_0)$-relaxed QK of $H_0$ with $\mathrm{dist}_D(3, 2) = 3$ while $2 \to 3$ blocks $Q_2 \cup \{2\}$.

### 1.5 Diameter-$\le 2$ / All-King $\alpha(D) \le 2$ $\mathrm{JointStrongSim}(D)$ — **AIRTIGHT**

**Lemma 1.5 (Weighted IS Domination for $\alpha \le 2$, arbitrary digons & zero weights).** *Let $H = (P, A_H)$ be a finite loopless digraph with $\alpha(H) \le 2$ and weights $w : P \to \mathbb{R}_{\ge 0}$ with $w(P) > 0$. Then there exists a non-empty independent set $I \subseteq P$ ($|I| \in \{1, 2\}$) with $w(N^+_H[I]) > \frac{1}{2} w(P)$.*

**Proof.** For each $x \in P$, let $B_P(x) := P \setminus (N^+_H[x] \cup N^-_H(x))$. Since $\alpha(H) \le 2$, $H[B_P(x)]$ is semicomplete (arbitrary digons). If $w(B_P(x)) > 0$, then
$$\sum_{y \in B_P(x)} w(y) w(N^+_{H[B_P(x)]}[y]) \ge \sum_{y \in B_P(x)} w(y)^2 + \sum_{\{y, z\} \subseteq B_P(x)} w(y)w(z) = \frac{1}{2}\Big(w(B_P(x))^2 + \sum_{y \in B_P(x)} w(y)^2\Big) > \frac{1}{2} w(B_P(x))^2,$$
so $\exists y \in B_P(x)$ with $I_x := \{x, y\}$ independent and $w(N^+_H[I_x]) > w(N^+_H[x]) + \frac{1}{2}w(B_P(x))$. If $w(B_P(x)) = 0$, set $I_x := \{x\}$. Averaging over $x \in P$ with weights $w(x)$: every adjacent pair $\{x, z\}$ contributes $\ge w(x)w(z)$ (digons contribute $2w(x)w(z)$), every non-adjacent pair contributes $\frac{1}{2}w(x)w(z) + \frac{1}{2}w(z)w(x) = w(x)w(z)$, and the diagonal contributes $\sum_{x \in P} w(x)^2 > 0$ (even with zero weights, since $w(P) > 0$). Thus $\sum_{x \in P} w(x) w(N^+_H[I_x]) > \frac{1}{2} w(P)^2$, so $\max_{x \in P} w(N^+_H[I_x]) > \frac{1}{2} w(P)$. $\blacksquare$

**Theorem 1.5.** *Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ and $\mathrm{diam}(D) \le 2$ (including $\delta^+(D) + \delta^-(D) \ge n - 1$, arbitrary digons) satisfies $\mathrm{JointStrongSim}(D)$.*

**Proof.** Suppose $(P, M, w)$ is a Farkas witness. Since $\mathrm{diam}(D) \le 2$, every non-empty independent set is a QK of $D$.
- If $w(P) \le w(M)$: if $V \setminus M \neq \emptyset$, pick $v \in V \setminus M$; then $Q = \{v\}$ has $w(N^+[Q] \cap P) - w(Q \cap M) \ge 0 \ge \frac{1}{2}(w(P) - w(M))$. If $V = M$, since $|V| \ge 2$, pick $v \in V$ minimizing $w(v) \le \frac{1}{2}w(M)$; then $Q = \{v\}$ has $-w(v) \ge -\frac{1}{2}w(M) = \frac{1}{2}(w(P) - w(M))$. Contradiction.
- If $w(P) > w(M)$: by Lemma 1.5 on $D[P]$, $\exists$ non-empty independent $I \subseteq P$ (hence $I \cap M = \emptyset$ and $I$ is a QK of $D$) with $w(N^+[I] \cap P) - w(I \cap M) > \frac{1}{2}w(P) \ge \frac{1}{2}(w(P) - w(M))$. Contradiction. $\blacksquare$

### 1.6 Exhaustive $n = 6$ All-SC Certification (45-Orbit Symmetry Breaking) — **AIRTIGHT**

Relabeling a vertex of minimum out-degree $\delta^+(D) \ge 1$ as vertex $0$ partitions the remaining $n - 1$ vertices into $(a, b, c, d)$ (digons, one-way out, one-way in, non-neighbors) with $a + b + c + d = n - 1$, $a + b \ge 1$, $a + c \ge 1$. By inclusion-exclusion, the number of lossless orbits is $\binom{n + 2}{3} - 2n + 1$, giving $5, 13, 26, 45$ for $n = 3, 4, 5, 6$. Our independent C++17 enumerator (`exh_n6_all_sc.cpp`) confirms in 0.84s:
- $n = 3, 4, 5$: exact OEIS A035512 counts $5, 83, 5048$ non-isomorphic SC digraphs, $0$ non-Strong-$P$.
- $n = 6$: all $45$ orbits, $10,510,414$ SC digraphs checked, $0$ non-Strong-$P$, and $4,232$ non-isomorphic oriented SC digraphs reproduced.

---

## Target 2: Progress Toward Sealing $\alpha(D) \le 2$ for $\mathrm{JointStrongSim}(D)$

### 2.1 NEW THEOREM: Complete Closure of $\alpha(D) = 1$ (All Semicomplete Digraphs, Arbitrary Digons)

**Theorem 2.1.** *Every finite loopless source-free semicomplete digraph $D$ ($\alpha(D) = 1$, arbitrary digons) satisfies $\mathrm{JointStrongSim}(D)$.*

**Proof.** Let $D$ be a minimal counterexample (since $\alpha \le 1$ is hereditary). By Theorem 1.5, $\mathrm{diam}(D) \ge 3$, so pick $x, y \in V(D)$ with $\mathrm{dist}_D(x, y) \ge 3$. Since $\alpha(D) = 1$:
1. $x \not\to y \implies y \to x$.
2. For every $z \in N^-_D(y) \setminus \{x\}$, we have $x \not\to z$ (else $x \to z \to y$ gives $\mathrm{dist}(x, y) \le 2$), so $z \to x$. Hence $N^-_D(y) \setminus \{x\} \subseteq N^-_D(x)$.
3. For every $w \in N^+_D(x)$, we have $w \not\to y$ (else $x \to w \to y$ gives $\mathrm{dist}(x, y) \le 2$), so $y \to w$. Thus $d^-_{D - x}(w) \ge 1$ for all $w \in N^+_D(x)$, and $d^-_{D - x}(w) = d^-_D(w) \ge 1$ for all $w \notin N^+_D(x)$, so $D - x$ is source-free.

Hence $x$ is generalized in-dominated by $y$ with $D - x$ source-free, contradicting minimality via Theorem 1.1. $\blacksquare$

*Note:* This immediately seals arbitrary non-module SCC DAGs whose non-trivial SCCs are semicomplete (arbitrary digons), including non-Strong-$P$, $\mathrm{diam} \ge 3$ SC tournaments such as $T_7 + \{7\}$ ($7 \to 0$, $\{1..6\} \to 7$, exact JSS `max_y = 4/7`).

### 2.2 NEW THEOREM: Two Disjoint QKs & Unconditional WSQK for ALL $\alpha(D) \le 2$

**Theorem 2.2.** *Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ (arbitrary digons, arbitrary diameter) has two disjoint quasi-kernels $Q_1, Q_2$. Consequently, WSQK ($\Pr[v \in Q] \le \frac{1}{2}$ for all $v$) holds unconditionally for all $\alpha(D) \le 2$, and any Farkas witness $(P, M, w)$ to $\mathrm{JointStrongSim}(D)$ satisfies $w(P) > 0$ and*
$$w(N^+[Q_1] \cap P) + w(N^+[Q_2] \cap P) + w(M \setminus (Q_1 \cup Q_2)) < w(P)$$
*for every disjoint QK pair $(Q_1, Q_2)$.*

**Proof.** First, in *any* source-free digraph $D$, no vertex $u$ lies in every QK: pick $v \in N^-(u)$ and CL-lift any QK $Q'$ of $D - N^+[v]$; neither $Q'$ nor $Q' \cup \{v\}$ contains $u \in N^+(v)$. Now suppose every two QKs of $D$ intersect. Since $\alpha(D) \le 2$, every QK has size $1$ or $2$. No QK has size $1$ (else a QK avoiding its unique vertex would be disjoint from it). Pick a QK $Q_1 = \{a, b\}$; a QK avoiding $a$ must be $Q_2 = \{b, c\}$; a QK avoiding $b$ must intersect both $Q_1$ and $Q_2$, forcing $Q_3 = \{a, c\}$. Then $\{a, b, c\}$ is an independent set of size $3$, contradicting $\alpha(D) \le 2$. Finally, summing $\Phi(Q_1) + \Phi(Q_2) < w(P) + w(M)$ using $Q_1 \cap Q_2 = \emptyset$ gives $w(M \setminus Q_1) + w(M \setminus Q_2) = w(M) + w(M \setminus (Q_1 \cup Q_2))$, yielding the stated inequality and forcing $w(P) > 0$. $\blacksquare$

### 2.3 $\alpha(D) \le 2$, $\mathrm{diam}(D) \ge 3$ Decomposition & Exact Remaining Obstruction

For a minimal counterexample $D$ to $\mathrm{JointStrongSim}(D)$ with $\alpha(D) \le 2$, we now have:
1. $D$ is strongly connected, $|V(D)| \ge 7$, $\alpha(D) = 2$, $\mathrm{diam}(D) \ge 3$, $w(P) > 0$.
2. $D$ has no Generalized In-Dominated vertex (Thm 1.1) and no Generalized Non-Adjacent In-Dominated vertex (Thm 3.1 below).
3. Every universal vertex $x$ ($B(x) = \emptyset$) with $\delta^-(D) \ge 2$ is a king of $D$ (by the proof of Thm 2.1).
4. **Case A ($\exists x, y$ with $\mathrm{dist}(x, y) \ge 3$ and $y \not\to x$):** $\{x, y\}$ is an independent pair, $N^+(x) \cap N^-(y) = \emptyset$, and every $z \notin \{x, y\} \cup N^+(x) \cup N^-(y)$ satisfies $z \to x$ or $y \to z$.
5. **Case B ($\forall (x, y)$ with $\mathrm{dist}(x, y) \ge 3$, $y \to x$):** Every non-adjacent pair $\{a, b\}$ satisfies $\mathrm{dist}(a, b) = \mathrm{dist}(b, a) = 2$, and for every non-king $x$ and $y \in F(x)$, non-domination forces either $\exists z \in N^-(y) \setminus \{x\}$ with $\{x, z\}$ independent or $\exists w \in N^+(x)$ with $N^-(w) = \{x\}$ (so $\{y, w\}$ is independent).

**Exact Remaining Obstruction:** In Lemma 1.5, Weighted IS Domination produces a non-empty independent set $I \subseteq P$ ($|I| \in \{1, 2\}$) with $w(N^+[I] \cap P) > \frac{1}{2}w(P)$ and $I \cap M = \emptyset$. When $\mathrm{diam}(D) \ge 3$, $I$ may fail to be a QK of $D$ (there may exist $z \in V \setminus N^{+2}[I]$ with $z \to I$). Completing $\alpha(D) \le 2$ requires either (i) modifying the Weighted IS Domination averaging to stay inside the family of QKs of $D$ (or lifting $I$ via a bounded-cost vertex in $M$), or (ii) sealing $\mathrm{diam}(D) \ge 3$ directly via the Case A / Case B partition. Empirically, across 743 random $\alpha \le 2, \mathrm{diam} \ge 3$, no-Gen-In-Dom SC digraphs ($n = 7, 8, 9$; 723 Case A, 20 Case B), 100% satisfied Strong-$P(D)$ with tightest exact JSS value `max_y = 1/2` (witnesses verified in `verify_all.py` Suite 2.3).

---

## Target 3: Domination & Peeling Generalizations on General SC Digraphs

### 3.1 NEW THEOREM: Generalized Non-Adjacent In-Domination (Asymmetric False Twin Preservation)

**Theorem 3.1.** *Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons). Suppose $u, v \in V$ are **non-adjacent** ($u \not\to v$, $v \not\to u$) and satisfy:*
1. $N^-_D(u) \subseteq N^-_D(v)$,
2. $N^-_D(v) \cup N^+_D(v) \subseteq N^-_D(u) \cup N^+_D(u)$ (i.e., $N_D(v) \subseteq N_D(u)$), and
3. $D - v$ is source-free.

*Then $\mathrm{JointStrongSim}(D - v) \implies \mathrm{JointStrongSim}(D)$ (and $\mathrm{Strong}\text{-}P(D - v) \implies \mathrm{Strong}\text{-}P(D)$).*

**Proof.** Given a $\mathrm{JointStrongSim}(D - v)$ distribution $\mu$ on $D - v$, lift each $Q \in \mathrm{supp}(\mu)$ to $Q' := Q \cup \{v\}$ if $u \in Q$, and $Q' := Q$ if $u \notin Q$.
- *Independence:* If $u \notin Q$, $Q' = Q$ is independent in $D$. If $u \in Q$, then for every $q \in Q \setminus \{u\}$, $q \notin N_D(u) \supseteq N_D(v)$, so $q$ is non-adjacent to $v$; since $u, v$ are non-adjacent, $Q \cup \{v\}$ is independent in $D$.
- *2-reachability:* Every $x \in V(D - v)$ is 2-reached by $Q \subseteq Q'$. For $v$: if $u \in Q$, then $v \in Q'$ (0-reached); if $u \notin Q$, then $Q$ reaches $u$ in 1 or 2 steps via some $w \in N^-_D(u) \subseteq N^-_D(v)$, so $Q$ reaches $v$ in $\le 2$ steps.
- *Marginals:* For $x \in V(D - v)$, $x \in Q' \iff x \in Q$ and $N^+_{D-v}[Q] \subseteq N^+_D[Q']$. For $v$, $\Pr[v \in Q'] = \Pr[u \in Q] \le \frac{1}{2}$, and $u \in N^+_{D-v}[Q] \implies v \in N^+_D[Q']$, so $\Pr[v \in N^+_D[Q']] \ge \Pr[u \in N^+_{D-v}[Q]] \ge \frac{1}{2}$. $\blacksquare$

*Remark:* This strictly generalizes False Twins ($N^-(u) = N^-(v)$, $N^+(u) = N^+(v)$): $v$ may gain arbitrary in-neighbors from $N^+(u)$ and drop or redirect out-neighbors anywhere inside $N_D(u)$ (including becoming a sink). In contrast, **Out-Domination** and **2-Step In-Domination** fail direct QK lifting (witnessed by $C_3 + (0 \to 3)$ and $C_5 + (0 \to 5)$, where $\{1, 3\}$ is a QK of $C_5$ but $\mathrm{dist}_D(\{1, 3\}, 5) = 3$).

### 3.2 NEW THEOREM: Extended $\lvert R(u) \rvert = 1$ Peeling & In-Degree 1 Trichotomy

**Theorem 3.2.** *Let $D$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ with Farkas witness $(P, M, w)$. Define*
$$U^*_{\mathrm{peel}}(D) := U_{\mathrm{dig}}(D) \cup U_{\mathrm{peel}}(D) \cup \big\{u \in V(D) : R(u) = \{w\} \text{ and } \forall s \in S(H_u),\; \mathrm{dist}_D(w, s) \le 2\big\}.$$
*Then every $u \in U^*_{\mathrm{peel}}(D)$ satisfies $u \in M$ and $w(u) > w(N^+(u)) + w(R(u) \cap M)$, and **$U^*_{\mathrm{peel}}(D)$ is an independent set** in $D$.*

**Proof.** If $R(u) = \{w\}$ and $\mathrm{dist}_D(w, s) \le 2$ for every $s \in S(H_u)$, apply Lemma 1.3 to $H_u$ to obtain an $S(H_u)$-relaxed JSS distribution $\mu_u$, and apply the standard CL-lift. When $w \notin Q_2$, $Q_2 \cup \{u\}$ 2-reaches $S(H_u)$ via $u$; when $w \in Q_2$, $Q_2$ 2-reaches $S(H_u)$ via $w$. Since $q_u = 1 - \Pr_{\mu_u}[w \in Q_2] \ge \frac{1}{2}$, the proof of Theorem 1.2 gives $u \in M$ and $w(u) > w(N^+(u)) + w(\{w\} \cap M)$, and any adjacent pair in $U^*_{\mathrm{peel}}(D)$ yields $w(u) > w(r) > w(u)$ (or the explicit primal mixture). $\blacksquare$

**Consequences for $\delta^-(D) = 1$ and $\Delta^-(D) \le 3$:**
- **In-Degree 1 Trichotomy:** If $d^-_D(u) = 1$ with $N^-_D(u) = \{w\}$ in a minimal counterexample $D$:
  1. For every $v \in N^+(u) \setminus \{w\}$, if $w \to v$, then $D - v$ must have a source $x$ (so $N^-_D(x) = \{v\}$, forcing another in-degree-1 vertex).
  2. If $u \leftrightarrow w$, then $u \in U_{\mathrm{dig}}(D) \subseteq U^*_{\mathrm{peel}}(D)$, so $u \in M$ and $w(u) > w(N^+(u)) \ge w(w)$.
  3. If $u \not\to w$, then either $u \in U^*_{\mathrm{peel}}(D)$ (so $u \in M$, $w(u) > w(N^+(u)) + w(\{w\} \cap M)$, and $u$ is non-adjacent to every other vertex of $U^*_{\mathrm{peel}}(D)$), OR there exists $s \in V(H_u)$ with $N^-_D(s) \subseteq N^+(u)$ and $\mathrm{dist}_D(w, s) \ge 3$.
- **$\Delta^-(D) \le 3$ with $\delta^-(D) \ge 2$:** No digon $u \leftrightarrow v$ with $d^-(u) = 2$ can have the unique other in-neighbor $w \in N^-(u) \setminus \{v\}$ also pointing to $v$; and no arc $u \to v$ with $d^-(u) \le 3$ can have all $d^-(u) - \mathbf{1}_{v \to u}$ other in-neighbors of $u$ pointing to $v$.
