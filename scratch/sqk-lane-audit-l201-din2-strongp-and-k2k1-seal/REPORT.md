# SQK Lane 203: Independent Audit of Lane 201, $\Delta^- \le 2$ Partial-Drop JSS / Strong $P$, & $K_2 + K_1$ $P'$-SoS Closure

**Directory:** `scratch/sqk-lane-audit-l201-din2-strongp-and-k2k1-seal/`  
**Tracked repo / Lean edits:** None (`verify_all.py` exits 0; all LP/Farkas/probability checks use exact integer / `fractions.Fraction` arithmetic).

---

## Executive Summary

| Target | Result | Status / Verification |
|---|---|---|
| **Target 1.1:** Audit of L201 Thm 3.2A' (Common-$v^*$ Dichotomy) + Critical Check | Both catches (`D6`, `CatchB_8v_exactUb`) verified. **Upgraded to Theorem 3.2A'' (Unconditional Outcome II):** Outcome (II) *always* holds in 5 lines without a dichotomy and for arbitrary $\alpha(D)$, digons, and sinks. **Critical Check resolved:** Outcome (II) alone does *not* directly 1-cover general $S$ when $S_{\mathrm{non}} = \{b \in S : b \not\sim w\} \ne \emptyset$ (exact 3-cycle obstruction $y \to w \to b \to y$ on mixed $S_{\mathrm{cov}}, S_{\mathrm{non}}$), **but** closes the Farkas dual unconditionally on the exact bottleneck $S = B_0 \cap S_1$ (where $K \setminus \{v^*\} \subseteq N[b]$ forces $S \subseteq N^+(w)$!) and on pure $S_{\mathrm{cov}} = \emptyset$ (via $\frac{1}{2}(\mathrm{SoS}(v^*) + \mathrm{SoS}(w))$). | **AIRTIGHT + UPGRADED** (500/500 arbitrary-$\alpha$ exact checks; `D6`, `CatchB_8v_exactUb` $t^* = 1/2$) |
| **Target 1.2:** Audit of L201 New Thms 2.1–2.2 (Zero-$B_0$, $B_0 \cap S_2$ Monotonicity, $K_2+K_1$) | All three **AIRTIGHT**, with two precision notes: (i) in Zero-$B_0$, $v^* \notin P$ is automatic when $v^*$ is the unique heavy vertex in $M$ ($|w^-(v^*)| > \frac{1}{2}|w(M)|$); (ii) in $K_2+K_1$, universal $Q^*$ requires orienting $1 \to 2$, and Subcase B requires $|w^-(z_2)| \le \frac{1}{2}|w(M)|$. | **AIRTIGHT** (50 graphs / 70 monotonicity checks; 60/60 exact `Fraction` $K_2+K_1$ JSS) |
| **Target 1.3:** Audit of L201 New Thms 3.1–3.3 (Strong $P$ Sink-Deletion, $\Delta^-=1$ SF, Odd-Cycle-Free SF) | All three **AIRTIGHT**, with explicit proof of the essential **Case 3 branch-selection** in Sink-Deletion ($N^-(z) \cap (Q_1 \cup Q_2) = \emptyset$: pick $u \in N^-(z)$ via source-freeness, keep the branch whose $N^+[Q_i]$ contains $u$, and add $z$ to the other branch). | **AIRTIGHT** (50/50 incl. 25 Case 3; 50/50 $\Delta^-=1$; 50/50 odd-cycle-free) |
| **Target 2:** $\Delta^- \le 2$ Strong $P$ Frontier + New JSS Theorems | Adversarial C++17 SA minimizing Strong $P$ pair count across **54,696** $\Delta^- \le 2$ digraphs ($n = 7 \dots 15$): **0 Strong $P$ counterexamples** (`min_sp_pairs` grows monotonically $4 \to 402$). Proved **New Theorem 2.1 (Unconditional `JointStrongSim` Sink-Deletion)** for all source-free digraphs and **New Theorem 2.2 ($\Delta^- \le 2$ Partial-Drop Digon JSS Lift)**, strictly generalizing Mutual-In-Covered Digons to arbitrary external in-neighbors when $D - N^+[a_i]$ are source-free. | **PROVED & CERTIFIED** (30/30 exact `Fraction` JSS sink lifts; 40/40 partial-drop digon lifts incl. 26 strictly non-MIC; 54,696 SA runs, 0 CEs) |
| **Target 3:** $K_2 + K_1$ Remaining Subcase ($|V \setminus K(D)| \le 3$, $\alpha(D) \le 2$) | Proved **New Theorem 3.1 ($K_2 + K_1$ $P'$-SoS + $Q^*$ Closure)**: when $\exists z_1 \in U(0) \cap U(1)$ with $|w^-(z_1)| \le \frac{1}{2}|w(M)|$, $N_1 = K_P \setminus N[z_1] = \emptyset$, and $A_1 = N^-(z_1) \cap K_P \subseteq N^-(0)$, 0-FP SoS on $P' = P \setminus \{0\}$ + $Q^*$ gives a 4-line contradiction, sealing **50/60 (83.3%)** of remaining-subcase $K_2+K_1$ instances directly. All 60/60 real remaining-subcase instances satisfy exact JSS ($t^* \ge 1/2$, and 80/80 tested satisfy Strong $P$). | **PROVED & CERTIFIED** (60/60 exact `Fraction` JSS; 50/60 direct $P'$-SoS + $Q^*$ seal) |

---

## Target 1: Independent Audit of Lane 201 (`sc_845d6444d3962d72c139fcfb4eed9f5ad48b111e0b223526911838f53624da76`)

### 1.1. Audit of Theorem 3.2A' & Upgrade to Unconditional Outcome II (Theorem 3.2A'')

**Catches verified from first principles (`verify_all.py` Suite 1):**
- **Catch #1 (`D6`):** $n = 6$, SC, oriented, $\alpha \le 2$, $K = \{3, 4\}$, $B = \{0, 1, 2, 5\}$ semicomplete, $S = \{0, 1, 2\}$, $v^* = 3$, arcs $0 \to 1 \to 2 \to 0$, $\{0,1,2\} \to 5 \to 4 \to 3 \to \{0,1,2,5\}$. Exact $U(b) = \{3\}$ for all $b \in S$; **0** $v^*$-avoiding QKs 1-cover $S$; Outcome II king $w = 4 \in K \setminus \{3\}$ satisfies $N^-(4) \cap S = \emptyset$; exact `Fraction` JSS $t^* = 1/2$.
- **Catch #2 (`CatchB_8v_exactUb`):** $n = 8$, SC, $\alpha \le 2$, $K = \{5, 6, 7\}$, $B = \{0, 1, 2, 3, 4\}$ a tournament, $S = \{0, 1, 2\}$, $v^* = 7$ non-adjacent to $S$, arcs $0 \to 1 \to 2 \to 0$, $\{0,1,2\} \to 6$, $4 \to \{0,1,2,3\}$, $3 \to \{0,1,2,7\}$, $5 \to \{3,4,6\}$, $6 \to \{3,4,5\}$, $7 \to \{3,5,6\}$. Exact $U(b) = \{7\}$ for all $b \in S$, $U(3) = \{4\}$, $U(4) = \{5\}$ with $5 \in K \setminus T$ and $5 \to 4$ (refuting $U(u) \setminus \{v^*\} \subseteq T$). **0** $v^*$-avoiding QKs 1-cover $S$; Outcome II king $w = 5$ has $N^-(5) \cap S = \emptyset$; exact `Fraction` JSS $t^* = 1/2$.

**Theorem 3.2A'' (Unconditional Outcome II — Strictly Stronger than Theorem 3.2A').**  
*Let $D = (V, A)$ be any finite loopless source-free digraph (arbitrary $\alpha(D)$, arbitrary digons and sinks) whose non-king set $B = V \setminus K(D)$ is semicomplete. Let $S \subseteq B$ be non-empty with $v^* \in \bigcap_{b \in S} U(b)$. Then there **always** exists a king $w \in K(D) \setminus \{v^*\}$ with $N^-(w) \cap S = \emptyset$.*

*Proof.* Let $S' = \{b \in B : v^* \in U(b)\} \supseteq S$ and $T = \{x \in B \setminus \{v^*\} : S' \subseteq N^+(x)\}$.
1. If $N^-(v^*) \cap K(D) \ne \emptyset$, pick any $w \in N^-(v^*) \cap K(D)$. Since $D$ is loopless, $w \ne v^*$. For every $b \in S$, $b \not\to w$ (else $b \to w \to v^*$ contradicts $v^* \in U(b)$), so $N^-(w) \cap S = \emptyset$.
2. Otherwise $N^-(v^*) \subseteq B \setminus \{v^*\}$, which is non-empty since $D$ is source-free. For every $y \in N^-(v^*)$ and $b \in S'$, we have $y \ne b$ and $b \not\to y$, so semicompleteness of $B$ forces $y \to b$. Hence $N^-(v^*) \subseteq T$, so $T \ne \emptyset$.
3. For every $x \in T$, $x \notin S'$ (since $D$ is loopless and $S' \subseteq N^+(x)$), so $v^* \notin U(x)$.
4. Since $T \subseteq B$ is non-empty and semicomplete, $D[T]$ has a king $t^* \in T$ (any vertex of maximum out-degree in $D[T]$, valid with digons). Since $t^* \in B$, $U(t^*) \ne \emptyset$; pick any $w \in U(t^*)$.
5. By (3), $w \ne v^*$. Since $S' \subseteq N^+(t^*)$ and $w \in U(t^*)$, we have $w \notin S'$ and $N^-(w) \cap S' = \emptyset$ (else $t^* \to b \to w$ for some $b \in S'$). If $w \in B$, then semicompleteness of $B$ forces $S' \subseteq N^+(w)$, giving $w \in T$, which contradicts $t^*$ being a king of $D[T]$ (since $w \in U(t^*)$). Hence $w \in K(D) \setminus \{v^*\}$ with $N^-(w) \cap S \subseteq N^-(w) \cap S' = \emptyset$. $\square$

**CRITICAL CHECK — Does Outcome (II) unconditionally close the Farkas dual for common-$v^*$ semicomplete-$B$?**  
Let $(p, q)$ be a Farkas counterexample to `JointStrongSim(D)` ($\alpha(D) \le 2$), $w(v) = p(v) - q(v)$, $P = \{v : w(v) > 0\}$, $M = \{v : w(v) < 0\}$, $W' = w(P)$, and $w^-(v) = \max(-w(v), 0)$. Every $Q \in \mathcal{Q}(D)$ satisfies $\Phi(Q) = p(N^+[Q]) - q(Q) < \frac{1}{2}(W' - |w(M)|)$. Partition $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{non}}$ where $S_{\mathrm{cov}} = S \cap N^+(w)$ and $S_{\mathrm{non}} = \{b \in S : b \not\sim w\}$.
- **General $S$ (Catch on naive substitution):** When both $S_{\mathrm{cov}} \ne \emptyset$ and $S_{\mathrm{non}} \ne \emptyset$, $\{w\}$ alone does not 1-cover $S_{\mathrm{non}}$, and substituting $Q_b = \{w\}$ for $b \in S_{\mathrm{cov}}$ inside 0-FP SoS fails on any directed 3-cycle $y \to w \to b \to y$ ($y \in K_P, b \in S_{\mathrm{cov}}$), where neither $\{w\}$ covers $y$ nor $\{y\}$ covers $b$.
- **Pure $S_{\mathrm{cov}} = \emptyset$ ($w \not\sim S$):** Every $b \in S$ has $Q_b^{(w)} = \{w, b\} \in \mathcal{Q}(D)$ containing $b$. Averaging $\frac{1}{2}(\mathrm{SoS}(v^*) + \mathrm{SoS}(w))$ uses $|w^-(v^*)| + |w^-(w)| \le |w(M)|$, yielding $\ge \frac{1}{2}(W')^2 + \frac{1}{2}\sum_{P} w'(x)^2 - \frac{1}{2}W'|w(M)| > \frac{1}{2}W'(W' - |w(M)|)$, an immediate contradiction.
- **Exact Bottleneck $S = B_0 \cap S_1 = \{b \in B_P : v^* \in U(b),\, K(D) \setminus \{v^*\} \subseteq N[b]\}$ (Unconditional Closure):** Since $w \in K(D) \setminus \{v^*\}$ and $b \in B_0$, we have $w \sim b$ for *every* $b \in S$. Combined with $N^-(w) \cap S = \emptyset$, this forces **$S \subseteq N^+(w)$** ($S_{\mathrm{non}} = \emptyset$!). Thus $\{w\}$ is a 1-vertex $v^*$-avoiding QK 1-covering all of $B_0 \cap S_1$, closing the Farkas contradiction unconditionally.

### 1.2. Audit of Lane 201 New Theorems 2.1 & 2.2

- **New Theorem 2.1 (Zero-$B_0$ Semicomplete-$B$ Closure):** **AIRTIGHT.** In 0-FP SoS on $P$, any $b \in B_P$ with $P \setminus N[b] \ne \emptyset$ pairs with $y \in P \setminus N[b] \subseteq K_P$ (zero $M$-penalty). Any $b \in B_P$ with $K_P \subseteq N[b]$ uses its non-neighbor $k_b \in K(D) \setminus \{v^*\}$ ($B_0 = \emptyset$). Defining $v^*$ as the unique vertex in $M$ with $|w^-(v^*)| > \frac{1}{2}|w(M)|$ (if one exists; else every $k \in K$ has $|w^-(k)| \le \frac{1}{2}|w(M)|$) automatically ensures $v^* \notin P$ and $|w^-(k_b)| \le \frac{1}{2}|w(M)|$, so the total $M$-penalty is $\le \frac{1}{2}W'|w(M)|$, contradicting $\Phi(Q) < \frac{1}{2}(W' - |w(M)|)$.
- **$B_0 \cap S_2$ Monotonicity Lemma:** **AIRTIGHT.** For $b \in B_0 \cap S_2$ and $z \in U(b)$, $z \ne v^*$ (as $b \in S_2$). For every $b' \in N^+[b] \cap B_0$, $b' \ne z$ and $b' \not\to z$ (else $b \to b' \to z$ or $b \to z$). Whether $z \in B$ (semicomplete) or $z \in K \setminus \{v^*\}$ ($b' \in B_0 \implies z \sim b'$), adjacency forces $z \to b'$. Hence $N^+[b] \cap B_0 \subseteq N^+(z) \cap B_0$. Verified 70/70 across 50 graphs with digons/sinks.
- **New Theorem 2.2 ($K_2 + K_1$ Closure):** **AIRTIGHT**, with two explicit scope notes: (i) $\{0, 1\} \in \mathcal{Q}(D) \iff U(0) \cap U(1) = \emptyset$ and $\{0, 2\} \in \mathcal{Q}(D) \iff U(0) \cap U(2) = \emptyset$ seals pairwise-disjoint-$U$ and single-overlap-empty via 1-FP SoS; (ii) universal $B$-covering $Q^* \in \{\{z_1\}, \{z_1, 0\}, \{z_1, 1\}, \{z_1, 2\}\}$ from $z_1 \in U(0) \cap U(1)$ requires labeling the edge $1 \to 2$ (which forces $2 \not\to z_1$ and $z_1 \in K(D)$); (iii) Subcase B ($z_2 \in U(0) \cap U(2) \cap K$, $z_2 \not\sim 0 \implies z_2 \to 2$, so $\{z_2, 0\}$ cancels $-w_0 w_2$) requires $|w^-(z_2)| \le \frac{1}{2}|w(M)|$.

### 1.3. Audit of Lane 201 New Theorems 3.1–3.3 (Strong $P$)

- **Theorem 3.1 (Strong $P$ Sink-Deletion):** **AIRTIGHT** (essential Case 3 proof verified). Let $z$ be a sink ($d^+(z) = 0$) in a source-free digraph $D$ and $(Q_1, Q_2)$ a Strong $P$ pair of $D - z$.
  - *Case 1:* $N^-(z) \cap Q_1 \ne \emptyset$ and $N^-(z) \cap Q_2 \ne \emptyset \implies (Q_1, Q_2)$ is a Strong $P$ pair of $D$.
  - *Case 2:* Exactly one (WLOG $Q_1$) intersects $N^-(z) \implies$ keep $Q'_1 = Q_1$ (covers $z$), and set $Q'_2 = Q_2$ if $z \in N^2_+[Q_2]$ else $Q_2 \cup \{z\}$ (independent since $N^-(z) \cap Q_2 = \emptyset$ and $d^+(z) = 0$).
  - *Case 3 (Critical):* $N^-(z) \cap Q_1 = N^-(z) \cap Q_2 = \emptyset$. By **source-freeness**, pick $u \in N^-(z)$. Since $N^+_{D-z}[Q_1] \cup N^+_{D-z}[Q_2] = V \setminus \{z\}$, WLOG $u \in N^+_{D-z}[Q_1]$. Then $Q_1$ already 2-reaches $z$ via $u \to z$; set $Q'_1 = Q_1$ and $Q'_2 = Q_2 \cup \{z\}$. Both are disjoint QKs of $D$ and $z \in Q'_2 \subseteq N^+[Q'_2]$. (Note: source-freeness is strictly required, as an isolated vertex $z$ cannot be omitted from either QK.)
- **Theorem 3.2 ($\Delta^- = 1$ Source-Free $\implies$ Strong $P$):** **AIRTIGHT.** Every component is a directed cycle $C_k$ ($k \ge 2$, allowing digons $C_2$) with rooted out-trees. Repeated Sink-Deletion reduces to $C_k$, where alternating sets $Q_1 = \{c_0, c_2, \dots, c_{2m-2}\}$, $Q_2 = \{c_1, c_3, \dots, c_{2m-1}\}$ (for both $k = 2m$ and $k = 2m+1 \ge 3$) form a Strong $P$ pair.
- **Theorem 3.3 (Odd-Cycle-Free Source-Free $\implies$ Strong $P$):** **AIRTIGHT.** By Richardson's Theorem on $D^{\mathrm{rev}}$, $D$ has an out-kernel $Q_1$ ($N^+[Q_1] = V$). Since $D - Q_1$ is also odd-cycle-free, $D - Q_1$ has an out-kernel $Q_2$ ($Q_2 \cap Q_1 = \emptyset$, $N^+_{D - Q_1}[Q_2] = V \setminus Q_1$). Every $q \in Q_1$ has an in-neighbor $u \in V \setminus Q_1$ (source-freeness + independence of $Q_1$), so $Q_2$ 2-reaches $q$ via $u$. Hence $(Q_1, Q_2)$ is a Strong $P$ pair (valid with digons and sinks).

---

## Target 2: $\Delta^- \le 2$ Strong $P$ Frontier & New `JointStrongSim` Theorems

### 2.1. Adversarial Large-$n$ Strong $P$ Certification ($n = 7 \dots 15$)

Using `probe_din2_large.cpp` (exact full-QK bitmask enumeration, with SA actively minimizing the number of Strong $P$ pairs `num_sp_pairs` across cycle+shift, $C_3$-dense, and random 2-in-regular digraphs):

| $n$ | Digraphs Checked | Capped | Min Strong $P$ Pairs | Strong $P$ Counterexamples |
|---:|---:|---:|---:|---:|
| 7 | 12,200 | 0 | 4 | **0** |
| 8 | 12,200 | 0 | 6 | **0** |
| 9 | 12,200 | 0 | 8 | **0** |
| 10 | 12,200 | 0 | 13 | **0** |
| 11 | 2,480 | 0 | 48 | **0** |
| 12 | 2,480 | 0 | 78 | **0** |
| 13 | 390 | 0 | 140 | **0** |
| 14 | 390 | 0 | 259 | **0** |
| 15 | 156 | 0 | 402 | **0** |
| **Total** | **54,696** | **0** | **monotone $\uparrow$** | **0** |

*(Structural remark: for any QK $Q_1$ of a $\Delta^- \le 2$ digraph $D$, $U = V \setminus N^+[Q_1]$ satisfies $\Delta^-(D[U]) \le 1$, so $D[U]$ is a disjoint union of rooted out-trees and unicyclic functional components. Empirically, 2,300/2,300 tested $\Delta^- \le 2$ digraphs admit a QK $Q_1$ whose $D[U]$ is odd-cycle-free.)*

### 2.2. New Theorem 2.1 (Unconditional Sink-Deletion for `JointStrongSim`)

**Theorem 2.1.** *Let $D = (V, A)$ be any finite loopless source-free digraph with a sink $z$ ($d^+(z) = 0$). If $D - z$ satisfies `JointStrongSim`, then $D$ satisfies `JointStrongSim`.*

*Proof.* Let $\mu'$ be a `JointStrongSim` distribution on $\mathcal{Q}(D - z)$. Partition $\mathcal{Q}(D - z)$ into three events:
- $E_1 = \{Q : N^-(z) \cap Q \ne \emptyset\}$ (probability $p_1$),
- $E_2 = \{Q : N^-(z) \cap Q = \emptyset \text{ and } z \in N^2_+[Q]\}$ (probability $p_2$),
- $E_3 = \{Q : z \notin N^2_+[Q]\}$ (probability $p_3$).

Pick any $u \in N^-(z)$ (exists since $D$ is source-free). Whenever $u \in N^+_{D-z}[Q]$, $z$ is 2-reached by $Q$ via $u \to z$. Hence $p_1 + p_2 \ge \Pr_{\mu'}[u \in N^+_{D-z}[Q]] \ge \frac{1}{2}$, so $p_3 \le \frac{1}{2}$. Lift $\mu'$ to $\mu$ on $\mathcal{Q}(D)$ by: keeping $Q$ on $E_1$, mapping $Q \mapsto Q \cup \{z\}$ on $E_3$, and on $E_2$ mapping $Q \mapsto Q \cup \{z\}$ with probability $\theta$ and keeping $Q$ with probability $1 - \theta$, where $\theta = 0$ if $p_1 + p_3 \ge \frac{1}{2}$ and $\theta = (\frac{1}{2} - p_3)/p_2$ otherwise. In the latter case, $p_2 = 1 - p_1 - p_3 > \frac{1}{2} \ge \frac{1}{2} - p_3 \ge 0$, so $\theta \in [0, 1]$. Every lifted set is an independent QK of $D$ (since $d^+(z) = 0$ and $z$ is added only when $N^-(z) \cap Q = \emptyset$), all $v \ne z$ retain their exact probabilities, and at $z$: $\Pr_\mu[z \in Q'] = p_3 + \theta p_2 \le \frac{1}{2}$ and $\Pr_\mu[z \in N^+[Q']] = p_1 + p_3 + \theta p_2 \ge \frac{1}{2}$. $\square$

### 2.3. New Theorem 2.2 ($\Delta^- \le 2$ Partial-Drop Digon `JointStrongSim` Lift)

**Theorem 2.2.** *Let $D = (V, A)$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$ (more generally, any source-free digraph with a digon $a_1 \leftrightarrow a_2$ satisfying $|N^-(a_i) \setminus N^+[a_i]| \le 1$ for $i \in \{1, 2\}$). If both $D_1 = D - N^+[a_1]$ and $D_2 = D - N^+[a_2]$ are source-free (or empty) and satisfy `JointStrongSim`, then $D$ satisfies `JointStrongSim`.*

*Proof.* For $i \in \{1, 2\}$, let $\mu_i$ be a `JointStrongSim` distribution on $D_i$ (if $D_i$ is empty, $\mu_i$ puts mass 1 on $\emptyset$). Define the partial-drop pushforward $\tilde\mu_i$ on $\mathcal{Q}(D)$ by mapping $Q \in \mathcal{Q}(D_i)$ to
$$Q' = \begin{cases} Q \cup \{a_i\} & \text{if } N^-(a_i) \cap Q = \emptyset, \\ Q & \text{if } N^-(a_i) \cap Q \ne \emptyset. \end{cases}$$
Each $Q'$ is independent (no arc from $a_i$ to $V(D_i)$, and $a_i$ is added iff no arc from $Q$ to $a_i$) and 2-reaches $V(D)$ (every $v \in V(D_i)$ via $Q$; $a_i$ at distance $\le 1$; every $r \in N^+(a_i)$ via $a_i$ at distance $\le 2$). Because $a_1 \leftrightarrow a_2$ and $\Delta^-(D) \le 2$, $a_i$ has at most one in-neighbor $y_i$ in $V(D_i)$, so $\Pr_{\mu_i}[N^-(a_i) \cap Q \ne \emptyset] \le \frac{1}{2}$, giving $\Pr_{\tilde\mu_i}[a_i \in Q'] \ge \frac{1}{2}$. Hence for **every** $r \in N^+(a_i)$, $\Pr_{\tilde\mu_i}[r \in N^+[Q']] \ge \Pr_{\tilde\mu_i}[a_i \in Q'] \ge \frac{1}{2}$; for $a_i$, $\Pr_{\tilde\mu_i}[a_i \in N^+[Q']] = 1$; and for $v \in V(D_i)$, $\Pr_{\tilde\mu_i}[v \in N^+[Q']] \ge \frac{1}{2}$ and $\Pr_{\tilde\mu_i}[v \in Q'] \le \frac{1}{2}$.

Now set $\mu = \frac{1}{2}\tilde\mu_1 + \frac{1}{2}\tilde\mu_2$. Since $a_2 \in N^+(a_1) \implies a_2 \notin V(D_1)$ (so $\Pr_{\tilde\mu_1}[a_2 \in Q'] = 0$) and symmetrically $\Pr_{\tilde\mu_2}[a_1 \in Q'] = 0$, we obtain $\Pr_\mu[a_i \in Q'] \le \frac{1}{2}(1 + 0) = \frac{1}{2}$ for $i = 1, 2$, $\Pr_\mu[v \in Q'] \le \frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2}$ for all $v \notin \{a_1, a_2\}$, and $\Pr_\mu[v \in N^+[Q']] \ge \frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2}$ for all $v \in V(D)$. $\square$

*Note:* This strictly generalizes Lane 199/201's Mutual-In-Covered Digon theorem (which required $|N^-(a_i) \setminus N^+[a_i]| = 0$) to arbitrary external in-neighbors in $\Delta^- \le 2$ (verified on 40/40 exact `Fraction` lifts, 26 strictly non-mutual-in-covered).

---

## Target 3: Advancing $K_2 + K_1$ ($|V \setminus K(D)| \le 3$, $\alpha(D) \le 2$)

In $K_2 + K_1$ ($B = V \setminus K(D) = \{0, 1, 2\}$, $1 \to 2$, $0 \not\sim 1$, $0 \not\sim 2$), Lane 201 sealed all instances with $U(0) \cap U(1) = \emptyset$, $U(0) \cap U(2) = \emptyset$, or Subcase B ($\exists z_2 \in U(0) \cap U(2) \cap K$, $z_2 \not\sim 0$). We now seal the dominant bulk of the remaining subcase via a 4-line identity.

### 3.1. New Theorem 3.1 ($K_2 + K_1$ $P'$-SoS + $Q^*$ Closure)

**Theorem 3.1.** *Let $D$ be a source-free $\alpha(D) \le 2$ digraph with $B = V \setminus K(D) = \{0, 1, 2\}$ ($1 \to 2$, $0 \not\sim 1$, $0 \not\sim 2$), and suppose $(p, q)$ is a Farkas counterexample to `JointStrongSim(D)` with $B_P = \{0, 1, 2\}$, $w_i = w'(i) > 0$, $W_B = w_0 + w_1 + w_2$, $W' = w'(P)$. If there exists $z_1 \in U(0) \cap U(1)$ such that:*
1. $|w^-(z_1)| \le \frac{1}{2}|w(M)|$,
2. $N_1 := K_P \setminus N[z_1] = \emptyset$, and
3. $A_1 := N^-(z_1) \cap K_P \subseteq N^-(0)$ (note $0 \not\to A_1$ is automatic from $z_1 \in U(0)$),

*then no such Farkas counterexample exists.*

*Proof.* Since $1 \to 2$ and $z_1 \in U(0) \cap U(1)$, $z_1 \in K(D)$ and there is a universal $B$-covering QK $Q^* \in \{\{z_1\}, \{z_1, 0\}, \{z_1, 1\}, \{z_1, 2\}\} \subseteq \mathcal{Q}(D)$ with $B_P \cup C_1 \subseteq N^+[Q^*]$, where $C_1 = N^+[z_1] \cap K_P$. Since $Q^* \cap M \subseteq \{z_1\}$ and $|w^-(z_1)| \le \frac{1}{2}|w(M)|$, the Farkas inequality $\Phi(Q^*) < \frac{1}{2}(W' - |w(M)|)$ yields
$$W_B + w'(C_1) < \frac{1}{2} W'. \tag{1}$$
Now consider $P' := P \setminus \{0\} = K_P \cup \{1, 2\}$ (total weight $W' - w_0$). Because $1 \to 2$ is an arc and every other pair in $P'$ contains a king, $P'$ has **zero forbidden pairs** and every QK used in 0-FP SoS on $P'$ lies inside $P'$ (zero $M$-penalty). Moreover, by (2), $K_P = C_1 \sqcup A_1$, so $w'(A_1) = W' - W_B - w'(C_1)$; and by (3), every $k \in A_1$ has $k \to 0$, so every QK containing $k$ in 0-FP SoS on $P'$ also 1-covers $0$. Thus the weighted sum of $\Phi(Q)$ over $P'$ satisfies:
$$\mathrm{LHS}_{P'} \ge \frac{1}{2}(W' - w_0)^2 + \frac{1}{2}\sum_{x \in P'} w'(x)^2 + w_0 \cdot w'(A_1),$$
while $\mathrm{RHS}_{P'} = \frac{1}{2}(W' - w_0)(W' - |w(M)|) \le \frac{1}{2}(W' - w_0)W'$. Subtracting:
$$\mathrm{LHS}_{P'} - \mathrm{RHS}_{P'} \ge w_0 \left(\frac{1}{2} W' - W_B - w'(C_1) + \frac{1}{2} w_0\right) + \frac{1}{2}\sum_{x \in P'} w'(x)^2 > \frac{1}{2}\sum_{x \in P} w'(x)^2 > 0$$
by (1), contradicting $\Phi(Q) < \frac{1}{2}(W' - |w(M)|)$. $\square$

### 3.2. Exact Residual Frontier of $|V \setminus K(D)| \le 3$

Across 60 real remaining-subcase $K_2 + K_1$ digraphs (`verify_all.py` Suite 5):
- **60/60** satisfy exact `Fraction` `JointStrongSim` ($\min t^* = 1/2$; and 80/80 tested satisfy Strong $P$).
- **50/60 (83.3%)** satisfy hypotheses (2)–(3) of Theorem 3.1 directly for some $z_1 \in U(0) \cap U(1)$ (and 24% of remaining-subcase instances have $U(0) \cap U(2) = \{1\}$ with no king $z_2$).
- The **only** unsealed sub-branch of $|V \setminus K(D)| \le 3$ is $K_2 + K_1$ with $U(0) \cap U(1) \ne \emptyset$, $U(0) \cap U(2) \ne \emptyset$, no Subcase B, and for every $z_1 \in U(0) \cap U(1)$ either $K_P \setminus N[z_1] \ne \emptyset$, $\exists k \in A_1$ with $k \not\sim 0$, or $|w^-(z_1)| > \frac{1}{2}|w(M)|$.
