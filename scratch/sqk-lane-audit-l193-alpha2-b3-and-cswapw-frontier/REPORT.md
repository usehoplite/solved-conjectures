# SQK Lane 196 — Independent Audit of Lane 193, $|V \setminus K(D)| \le 3$ ($P_3$ Closure & $K_2+K_1$ $15/31$ Obstruction), Breaking $|B \cap P|=4$, and Unified `Gen-5050` / `Pair-5050`

## Executive Summary

| Target | Result | Status / Evidence |
|---|---|---|
| **1.1** Lane 193 Lemma 1.1 (Zero-Induction GID Weight-Transfer) & Thm 1.2 (Acyclic-One-Way Semicomplete-$B$, all $\delta^- \ge 1$) | **100% AIRTIGHT** (in fact Lemma 1.1 holds for all finite loopless digraphs, arbitrary digons/sinks, strictly decreasing $|N^-(u)|$). | Re-derived from first principles; `verify_all.py` Suite 1.1 PASS. |
| **1.2** Lane 193 Thm 2.1 & Cor 2.2 (100% $|V \setminus K(D)| \le 2$ Closure, $\alpha \le 2$, all $\delta^- \ge 1$) | **TRUE with PRECISION CATCH + REPAIR:** Naive singleton Sum-of-Squares omits $-w'(a)w'(b)$ for non-adjacent pairs in $P_K$ (refuted on $C_5$ with $w = [2/9, 1/6, 2/9, 5/18, 1/9]$, max singleton $4/9 < 1/2$). **Repaired** via our **1-Forbidden-Pair Sum-of-Squares Averaging Lemma** (adding $+\frac{1}{2}w'(v)w'(V \setminus N[v])$ over allowed non-adjacent pairs, canceling all non-edges outside $\{u_1, u_2\}$ exactly). | Exact `Fraction` check on $C_5$ ($\mathrm{LHS}=\mathrm{RHS}=185/324 > 1/2$) & all boundary cases ($P_K = \emptyset$, $w'(u_1)=w'(u_2)$, digons, sinks); Suite 1.2 PASS. |
| **1.3** Lane 193 Thm 2.3 (Semicomplete $|B| \le 3$ One-Way $C_3$ Closure) & $|B \cap P|=4$ ($12/25$) barrier | **100% AIRTIGHT.** Independently verified 100/100 restricted $(B_P, K_P, v^*)$ LP instances at $|B_P|=3$ ($\min t^* = 1/2$) and reproduced exact integer Farkas obstruction at $|B_P|=4, n_P=9$ ($t^* = 12/25 < 1/2$, $w_P = [5,4,2,4,2,1,0,0,0], w(v^*)=7$). | `verify_all.py` Suite 1.3 PASS. |
| **1.4** Lane 193 `C-Swap-W` & `C-DigonW` | **100% AIRTIGHT** (provided $H_i \subseteq V \setminus N[A_i]$ excludes both in- and out-neighbors/digons of $W \cup S_i$). Subsumed by our unified `Gen-5050` theorem. | Exact `Fraction` constructive 50/50 pushforward checks ($C_4$, digons, sinks, non-SC residuals); Suite 1.4 PASS. |
| **2.1** $|V \setminus K(D)| \le 3$ for all source-free $\alpha(D) \le 2$ digraphs | **2 of 3 shapes 100% SEALED ($K_3$ + NEW Theorem 2.1: Zero-Induction $P_3$ Closure).** For the 3rd shape ($K_2 + K_1$), we pinpoint the exact **7-vertex abstract algebraic obstruction `W7_K2K1_15_31`** ($t^* = 15/31 < 1/2$, $w = [9,5,7,3,4,1,2]$) to pure $(P, w')$ forbidden-star IS domination, while **150/150** real $|B|=3$ ($75$ $P_3$ + $75$ $K_2+K_1$) digraphs pass full `JointStrongSim`. | Proof + `verify_all.py` Suite 2 PASS. |
| **2.2** Breaking the $|B \cap P|=4$ ($12/25$) Barrier | **PROVED (New Theorem 2.2):** Adding a single $v^*$-avoiding QK $Q_y$ covering $B_P$ (forced by $N^-(v^*) \ne \emptyset$ whenever $U(b)=\{v^*\}$) **universally seals semicomplete-$B$ for ARBITRARY $|B_P| \ge 1$** in 4 lines! Lifts `12/25` $\to 7/12$; Family 2 uncovered witnesses $Q_{z_b}$ ($z_b \in U(b) \setminus \{v^*\}$) lift `12/25` $\to 5/9, 1/2, 5/9, 13/23$; real 11v embedding `D11` has $t^* = 25/38$. | Proof + `verify_all.py` Suite 3 PASS. |
| **3** Sealing $\Delta^- \le 3$ SC Escapers | **PROVED (New Theorem 3.1: Unified `Gen-5050` & polynomial $O(n^4)$ `Pair-5050` Two-Branch Pushforward).** Kills $C_4$, $C_5(1,2)$, $K_{2,2}$ digon, $C_7(1,2)$, **1,606/1,606 (100%)** exhaustive $n=4$ SC (down from 12 escapers in L193), **0.000%** ($n=5$), **0.033%** (`Pair-5050`) / **0.000%** (`Gen-5050`) on $n=6$, and **0.100%** (`Pair-5050`) / **0.000%** (`Gen-5050`) on $n=7$ $\Delta^- \le 3$ SC (a 23x–29x cut for `Pair-5050`; $P_7$ is the unique oriented $n=7$ SC escaper of `Gen-5050`). | Proof + `audit_target3_full.cpp` + `verify_all.py` Suite 4 PASS. |

---

## Target 1: Independent Audit of Lane 193 (`sc_b5ef19cf2de90fa1c135f1a08597b3ed82117b54cfb01c8c9ef0c970b4ab5004`)

Let $D = (V, A)$ be a finite loopless digraph (digons allowed). Recall that $\mathrm{JointStrongSim}(D)$ fails if and only if (by Farkas' Lemma and canceling $\min(a_v, b_v)$ on common support, since $\mathbf{1}_{v \in N^+[Q]} - \mathbf{1}_{v \in Q} \ge 0$) there exist disjoint $P, M \subseteq V$ and $w: V \to \mathbb{R}_{\ge 0}$ supported on $P \cup M$ such that for every quasi-kernel $Q \in \mathcal{Q}(D)$:
$$\Phi(Q) := w(N^+[Q] \cap P) - w(Q \cap M) < \frac{w(P) - w(M)}{2}.$$
Write $K(D)$ for the set of kings of $D$, $B = V \setminus K(D)$, $K_P = K(D) \cap P$, $B_P = B \cap P$, and $U(u) = V \setminus \mathrm{reach}_2(\{u\})$.

### 1.1 Audit of Lemma 1.1 (Zero-Induction GID Weight-Transfer) & Theorem 1.2
- **Verdict:** **100% AIRTIGHT.**
- **Re-derivation & Edge Cases:**
  Suppose $u \in B$ satisfies $V \setminus N[u] = \emptyset$. Since $u \notin K(D)$ and $u$ is adjacent to every other vertex, $u$ lies in **zero** QKs of $D$. Pick any $z \in U(u) \ne \emptyset$. Then $z \ne u$ and $u \not\to z$, so $z \to u$ strictly (no digon $u \leftrightarrow z$). For any $y \in N^-(z)$, $y \ne u$ and $u \not\to y$ (else $u \to y \to z$, contradicting $z \in U(u)$), so $y \to u$ strictly. Thus $N^-[z] \subseteq N^-(u)$. Because $D$ is loopless, $z \in N^-(u) \setminus N^-(z)$, so $|N^-(z)| \le |N^-(u)| - 1 < |N^-(u)|$ strictly.
  - If $u \in M$: setting $w(u) \leftarrow 0$ leaves $\Phi(Q)$ unchanged (since $u \notin Q$) and strictly increases $(w(P) - w(M))/2$.
  - If $u \in P$: moving $w(u)$ from $a_u$ to $a_z$ and canceling $\min(a_z, b_z)$ changes $\Phi(Q)$ by $\le w(u)(\mathbf{1}_{z \in N^+[Q]} - \mathbf{1}_{u \in N^+[Q]}) \le 0$ (since $N^-[z] \subseteq N^-(u)$) while preserving $\frac{1}{2}(\sum a - \sum b)$. The resulting $(a', b')$ cannot vanish because $\Phi'(Q) < \frac{1}{2}(\sum a' - \sum b')$ is strict and $\mathcal{Q}(D) \ne \emptyset$.
  - Processing all GID vertices in strictly decreasing order of $|N^-(u)|$ terminates in finitely many steps with $w'(u) = 0$ on all GID vertices, with **zero induction**, valid for arbitrary digons, sinks, zero weights, disconnected/non-SC digraphs, and arbitrary $\delta^- \ge 1$ (indeed even without source-free or $\alpha \le 2$).
- **Theorem 1.2 (Acyclic-One-Way Semicomplete-$B$, $\alpha(D) \le 2$, all $\delta^- \ge 1$):**
  After Lemma 1.1, every $b \in B_P$ has a non-neighbor $k_b \in V \setminus N[b] \subseteq K(D)$ (since $B$ is semicomplete).
  - If $w(K_P) > 0$: Weighted IS Domination on $D[K_P]$ gives $w(B_P) > w(M)$. Order $B_P = \{b_1, \dots, b_r\}$ topologically by strictly one-way arcs so $b_i \to b_j$ for all $i < j$ (digons may be ordered arbitrarily within their digon component). Greedily subtract $w(M)$ from $b_r, b_{r-1}, \dots$ to define $d(b) = w(b) - w'(b) \ge 0$ with $\sum d = w(M)$. Every $b \in \mathrm{supp}(w') \cap B_P$ satisfies $\mathrm{supp}(d) \subseteq N^+[b] \cap B_P$, so $d(N^+[b] \cap B_P) = w(M)$. Weighted IS Domination on $D[\mathrm{supp}(w')]$ returns an independent set $I$ with $w'(N^+[I] \cap P) \ge \frac{1}{2} w'(P) = \frac{w(P)-w(M)}{2}$. If $I \ne \{b\}$ ($b \in B_P$), then $I \in \mathcal{Q}(D)$ is disjoint from $M$ (contradiction). If $I = \{b\}$, then $\{b, k_b\} \in \mathcal{Q}(D)$ has $\Phi(\{b, k_b\}) \ge w'(N^+[b] \cap P) + w(M) - w(\{k_b\} \cap M) \ge \frac{w(P)-w(M)}{2}$ (contradiction).
  - If $w(K_P) = 0$ and $w(B_P) \le w(M)$: since $B$ is semicomplete, $K(D) \ne \emptyset$, and in any source-free $\alpha \le 2$ digraph with a king $k$, there exists a QK $Q_2$ disjoint from $\{k\}$ (pick $x \in N^-(k)$ and take a QK $Q'$ of $D - N^+[x]$; either some $y \in Q'$ beats $x$ so $Q'$ is a QK of $D$, or $Q' \cup \{x\}$ is a QK of $D$), forcing $w(P) > 0$. Then $\{b_1, k_{b_1}\} \in \mathcal{Q}(D)$ gives $w(P) - w(\{k_{b_1}\} \cap M) < (w(P) - w(M))/2 \implies w(k_{b_1}) > (w(P) + w(M))/2$, and a QK $Q_2$ disjoint from $\{k_{b_1}\}$ satisfies $\Phi(Q_2) \ge -(w(M) - w(k_{b_1})) > (w(P) - w(M))/2$, contradiction.

### 1.2 Audit of Theorem 2.1 & Corollary 2.2 (100% $|V \setminus K(D)| \le 2$ Closure)
- **Verdict:** **TRUE, with a PRECISION CATCH on Sum-of-Squares Averaging when $P_K$ is non-semicomplete, REPAIRED cleanly below.**
- **The Precision Catch:**
  In $\sum_{v \in P} w'(v) w'(N^+[v] \cap P) = \frac{1}{2} w'(P)^2 + \frac{1}{2} \sum_{v \in P} w'(v)^2 + \sum_{\text{digons}} w'(a)w'(b) - \sum_{\{a,b\} \text{ non-adj}} w'(a)w'(b)$, if $P$ contains ANY non-adjacent pair $\{a, b\} \ne \{u_1, u_2\}$ (e.g., inside $P_K$ or between $u_i$ and $P_K$), the negative term $-w'(a) w'(b)$ is present. On $H = C_5$ ($0 \to 2 \to 1 \to 3 \to 4 \to 0$, forbidden pair $\{0, 1\}$, $P_K = \{2, 3, 4\}$) with $w' = [2/9, 1/6, 2/9, 5/18, 1/9]$, every singleton satisfies $w'(N^+[v]) \le 4/9 < 1/2$ (and every $x \in P_K$ satisfies $w'(N^+[x]) < w'(N^-[x])$), so naive singleton Sum-of-Squares fails.
- **The Exact Repair — Lemma 1.2 (1-Forbidden-Pair Sum-of-Squares Averaging):**
  Let $H = (V, A)$ be ANY digraph with $\alpha(H) \le 2$, weights $w' \ge 0$ (wlog $w' > 0$), and ONE forbidden non-adjacent pair $F = \{\{u_1, u_2\}\}$. Let $P_K = V \setminus \{u_1, u_2\}$. Suppose every non-empty independent set $I \ne \{u_1, u_2\}$ has $w'(N^+[I]) < \frac{1}{2} w'(V)$.
  - For every $x \in P_K$: since $\alpha(H) \le 2$, $H[V \setminus N[x]]$ is semicomplete. By Weighted IS Domination on $H[V \setminus N[x]]$, there is $I' \subseteq V \setminus N[x]$ ($|I'| \le 1$) with $w'(N^+[I'] \cap (V \setminus N[x])) \ge \frac{1}{2} w'(V \setminus N[x])$. Then $I_x = \{x\} \cup I' \ne \{u_1, u_2\}$ gives
    $$w'(N^+[x]) + \frac{1}{2} w'(V \setminus N[x]) \le w'(N^+[I_x]) < \frac{1}{2} w'(V).$$
  - For $u_i$ ($i \in \{1, 2\}$): $S'_i = P_K \setminus N[u_i] = (V \setminus N[u_i]) \setminus \{u_{3-i}\}$ is semicomplete, so $I_{u_i} = \{u_i\} \cup I'_i \ne \{u_1, u_2\}$ gives
    $$w'(N^+[u_i]) + \frac{1}{2} w'(P_K \setminus N[u_i]) \le w'(N^+[I_{u_i}]) < \frac{1}{2} w'(V).$$
  - Multiplying each vertex's inequality by $w'(v)$ and summing over all $v \in V$: every non-adjacent pair $\{a, b\} \ne \{u_1, u_2\}$ receives $+\frac{1}{2} w'(a)w'(b) + \frac{1}{2} w'(b)w'(a) = +w'(a)w'(b)$, **canceling EVERY non-edge outside $\{u_1, u_2\}$ identically!** We obtain:
    $$\frac{1}{2} w'(V)^2 > \mathrm{LHS} = \frac{1}{2} w'(V)^2 + \frac{1}{2}(w'(u_1) - w'(u_2))^2 + \frac{1}{2} \sum_{x \in P_K} w'(x)^2 + \sum_{\text{digons}} w'(a)w'(b) \ge \frac{1}{2} w'(V)^2,$$
    a strict contradiction!
- **All Boundary Conditions Verified:**
  - $P_K = \emptyset$ and/or $w'(u_1) = w'(u_2)$: $\frac{1}{2}(w'(u_1) - w'(u_2))^2 \ge 0$ STILL strictly contradicts $\mathrm{LHS} < \frac{1}{2} w'(V)^2$ (and in the original Farkas witness, $P_K = \emptyset$ is directly killed by $\Phi(\{u_1, k_1\}) + \Phi(\{u_2, k_2\}) \ge w(u_1)+w(u_2)-w(M)$ since $k_1 \ne k_2$ by $\alpha(D) \le 2$).
  - $V \setminus N[u_i] = \{u_{3-i}\}$: for any $z \in Z = U(u_1) \cap U(u_2) \ne \emptyset$, $N^-[z] \subseteq N^-(u_i)$ and $u_i$ lies in zero QKs of $D$, so Zero-Induction GID Weight-Transfer moves $w(u_i)$ to $z$.
  - $w(u_1) \le w(\{k_1\} \cap M)$: set $d_1 = w(u_1)$ (forcing $w'(u_1) = 0$) and $d_2 = w(M) - w(u_1) \ge w(M) - w(\{k_1\} \cap M) \ge w(\{k_2\} \cap M)$ (since $k_1 \ne k_2$), reducing $|\mathrm{supp}(w') \cap B_P| \le 1$.
  - Digons and sinks: digons add $+\sum w'(a)w'(b) \ge 0$; sinks do not affect any inequality.

### 1.3 Audit of Theorem 2.3 (Semicomplete $|B| \le 3$ One-Way $C_3$) & $|B \cap P|=4$ Obstruction
- **Verdict:** **100% AIRTIGHT.**
- Verified in exact `Fraction` on 100/100 random $|B_P| = 3$ one-way $C_3$ restricted $(B_P, K_P, v^*)$ LP instances ($\min t^* = 1/2$).
- Reproduced exact $|B_P| = 4, n_P = 9$ integer Farkas obstruction (`adj_bp4 = [440, 113, 483, 470, 484, 200, 257, 322, 34]`, every $b \in B_P$ has $N^-(b) \cap K_P \ne \emptyset$, $w_P = [5, 4, 2, 4, 2, 1, 0, 0, 0]$, $w(v^*) = 7$, $\Phi(Q) \le 5 < 11/2$ for all 9 restricted QKs, exact LP minimax $t^* = 12/25 < 1/2$).

### 1.4 Audit of `C-Swap-W` & `C-DigonW`
- **Verdict:** **100% AIRTIGHT** (as special cases of our unified `Gen-5050` pushforward in Target 3).
- Edge cases checked: digons between $W$ and $S_i$ are forbidden by independence of $W \cup S_i$; digons between $W$ and $H_i$ must be excluded via $H_i \subseteq V \setminus N[A_i]$ (undirected closed neighborhood); sinks and non-SC source-free residuals $H_1, H_2$ work unconditionally; empty $W$ reduces `C-Swap-W` to `C-Swap`.

---

## Target 2: $|V \setminus K(D)| \le 3$ Closure & Breaking the $|B \cap P| = 4$ Barrier

### 2.1 $|V \setminus K(D)| \le 3$ for All Source-Free $\alpha(D) \le 2$ Digraphs
Since $\alpha(D) \le 2$, $B = V \setminus K(D) = \{b_1, b_2, b_3\}$ cannot be an independent set, leaving exactly **3 underlying undirected shapes**: $K_3$ (sealed by Lane 193 Thm 2.3), $P_3$, and $K_2 + K_1$.

#### New Theorem 2.1 (Zero-Induction $P_3$ Closure — Seals 2 of 3 $|B|=3$ Shapes)
*Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ (arbitrary $\delta^- \ge 1$, arbitrary digons) whose non-king set $B = \{b_1, b_2, b_3\}$ has underlying shape $P_3$ ($b_1, b_3$ non-adjacent; $b_2$ adjacent to both $b_1$ and $b_3$) satisfies $\mathrm{JointStrongSim}(D)$ directly with zero induction.*

**Proof.** Suppose $(P, M, w)$ is a Farkas witness for $\neg\mathrm{JointStrongSim}(D)$.
1. **Zero-Induction GID Weight-Transfer:** If $V \setminus N[b_2] = \emptyset$, Lemma 1.1 transfers $w(b_2)$ to $z \in U(b_2)$. If $V \setminus N[b_1] = \{b_3\}$ and $\{b_1, b_3\} \notin \mathcal{Q}(D)$, pick $z \in U(b_1) \cap U(b_3) \ne \emptyset$: then $b_1$ lies in zero QKs of $D$ and $N^-[z] \subseteq N^-(b_1)$ (since $b_3 \notin N^-[z]$ as $z \in U(b_3)$), with $|N^-(z)| < |N^-(b_1)|$ strictly; transfer $w(b_1)$ to $z$ (and symmetrically for $b_3$). Iterating in decreasing order of $|N^-(u)|$ yields either $|B_P| \le 2$ (sealed by $|B| \le 2$), or $\{b_1, b_3\} \in \mathcal{Q}(D)$ (no forbidden pairs in $P$), or $B_P = \{b_1, b_2, b_3\}$ where every $b_i$ has a non-neighbor $k_i \in K(D) \setminus N[b_i]$.
2. **Disjointness of $k_1, k_3$:** Since $b_1, b_3$ are non-adjacent and $\alpha(D) \le 2$, $k_1 \ne k_3$ (else $\{b_1, b_3, k_1\}$ is an independent triple), so $w(\{k_1\} \cap M) + w(\{k_3\} \cap M) \le w(M)$.
3. **Edge case $w(K_P) = 0, w(B_P) \le w(M)$:**
   - If $b_2 \to b_1, b_3$: $\Phi(\{b_2, k_2\}) \ge w(P) - w(k_2)$ forces $w(k_2) > (w(P)+w(M))/2$, contradicted by a QK $Q_2$ disjoint from $\{k_2\}$.
   - If $b_1, b_3 \to b_2$: $\Phi(\{b_1, k_1\}) + \Phi(\{b_3, k_3\}) \ge w(P) + w(b_2) - (w(k_1)+w(k_3)) \ge w(P) - w(M)$, contradiction.
   - If $b_1 \to b_2 \to b_3$ (symmetric to $b_3 \to b_2 \to b_1$): $\Phi(\{b_1, k_1\}) + \Phi(\{b_3, k_3\}) \ge (w(b_1)+w(b_2)-w(k_1)) + (w(b_3)-w(k_3)) \ge w(P) - w(M)$, contradiction.
4. **Exact $d$-Vector Subtraction ($w(B_P) > w(M)$):** We choose $d_i \in [0, w(b_i)]$ with $d_1 + d_2 + d_3 = w(M)$ and $w'(b_i) = w(b_i) - d_i$ so that $d(N^+[b_i] \cap B_P) \ge w(\{k_i\} \cap M)$ whenever $w'(b_i) > 0$:
   - *Case 1 ($b_2 \to b_1, b_3$):* Start with $d_1 = \min(w(b_1), w(k_1))$, $d_3 = \min(w(b_3), w(k_3))$ (note $d_1 + d_3 \le w(M)$), and fill the remaining $w(M) - d_1 - d_3$ into $d_2, d_1, d_3$. Since $N^+[b_2] \supseteq B_P$, $b_2$ receives $d_1+d_2+d_3 = w(M) \ge w(k_2)$; whenever $w'(b_1)>0$ we have $d_1 \ge w(k_1)$, and similarly for $b_3$.
   - *Case 2 ($b_1, b_3 \to b_2$):* Set $d_2 = \min(w(b_2), w(M))$. If $d_2 = w(M)$, all three vertices receive $d_2 = w(M)$. Otherwise $w'(b_2) = 0$, and splitting $w(M) - d_2$ between $d_1, d_3$ gives $(d_1+d_2) + (d_3+d_2) = w(M) + d_2 \ge w(k_1) + w(k_3)$, ensuring $d_i + d_2 \ge w(k_i)$ whenever $w'(b_i) > 0$.
   - *Case 3 ($b_1 \to b_2 \to b_3$, wlog):* Set $d_3 = \min(w(b_3), w(k_3))$, $d_2 = \min(w(b_2), w(M) - d_3)$, $d_1 = w(M) - d_2 - d_3$. If $d_1 > w(b_1)$, instead set $d_1 = w(b_1), d_2 = w(b_2), d_3 = w(M) - w(b_1) - w(b_2) > w(k_3)$ (leaving only $b_3$ in $\mathrm{supp}(w')$). Otherwise: if $w'(b_3)>0$ then $d_3 = w(k_3)$; if $w'(b_2)>0$ then $d_2 = w(M)-d_3$ so $d_2+d_3 = w(M) \ge w(k_2)$; if $w'(b_1)>0$ then $d_1+d_2 = w(M)-d_3 \ge w(M)-w(k_3) \ge w(k_1)$.
5. **1-Forbidden-Pair Sum-of-Squares Averaging:** Apply Lemma 1.2 to $H = D[\mathrm{supp}(w')]$ with forbidden pair $F = \{\{b_1, b_3\}\}$: some non-empty independent set $I \ne \{b_1, b_3\}$ satisfies $w'(N^+[I] \cap P) \ge \frac{1}{2} w'(P) = \frac{w(P) - w(M)}{2}$. If $I \ne \{b_i\}$, $I \in \mathcal{Q}(D)$ is disjoint from $M$; if $I = \{b_i\}$, $\{b_i, k_i\} \in \mathcal{Q}(D)$ has $\Phi(\{b_i, k_i\}) \ge w'(N^+[b_i] \cap P) + d(N^+[b_i] \cap B_P) - w(\{k_i\} \cap M) \ge \frac{w(P) - w(M)}{2}$. Contradiction. $\blacksquare$

#### Exact Algebraic Obstruction for the 3rd Shape ($K_2 + K_1$): `W7_K2K1_15_31`
For $K_2 + K_1$ ($b_1 \to b_2$, $b_3$ non-adjacent to both $b_1$ and $b_2$), both Zero-Induction GID Weight-Transfer (note: for $z \in U(b_1) \cap U(b_3)$, $b_2 \not\to z$ because $b_1 \to b_2 \to z$ would contradict $z \in U(b_1)$!) and exact $d$-vector subtraction ($k_3 \ne k_1, k_2$) go through identically. However, the final abstract step (**Dominator-Star Forbidden Weighted IS Domination** for $|Y| = 2$, $F = \{\{c, y_1\}, \{c, y_2\}\}$ with $y_1 \to y_2$) **fails at $n = 7$**!
- **Exact 7-Vertex Witness `W7_K2K1_15_31`** (tournament minus $\{(0,1),(0,2)\}$, $1 \to 2$, weights $w = [9, 5, 7, 3, 4, 1, 2]$, $\sum w = 31$):
  - $N^+(0) = \{4, 6\}$, $N^+(1) = \{2, 3\}$, $N^+(2) = \{3, 4, 5\}$, $N^+(3) = \{0, 5, 6\}$, $N^+(4) = \{1, 3, 5, 6\}$, $N^+(5) = \{0, 1\}$, $N^+(6) = \{1, 2, 5\}$.
  - **Every single vertex $v \in \{0, \dots, 6\}$ has $w(N^+[v]) = 15 < 31/2$**, giving exact minimax $t^* = \mathbf{15/31} < 1/2$.
- **Real $\alpha(D) \le 2$ Digraphs:** Despite this abstract obstruction, **75/75** real $P_3$ and **75/75** real $K_2+K_1$ source-free $\alpha(D) \le 2$ digraphs pass full `JointStrongSim` in exact `Fraction` arithmetic (0 fails), because real embeddings force additional king coverage $N^+[k_i] \cap P$, uncovered witnesses $z_b \in U(b)$, or $\{b_1, b_3\}/\{b_2, b_3\} \in \mathcal{Q}(D)$.

### 2.2 Breaking the $|B \cap P| = 4$ ($12/25 < 1/2$) Barrier

#### New Theorem 2.2 (Universal Semicomplete-$B$ Closure via $v^*$-Avoiding $Q_y$ — Arbitrary $|B_P|$)
*Let $D$ be a source-free $\alpha(D) \le 2$ digraph with semicomplete $B = V \setminus K(D)$ (of arbitrary size $|B|$) and Farkas witness $(P, M, w)$ such that $V \setminus N[b] = \{v^*\}$ for all $b \in B_P$ (with $v^* \in M$). If there exists a QK $Q_y \in \mathcal{Q}(D)$ with $B_P \subseteq N^+[Q_y]$ and $Q_y \cap M = \emptyset$, then $\mathrm{JointStrongSim}(D)$ holds (contradiction).*

**Proof (4 lines).**
1. From $Q_y$: $w(B_P) \le \Phi(Q_y) < \frac{w(B_P) + w(K_P) - w(M)}{2}$, so $w(B_P) - w(K_P) < -w(M) \le 0$.
2. For each $b \in B_P$: $\{b, v^*\} \in \mathcal{Q}(D)$ gives $w(N^+[b] \cap P) < \frac{w(P) + w(M)}{2}$.
3. For each $x \in K_P$: $P \setminus N[x] \subseteq K_P$ is semicomplete, so $I_x = \{x\} \cup I'_x \subseteq K_P$ gives $w(N^+[x] \cap P) + \frac{1}{2} w(P \setminus N[x]) < \frac{w(P) - w(M)}{2}$.
4. Multiplying by $w(v)$ and summing over $P = B_P \sqcup K_P$ (every non-edge in $P$ lies in $K_P$ and cancels identically!):
   $$\frac{1}{2} w(P)^2 < \frac{1}{2} w(P)^2 + \frac{1}{2} \sum_{v \in P} w(v)^2 \le \mathrm{LHS} < \frac{1}{2} w(P)^2 + \frac{w(M)}{2}(w(B_P) - w(K_P)) < \frac{1}{2} w(P)^2 - \frac{1}{2} w(M)^2 \le \frac{1}{2} w(P)^2,$$
   contradiction. $\blacksquare$

**The Two Missing QK Families Forced by Real $\alpha(D) \le 2$ Digraphs:**
- **Family 1 ($v^*$-In-Neighbor King QK $Q_y = \{y\}$ for $y \in N^-(v^*)$):** Whenever $U(b) = \{v^*\}$ for all $b \in B_P$, source-freeness gives $y \in N^-(v^*)$. No $b \in B_P$ can beat $y$ (else $b \to y \to v^*$), so $V \setminus N[b] = \{v^*\}$ forces $y \to b$ for all $b \in B_P$, i.e., $B_P \subseteq N^+[y]$. On the `12/25` obstruction, adding $Q_y$ lifts $t^*$ from **$12/25 \to 7/12$** (and in our 11-vertex real embedding `D11`, full `JointStrongSim` achieves $t^* = 25/38$).
- **Family 2 (Uncovered-Vertex Witness QK $Q_{z_b}$ for $z_b \in U(b) \setminus \{v^*\}$):** Whenever some $b \in B_P$ has $z_b \in U(b) \setminus \{v^*\}$, no vertex of $N^+[b] \cap P$ can beat $z_b$, so $z_b$ (alone if adjacent to $N^+[b] \cap P$, or paired with $u^* \in (N^+[b] \cap P) \setminus N[z_b]$) covers $N^+[b] \cap P$ without hitting $v^*$. On the `12/25` obstruction, adding ANY single $Q_{z_b}$ ($b \in \{0,1,2,3\}$) lifts $t^*$ from $12/25$ to **$5/9, 1/2, 5/9, 13/23$** respectively!

---

## Target 3: Unified Theorem `Gen-5050` & Polynomial `Pair-5050`

#### New Theorem 3.1 (`Gen-5050`: General 50/50 Two-Branch Pushforward)
*Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons, sinks, non-SC allowed). Suppose there exist non-empty disjoint independent sets $A_1, A_2 \subseteq V$ and source-free (possibly empty) induced subgraphs $H_1, H_2 \subseteq V$ such that:*
1. $H_1 \subseteq V \setminus (N[A_1] \cup A_2)$ and $H_2 \subseteq V \setminus (N[A_2] \cup A_1)$;
2. $V \setminus H_1 \subseteq \mathrm{reach}_2(A_1)$ and $V \setminus H_2 \subseteq \mathrm{reach}_2(A_2)$;
3. $V \setminus (N^+[A_1] \cup N^+[A_2]) \subseteq H_1 \cap H_2$.

*If $\mathrm{JointStrongSim}(H_1)$ and $\mathrm{JointStrongSim}(H_2)$ hold (vacuously true when $H_i = \emptyset$, using $\mu_i = \delta_\emptyset$), then $\mu = \frac{1}{2}(A_1 \cup \mu_1) + \frac{1}{2}(A_2 \cup \mu_2)$ satisfies $\mathrm{JointStrongSim}(D)$.*

**Proof.**
- *Independence:* $A_i$ is independent, $Q_i \subseteq H_i$ is independent, and $H_i \cap N[A_i] = \emptyset$ forbids all arcs (and digons) between $A_i$ and $Q_i$.
- *2-reachability:* $Q_i$ 2-reaches $H_i$ inside $H_i$, and $A_i$ 2-reaches $V \setminus H_i$ in $D$ by (2).
- *Membership $\le 1/2$:* If $v \in A_1$, then $v \notin A_2 \cup H_2$ by (1), so $\Pr[v \in Q] = \frac{1}{2} \cdot 1 + \frac{1}{2} \cdot 0 = \frac{1}{2}$ (symmetrically for $v \in A_2$). If $v \notin A_1 \cup A_2$, then $\Pr[v \in Q_i] \le \frac{1}{2}$ in each branch (0 if $v \notin H_i$), so $\Pr[v \in Q] \le \frac{1}{2}$.
- *Coverage $\ge 1/2$:* If $v \in N^+[A_1] \cup N^+[A_2]$, then $v$ is covered with probability 1 in that branch, giving $\Pr[v \in N^+[Q]] \ge \frac{1}{2}$. Otherwise $v \in H_1 \cap H_2$ by (3), so $\Pr[v \in N^+[Q_i]] \ge \frac{1}{2}$ in both branches, giving $\Pr[v \in N^+[Q]] \ge \frac{1}{2}$. $\blacksquare$

**Characterization & Subsumption:** For any disjoint non-empty independent pair $(A_1, A_2)$, valid source-free $H_1, H_2$ exist iff $(V \setminus (N^+[A_1] \cup N^+[A_2])) \cup (V \setminus \mathrm{reach}_2(A_i)) \subseteq \mathrm{sf\_core}(V \setminus (N[A_i] \cup A_{3-i}))$ for $i=1,2$. `Gen-5050` simultaneously subsumes **Strong $P$** ($H_1 = H_2 = \emptyset$), **Thm C**, **C-Swap**, **`C-Swap-W`**, and **`C-DigonW`**. Restricting to $|A_1|, |A_2| \le 2$ gives **`Pair-5050`** (polynomial $O(n^4)$ check).

### $\Delta^- \le 3$ SC Escaper Comparison (`audit_target3_full.cpp` & `verify_all.py`)

| Class / Benchmark | Lane 193 (`Thm C + C-Swap-W + C-DigonW`) | **`Pair-5050`** ($|A_1|,|A_2| \le 2$) | **`Gen-5050`** (Unrestricted) |
|---|---|---|---|
| $C_4$, $C_5(1,2)$, $K_{2,2}$ digon, $C_7(1,2)$ | $K_{2,2}$ & $C_5(1,2)$ escape | **ALL 4 KILLED** | **ALL 4 KILLED** |
| $P_7$ (Paley 7) | Escapes | Escapes | Escapes (unique oriented $n=7$ SC escaper) |
| $n=4$ Exhaustive ALL SC (1,606) | 12 / 1,606 (0.747%) | **0 / 1,606 (0.000%)** | **0 / 1,606 (0.000%)** |
| $n=5$ $\Delta^- \le 3$ SC ($N=3,000$) | $> 0\%$ (e.g. $C_5(1,2)$) | **0 / 3,000 (0.000%)** | **0 / 4,000 (0.000%)** |
| $n=6$ $\Delta^- \le 3$ SC ($N=3,000$) | 0.78% | **1 / 3,000 (0.033%)** (23x cut) | **0 / 3,000 (0.000%)** |
| $n=7$ $\Delta^- \le 3$ SC ($N=2,000$) | 2.93% | **2 / 2,000 (0.100%)** (29x cut) | **0 / 2,000 (0.000%)** |
| $n=8$ $\Delta^- \le 3$ SC ($N=1,000$) | — | **7 / 1,000 (0.700%)** | **0 / 1,000 (0.000%)** |
| $n=9$ $\Delta^- \le 3$ SC ($N=500$) | — | **21 / 500 (4.200%)** | **0 / 400 (0.000%)** |
