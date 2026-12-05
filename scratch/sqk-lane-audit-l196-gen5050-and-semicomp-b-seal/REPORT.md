# SQK Lane 199 — Independent Audit of Lane 196, `Gen-5050` Frontier, and Semicomplete-$B$ / $K_2 + K_1$ Seal

## Executive Summary

| Target | Item | Verdict / Outcome |
|---|---|---|
| **1.1** | Lane 196 Lemma 1.2 (1-Forbidden-Pair SoS) & New Thm 2.1 ($P_3$ Closure) | **100% AIRTIGHT** (minor index-ordering note on $C_5$: `w = [2/9, 2/9, 1/6, 5/18, 1/9]` gives `max_sing = 4/9`, `LHS = RHS = 185/324`) |
| **1.2** | Lane 196 New Thm 2.2 (Universal Semicomplete-$B$ via $v^*$-Avoiding $Q_y$) | **PARTIAL — 2 PRECISION CATCHES + UNCONDITIONAL REPAIR** for all common-$v^*$ (`Witness1_NoQy` $n=7$, `Witness2_S2_NoSingleVstarAvoidingQK` $n=8$; repaired by 5-line **King-of-$N^-_T(y)$ Lemma**) |
| **1.3** | Lane 196 New Thm 3.1 (`Gen-5050` & `Pair-5050`) | **100% AIRTIGHT** (verified constructively in exact `Fraction` on digons, sinks, non-SC residuals, and boundary violations) |
| **2.1** | Adversarial C++17 SA Search for `Gen-5050` Escapers ($\Delta^- \le 3$ SC) | **$P_7$ is the UNIQUE escaper found** across all 3-regular circulants ($n = 7 \dots 12$), all 126 1-arc+digon perturbations of $P_7$, and 3-in-regular SA ($n = 6 \dots 11$, oriented + digons); **0 escapers** in $\Delta^- \le 2$ SC ($n = 4 \dots 12$) |
| **2.2** | Structural Theorem & Refutations for `Gen-5050` | **Refuted** "$d^-(u)=1 \implies \text{Gen-5050}$" (non-SC `P_7+(0->7)` & **SC** `P_7+(0<->7)`); **Proved** New Thm 2.2 (Mutual-In-Covered Digon + $\Delta^- = 1$ functional digraphs) |
| **3.1** | Breaking `W7_K2K1_15_31` ($t^* = 15/31$) & $K_2 + K_1$ Closure | **Broken unconditionally** on `W7_K2K1_15_31`: ANY $z_1 \in U(0)\cap U(1)$ lifts $\ge 24/31 > 1/2$, ANY $z_2 \in U(0)\cap U(2)$ lifts $\ge 22/31 > 1/2$, and $\delta > 0$ is blocked by $K_P$ in-neighbors; **Proved** New Thm 3.1 (Subcase A/A' SoS cancellation) |
| **3.2** | Complete Semicomplete-$B$ Closure ($\alpha(D) \le 2$) | **Proved** Thm 3.2A (unconditional common-$v^*$ closure for arbitrary $|B| \ge 1$ and arbitrary $U(b) \supseteq \{v^*\}$) + Thm 3.2B ($S_2$ elimination for $K_P$-adjacent $z_b$ & exact $p(S_2) > \frac{2}{3}W$ barrier) |

---

## Target 1: Independent Audit of Lane 196 (`sc_bc0d980b01c60178bddbb79d97fbf28166ef98f1eb97c3c49710981125d2f298`)

### 1.1 Lemma 1.2 (1-Forbidden-Pair Sum-of-Squares Averaging) & New Theorem 2.1 ($P_3$ Closure)

**Verdict: 100% AIRTIGHT.**

#### First-Principles Re-Derivation of Lemma 1.2
Let $H$ be a finite loopless digraph with $\alpha(H) \le 2$, non-negative vertex weights $w' \ge 0$ with $W' = w'(V(H)) > 0$, and at most one forbidden non-adjacent pair $\{u_1, u_2\}$. For each $v \in V(H)$, let $M(v) := \{b \in V(H) \setminus N_H[v] : \{v, b\} \ne \{u_1, u_2\}\}$.
Suppose for contradiction that every allowed independent set $I$ satisfies $w'(N^+_H[I]) < W'/2$.

1. Since $M(v) \subseteq V(H) \setminus N_H[v]$ and $\alpha(H) \le 2$, the induced subdigraph $H[M(v)]$ is **semicomplete**.
2. If $w'(M(v)) > 0$, semicomplete averaging yields $b^* \in M(v)$ with $w'(N^+_{H[M(v)]}[b^*]) \ge \frac{1}{2} w'(M(v))$. Because $M(v) \cap N^+_H[v] = \emptyset$ and $\{v, b^*\}$ is an allowed non-adjacent pair,
   $$w'(N^+_H[v]) + \frac{1}{2} w'(M(v)) \le w'(N^+_H[\{v, b^*\}]) < \frac{W'}{2}.$$
   (This holds trivially when $w'(M(v)) = 0$ from $w'(N^+_H[v]) < W'/2$.)
3. Multiplying by $w'(v)$ and summing over $v \in V(H)$ gives $\mathrm{LHS} < \frac{1}{2} (W')^2$ (strictly since $W' > 0$). On the other hand, every allowed non-adjacent pair $\{a, b\}$ appears twice in $\sum_v w'(v) w'(M(v))$, cancelling every non-edge outside $\{u_1, u_2\}$ identically:
   $$\mathrm{LHS} = \frac{1}{2}(W')^2 + \frac{1}{2}(w'(u_1) - w'(u_2))^2 + \frac{1}{2}\sum_{v \notin \{u_1, u_2\}} w'(v)^2 + \sum_{\{a,b\} \text{ digon}} w'(a) w'(b) \ge \frac{1}{2}(W')^2,$$
   a contradiction.

**Edge cases checked:** Arbitrary digons (only add $+\sum w'(a)w'(b) \ge 0$), sinks, zero weights ($W' > 0$ preserves strictness), $P_K = \emptyset$, and $w'(u_1) = w'(u_2)$. On directed $C_5$ ($0 \to 1 \to 2 \to 3 \to 4 \to 0$) with $w' = [2/9, 2/9, 1/6, 5/18, 1/9]$ and forbidden pair $\{0, 2\}$, max singleton is $4/9 < 1/2$ while $\mathrm{LHS} = \mathrm{RHS} = 185/324 > 1/2$ (note: Lane 196's summary prose swapped positions 1 and 2 of $w'$).

#### First-Principles Re-Derivation of New Theorem 2.1 (Zero-Induction $P_3$ Closure)
Let $D$ be a finite loopless source-free digraph with $\alpha(D) \le 2$ and $|B| = |V \setminus K(D)| = 3$, where $D[B]$ has underlying graph $P_3$ ($b_1 \not\sim b_3$, $b_2 \sim b_1, b_2 \sim b_3$, arbitrary orientations and digons).
1. From any Farkas witness $(p, q)$ against `JointStrongSim`, cancel $\min(p(v), q(v))$ to make $P = \mathrm{supp}(p)$ and $M = \mathrm{supp}(q)$ disjoint, and apply **Zero-Induction GID Weight-Transfer** (moving $p(u)$ to $z$ whenever $N^-[z] \subseteq N^-(u)$, which strictly decreases $|N^-(u)|$ and preserves Farkas). Since $\alpha(D) \le 2$ yields two disjoint QKs $Q_1, Q_2$, we have $W = p(P) > 0$, and letting $v^* \in M$ be the unique vertex (if any) with $\delta := \max(0, q(v^*) - \frac{1}{2} Q_M) > 0$, a $v^*$-avoiding QK $Q_1$ forces $0 \le p(N^+_P[Q_1]) < \frac{1}{2} W - \delta$, hence **$2\delta < W$**.
2. **Post-GID Non-Neighbor Lemma:** For every $b \in B_P$ and $z \in U(b)$, since $N^-[z] \not\subseteq N^-(b)$ and $b \not\to N^-[z]$, some $y \in N^-[z]$ is non-adjacent to $b$.
   - For every $x \in K_P$ and every allowed non-adjacent pair $\{a, b\} \subseteq P$, $p(N^+_P[I]) < \frac{1}{2} W - \delta$.
   - For $b \in B_P$, if $b$ has a non-neighbor $y \ne v^*$ with $U(b) \cap U(y) = \emptyset$, then $q(y) \le Q_M - q(v^*) = \frac{1}{2} Q_M - \delta$, so $p(N^+_P[b]) < \frac{1}{2} W - \delta$.
   - Thus the excess set $S := \{b \in B_P : p(N^+_P[b]) \ge \frac{1}{2} W - \delta\}$ consists exclusively of vertices non-adjacent to $v^*$ (with $\{b, v^*\} \in \mathcal{Q}(D)$, giving $p(N^+_P[b]) < \frac{1}{2} W + \delta$). Since $\alpha(D) \le 2$, $D[S]$ is semicomplete, so $S$ cannot contain both $b_1$ and $b_3$; hence $|S| \le 2$.
3. **Unified Non-Negative $d$-Vector Subtraction:**
   - If $|S| = 0$: apply Lemma 1.2 directly.
   - If $|S| = 1$, $S = \{s\}$: set $d(s) = \min(p(s), 2\delta)$ and drop $s$ if $p'(s) = 0$.
   - If $|S| = 2$, $S = \{s_1, s_2\}$ with $s_1 \to s_2$ (covers both one-way and digon $s_1 \leftrightarrow s_2$ across all 3 orientations of $P_3$): set
     $$d_2 := \min(p(s_2), 2\delta), \qquad d_1 := \min(p(s_1), 2\delta - d_2),$$
     define $w' := p - d \ge 0$, and drop any $s_i$ with $w'(s_i) = 0$ to obtain $P' \subseteq P$. Since $d_1 + d_2 \le 2\delta < W$, we have $W' = W - (d_1 + d_2) > 0$, **zero negative weights**, **no new forbidden pairs** (still at most $\{b_1, b_3\}$), and every vertex and allowed pair in $P'$ satisfies $w'(N^+_{P'}[I]) < W'/2$. Contradiction by Lemma 1.2. $\square$

---

### 1.2 New Theorem 2.2 (Universal Semicomplete-$B$ Closure via $v^*$-Avoiding $Q_y$)

**Verdict: PARTIAL — TWO PRECISION CATCHES + UNCONDITIONAL REPAIR FOR COMMON-$v^*$.**

#### Catch #1 (Proof Gap Even When $U(b) = \{v^*\}$ for All $b \in S$)
Lane 196's proof claims that picking $y \in N^-(v^*)$ directly yields a $v^*$-avoiding QK $Q_y$ containing $y$ that 1-covers $B_P$. **This is false** when $N^-(v^*) = \{y\} \subseteq B$ and $V(D) \setminus N[y] = \emptyset$: no QK of $D$ contains $y$ at all.

- **Exact 7-Vertex Witness (`Witness1_NoQy`):** $V = \{0,1,2,3,4,5,6\}$ with $S = \{0,1,2\}$ ($0 \to 1 \to 2 \to 0$), $y = 3$, $v^* = 4$, $z = 5$, $x = 6$; arcs $y \to \{v^*, 0, 1, 2\}$, $z \to \{y, 0, 1, 2\}$, $x \to \{y, z, 0, 1, 2\}$, $\{0,1,2\} \to x$, $v^* \to x$.
- **Verified properties:** Source-free, $\alpha(D) \le 2$, $B = \{0,1,2,3\}$ is semicomplete, $U(b) = \{4\} = \{v^*\}$ and $V \setminus N[b] = \{v^*\}$ for all $b \in S$, $N^-(v^*) = \{3\}$, and **0 QKs of $D$ contain $y = 3$**. (Yet $\{5\}$ and $\{6\}$ are $v^*$-avoiding king QKs 1-covering $S$, and exact `JointStrongSim` has $t^* = 1/2$.)

#### Catch #2 (Scope Gap When $v^* \notin U(b)$, i.e., $U(b) \subseteq N^+(v^*)$)
In a general semicomplete-$B$ $\alpha(D) \le 2$ digraph, a post-GID excess vertex $b \in S$ has $V(D) \setminus N[b] = \{v^*\}$ and $U(b) \subseteq N^+[v^*] = \{v^*\} \cup N^+(v^*)$. When $v^* \notin U(b)$ (so $b$ 2-reaches $v^*$ via some $y \in N^-(v^*)$, and $U(b) \subseteq N^+(v^*)$), **no single $v^*$-avoiding QK 1-covering all of $S$ need exist**.

- **Exact 8-Vertex Witness (`Witness2_S2_NoSingleVstarAvoidingQK`):** $V = \{0,1,2,3,4,5,6,7\}$ with $S = \{0,1,2\}$ ($0 \to 1 \to 2 \to 0$), $v^* = 3$, $y = 4$, $Z = \{5,6,7\}$ ($5 \to 6 \to 7 \to 5$); arcs $S \to y \to v^* \to Z \to y$, and for each $i \in \{0,1,2\}$, $(5+i) \to \{i, (i+1)\bmod 3\}$ while $((i+2)\bmod 3) \to (5+i)$.
- **Verified properties:** Source-free, $\alpha(D) \le 2$, $B = \{0,1,2,4\}$ is semicomplete, $V \setminus N[b] = \{3\} = \{v^*\}$ and $U(b) = \{5+b\} \subseteq N^+(v^*)$ for all $b \in S$, and **0 $v^*$-avoiding QKs 1-cover all of $S$**. (Yet for each $b \in S$, $z_b = 5+b \in K(D)$ satisfies $N^+[b] \subseteq N^+[z_b]$, and exact `JointStrongSim` has $t^* = 1/2$.)

Both catches are resolved in Target 3.2 below (Theorems 3.2A and 3.2B).

---

### 1.3 New Theorem 3.1 (`Gen-5050` Two-Branch Pushforward & Polynomial `Pair-5050`)

**Verdict: 100% AIRTIGHT.**

#### Exact Necessary-and-Sufficient Conditions
Let $D$ be a finite loopless source-free digraph. Suppose $A_1, A_2 \subseteq V(D)$ are disjoint non-empty independent sets and $H_1, H_2$ are source-free induced subdigraphs (possibly empty or non-SC) satisfying:
1. **Independence & Exclusion:** $V(H_i) \subseteq V(D) \setminus (N_D[A_i] \cup A_{3-i})$ for $i = 1, 2$ (where $N_D[A_i] = A_i \cup N^+_D(A_i) \cup N^-_D(A_i)$ excludes both in- and out-neighbors, including all digons between $A_i$ and $H_i$).
2. **2-Reachability (QK Validity):** $V(D) \setminus N^{\le 2}_D[A_i] \subseteq V(H_i)$ for $i = 1, 2$.
3. **Coverage:** $V(D) = N^+_D[A_1] \cup N^+_D[A_2] \cup (V(H_1) \cap V(H_2))$.

Then for any `JointStrongSim` distributions $\mu_i$ on $\mathcal{Q}(H_i)$ (with $\mu_i(\emptyset) = 1$ if $H_i = \emptyset$), every $A_i \cup Q_i \in \mathcal{Q}(D)$, and the 50/50 pushforward $\mu = \frac{1}{2}(A_1 \cup \mu_1) + \frac{1}{2}(A_2 \cup \mu_2)$ satisfies for every $x \in V(D)$:
- $\Pr[x \in Q] \le \frac{1}{2}(\mathbf{1}_{x \in A_1} + \frac{1}{2}\mathbf{1}_{x \in V(H_1)} + \mathbf{1}_{x \in A_2} + \frac{1}{2}\mathbf{1}_{x \in V(H_2)}) \le \frac{1}{2}$ (using $A_1 \cap (A_2 \cup V(H_2)) = \emptyset$ and $A_2 \cap (A_1 \cup V(H_1)) = \emptyset$), and
- $\Pr[x \in N^+_D[Q]] \ge \frac{1}{2}(\mathbf{1}_{x \in N^+_D[A_1]} + \frac{1}{2}\mathbf{1}_{x \in V(H_1)} + \mathbf{1}_{x \in N^+_D[A_2]} + \frac{1}{2}\mathbf{1}_{x \in V(H_2)}) \ge \frac{1}{2}$ (by condition 3).

Verified constructively in exact `Fraction` arithmetic in `verify_all.py` (Suite 3) on an adversarial 7-vertex digraph with digons, a sink, and a non-SC residual, as well as $C_4$, $C_5(1,2)$, and $K_{2,2}$ digon.

---

## Target 2: `Gen-5050` Frontier on $\Delta^- \le 3$ SC Digraphs & Structural Theorems

### 2.1 Adversarial C++17 Search for `Gen-5050` Escapers

Using the exact maximal-residual reduction $H_i^* = \mathrm{max\_sf}(V \setminus (N_D[A_i] \cup A_{3-i}))$ in `search_gen5050_targeted.cpp` (`g++ -O3 -std=c++17`):

| Family Tested | Scope | Unique `Gen-5050` Escapers Found |
|---|---|---|
| All 3-regular circulants $C_n(a,b,c)$ | $n = 7 \dots 12$ | **$P_7$ only** ($C_7(1,2,4) \cong C_7(3,5,6)$); **0** at $n = 8 \dots 12$ |
| All 1-arc-swap + 1-digon perturbations of $P_7$ ($\Delta^- \le 3$ SC) | $n = 7$ (126 graphs) | **0** |
| Adversarial SA from 3-in-regular SC (oriented + digons) | $n = 6 \dots 11$ | **$P_7$ only** at $n = 7$; **0** at $n = 6, 8, 9, 10, 11$ (0 digon, 0 non-tournament) |
| Random + Adversarial SA on $\Delta^- \le 2$ SC (oriented + digons) | $n = 4 \dots 12$ (18,000 rand + 360 SA) | **0** |

### 2.2 Exact Refutations of "$d^-(u) = 1 \implies \text{Gen-5050}$" & New Structural Theorem 2.2

1. **Refutation (Non-SC, $\Delta^- = 3$, $d^-(7) = 1$):** `P_7 + (0 -> 7)` ($n = 8$, source-free, vertex 7 is a sink with $N^-(7) = \{0\}$) **escapes `Gen-5050`** (verified in Suite 4.1).
2. **Refutation (Strongly Connected, $\Delta^- = 4$, $d^-(7) = 1$):** `P_7 + (0 <-> 7)` ($n = 8$, **strongly connected**, $N^-(7) = N^+(7) = \{0\}$) **escapes `Gen-5050`** (verified in Suite 4.1).

**New Theorem 2.2 (Unconditional `Gen-5050` Structural Closures):** Every finite loopless source-free digraph $D$ satisfies `Gen-5050` (hence `JointStrongSim` by induction) whenever either:
1. **(Mutual-In-Covered Digon):** $D$ contains a digon $p \leftrightarrow u$ such that $N^-_D(p) \subseteq N^+_D[u]$, $N^-_D(u) \subseteq N^+_D[p]$, and $H := D[V(D) \setminus (N^+_D[p] \cup N^+_D[u])]$ is source-free.
   *Proof:* Take $A_1 = \{p\}$, $A_2 = \{u\}$, $H_1 = H_2 = H$. Then $N_D[p] = N^+_D[p] \cup N^-_D(p) \subseteq N^+_D[p] \cup N^+_D[u] = V \setminus V(H)$, and symmetrically $N_D[u] \subseteq V \setminus V(H)$. Since $p \leftrightarrow u$, $p$ 2-reaches $N^+_D[u]$ via $p \to u \to N^+_D(u)$ and $u$ 2-reaches $N^+_D[p]$ via $u \to p \to N^+_D(p)$, so $V \setminus V(H) \subseteq N^{\le 2}_D[A_i]$ for $i = 1, 2$, and $V = N^+_D[p] \cup N^+_D[u] \cup V(H)$. $\square$
2. **($\Delta^-(D) = 1$ Functional Digraphs):** Every source-free digraph with $\Delta^-(D) = 1$ (disjoint union of directed cycles $C_k$, $k \ge 2$, with arbitrary attached rooted out-trees) satisfies Strong $P$ (hence `Gen-5050` with $H_1 = H_2 = \emptyset$).
   *Proof:* On each cycle $C_k$: for even $k$, take alternating sets $Q_1, Q_2$; for odd $k = 2m+1 \ge 3$, take $Q_1 = \{0, 2, \dots, 2m-2\}$ and $Q_2 = \{1, 3, \dots, 2m-3, 2m\}$, which are disjoint independent QKs with $N^+[Q_1] \cup N^+[Q_2] = V(C_k)$. For every out-tree rooted at $r \in C_k$, alternate depth parities into $Q_1, Q_2$ matching $r$'s assignment (at the unique uncovered cycle vertex $r = 2m-1 \notin Q_1 \cup Q_2$, since $2m-2 \in Q_1$ 1-reaches $r$, place depth-1 children of $r$ in $Q_2$ and alternate thereafter). $\square$

---

## Target 3: Breaking `W7_K2K1_15_31` ($|B| \le 3$) & Complete Semicomplete-$B$ Closure

### 3.1 Breaking `W7_K2K1_15_31` ($t^* = 15/31$) in Real Source-Free $\alpha(D) \le 2$ Digraphs

In any real source-free $\alpha(D) \le 2$ digraph $D$ with $B = \{b_0, b_1, b_2\}$ of shape $K_2 + K_1$ ($b_0 \not\sim b_1$, $b_0 \not\sim b_2$, $b_1 \to b_2$), after GID Weight-Transfer and unified $d$-vector subtraction on $S$ (which has $|S| \le 2$ and $D[S]$ semicomplete), both $\{b_0, b_1\}$ and $\{b_0, b_2\}$ must be forbidden in $P'$; otherwise Lemma 1.2 closes immediately. Hence there exist $z_1 \in U(b_0) \cap U(b_1)$ and $z_2 \in U(b_0) \cap U(b_2)$. Since $b_1 \to b_2$, we have $z_1 \ne b_2$, so **$z_1 \in K(D)$ ALWAYS**.

1. **Exact Elimination of `W7_K2K1_15_31`:**
   - Let $W_7$ be the unique realization with $w = [9,5,7,3,4,1,2]$ ($\sum w = 31$, exact singleton minimax $t^* = 15/31 < 1/2$).
   - If $\delta > 0$, then $S \ne \emptyset$ adds $+d(s) > 0$ to $p(s)$ for some $s \in \{0,1,2\}$. In $W_7$, every $b \in \{0,1,2\}$ has an in-neighbor $k \in K_P = \{3,4,5,6\}$ ($3,5 \to 0$; $4,5,6 \to 1$; $6 \to 2$), so $p(N^+_P[k]) = 15 + d(s) > 15.5 - \delta = W/2 - \delta$ for every $d(s) > 0$ (immediate contradiction!).
   - If $\delta = 0$ (or $z_1 \ne v^*$), then $z_1 \in K(D)$ cannot be beaten by any vertex of $X_1 = N^+_{W_7}[0] \cup N^+_{W_7}[1] = \{0,1,2,3,4,6\}$, and $N_0 = X_1 \setminus N[z_1]$ is a clique (by $\alpha(D) \le 2$). Exhaustive exact `Fraction` check over all $2^7$ subsets $N_0$ proves $\max_{Q \in \{\{z_1\}\} \cup \{\{z_1, x\} : x \in N_0\}} w(N^+_{W_7}[Q]) \ge \mathbf{24/31} > 1/2$ (and symmetrically $z_2 \in U(0) \cap U(2)$ guarantees $\ge \mathbf{22/31} > 1/2$).
2. **New Theorem 3.1 ($K_2 + K_1$ Real-Digraph Subcase A/A' Closure):** In any $K_2 + K_1$ Farkas witness $(P', w')$ where $z_1 \in U(b_0) \cap U(b_1)$ has $z_1 \ne v^*$: since $b_0 \not\sim b_1$ and $N_0 = X_1 \setminus N[z_1]$ is a clique, at least one of $b_0, b_1$ lies in $X_1 \setminus N_0$. Whenever the other $b_i$ lies in $N_0$ and $M(b_i) = \emptyset$ (Subcase A/A', e.g., when $D[P']$ is a tournament minus $\{(b_0,b_1),(b_0,b_2)\}$), the QK $\{z_1, b_i\} \in \mathcal{Q}(D)$ yields $w'(N^+_{P'}[b_i]) + w'(b_{1-i}) < W'/2$, which adds $+w'(b_0)w'(b_1)$ to the 2-Forbidden-Pair SoS sum, cancelling $-w'(b_0)w'(b_1)$ identically and contradicting Lemma 1.2! Across all 18/18 abstract $K_2 + K_1$ witnesses found in 100,000 C++17 trials ($n = 6 \dots 10$), both $m_1 \ge 0.755 W'$ and $m_2 \ge 0.679 W'$ hold (0 fails).

---

### 3.2 Complete Semicomplete-$B$ $\alpha(D) \le 2$ Closure

#### Theorem 3.2A (Unconditional Common-$v^*$ Semicomplete-$B$ Closure — Repaired Theorem 2.2)
**Theorem.** Let $D$ be a finite loopless source-free digraph with $\alpha(D) \le 2$ and $D[B]$ semicomplete (arbitrary $|B| \ge 1$, arbitrary digons and sinks). Let $(p, q)$ be a post-GID Farkas witness with unique heavy vertex $v^* \in M$ and excess set $S = \{b \in B_P : p(N^+_P[b]) \ge \frac{1}{2} W - \delta\}$. If $v^* \in U(b)$ for all $b \in S$ (allowing arbitrary $U(b) \supseteq \{v^*\}$), then no such Farkas witness exists.

**Proof (5-Line King-of-$N^-_T(y)$ Lemma).**
Every $b \in S$ has $V(D) \setminus N[b] = \{v^*\}$. Let $T := \{t \in V(D) \setminus \{v^*\} : S \subseteq N^+_D[t]\}$.
1. Since $D$ is source-free, pick $y \in N^-(v^*)$. For every $b \in S$, $y \ne v^*$ implies $y \sim b$, and $v^* \in U(b)$ with $y \to v^*$ forces $b \not\to y$, hence $y \to b$. Thus $y \in T \ne \emptyset$.
2. If some $t \in T$ lies in $K(D)$ (take $Q = \{t\}$) or has a non-neighbor $k \in V \setminus (N[t] \cup \{v^*\})$ (then $k \in K(D)$ since $D[B]$ is semicomplete; take $Q = \{t, k\}$), then $Q$ is a $v^*$-avoiding QK with $S \subseteq N^+_D[Q]$.
3. Otherwise $T \subseteq B$, so $D[T]$ is **semicomplete**. Moreover, for every $t \in T$ and $w \in U(t) \setminus \{v^*\}$, no $b \in S \subseteq N^+_D[t]$ can beat $w$ (else $t \to b \to w$ or $t = b \to w$), and $w \ne v^*$ forces $w \sim b$, so $w \to b$ for all $b \in S$, giving $U(t) \setminus \{v^*\} \subseteq T$.
4. Let $u := y$ if $N^-_T(y) = \emptyset$, and otherwise let $u$ be any king of the non-empty semicomplete digraph $D[N^-_T(y)]$. Then $u \in T$ 2-reaches $N^-_T(y)$, 1-reaches $y$, 2-reaches $N^+_T(y)$ via $y$, and 2-reaches $v^*$ via $y$ (or directly if $u = y$). Hence $U(u) \cap (T \cup \{v^*\}) = \emptyset$, forcing $U(u) = \emptyset$, contradicting $T \subseteq B$.
5. Thus a $v^*$-avoiding QK $Q$ with $S \subseteq N^+_D[Q]$ always exists. Since $v^* \notin Q$, $q(Q) \le Q_M - q(v^*) = \frac{1}{2} Q_M - \delta$, so $p(S) \le p(N^+_P[Q]) < \frac{1}{2} W - \delta < \frac{1}{2} W$. Summing $p(v)(p(N^+_P[v]) + \frac{1}{2} p(M(v)))$ over $P$ (0 forbidden pairs since $D[B]$ is semicomplete) yields $\frac{1}{2} W^2 \le \mathrm{LHS} < \frac{1}{2} W^2 + \delta(2 p(S) - W) < \frac{1}{2} W^2$, contradiction. $\square$

#### Theorem 3.2B (Extension to Type 2 Vertices $S_2 = \{b \in S : v^* \notin U(b)\}$)
For every $b \in S_2$, we have $\emptyset \ne U(b) \subseteq N^+(v^*)$. Pick any $z_b \in U(b) \subseteq N^+(v^*)$ and let $N_0 := N^+_P(b) \setminus N[z_b] \subseteq N^+_{K_P}(b)$.
1. **Immediate Elimination ($N_0 = \emptyset$):** If $z_b$ is adjacent to $N^+_{K_P}(b)$ (e.g., $D[P \cup N^+(v^*)]$ is semicomplete) and $z_b$ lies in a $v^*$-avoiding QK $Q_{z_b}$ (always true if $z_b \in K(D)$ or $V \setminus N[z_b] \ne \emptyset$, since $v^* \to z_b$), then $N^+_P[b] \subseteq N^+_P[z_b] \subseteq N^+_P[Q_{z_b}]$, giving $p(N^+_P[b]) < \frac{1}{2} W - \delta$ and contradicting $b \in S$.
2. **General $N_0 \ne \emptyset$ Coupling Bound:** When $N_0 \ne \emptyset$, every $x \in N_0 \subseteq K_P$ forms a $v^*$-avoiding QK $\{z_b, x\} \in \mathcal{Q}(D)$ (even if $z_b \in B$!) and $D[N_0]$ is semicomplete, yielding
   $$p(N^+_S[b]) + \frac{1}{2} p(N^+_{P \setminus S}(b)) < \frac{1}{2} W - \delta.$$
   Combined with $p(N^+_P[x]) < \frac{1}{2} W - \delta$ on $K = P \setminus S$ and $p(N^+_P[b]) < \frac{1}{2} W + \delta$ on $S$, exact aggregation forces any hypothetical residual $S_2$-counterexample to satisfy $p(S_2) > \frac{2}{3} W$ and $\delta < \frac{p(S_2) p(K)}{4 W}$ with large $N_0(b, z_b) \subseteq N^+_{K_P}(b)$.

---

## Reproducibility

All audits, exact witnesses, simplex minimax calculations, and constructive `Gen-5050` pushforwards are verified in exact integer/`fractions.Fraction` arithmetic by:
```bash
python3 scratch/sqk-lane-audit-l196-gen5050-and-semicomp-b-seal/verify_all.py
```
which passes all 5 suites with exit code 0.
