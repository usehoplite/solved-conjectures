# SQK Lane 206 — Independent Audit of Lane 204, $|K|=4$ JSS Sealing, and Generalized Half-Blocker Lifts

## Executive Summary

We independently re-derived and audited all four results of Lane 204 (`sc_853d40bd15959e8711d809b1e500747e37b9f393b71e8657de1077268087381d`), investigated universal inductive $|K|=4$ $\mathrm{JointStrongSim}$ ($\mathrm{JSS}$) sealing, and proved two new non-modular $\mathrm{JSS}$ reductions that push elimination hit rates on oriented strongly connected $\Delta^+ \le 3$ and $\Delta^- \le 3$ digraphs substantially higher. All finite checks, witnesses, and lifted distributions are verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (3 suites, 8 checks, exit 0).

| Item | Verdict | Summary |
| :--- | :--- | :--- |
| **L204 Lemma 2.0** (Source-Peeling Relaxed-$\mathrm{JSS}$) | **AIRTIGHT (with critical QK caveat)** | Proved for arbitrary finite loopless digraphs (sources, sinks, digons, isolates, disconnected). Produces independent sets satisfying $\Pr[v \in I] \le \frac{1}{2}$ and $\Pr[v \in N^+_F[I]] \ge \frac{1}{2}$, **not** QKs of $F$ when $F$ has sources (84/120 tested digraphs have non-QK support sets). |
| **L204 Theorem 2.1** (Quarter-Kernel + 3-Leaf $|K|=4$ Closure) | **REPAIR REQUIRED (2 exact gaps under weak hypothesis)** | Under the weak hypothesis "at least one $B_j$ hits $A_1$", `W9_GapA` ($n=9$, source in $F_2$) and `W10_GapB` ($n=10$, blocked $P_1$ vertex with source-free $F_2$) produce non-QKs. **Repaired cleanly** by requiring every $B_j$ to 2-reach all of $V(D)$ (automatic when every $B_j$ hits $A_1$, e.g. in the $K_{1,3}$ overlap star). |
| **L204 Theorem 3.1** (Generalized Triangle + Half-Blocker Lift) | **100% AIRTIGHT** | Exact 4-event partition handles digons, sinks, shared $c_k/A_k/B_k$, and non-SC $H = D - K$. Verified on 150/150 exact `Fraction` lifts (133 with $|B_k| \ge 2$, 88 with $|K| \ge 2$). |
| **L204 Theorem 3.2** (Source-Absorbed Serial-Star Lift) | **100% AIRTIGHT** | Subsumed by New Theorem 3.3 ($|A_k|=1, B_S=\emptyset$). Verified on 120/120 exact `Fraction` lifts (digons, sinks, multi-star, non-SC $H$). |
| **Target 2** ("No 2-blocked-0-covered $P_1$" & Upgraded Thm 2.1') | **REFUTED & UPGRADED** | `D15_3blocked` (SC, 56 QKs, 0 SP), `D15_6in_1out` (SC, 56 QKs, 0 SP), and `D16_3blocked` (105 QKs, 0 SP) force a **3-blocked-0-covered** vertex in $P_1$ for every leaf base triple. **Upgraded Theorem 2.1'** adds residual half-blocker credit and seals all three witnesses plus 60/60 adversarial $|K|=4$ lifts. Remaining boundary for 100% universal $|K|=4$ is stated explicitly. |
| **Target 3** (New Thm 3.1+ & New Thm 3.3) | **PROVED & BENCHMARKED** | **Thm 3.1+** relaxes $B_k \subseteq N^-_H(A_k)$ via a 5-line 2-reachability blocking lemma (150/150 strict non-Thm-3.1 lifts). **Thm 3.3** lifts general $|A_k| \ge 1$ and $B_S \ne \emptyset$ serial stars (120/120 strict non-Thm-3.2 lifts). On oriented SC $\Delta^+ \le 3$ ($n=11$), Thm 3.1+ lifts single-rule coverage from $67.2\%$ to $75.8\%$ (+8.6 pp; combined with Thm 3.3 + Pair-5050 + Modular = $82.3\%$). |

---

## Target 1: Independent Audit of Lane 204 (`sc_853d40bd15959e8711d809b1e500747e37b9f393b71e8657de1077268087381d`)

### 1.1 Lemma 2.0 (Universal Source-Peeling Relaxed-$\mathrm{JSS}$)

**Statement.** Assume $\mathrm{JSS}(H)$ holds for all source-free loopless digraphs $H$ with $|V(H)| \le m$. Then every finite loopless digraph $F$ with $|V(F)| \le m$ (allowing sources, sinks, digons, isolates, and disconnected components) admits a probability distribution $\nu_F$ over **independent sets** $I \subseteq V(F)$ such that for every $v \in V(F)$,
```math
\Pr_{I \sim \nu_F}[v \in I] \le \frac{1}{2} \qquad\text{and}\qquad \Pr_{I \sim \nu_F}[v \in N^+_F[I]] \ge \frac{1}{2}.
```

**Proof (by induction on $|V(F)|$).**
- If $|V(F)| = 0$, $\nu_\emptyset = \delta_\emptyset$ holds vacuously.
- If $F$ is source-free, $\mathrm{JSS}(F)$ gives a distribution over QKs (hence independent sets) of $F$ satisfying both inequalities.
- If $F$ has a source $s \in V(F)$ ($N^-_F(s) = \emptyset$), let $F_1 = F - N^+_F[s]$ and $F_2 = F - \{s\}$. Both have strictly fewer vertices than $F$. Define $\nu_F$ by:
  - With probability $\frac{1}{2}$, sample $I_1 \sim \nu_{F_1}$ and output $I = \{s\} \cup I_1$. Because $N^-_F(s) = \emptyset$ and $N^+_F[s]$ is removed, $s$ has no arcs in either direction to $V(F_1)$, so $I$ is independent in $F$.
  - With probability $\frac{1}{2}$, sample $I_2 \sim \nu_{F_2}$ and output $I = I_2$ (independent in $F_2 \subseteq F$).
- Marginal verification for every $v \in V(F)$:
  1. $v = s$: $\Pr[s \in I] = \frac{1}{2} \cdot 1 + \frac{1}{2} \cdot 0 = \frac{1}{2}$, and $\Pr[s \in N^+_F[I]] = \frac{1}{2} \cdot 1 + \frac{1}{2} \cdot 0 = \frac{1}{2}$. (Since $N^-_F(s) = \emptyset$, equality $\frac{1}{2}$ is forced.)
  2. $v \in N^+_F(s)$: $\Pr[v \in I] = \frac{1}{2} \cdot 0 + \frac{1}{2}\Pr_{F_2}[v \in I_2] \le \frac{1}{4} \le \frac{1}{2}$, and $\Pr[v \in N^+_F[I]] = \frac{1}{2} \cdot 1 + \frac{1}{2}\Pr_{F_2}[v \in N^+_{F_2}[I_2]] \ge \frac{3}{4} \ge \frac{1}{2}$.
  3. $v \in V(F) \setminus N^+_F[s]$: $v \in V(F_1) \cap V(F_2)$, so $\Pr[v \in I] = \frac{1}{2}\Pr_{F_1}[v \in I_1] + \frac{1}{2}\Pr_{F_2}[v \in I_2] \le \frac{1}{2}$, and $\Pr[v \in N^+_F[I]] \ge \frac{1}{2}\Pr_{F_1}[v \in N^+_{F_1}[I_1]] + \frac{1}{2}\Pr_{F_2}[v \in N^+_{F_2}[I_2]] \ge \frac{1}{2}$. $\square$

**Critical Audit Finding.** Lemma 2.0 is **100% airtight as a Relaxed-$\mathrm{JSS}$ distribution over independent sets**, including isolates, sinks, digons, cascading sources, and disconnected $F$ (verified on 120/120 adversarial + random digraphs in `verify_all.py`). However, whenever $F$ has a source $s$, Branch 2 omits $s$ with probability $\frac{1}{2}$, and no vertex in $F_2$ has an arc to $s$, so $I_2$ **never** 2-reaches $s$ in $F$ (84/120 tested digraphs contain non-QK support sets). Consequently, when $\nu_{F_j}$ is lifted via an external base $B_j$, **every** $B_j$ must independently guarantee 2-reachability of $P_1$.

---

### 1.2 Theorem 2.1 (Quarter-Kernel + 3-Leaf $|K|=4$ $\mathrm{JSS}$ Closure)

Let $K = \{k_1, k_2, k_3, k_4\}$ be an out-kernel of a source-free digraph $D$, $P_1 \subseteq N^+_D(k_1) \setminus K$, and $B_2, B_3, B_4 \subseteq V(D) \setminus P_1$ be three independent sets with $B_j \cap K = \{k_j\}$ such that every $v \in V(D) \setminus P_1$ lies in at most $2$ of $\{K, B_2, B_3, B_4\}$ and is 1-covered by at least $2$ of them. For each $j \in \{2,3,4\}$, let $F_j = D[P_1 \setminus N_D[B_j]]$, sample $I_j \sim \nu_{F_j}$ (Lemma 2.0), set $Q_j = B_j \cup I_j$, and form the quarter-mixture $\mu = \frac{1}{4}\delta_K + \frac{1}{4}(\mu_2 + \mu_3 + \mu_4)$.

**Audit Catch (Two Exact Refutations of the Weak Hypothesis).**
If one only assumes that *at least one* $B_j$ hits $A_1 = N^-_D(k_1)$ (which suffices for $\Pr[k_1 \in N^+_D[Q]] \ge \frac{1}{2}$), then a branch $B_j$ that misses $A_1$ need not 2-reach $P_1$, and $\mu_j$ puts positive mass on **non-QKs**:

1. **Gap A (`W9_GapA`, $n=9$, source in $F_2$):**
   - Vertices $K = \{0,1,2,3\}$, $A = \{4,5,6\}$, $P_1 = \{7,8\}$ with arcs $4\to 0,1,5$; $1\to 5$; $5\to 2,6$; $2\to 6$; $6\to 3,4$; $3\to 4$; $0\to 7,8$; $7\to 8$.
   - Bases $B_2 = \{1,6\}$, $B_3 = \{2,4\}$ (hits $A_1 = \{4\}$), $B_4 = \{3,5\}$ each 2-reach $K \cup A$.
   - On branch $j=2$, $F_2 = \{7 \to 8\}$ has source $7$. Lemma 2.0 outputs $\{7\}$ (prob $\frac{1}{2}$), $\{8\}$ (prob $\frac{1}{4}$), and $\emptyset$ (prob $\frac{1}{4}$). Neither $B_2 \cup \{8\}$ nor $B_2$ 2-reaches vertex $7$ in `W9_GapA`.
2. **Gap B (`W10_GapB`, $n=10$, blocked $P_1$ vertex with source-free $F_2$):**
   - Same $K \cup A$, $P_1 = \{7,8,9\}$ with $0 \to 7,8,9$; $7 \to 8$; $8 \leftrightarrow 9$; and $7 \to 6$.
   - Vertex $7$ is blocked only by $B_2 = \{1,6\}$ (so 0 vertices are 2-blocked-0-covered), and $F_2 = \{8 \leftrightarrow 9\}$ is source-free. Yet $B_2 \cup I$ fails to 2-reach $7$ for **all 4** subsets $I \subseteq F_2$.

**Clean Repair.** Require that **every** $B_j$ ($j \in \{2,3,4\}$) 2-reaches all of $V(D)$ (equivalently, each $B_j$ is itself a QK of $D$; this holds automatically whenever every $B_j$ hits $A_1$, since $a \in B_j \cap A_1 \implies a \to k_1 \to P_1$). Under this hypothesis, every $Q_j = B_j \cup I_j$ is independent (by definition of $F_j = P_1 \setminus N_D[B_j]$) and 2-reaches all of $V(D)$ (since $B_j \subseteq Q_j$).

*(Note on isolated Lane 204 scratch files: other lanes' `scratch/` directories are not mounted in this workspace. We independently reconstructed and verified `D14` [56 QKs, 0 disjoint from $K$, 0 Strong $P$ pairs; sealed by Repaired Thm 2.1' with $\max\Pr[v\in Q] = \frac{1}{2}, \min\Pr[v\in N^+[Q]] = \frac{19}{28}$], and constructed exact strongly connected 0-SP witnesses `D15_3blocked` and `D15_6in_1out` below.)*

---

### 1.3 Theorem 3.1 (Generalized Triangle + Half-Blocker Independent-Set $\mathrm{JSS}$ Lift) — **100% AIRTIGHT**

**Statement.** Let $D$ be source-free and $K \subseteq V(D)$ a non-empty independent set such that $H = D - K$ is source-free and admits $\mathrm{JSS}(H)$ (via $\mu_H$). For each $k \in K$, let $A_k = N^-_D(k) \subseteq V(H)$ (non-empty) and $B_k = N^+_D(k) \setminus N^-_D(k) \subseteq V(H)$. Suppose for every $k \in K$:
1. $B_k \subseteq N^-_H(A_k)$; and
2. Either $|B_k| \le 1$, or there exists $c_k \in V(H)$ such that $U_k := N^-_H[c_k] \setminus A_k$ is disjoint from $B_k$ and completely adjacent (in either direction) to $B_k$.

Then $D$ admits $\mathrm{JSS}(D)$.

**Proof & Edge-Case Audit.**
Given $Q \sim \mu_H$, decide independently for each $k \in K$ whether to include $k$ using the 4-event partition:
- $E_1 = \{Q \cap A_k \ne \emptyset\}$ (prob $p_k$): omit $k$ ($k$ is 1-covered by $Q$).
- $E_2 = \{Q \cap A_k = \emptyset \land Q \cap B_k \ne \emptyset\}$ (prob $\beta_k$): omit $k$ ($k$ is 2-reached by $Q$ since $B_k \subseteq N^-_H(A_k)$).
- $E_3 = \{Q \cap (A_k \cup B_k \cup N^-_H(A_k)) = \emptyset\}$ (prob $r_k$): add $k$ with probability $1$.
- $E_4 = \{Q \cap (A_k \cup B_k) = \emptyset \land Q \cap N^-_H(A_k) \ne \emptyset\}$ (prob $q_k$): add $k$ with probability $\theta_k := 0$ if $q_k = 0$, else $\min\bigl(1, \frac{1/2 - r_k}{q_k}\bigr)$.

Bounds:
- Picking any $a \in A_k$, $\{a \in N^+_H[Q]\} \implies Q \cap (A_k \cup N^-_H(A_k)) \ne \emptyset$, which is disjoint from $E_3$; thus $r_k \le 1 - \Pr_{\mu_H}[a \in N^+_H[Q]] \le \frac{1}{2}$.
- If $|B_k| = 0$, $\beta_k = 0$. If $B_k = \{b\}$, $\beta_k \le \Pr_{\mu_H}[b \in Q] \le \frac{1}{2}$. If $|B_k| \ge 2$, suppose $c_k \in N^+_H[Q]$, so $Q$ contains some $x \in N^-_H[c_k]$. If $x \in A_k$, then $E_2$ fails; if $x \in U_k = N^-_H[c_k] \setminus A_k$, then $U_k$ is disjoint from and complete to $B_k$, so independence of $Q$ forces $Q \cap B_k = \emptyset$, and $E_2$ again fails. Hence $E_2$ is disjoint from $\{c_k \in N^+_H[Q]\}$, giving $\beta_k \le 1 - \Pr_{\mu_H}[c_k \in N^+_H[Q]] \le \frac{1}{2}$.
- Therefore $\theta_k \in [0, 1]$, $\Pr[k \in Q'] = r_k + \theta_k q_k \le \frac{1}{2}$, and $\Pr[k \in N^+_D[Q']] = p_k + r_k + \theta_k q_k = \min(p_k + \frac{1}{2}, 1 - \beta_k) \ge \frac{1}{2}$.
- **Edge cases:** (i) $c_k \in B_k \setminus A_k$ is automatically forbidden because $c_k \in U_k$ and $U_k \cap B_k = \emptyset$; (ii) $c_k \in A_k$ is allowed (then $U_k = N^-_H(c_k) \setminus A_k$); (iii) multiple $k \in K$ sharing $c_k, A_k, B_k$ work because $K$ is independent and each $k$'s rule depends only on $Q = Q' \cap V(H)$; (iv) digons $k \leftrightarrow a$ are excluded from $B_k$ and handled via $A_k$; (v) sinks and disconnected/non-SC $H$ are handled verbatim. $\square$

Verified on 150/150 exact `Fraction` lifts in `verify_all.py` (133 with $|B_k| \ge 2$, 88 with $|K| \ge 2$, including disconnected/non-SC $H$ and shared blockers).

---

### 1.4 Theorem 3.2 (Source-Absorbed Serial-Star $\mathrm{JSS}$ Lift) — **100% AIRTIGHT**

Theorem 3.2 is the exact special case $|A_k| = 1, B_S = \emptyset$ of **New Theorem 3.3** proved in Section 3.2 below. All edge cases (digons $k_i \leftrightarrow a_i$, sinks, multiple stars, disconnected/non-SC $H$) are airtight and verified on 120/120 exact `Fraction` lifts in `verify_all.py`.

---

## Target 2: $|K|=4$ $\mathrm{JSS}$ Sealing — Refutation & Upgraded Theorem 2.1'

### 2.1 Refutation of "No 2-Blocked-0-Covered Vertex in $P_1$"

Does every $|K|=4$ Strong $P$ counterexample admit a 3-leaf base family $(B_2, B_3, B_4)$ with no 2-blocked-0-covered vertex in $P_1$? **No.** We construct three exact witnesses where a vertex in $P_1$ is **3-blocked-0-covered** by **every** choice of leaf bases $(B_2, B_3, B_4)$:

1. **`D15_3blocked` ($n=15$, strongly connected, 56 QKs, 0 disjoint from $K$, 0 Strong $P$ pairs):**
   Take `D14` ($K = \{0,1,2,3\}$, $C_3 = \{4,5,6\}$ with $4\to 0,5$, $4\leftrightarrow 1$, $5\to 0,6$, $5\leftrightarrow 2$, $6\to 0,4$, $6\leftrightarrow 3$, and Paley tournament $P_7$ on $\{7,\dots,13\}$ with $0 \to P_7$) and add vertex $14 \in P_1$ with arcs $0 \to 14$, $P_7 \to 14$, and $14 \to \{4,5,6\}$. Every QK hitting $k_j$ ($j \in \{1,2,3\}$) has unique base $B_j$ on $K \cup A$ ($\{1,5\}, \{2,6\}, \{3,4\}$), and vertex $14$ is blocked and uncovered by all three.
2. **`D15_6in_1out` ($n=15$, strongly connected, 56 QKs, 0 disjoint from $K$, 0 Strong $P$ pairs):**
   Same as `D15_3blocked` with arc $7 \to 14$ reversed to $14 \to 7$. Vertex $14$ remains 3-blocked-0-covered.
3. **`D16_3blocked` ($n=16$, non-SF $P_1$, 105 QKs, 0 disjoint from $K$, 0 Strong $P$ pairs):**
   Add vertices $14, 15 \in P_1$ to `D14` with $0 \to 14, 15$, $14 \to 15$ (unique in-neighbor of $15$ in $P_1$, where $14$ is a source of $P_1$), $15 \to P_7$, and $15 \to \{4,5,6\}$.

### 2.2 Upgraded Theorem 2.1' (Quarter-Kernel + 3-Leaf Residual Half-Blocker Closure)

**Theorem 2.1'.** Let $K = \{k_1, k_2, k_3, k_4\}$ be an out-kernel of a source-free digraph $D$, $P_1 \subseteq N^+_D(k_1) \setminus K$, and $B_2, B_3, B_4 \subseteq V(D) \setminus P_1$ be three independent sets such that:
1. Every $B_j$ ($j \in \{2,3,4\}$) 2-reaches all of $V(D)$ (equivalently, each $B_j$ is a QK of $D$).
2. Every $v \in V(D) \setminus P_1$ appears in at most $2$ of $\{K, B_2, B_3, B_4\}$ and is 1-covered by at least $2$ of them.
3. For each $j \in \{2,3,4\}$, let $F_j = D[P_1 \setminus N_D[B_j]]$. Define the coverage credit $c_j(p)$ of branch $j$ for $p \in P_1$ by:
```math
c_j(p) := \begin{cases} 1 & \text{if } p \in N^+_D[B_j], \\ \frac{1}{2} & \text{if } p \in F_j \text{ or } \exists x \in F_j \text{ with } N^-_{F_j}[x] \subseteq N^-_D(p), \\ 0 & \text{otherwise.} \end{cases}
```
Assume that $c_2(p) + c_3(p) + c_4(p) \ge 1$ for every $p \in P_1$.

Then under induction on $|V(D)|$, $D$ admits $\mathrm{JSS}(D)$ via $\mu = \frac{1}{4}\delta_K + \frac{1}{4}(\mu_2 + \mu_3 + \mu_4)$, where $\mu_j$ outputs $B_j \cup I_j$ for $I_j \sim \nu_{F_j}$ (Lemma 2.0).

**Proof.**
- Every $Q_j = B_j \cup I_j$ is independent (no arcs between $B_j$ and $F_j$) and 2-reaches all of $V(D)$ (since $B_j \subseteq Q_j$ already 2-reaches $V(D)$).
- For $v \in V(D) \setminus P_1$, $I_j \subseteq P_1$ does not change $v$'s inclusion, so $\Pr_\mu[v \in Q] \le \frac{2}{4} = \frac{1}{2}$ and $\Pr_\mu[v \in N^+_D[Q]] \ge \frac{2}{4} = \frac{1}{2}$.
- For $p \in P_1$: $p \notin K \cup B_2 \cup B_3 \cup B_4$, so $\Pr_\mu[p \in Q] \le \frac{1}{4}(0 + \frac{1}{2} + \frac{1}{2} + \frac{1}{2}) = \frac{3}{8} \le \frac{1}{2}$. For coverage, $k_1 \in K$ gives $\frac{1}{4}$ from $\delta_K$. In branch $j$:
  - If $p \in N^+_D[B_j]$, $\Pr[p \in N^+_D[Q_j]] = 1 = c_j(p)$.
  - If $p \in F_j$, Lemma 2.0 gives $\Pr[p \in N^+_{F_j}[I_j]] \ge \frac{1}{2} = c_j(p)$.
  - If $\exists x \in F_j$ with $N^-_{F_j}[x] \subseteq N^-_D(p)$, then whenever $x \in N^+_{F_j}[I_j]$ (prob $\ge \frac{1}{2}$ by Lemma 2.0), $I_j$ hits $N^-_{F_j}[x] \subseteq N^-_D(p)$, so $p \in N^+_D[I_j] \subseteq N^+_D[Q_j]$, giving $\Pr[p \in N^+_D[Q_j]] \ge \frac{1}{2} = c_j(p)$.
- Summing over all 4 branches gives $\Pr_\mu[p \in N^+_D[Q]] \ge \frac{1}{4}(1 + c_2(p) + c_3(p) + c_4(p)) \ge \frac{1}{2}$. $\square$

**Verification & Residual Half-Blocker Duality.**
Upgraded Theorem 2.1' seals `D14`, `D15_3blocked` ($\max\Pr = \frac{1}{2}, \min\mathrm{cov} = \frac{19}{28}$), `D15_6in_1out` (via residual half-blocker $x=10 \in P_7$, since $N^-_{P_7}[10] = \{8,9,10,13\} \subseteq N^-_D(14)$), `D16_3blocked` (via source $x=14 \in F_j$, $\max\Pr = \frac{1}{2}, \min\mathrm{cov} = \frac{5}{8}$), and 60/60 adversarial $|K|=4$ lifts with non-SF $P_1$.

**Proposition 2.2 (Tournament-Adjacent Duality).** Suppose $p^* \in P_1$ is 3-blocked ($p^* \to \{a_{12}, a_{13}, a_{14}\}$) and adjacent (in either direction) to every vertex of $F_j$. Then *either* $p^*$ has a residual half-blocker $x \in F_j$ (so $c_j(p^*) \ge \frac{1}{2}$), *or* $\{p^*\}$ itself is a QK of $D$ disjoint from $K$ (producing a Strong $P$ pair with $K$).
*Proof.* If no $x \in F_j$ satisfies $N^-_{F_j}[x] \subseteq N^-_D(p^*)$, then every $x \in F_j$ has $N^-_{F_j}[x] \cap (F_j \setminus N^-_D(p^*)) \ne \emptyset$. Since $p^*$ is adjacent to all of $F_j$, $F_j \setminus N^-_D(p^*) = N^+_{F_j}(p^*)$, so $N^+_{F_j}(p^*)$ 1-dominates all of $F_j$, meaning $p^*$ 2-reaches all of $F_j$ (and $C_3 \cup K$). $\square$

**Remaining Open Boundary for 100% Universal $|K|=4$ Sealing.** While Upgraded Theorem 2.1' closes every tournament-adjacent 3-blocked-0-covered vertex, a universal inductive $|K|=4$ proof still needs to handle the case where a 2/3-blocked-0-covered vertex $p^* \in P_1$ has non-neighbors in $F_j$ (so $F_j \setminus N^-_D(p^*) \ne N^+_{F_j}(p^*)$) and no single-vertex residual half-blocker $x \in F_j$, without creating a QK disjoint from $K$.

---

## Target 3: Generalized Half-Blocker & Serial-Star Lifts for Oriented $\Delta^+ \le 3$ and $\Delta^- \le 3$

### 3.1 New Theorem 3.1+ (Relaxed-2-Reach Half-Blocker Independent-Set $\mathrm{JSS}$ Lift)

**Statement.** In Theorem 3.1, replace hypothesis (1) ($B_k \subseteq N^-_H(A_k)$) by the strictly weaker condition:
> **(1')** For every $b \in B_k$, *either* $b \in N^-_H(A_k)$, *or* there exists $a \in A_k$ such that $b \notin N^{--}_H(a)$ and $N^{--}_H(a) \setminus N^-_H[a] \subseteq N_H[b]$, where $N^{--}_H(a) := N^-_H(N^-_H(a))$ and $N_H[b] := \{b\} \cup N^+_H(b) \cup N^-_H(b)$.

Then $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$ with the exact same lifting rule as Theorem 3.1.

**Proof.** We only need to verify that on event $E_2 = \{Q \cap A_k = \emptyset \land Q \cap B_k \ne \emptyset\}$, the QK $Q$ of $H$ 2-reaches $k$ in $D$ (i.e., $Q \cap N^-_H(A_k) \ne \emptyset$). Pick $b \in Q \cap B_k$. If $b \in N^-_H(A_k)$, we are done. Otherwise, let $a \in A_k$ witness (1'). Since $Q$ is a QK of $H$, $Q$ must 2-reach $a$, so $Q$ intersects $N^-_H[a] \cup \bigl(N^{--}_H(a) \setminus N^-_H[a]\bigr)$. Because $b \in Q$, $b \notin N^{--}_H(a)$, and $N^{--}_H(a) \setminus N^-_H[a] \subseteq N_H[b]$, every vertex of $N^{--}_H(a) \setminus N^-_H[a]$ is adjacent to $b$ in $H$ and hence cannot belong to the independent set $Q$. Thus $Q$ intersects $N^-_H[a] = \{a\} \cup N^-_H(a)$. Since $Q \cap A_k = \emptyset$, $a \notin Q$, so $Q \cap N^-_H(a) \ne \emptyset$. $\square$

Verified on 150/150 strict (non-Thm-3.1, having $B_k \not\subseteq N^-_H(A_k)$) exact `Fraction` lifts in `verify_all.py`.

---

### 3.2 New Theorem 3.3 (Half-Blocker Serial-Star $\mathrm{JSS}$ Lift)

**Statement.** Let $D$ be source-free and $T = \{k\} \cup S$ a disjoint star with $S \ne \emptyset$ independent, $N^-_D(s) = \{k\}$ for all $s \in S$, no arcs from $S$ to $T$, and $H = D - T$ source-free and non-empty admitting $\mathrm{JSS}(H)$ (via $\mu_H$). Let $A_k = N^-_D(k) \subseteq V(H)$ (non-empty), assume $N^+_D(k) \subseteq A_k \cup S$, and let $B_S = \bigl(\bigcup_{s \in S} N^+_D(s)\bigr) \setminus A_k \subseteq V(H)$. Suppose:
1. **(Cond 1)** Either $|A_k| = 1$, or there exists $c \in V(H)$ such that $N^-_H[c]$ is disjoint from and completely adjacent to $A_k$.
2. **(Cond 2)** There exists $d \in A_k$ such that $W := N^-_H[d] \setminus A_k$ is disjoint from and completely adjacent to $B_S$.

Then $D$ admits $\mathrm{JSS}(D)$.

**Proof.**
Partition $Q \sim \mu_H$ into three disjoint events:
- $E_A = \{Q \cap A_k \ne \emptyset\}$ (prob $p_k$): output $Q$. (Every $s \in S$ is 2-reached via $a \to k \to s$.)
- $E_{\mathrm{force}} = \{Q \cap A_k = \emptyset \land (Q \cap N^-_H(A_k) = \emptyset \lor Q \cap B_S \ne \emptyset)\}$ (prob $r+g$): output $Q \cup \{k\}$. (Independent since $Q \cap A_k = \emptyset$ and $N^+_D(k) \subseteq A_k \cup S$; 1-covers $k$ and $S$.)
- $E_{\mathrm{flex}} = \{Q \cap A_k = \emptyset \land Q \cap N^-_H(A_k) \ne \emptyset \land Q \cap B_S = \emptyset\}$ (prob $\delta = 1 - p_k - (r+g)$): output $Q \cup \{k\}$ with probability $\theta$, and $Q \cup S$ with probability $1-\theta$. (Both are independent and valid QKs: in $Q \cup S$, $k$ is 2-reached by $Q \cap N^-_H(A_k) \ne \emptyset$, and $S$ has no arcs to/from $Q$.)

Bounds:
- By Cond 1, $p_k \le \frac{1}{2}$ (if $|A_k|=1$, $p_k = \Pr[a \in Q] \le \frac{1}{2}$; if $|A_k| \ge 2$, $E_A$ is disjoint from $\{c \in N^+_H[Q]\}$).
- By Cond 2, consider $\{d \in N^+_H[Q]\} = \{Q \cap N^-_H[d] \ne \emptyset\}$. Since $d \in A_k$, $N^-_H[d] = (N^-_H[d] \cap A_k) \cup W$ with $W \subseteq N^-_H(d) \subseteq N^-_H(A_k)$. If $x \in Q \cap A_k$, $E_{\mathrm{force}}$ fails. If $x \in Q \cap W$, then $Q \cap N^-_H(A_k) \ne \emptyset$, and because $W$ is disjoint from and complete to $B_S$, $Q \cap B_S = \emptyset$, so $E_{\mathrm{force}}$ again fails. Hence $E_{\mathrm{force}}$ is disjoint from $\{d \in N^+_H[Q]\}$, giving $r+g \le 1 - \Pr_{\mu_H}[d \in N^+_H[Q]] \le \frac{1}{2}$.
- Therefore $\delta = 1 - p_k - (r+g) \ge \frac{1}{2} - (r+g) \ge 0$. Set $\theta = 0$ if $\delta = 0$, else $\theta = \frac{1/2 - (r+g)}{\delta} \in [0,1]$. Then:
  - $\Pr[k \in Q'] = (r+g) + \theta\delta = \frac{1}{2}$, and $\Pr[k \in N^+_D[Q']] = p_k + \frac{1}{2} \ge \frac{1}{2}$.
  - For every $s \in S$: $\Pr[s \in Q'] = (1-\theta)\delta = \frac{1}{2} - p_k \le \frac{1}{2}$, and $\Pr[s \in N^+_D[Q']] = \Pr[k \in Q'] + \Pr[s \in Q'] = 1 - p_k \ge \frac{1}{2}$.
  - For every $v \in V(H)$: $Q' \cap V(H) = Q$, preserving $\mathrm{JSS}(H)$. $\square$

Verified on 120/120 strict (non-Thm-3.2, having $|A_k| \ge 2$ or $B_S \ne \emptyset$) exact `Fraction` lifts in `verify_all.py`.

---

### 3.3 C++17 Benchmark on Oriented SC $\Delta^+ \le 3$ and $\Delta^- \le 3$ (`screen_target3.cpp`)

Random oriented strongly connected digraphs ($N = 2000$ per $n$, built from a random Hamiltonian cycle plus random oriented arcs respecting the degree cap):

#### Oriented SC $\Delta^+ \le 3$
| $n$ | Thm 3.1 | **Thm 3.1+** | Thm 3.2 | **Thm 3.3** | Pair-5050 | Modular | **Combined** | Escapers (/2000) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 80.2% | **92.2%** (+12.0pp) | 0.0% | 2.3% | 86.5% | 3.5% | **98.1%** | 38 |
| 8 | 81.0% | **89.8%** (+8.8pp) | 0.0% | 0.9% | 80.5% | 1.4% | **97.4%** | 52 |
| 9 | 77.2% | **87.2%** (+10.0pp) | 0.0% | 0.7% | 61.7% | 0.5% | **95.0%** | 100 |
| 10 | 71.3% | **81.1%** (+9.8pp) | 0.0% | 0.2% | 40.9% | 0.4% | **90.2%** | 195 |
| 11 | 67.2% | **75.8%** (+8.6pp) | 0.0% | 0.2% | 19.8% | 0.3% | **82.3%** | 354 |
| 12 | 61.8% | **69.4%** (+7.6pp) | 0.0% | 0.2% | 11.5% | 0.1% | **73.2%** | 535 |

#### Oriented SC $\Delta^- \le 3$
| $n$ | Thm 3.1 | **Thm 3.1+** | Thm 3.2 | **Thm 3.3** | Pair-5050 | Modular | **Combined** | Escapers (/2000) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 82.3% | **93.5%** (+11.2pp) | 0.0% | 1.4% | 91.1% | 3.3% | **98.7%** | 27 |
| 8 | 80.7% | **91.0%** (+10.3pp) | 0.0% | 1.0% | 83.4% | 1.4% | **97.7%** | 47 |
| 9 | 75.1% | **86.7%** (+11.6pp) | 0.0% | 0.8% | 67.5% | 0.6% | **95.5%** | 91 |
| 10 | 73.0% | **79.3%** (+6.3pp) | 0.0% | 0.2% | 54.4% | 0.4% | **90.8%** | 184 |
| 11 | 71.8% | **78.2%** (+6.4pp) | 0.0% | 0.4% | 32.8% | 0.3% | **86.0%** | 280 |
| 12 | 70.0% | **74.4%** (+4.4pp) | 0.0% | 0.1% | 16.6% | 0.2% | **78.3%** | 434 |

**Sample $n=8$ Escapers (prime, non-Pair-5050, non-Thm-3.1+, non-Thm-3.3):**
- $\Delta^+ \le 3$: `0->{7} 1->{2} 2->{0,3} 3->{6} 4->{0,1,3} 5->{0,4} 6->{1,5} 7->{1,3}`
- $\Delta^- \le 3$: `0->{1,4,7} 1->{4,7} 2->{0,1,4} 3->{2} 4->{5} 5->{0,3,7} 6->{3} 7->{3,6}`

Note that Thm 3.2 has $0.0\%$ hits on strongly connected digraphs because an SC digraph cannot have a vertex $s$ with $N^-(s) = \{k\}$ and $N^+(s) \subseteq \{a\} = N^-(k)$ unless $k \to s \to a \to k$ is an isolated 3-cycle ear with no other outgoing arcs from $k$ or $s$, whereas Thm 3.3 immediately gains positive hits ($0.1\%$–$2.3\%$) on SC digraphs by allowing $B_S \ne \emptyset$ and $|A_k| \ge 2$.

---

## Verification

Run the exact integer / `fractions.Fraction` verifier:
```bash
python3 scratch/sqk-lane-audit-l204-half-blocker-and-k4-jss-seal/verify_all.py
```
Expected exit code: `0`, reporting all 3 suites (8 checks) passing.
