# SQK Lane 209 — Independent Audit of Lane 206, Cracking the $\Delta^{\pm} \le 3$ $\mathrm{JSS}$ Frontier, and Refuting Universal Upgraded Theorem 2.1'

## Executive Summary

All results below are proved from first principles and verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (3/3 suites, 8/8 checks PASS, exit 0), alongside C++17 benchmarks (`screen_d3_frontier.cpp`, `screen_d3_v2.cpp`, $N = 2000$ per size). No tracked repository or Lean files were modified.

| Target | Result / Theorem | Verdict | Exact Verification |
|---|---|---|---|
| **1.1** | L206 Thm 3.1+ (Relaxed-2-Reach HB Lift) | **100% AIRTIGHT** | 160/160 strict non-Thm-3.1 exact `Fraction` lifts (digons, sinks, non-SC, $\lvert K \rvert \ge 2$); $C_5 + k$ sharpness |
| **1.2** | L206 Thm 3.3 (HB Serial-Star Lift) | **AIRTIGHT w/ sharp $c_S = a^* \in A_k$ catch** | 120/120 strict $B_S \ne \emptyset$ exact `Fraction` lifts; 7v `W_SerialStar_SepHB` proves $c_S \notin A_k$ fails ($\Pr[k \in Q'] = 1$) |
| **1.3** | L206 Upgraded Thm 2.1' & Prop 2.2 | **100% AIRTIGHT** | `D14` (56 QKs, 0 disjK, 0 SP) & SC `D15_3blocked` (56 QKs, 0 disjK, 0 SP; `max_inc=1/2, min_cov=19/28`) |
| **2.1** | **NEW Thm 2.1** (Unified `HB+` & `Any-v / Pair-v` Lift) | **PROVED (Unconditional)** | 150/150 strict non-L206 exact `Fraction` lifts; ori SC $\Delta^+ \le 3$ $n=12$: `3.1+` 62.0% $\to$ `K1+K2` **87.0%** (+25.0pp) |
| **2.2** | **NEW Thm 2.2** (Half-Blocker Partial-Drop $(A_1, A_2)$) | **PROVED (Unconditional)** | 50/50 strict non-L205 ($\lvert M_i(a) \rvert \ge 2$) exact `Fraction` lifts |
| **3.1** | Refutation of Universal Upgraded Thm 2.1' | **REFUTED (Explicit SC Witnesses)** | `D18_C3_Tour` (minimal bases) & **`D64_Escape_All`** (SC, 254 QKs, 0 disjK, 0 SP; **0/54,949** leaf-base triples seal it!) |
| **3.2** | **NEW Thm 3.1** (Sub-Residual Thm 2.1'' Closure) | **PROVED (Unconditional)** | Seals `D64_Escape_All` (`max_inc=1/2, min_cov=49/76`) + 40/40 adversarial non-tournament-adj lifts |

---

## Target 1: Independent Audit of Lane 206 (`sc_d3f19308ee561531307becad9cd5b5eb67b5e9b2c5b6caaaecf7a87fb57db789`)

### 1.1 Audit of Theorem 3.1+ (Relaxed-2-Reach Half-Blocker Independent-Set $\mathrm{JSS}$ Lift)

**Statement.** Let $D$ be a finite loopless source-free digraph (digons, sinks, and non-SC components allowed) and $K \subseteq V(D)$ a nonempty independent set with $H = D - K$ source-free. For each $k \in K$, set $A_k = N^-_D(k) \subseteq V(H)$ (nonempty) and $B_k = N^+_D(k) \setminus A_k \subseteq V(H)$. Suppose $\mathrm{JSS}(H)$ holds, and for every $k \in K$:
1. *(Half-Blocker)* Either $\lvert B_k \rvert \le 1$, or there exists $c_k \in V(H)$ such that $U_k := N^-_H[c_k] \setminus A_k$ is disjoint from and completely adjacent in $H$ to $B_k$.
2. *(Relaxed-2-Reach)* For every $b \in B_k \setminus N^-_H(A_k)$, there exists $a \in A_k$ such that $b \notin N^{--}_H(a)$ and $N^{--}_H(a) \setminus N^-_H[a] \subseteq N_H[b]$.

Then $\mathrm{JSS}(D)$ holds.

**Audit & Proof.** Let $\nu$ be a $\mathrm{JSS}$ distribution on $\mathcal{QK}(H)$. For each $k \in K$, partition $\mathcal{QK}(H)$ into:
- $E_{\mathrm{in}}(k) = \{A_k \cap Q \ne \emptyset\}$ (prob $r_k$),
- $E_{\mathrm{block}}(k) = \{A_k \cap Q = \emptyset,\; B_k \cap Q \ne \emptyset\}$ (prob $s_k$),
- $E_{\mathrm{free,unr}}(k) = \{(A_k \cup B_k) \cap Q = \emptyset,\; A_k \cap N^+_H(Q) = \emptyset\}$ (prob $q_{\mathrm{unr}}$),
- $E_{\mathrm{free,2r}}(k) = \{(A_k \cup B_k) \cap Q = \emptyset,\; A_k \cap N^+_H(Q) \ne \emptyset\}$ (prob $q_{\mathrm{2r}}$).

1. *Half-Blocker bound ($s_k \le 1/2$):* If $B_k = \emptyset$ then $s_k = 0$; if $B_k = \{b\}$ then $s_k \le \Pr_\nu[b \in Q] \le 1/2$. Otherwise, if $Q \in E_{\mathrm{block}}(k)$ and $c_k \in N^+_H[Q]$, then some $u \in N^-_H[c_k] \cap Q$ must lie in $U_k$ (since $A_k \cap Q = \emptyset$) and some $b \in B_k \cap Q$, contradicting independence of $Q$ since $U_k \cap B_k = \emptyset$ and $U_k$ is complete to $B_k$. Hence $s_k \le 1 - \Pr_\nu[c_k \in N^+_H[Q]] \le 1/2$.
2. *2-Reach on $E_{\mathrm{block}}(k)$:* Pick $b \in B_k \cap Q$. If $b \in N^-_H(A_k)$, then $b \to a \to k$ 2-reaches $k$. Otherwise let $a \in A_k$ be the witness from (2). Since $Q \in \mathcal{QK}(H)$, $Q$ reaches $a$ in $\le 2$ steps in $H$. We have $a \notin Q$ (as $A_k \cap Q = \emptyset$). Any $x \in N^{--}_H(a) \setminus N^-_H[a]$ lies in $N_H[b]$; since $b \notin N^{--}_H(a)$, $x \ne b$, so $x$ is adjacent to $b \in Q$ in $H$ and cannot lie in the independent set $Q$. Thus $Q \cap N^-_H(a) \ne \emptyset$, so $q \to a \to k$ 2-reaches $k$.
3. *Inclusion & 1-coverage via coupled coin:* For any $a \in A_k$, $E_{\mathrm{free,unr}}(k) \subseteq \{a \notin N^+_H[Q]\}$, so $q_{\mathrm{unr}} \le 1/2$. Set $\theta_k = 0$ if $q_{\mathrm{2r}} = 0$ else $\min(1, (1/2 - q_{\mathrm{unr}}) / q_{\mathrm{2r}}) \in [0, 1]$. Sampling $Q \sim \nu$ and $U \sim \mathrm{Unif}[0, 1]$ independently and setting $Q' = Q \cup \{k \in K : Q \in E_{\mathrm{free,unr}}(k) \text{ or } (Q \in E_{\mathrm{free,2r}}(k) \land U < \theta_k)\}$ yields an independent QK of $D$ on every sample point (since $K$ is independent), preserves $\Pr[v \in Q'] \le 1/2$ and $\Pr[v \in N^+_D[Q']] \ge 1/2$ for all $v \in V(H)$, and gives $\Pr[k \in Q'] = \min(q_{\mathrm{unr}} + q_{\mathrm{2r}}, 1/2) \le 1/2$ and $\Pr[k \in N^+_D[Q']] = r_k + \min(q_{\mathrm{unr}} + q_{\mathrm{2r}}, 1/2) \ge \min(1 - s_k, 1/2) = 1/2$.

**Edge cases & Sharpness.** Digons ($k \leftrightarrow a$ puts $a \in A_k \setminus B_k$; digons $a \leftrightarrow b$ put $b \in N^-_H(A_k)$; digons in $H$ only strengthen $N_H[b]$), sinks in $H$, non-SC bases, and $\lvert K \rvert \ge 2$ all hold without modification. Sharpness of $b \notin N^{--}_H(a)$ is witnessed by $H = C_5$ ($0 \to 1 \to 2 \to 3 \to 4 \to 0$) with $A_k = \{0\}$, $B_k = \{3\}$: $N^{--}_H(0) \setminus N^-_H[0] = \{3\} \subseteq N_H[3]$, yet $Q = \{3, 1\} \in \mathcal{QK}(C_5)$ fails to 2-reach $k$.

**Verdict:** **100% AIRTIGHT** (160/160 strict non-Thm-3.1 exact `Fraction` lifts PASS).

### 1.2 Audit of Theorem 3.3 (Half-Blocker Serial-Star $\mathrm{JSS}$ Lift) & Sharp Separate-HB Catch

**Setup.** Let $k \in V(D)$ be such that $D - k$ is not source-free, let $S_k = \{s \in V(D) \setminus \{k\} : N^-_D(s) = \{k\}\} \ne \emptyset$, and let $H = D - (\{k\} \cup S_k)$ be source-free (if $H = \emptyset$, $\frac{1}{2}\delta_{\{k\}} + \frac{1}{2}\delta_{S_k}$ is an immediate $\mathrm{JSS}$). Set $A_k = N^-_D(k) \cap V(H)$, $B_k = (N^+_D(k) \cap V(H)) \setminus A_k$, and $B_S = N^+_D(S_k) \cap V(H)$.

**Sharp Audit Catch (`W_SerialStar_SepHB`, $n = 7$).** If $S_k \cap N^-_D(k) = \emptyset$ (e.g., oriented $D$) and one only requires $B_S$ to have an *arbitrary* half-blocker $c_S \in V(H)$ (not necessarily $c_S \in A_k$), the lift **FAILS**: take $H = C_4 \cup \{4\}$ with $0 \to 1 \to 2 \to 3 \to 0$, $0 \to 4 \to 3$, and $\mathrm{JSS}(H)$ distribution $\nu = \frac{1}{2}\delta_{\{0,2\}} + \frac{1}{2}\delta_{\{1,3\}}$. Attach $4 \to k \to s \to 0$ ($A_k = \{4\}$, $B_k = \emptyset$, $B_S = \{0\}$, which is trivially half-blocked by $c_S = 1 \notin A_k$). On $Q_1 = \{0, 2\}$, $0 \in B_S \cap Q_1$ forbids adding $s$, forcing $k \in Q'$; on $Q_2 = \{1, 3\}$, $4 \notin N^+_H[Q_2]$ means $Q_2$ does not 2-reach $k$, again forcing $k \in Q'$. Thus $\Pr[k \in Q'] = 1 > 1/2$ for every lift of $\nu$!

**Airtight Hypotheses & Proof.** Assume $\mathrm{JSS}(H)$ holds, and:
1. If $B_k \ne \emptyset$: $B_k$ has a half-blocker $c_k \in V(H)$ (avoiding $A_k$), $B_S \setminus A_k$ is disjoint from and completely adjacent in $H$ to $B_k$, and if $S_k \cap N^-_D(k) = \emptyset$ then $B_k$ satisfies Relaxed-2-Reach to $A_k$ in $H$.
2. Either $B_S = \emptyset$, OR ($S_k \cap N^-_D(k) \ne \emptyset$ and $B_S$ has any half-blocker in $H$), OR there exists $a^* \in A_k$ such that $N^-_H[a^*]$ is disjoint from and completely adjacent in $H$ to $B_S$.

*Proof.* Define $E_1 := \{a^* \in N^+_H[Q]\}$ (in the $a^* \in A_k$ case) or $E_1 := \{B_S \cap Q = \emptyset\}$ (in the digon-$S_k$ / $B_S = \emptyset$ case), and $E_0 = \Omega \setminus E_1$. By (2), $\Pr_\nu[E_0] \le 1/2$ and on $E_1$ we always have $B_S \cap Q = \emptyset$ AND $Q \cup S_k$ 2-reaches $k$. Partition $\mathcal{QK}(H)$ into $E_{\mathrm{block}}(k)$ (prob $s_k \le 1/2$: add $S_k$), $E_{\mathrm{free}}(k) \cap E_0$ (prob $q_0 \le 1/2$: add $k$), $E_{\mathrm{free}}(k) \cap E_1$ (prob $q_1$: add $k$ w.p. $\theta$ and $S_k$ w.p. $1 - \theta$), $E_{\mathrm{in}}(k) \cap E_0$ (prob $r_0 \le 1/2$: add $\emptyset$), and $E_{\mathrm{in}}(k) \cap E_1$ (prob $r_1$: add $S_k$ w.p. $\phi$ and $\emptyset$ w.p. $1 - \phi$). Set $\theta = 0$ if $q_1 = 0$ else $\min(1, (1/2 - q_0)/q_1) \in [0, 1]$.
- If $q_0 + q_1 \ge 1/2$, then $p_k = 1/2$; set $\phi = 0$. Then $p_S = s_k + (1 - \theta)q_1 = s_k + q_0 + q_1 - 1/2 = 1/2 - r_k \le 1/2$, and $p_k + p_S \ge 1/2$.
- If $q_0 + q_1 < 1/2$, then $\theta = 1$ (if $q_1 > 0$) and $p_k = q_0 + q_1 < 1/2$, while $r_k + p_k = 1 - s_k \ge 1/2$. Set $\phi = 0$ if $r_1 = 0$ else $\max(0, (1/2 - q_0 - q_1 - s_k)/r_1)$. Since $q_0 + q_1 + s_k + r_1 = 1 - r_0 \ge 1/2$, we have $\phi \in [0, 1]$, $p_k + p_S \ge 1/2$, and $p_S = s_k + \phi r_1 \le \max(s_k, 1/2 - q_0 - q_1) \le 1/2$.
Since $\{s \in N^+_D[Q']\} = \{k \in Q'\} \sqcup \{s \in Q'\}$, every $s \in S_k$ has inclusion $p_S \le 1/2$ and 1-coverage $p_k + p_S \ge 1/2$. $\square$

**Verdict:** **AIRTIGHT** under the sharp condition $c_S = a^* \in A_k$ (or digon $s \to k$) — 120/120 strict $B_S \ne \emptyset$ exact `Fraction` lifts PASS.

### 1.3 Audit of Upgraded Theorem 2.1' & Proposition 2.2

- **Repaired 2-Reach Condition:** Because Lemma 2.0 (Source-Peeling Relaxed-$\mathrm{JSS}$) produces independent sets $R_j \subseteq F_j$ that are not necessarily QKs of $F_j$ when $F_j$ has sources, requiring **every leaf base $B_j$ to 2-reach all of $V(D)$** ($B_j \in \mathcal{QK}(D)$) guarantees $B_j \cup R_j \in \mathcal{QK}(D)$ for every $R_j \in \mathrm{supp}(\rho_j)$.
- **Residual Half-Blocker Credit:** If $p \in V(D) \setminus (K \cup N^+_D[B_j] \cup F_j)$ has $x \in F_j$ with $N^-_{F_j}[x] \subseteq N^-_D(p)$, then $\{x \in N^+_{F_j}[R_j]\} \subseteq \{p \in N^+_D(R_j)\}$, giving $c_j(p) = \Pr_{\rho_j}[p \in N^+_D[B_j \cup R_j]] \ge \Pr_{\rho_j}[x \in N^+_{F_j}[R_j]] \ge 1/2$.
- **Proposition 2.2 (Complete-Adjacency Duality):** If $p \notin F_j$ is adjacent to every $x \in F_j$, then either $\exists x \in F_j$ with $N^-_{F_j}[x] \subseteq N^-_D(p)$ (credit $1/2$), or every $x \in F_j$ has either $p \to x$ or $\exists y \in N^-_{F_j}(x)$ with $p \to y \to x$, so $p$ 2-reaches all of $F_j$.
- **Reconstructed Witnesses:** `D14` ($K_4 + C_3 + P_7$: 56 QKs, 0 disjK, 0 SP) and strongly connected `D15_3blocked` ($D_{14} + p_{14}$ with $0 \to 14 \to \{4,5,6\}$ and $P_7 \to 14$: SC, 56 QKs, 0 disjK, 0 SP) are both verified and sealed by Upgraded Thm 2.1' in exact `Fraction` arithmetic (`max_inc = 1/2`, `min_cov = 19/28`).

---

## Target 2: Cracking the Remaining $\Delta^+ \le 3$ and $\Delta^- \le 3$ $\mathrm{JSS}$ Frontier

### 2.1 Escaper Anatomy ($N = 2000$ Random Oriented SC Digraphs per Size)

In `screen_d3_frontier.cpp`, across 2,000 random oriented SC digraphs for each $n \in \{10, 11, 12\}$ and $\Delta^+ \le 3$ / $\Delta^- \le 3$, **100% of escapers** (`no_sf_del = 0`) still have a vertex $k$ with $D - k$ source-free, and both failure modes (`2r_ok_no_hb` and `hb_ok_no_2r`) occur simultaneously on 65%–85% of escapers (e.g., at $n=12$, $\Delta^+ \le 3$: 729 base escapers, `no_sf_del=0`, `2r_ok_no_hb=621`, `hb_ok_no_2r=499`, avg $\delta^+ = 2.2$, $\delta^- = 1.2$, avg $C_3 = 8.5$).

### 2.2 New Theorem 2.1 (Unified QK-Incompatibility Half-Blocker & Universal 2-Reach Obstruction Independent-Set $\mathrm{JSS}$ Lift)

Let $D$ be a finite loopless source-free digraph and $K \subseteq V(D)$ a nonempty independent set with $H = D - K$ source-free. For $x \in V(H)$, write $N_H[x] = \{x\} \cup N^-_H(x) \cup N^+_H(x)$, $R^+_2(x) = \{x\} \cup N^+_H(x) \cup N^{++}_H(x)$, and $R^-_2(x) = \{x\} \cup N^-_H(x) \cup N^{--}_H(x)$.

**Definition (QK-Incompatibility avoiding $A_k$).** Two vertices $b, u \in V(H)$ are *QK-incompatible in $H$ avoiding $A_k$* if either $u \in N_H[b]$, or there exists $w \in V(H) \setminus (R^+_2(b) \cup R^+_2(u))$ with $R^-_2(w) \subseteq A_k \cup N_H[b] \cup N_H[u]$.

**Theorem 2.1.** Assume $\mathrm{JSS}(H)$ holds, and for every $k \in K$ (with $A_k = N^-_D(k)$, $B_k = N^+_D(k) \setminus A_k$):
1. *(QK-Incompatibility Half-Blocker, `HB+`)* Either $\lvert B_k \rvert \le 1$, or there exists $c_k \in V(H)$ such that $U_k := N^-_H[c_k] \setminus A_k$ is disjoint from $B_k$ and every $(b, u) \in B_k \times U_k$ is QK-incompatible in $H$ avoiding $A_k$.
2. *(Universal 2-Reach Obstruction, `Any-v / Pair-v`)* For every $b \in B_k \setminus N^-_H(A_k)$, setting $F_b := V(H) \setminus (A_k \cup N^-_H(A_k) \cup N_H[b])$ and $R_2(v) := R^-_2(v) \cap F_b$, either:
   - **(2a, `Any-v`)** $\exists v \in V(H) \setminus R^+_2(b)$ with $R_2(v) = \emptyset$ (specializing to $v = a \in A_k$ gives $A_k$-Free Relaxed-2-Reach `3.1++`: $N^{--}_H(a) \setminus (A_k \cup N^-_H(A_k)) \subseteq N_H[b]$), OR
   - **(2b, `Pair-v`)** $\exists v_1, v_2 \in V(H) \setminus R^+_2(b)$ such that $R_2(v_1)$ and $R_2(v_2)$ are disjoint and completely adjacent in $H$.

Then $\mathrm{JSS}(D)$ holds.

**Proof.** Identical to Theorem 3.1+ once we verify the two claims:
- *(From 1)* If $Q \in E_{\mathrm{block}}(k)$ and $c_k \in N^+_H[Q]$, pick $b \in B_k \cap Q$ and $u \in U_k \cap Q$ ($u \ne b$). Since $Q$ is independent, $u \notin N_H[b]$, so $\exists w \notin R^+_2(b) \cup R^+_2(u)$ with $R^-_2(w) \subseteq A_k \cup N_H[b] \cup N_H[u]$. Since $A_k \cap Q = \emptyset$ and $Q$ is independent with $b, u \in Q$, we get $Q \cap R^-_2(w) \subseteq \{b, u\}$; since $b, u \notin R^-_2(w)$, $Q$ fails to 2-reach $w$ in $H$, contradiction. Thus $s_k \le 1 - \Pr_\nu[c_k \in N^+_H[Q]] \le 1/2$.
- *(From 2)* Suppose $Q \in E_{\mathrm{block}}(k)$ has $b \in B_k \cap Q$ and $Q \cap N^-_H(A_k) = \emptyset$. Then $Q \subseteq \{b\} \cup F_b$. Under (2a), $Q \cap R^-_2(v) = \emptyset$, contradicting $Q \in \mathcal{QK}(H)$. Under (2b), $Q$ must hit both $R_2(v_1)$ and $R_2(v_2)$, contradicting independence of $Q$. Hence $Q \cap N^-_H(A_k) \ne \emptyset$, so $Q$ 2-reaches $k$. $\square$

### 2.3 New Theorem 2.2 (Half-Blocker Generalized Partial-Drop $(A_1, A_2)$ $\mathrm{JSS}$ Lift)

Let $A_1, A_2 \subseteq V(D)$ be disjoint nonempty independent sets with $A_2 \subseteq N^+_D(A_1)$ and $A_1 \subseteq N^+_D(A_2)$, such that $D_i = D - N^+_D[A_i]$ is source-free (or empty) and $\mathrm{JSS}(D_i)$ holds for $i = 1, 2$. If for every $i \in \{1, 2\}$ and every $a \in A_i$, the set $M_i(a) := N^-_D(a) \cap V(D_i)$ satisfies the `HB+` half-blocker condition in $D_i$ (avoiding $\emptyset$, automatic when $\lvert M_i(a) \rvert \le 1$), then $\mathrm{JSS}(D)$ holds via the 50/50 partial-drop mixture $Q'_i = Q_i \cup \{a \in A_i : M_i(a) \cap Q_i = \emptyset\}$.

*Proof.* Every $Q'_i$ is an independent QK of $D$ (dropped $a \in A_i$ are 1-reached by $Q_i$, so $N^+_D(a)$ is 2-reached). By `HB+`, $\Pr[a \in Q'_i] = 1 - \Pr[M_i(a) \cap Q_i \ne \emptyset] \ge 1/2$, so every $x \in N^+_D(a)$ gets 1-coverage $\ge 1/2$ in branch $i$ and $\ge 1/2$ in branch $3-i$ (and inclusion $\le 1/4$ if $x \notin A_{3-i}$, or $\le 1/2$ if $x \in A_{3-i}$). $\square$

### 2.4 Frontier Hit-Rate Benchmarks (`screen_d3_frontier.cpp` & `screen_d3_v2.cpp`, $N = 2000$)

| Class | $n$ | L206 `3.1+` | L206 Base All | `3.1++` ($A_k$-Free) | `Any-v` | `Pair-v` | `HB+PairV` ($\lvert K \rvert=1$) | **New Thm 2.1 (`K1+K2`)** | Gain vs `3.1+` |
|---|---|---|---|---|---|---|---|---|---|
| Ori SC $\Delta^+ \le 3$ | 10 | 78.2% | 79.2% | 87.3% | 88.5% | 88.8% | 89.7% | **90.2%** | **+12.0pp** |
| Ori SC $\Delta^+ \le 3$ | 11 | 70.0% | 71.5% | 82.2% | 84.3% | 85.0% | 87.8% | **88.5%** | **+18.5pp** |
| Ori SC $\Delta^+ \le 3$ | 12 | 62.0% | 63.5% | 79.9% | 82.2% | 82.5% | 86.0% | **87.0%** | **+25.0pp** |
| Ori SC $\Delta^- \le 3$ | 10 | 75.6% | 76.2% | 85.2% | 87.3% | 87.5% | 88.3% | **89.2%** | **+13.6pp** |
| Ori SC $\Delta^- \le 3$ | 11 | 70.8% | 71.5% | 81.4% | 83.6% | 84.1% | 85.5% | **86.9%** | **+16.1pp** |
| Ori SC $\Delta^- \le 3$ | 12 | 69.0% | 69.8% | 80.5% | 82.8% | 83.5% | 84.6% | **85.7%** | **+16.7pp** |

---

## Target 3: Refuting Universal Upgraded Theorem 2.1' & Proving Sub-Residual Theorem 2.1''

### 3.1 Explicit Refutation of Universal Upgraded Theorem 2.1' (`D18_C3_Tour` & `D64_Escape_All`)

We answer Target 3 in the **affirmative**: there exists an explicit, strongly connected, $\lvert K \rvert = 4$, 0-disj-$K$, 0-Strong-$P$ digraph that **escapes Upgraded Theorem 2.1' over ALL 4 roots and ALL valid leaf-base triples** (both minimal and extended!).

1. **Warmup (`D18_C3_Tour`, $n = 18$, SC, 74 QKs, 0 disjK, 0 SP):** Take $D_{14}$ ($K = \{0,1,2,3\}$, $C_3 = \{4,5,6\}$, $P_7 = \{7..13\}$), add a 3-cycle $T = \{14, 15, 16\}$ in $P_0$ with $14 \to 10$, $15 \to 12$, $16 \to 13$ and all other arcs from $P_7$ to $T$ (making $F = P_7 \cup T$ a 10-tournament), and add $p = 17 \in P_0$ with $17 \to \{4,5,6\}$, $17 \to 7$, $\{8..13\} \to 17$, and $17$ non-adjacent to $T$. On the minimal leaf bases $B_1 = \{1, 5\}$, $B_2 = \{2, 6\}$, $B_3 = \{3, 4\}$, vertex $17$ has 3 non-neighbors $T \subseteq F_j$ and **zero** single-vertex residual half-blockers in $F_j$ (every $x \in \{7,8,9,11\}$ has $7 \in N^-_F[x]$, and $10, 12, 13$ have $14, 15, 16 \in N^-_F[x]$). However, extending one base to $\{3, 4, 13\}$ still covers $17$.

2. **Full Refutation (`D64_Escape_All`, $n = 64$, SC, 254 QKs, 0 disjK, 0 SP):** Replace $P_7$ by the Paley tournament $P_{19}$ (which has domination number $\gamma(P_{19}) \ge 4$!), and set:
   - $K = \{0, 1, 2, 3\}$, $A = \{4, 5, 6\}$ ($C_3$ with $a_{0j} \to 0$, $j \leftrightarrow a_{0j}$),
   - $P_{19} = \{7..25\}$ and $P_{19}' = \{26..44\}$ (both copies of $P_{19}$ in $P_0$, with $26+x \to 7+x$ and $7+y \to 26+x$ for $y \ne x$, forming a 38-tournament $F$),
   - $B_{19} = \{45..63\}$ (19 blocked vertices in $P_0$, oriented as $P_{19}$ aligned with $7..25$, with $p_i \to \{4,5,6\}$, $p_i \to 7+i$, $7+j \to p_i$ for $j \ne i$, and $p_i$ non-adjacent to $P_{19}'$).
   - **Why `disjK = 0` and `SP = 0`:** Because $B_{19}$ is aligned with $P_{19}$, $p_i$ reaches only $\{i\} \cup (i + QR_{19})$ in $\le 2$ steps in $P_{19}$, missing all 9 vertices of $M_i = i + NQR_{19}$; and no single $t \in P_{19}'$ has $M_i \subseteq N^+_{P_{19}'}[t]$. Since $\alpha(A) = \alpha(F) = \alpha(B_{19}) = 1$, exact enumeration confirms **254 QKs, 0 disjK, 0 SP**.
   - **Why `D64_Escape_All` escapes Upgraded Thm 2.1' across ALL 54,949 valid leaf-base triples:** Every $p_i \in B_{19}$ has **zero** single-vertex residual half-blockers in $F$ (for $x = 7+i$, $x \notin N^-(p_i)$; for $x = 7+j$ with $j \ne i$, $26+j \in N^-_F[x] \setminus N^-(p_i)$). Moreover, no single $x \in F$ covers all 19 vertices of $B_{19}$, so any sealing triple must extend at least two leaf bases by vertices $x_1, x_2 \in F$ (or all three by $x_1, x_2, x_3 \in F$). Because $\gamma(P_{19}) \ge 4$, any 2 or 3 vertices in the tournament $F$ leave some $y \in P_{19}$ uncovered and blocked in all extended branches (getting total credit $\le 1/2 < 1$). Exhaustive check in `verify_all.py` confirms **0 / 54,949** leaf-base triples seal `D64_Escape_All`.

### 3.2 New Theorem 3.1 (Sub-Residual / Distributional Quarter-Kernel + 3-Leaf Closure — Theorem 2.1'')

**Theorem 3.1 (Sub-Residual Theorem 2.1'').** Let $D$ be a finite source-free digraph with a 1-reaching kernel $K = \{k_0, k_1, k_2, k_3\}$ and pairwise-disjoint leaf QKs $B_j \in \mathcal{QK}(D)$ ($B_j \cap K = \{k_j\}$ for $j \in \{1, 2, 3\}$) with residuals $F_j = V(D) \setminus (K \cup N_D[B_j])$. Suppose for each $j \in \{1, 2, 3\}$ there exists a subdigraph $S_j \subseteq F_j$ and a Relaxed-$\mathrm{JSS}$ distribution $\rho_j$ on independent sets of $S_j$ (so $\Pr_{\rho_j}[x \in R_j] \le 1/2$ and $\Pr_{\rho_j}[x \in N^+_{S_j}[R_j]] \ge 1/2$ for all $x \in S_j$) such that, defining the *distributional coverage credit*

```math
c_j^{\mathrm{dist}}(v) := \Pr_{R_j \sim \rho_j}\!\left[v \in N^+_D[B_j \cup R_j]\right],
```

every $v \in V(D)$ satisfies $\sum_{j=1}^3 c_j^{\mathrm{dist}}(v) \ge 1$. Then $\mu = \frac{1}{4}\delta_K + \frac{1}{4}\sum_{j=1}^3 \mu_j$ (where $\mu_j$ samples $B_j \cup R_j$, $R_j \sim \rho_j$) is an exact $\mathrm{JSS}$ distribution on $D$.

**Proof.** Since $B_j \in \mathcal{QK}(D)$ and $R_j \subseteq S_j \subseteq F_j$ is independent and non-adjacent to $B_j$, every $B_j \cup R_j$ is an independent QK of $D$. Inclusion: $\Pr_\mu[k_0 \in Q] = 1/4$, $\Pr_\mu[k_j \in Q] = 1/2$, and for $v \notin K$, $v$ lies in at most one $B_j$ (disjointness) and in each remaining branch has prob $\le 1/2$ (if $v \in S_j$) or $0$, so $\Pr_\mu[v \in Q] \le \frac{1}{4}(1 + 1/2 + 1/2) = 1/2$. Coverage: $\Pr_\mu[v \in N^+_D[Q]] = \frac{1}{4}(1 + \sum_{j=1}^3 c_j^{\mathrm{dist}}(v)) \ge 1/2$. $\square$

**Application to `D64_Escape_All`:** Taking $S_j = P_{19} \subsetneq F_j = P_{19} \cup P_{19}'$ and $\rho_j = \mathrm{Unif}(P_{19})$ gives $c_j^{\mathrm{dist}}(x) = 10/19 > 1/2$ on $P_{19}$ and $c_j^{\mathrm{dist}}(v) = 18/19 > 1/2$ on BOTH $P_{19}'$ and $B_{19}$, sealing `D64_Escape_All` with exact `Fraction` bounds `max_inc = 1/2`, `min_cov = 49/76 > 1/2`.
