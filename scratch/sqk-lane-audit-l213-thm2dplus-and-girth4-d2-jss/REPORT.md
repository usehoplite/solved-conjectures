# SQK Lane 215 Report: Independent Audit of Lane 213 (`Thm 2.D+`, `(P3)` Guard, `Thm 3.1`), Two New Unconditional Sparse/$d^\pm=1$ JSS Reductions, and Exhaustive $\Delta^+ \le 2$ Strong $P$ Census

## Executive Summary

1. **Target 1 — Independent Audit of Lane 213 (`sc_95a962b896ea7227e9f9803984789f28c59853fe0f72ab06910de609aeaff5d0` / `thr_a3c10d086993404d9a7588512bcde314`): BOTH AIRTIGHT (with explicit guards confirmed sharp).**
   - **Theorem 2.D+ (`Iterative-Peeling k-Branch HB+ Partial-Drop JSS Lift`):** Independently re-derived from first principles across all edge cases (dropped $a \in A_i$ vs. iteratively peeled $S_i$, non-uniform $\lambda_i$, digons, sinks, non-SC $D_i$, empty $D_i$). Verified constructively in exact `fractions.Fraction` arithmetic on **75/75** strict $(|M_i(a)| \ge 2, k \ge 3)$ lifts (`non_unif=37, S_nonempty=67, digon=30, Di_sink=28, Di_non_sc=28, Di_empty=66`).
   - **Sharp Edge-Case Guards:** Confirmed both guards by explicit minimal counterexamples:
     1. Dropping $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$ fails on a 5-vertex digraph (`(0,1),(1,2),(2,3),(3,4),(4,3),(3,0)`): dropping $a=0$ when $Q_i=\{3\}$ leaves peeled vertex $s=2$ at distance $3$.
     2. The `(P3)` `L206 3.1+` guard fails when $M_k = \emptyset$: on $H = C_3$ with $A_k = \{1, 2\}$ and $M_k = \emptyset$, $N^-_H(2) = \{1\} \subseteq A_k \cup M_k$ holds, yet $Q = \{0\} \in \mathcal{QK}(C_3)$ misses $A_k$.
   - **Theorem 3.1 (`Common-Blocker 3-Cycle Elimination`):** Independently re-derived via the exact optional-addition coin-flip $\theta \in [0, 1]$ on $E_{\mathrm{opt}} = \{Q \cap (A_k \cup B_k) = \emptyset \land Q \cap N^-_H(A_k) \neq \emptyset\}$. Verified on a purely oriented SC non-modular infinite chain ($n = 6 \dots 10$ with $|B_k| = 2, c_k = 3$; plus $n = 5$ with $|B_k| = 1$, noting that at $n = 5$ any oriented $|B_k| = 2$ common blocker forces $\{c_k, k\}$ to be a twin module).

2. **Target 2 — Cracking Sparse / $d^\pm = 1$ / Girth-$\ge 4$ Oriented Digraphs: TWO NEW UNCONDITIONAL JSS REDUCTIONS.**
   - Structural screen of surviving Lane 213 escapers confirmed $>95\%$ of $\Delta^+ \le 2$ escapers and $75\text{--}100\%$ of $\Delta^\pm \le 3$ escapers contain degree-$(1,1)$ subdivision vertices and serial arcs ($d^+(u_1) = d^-(u_2) = 1$).
   - **New Theorem A (`2-Step Isolated-Bridge u_1 -> u_2 -> W JSS Reduction`):** Unconditionally eliminates any arc $u_1 \to u_2$ with $W = N^+_D(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$, $H = D - Z$ nonempty and source-free, $N^+_D(u_1) \cup N^-_D(u_2) \subseteq Z$, and $A_1 = N^-_D(u_1) \cap V(H) \neq \emptyset$ having $|A_1| = 1$ or a half-blocker in $H$. Verified on **75/75** exact `Fraction` lifts (65 strict Lane 213 escapers + 10 adversarial digon/sink/non-SC/$|A_1| \ge 2$ edge cases).
   - **New Theorem B (`Unconditional 3-Vertex Subdivision-Path Contraction p -> u_1 -> u_2 -> u_3 -> w`):** The first non-induced (arc-adding) subdivision contraction for $\mathrm{JSS}$: replacing any 3-vertex $(1,1)$-path $p \to u_1 \to u_2 \to u_3 \to w$ ($p \neq w$) by the single arc $p \to w$ gives a strictly smaller source-free digraph $D'$ with $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$ unconditionally (even when $w \to p \in E(D)$ creates a digon in $D'$). Verified on **75/75** exact `Fraction` lifts (65 strict Lane 213 escapers + 10 adversarial edge cases).
   - **Combined Hit Rate Jump ($N = 2000$ per $n$):**
     - Oriented SC $\Delta^+ \le 2$: **$97.2\% \to 99.5\%$** ($n=7$, $80.7\%$ of escapers killed), **$88.5\% \to 93.0\%$** ($n=8$), **$76.8\% \to 86.2\%$** ($n=11$), **$74.7\% \to 84.8\%$** ($n=12$, $+10.1$ pp).
     - Oriented SC $\Delta^\pm \le 3$: **$98.3\% \to 98.8\%$** ($n=8$), **$92.5\% \to 94.4\%$** ($n=10$), **$88.5\% \to 90.5\%$** ($n=12$).

3. **Target 3 — Exhaustive $\Delta^+ \le 2$ `Strong P` Census: ZERO FAILURES.**
   - **40,450 / 40,450** general SC $\Delta^+ \le 2$ digraphs ($n \le 5$) satisfy Strong $P$ (`0` failures; $n \le 4$ also double-checked in Python).
   - **432,000 / 432,000** oriented SC $\Delta^+ \le 2$ digraphs ($n = 6$) satisfy Strong $P$ (`0` failures).
   - **38,000** random SC digraphs ($n = 7 \dots 12$, half oriented / half general) + **36,000** adversarial SA steps ($n = 7 \dots 12$, both SC and general SF) yielded **0 failures** (`min_StrongP_pairs >= 2` for $n=7..9$ and `>= 4` for $n=10..12$).

---

## Target 1: Independent Audit of Lane 213

### 1.1 Theorem 2.D+ (`Iterative-Peeling k-Branch HB+ Partial-Drop JSS Lift`)

**Statement.** Let $D = (V, E)$ be a finite loopless source-free digraph, and let $(\lambda_i, A_i)$ ($i = 1, \dots, k$, $k \ge 2$) satisfy $\lambda_i > 0$, $\sum_{i=1}^k \lambda_i = 1$, and each $A_i \subseteq V$ nonempty and independent in $D$. For each branch $i$:
- Let $R_i := V \setminus N^+_D[A_i]$, and iteratively delete sources from $D[R_i]$ to obtain the maximal source-free core $D_i = D[U_i]$ (possibly $U_i = \emptyset$) and peeled sources $S_i := R_i \setminus U_i$.
- For each $a \in A_i$, let $M_i(a) := N^-_D(a) \cap U_i$. Partition $A_i$ via:
  - $A_i^{\mathrm{safe}} := \{a \in A_i : M_i(a) = \emptyset\}$;
  - $A_i^{\mathrm{hb}} := A_i^{\mathrm{safe}} \cup \{a \in A_i : |M_i(a)| = 1 \text{ or } \exists x \in U_i \text{ with } N^-_{D_i}[x] \cap M_i(a) = \emptyset \text{ and every } q \in N^-_{D_i}[x] \text{ adjacent in } D_i \text{ to every } m \in M_i(a)\}$;
  - $A_i^{\mathrm{drop\text{-}half}} := \{a \in A_i : \exists x \in U_i \text{ with } N^-_{D_i}[x] \subseteq M_i(a)\}$.
- **Guard (`S_i` 2-reachability):** Require $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$.
- Define per-branch bounds $(p_i^{\mathrm{ub}}(v), c_i^{\mathrm{lb}}(v)) \in \{0, \tfrac{1}{2}, 1\}^2$:
  - $v \in A_i$: $p_i^{\mathrm{ub}}(v) = \tfrac{1}{2}$ if $v \in A_i^{\mathrm{drop\text{-}half}}$ else $1$; $c_i^{\mathrm{lb}}(v) = 1$.
  - $v \in N^+_D(A_i)$: $p_i^{\mathrm{ub}}(v) = 0$; $c_i^{\mathrm{lb}}(v) = 1$ if $v \in N^+_D(A_i^{\mathrm{safe}})$, else $\tfrac{1}{2}$ if $v \in N^+_D(A_i^{\mathrm{hb}})$ or $\exists x \in U_i$ with $N^-_{D_i}[x] \subseteq N^-_D(v) \cap U_i$, else $0$.
  - $v \in S_i$: $p_i^{\mathrm{ub}}(v) = 0$, $c_i^{\mathrm{lb}}(v) = 0$.
  - $v \in U_i$: $p_i^{\mathrm{ub}}(v) = \tfrac{1}{2}$, $c_i^{\mathrm{lb}}(v) = \tfrac{1}{2}$.

If $\sum_{i=1}^k \lambda_i p_i^{\mathrm{ub}}(v) \le \tfrac{1}{2}$ and $\sum_{i=1}^k \lambda_i c_i^{\mathrm{lb}}(v) \ge \tfrac{1}{2}$ for all $v \in V$, and every nonempty $D_i$ satisfies $\mathrm{JSS}(D_i)$, then $D$ satisfies $\mathrm{JSS}(D)$.

**Proof (from first principles).** For each branch $i$, draw $Q_i \sim \mu_i$ satisfying $\mathrm{JSS}(D_i)$ (with $Q_i = \emptyset$ deterministically when $U_i = \emptyset$) and set $A_i^{\mathrm{keep}}(Q_i) := \{a \in A_i : M_i(a) \cap Q_i = \emptyset\}$ and $\tilde{Q}_i := Q_i \cup A_i^{\mathrm{keep}}(Q_i)$.
1. *Independence:* $Q_i \subseteq U_i$ and $A_i^{\mathrm{keep}}(Q_i) \subseteq A_i$ are each independent; $U_i \cap N^+_D[A_i] = \emptyset$ forbids arcs $A_i \to U_i$; and the definition of $A_i^{\mathrm{keep}}(Q_i)$ forbids arcs $Q_i \to A_i^{\mathrm{keep}}(Q_i)$. This holds regardless of digons, sinks, or disconnected/non-SC $D_i$.
2. *2-reachability:* $U_i$ is 2-reached by $Q_i$; every $a \in A_i$ is either in $\tilde{Q}_i$ or has an in-neighbor in $Q_i$ (hence is 1-covered by $\tilde{Q}_i$); every $w \in N^+_D(a)$ ($a \in A_i$) is 1-reached if $a \in \tilde{Q}_i$ or 2-reached via $Q_i \to a \to w$ if $a$ is dropped; every $s \in S_i$ is 2-reached by $A_i^{\mathrm{safe}} \subseteq \tilde{Q}_i$ by the guard $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$.
3. *Probability bounds:*
   - For $a \in A_i^{\mathrm{hb}} \setminus A_i^{\mathrm{safe}}$: if $M_i(a) = \{m\}$, then $\Pr[a \in \tilde{Q}_i] = 1 - p_{\mu_i}(m) \ge \tfrac{1}{2}$. If $|M_i(a)| \ge 2$ with half-blocker $x \in U_i$, then $x \in N^+_{D_i}[Q_i]$ implies some $q \in Q_i \cap N^-_{D_i}[x]$ is adjacent in $D_i$ to every $m \in M_i(a)$ and disjoint from $M_i(a)$, forcing $Q_i \cap M_i(a) = \emptyset$ by independence of $Q_i$; hence $\Pr[a \in \tilde{Q}_i] \ge c_{\mu_i}(x) \ge \tfrac{1}{2}$.
   - For $a \in A_i^{\mathrm{drop\text{-}half}}$ with witness $x \in U_i$: $x \in N^+_{D_i}[Q_i] \implies Q_i \cap M_i(a) \neq \emptyset$, so $\Pr[a \in \tilde{Q}_i] \le 1 - c_{\mu_i}(x) \le \tfrac{1}{2}$.
   - All remaining bounds follow immediately from $\mathrm{JSS}(D_i)$ and $N^+_D[\tilde{Q}_i] \supseteq N^+_{D_i}[Q_i]$.
4. Taking $\mu := \sum_{i=1}^k \lambda_i \tilde{\mu}_i$ yields a valid $\mathrm{JSS}(D)$ distribution. $\square$

**Sharpness of `(P3)` $M_k = \emptyset$ Guard:** In single-vertex deletion (`L206 3.1+`), $M_k = N^-_H(A_k) \setminus A_k$ is the set of 2-step in-neighbors of $k$, so $N^-_H(a) \subseteq A_k$ implies $N^-_H(N^-_H(a)) \subseteq A_k \cup M_k$, forcing every $Q \in \mathcal{QK}(H)$ to hit $A_k \cup M_k$. When an arbitrary target set $A_k$ is passed with $M_k = \emptyset$, $N^-_H(a) \subseteq A_k$ no longer forces $Q \cap A_k \neq \emptyset$ because $a$ can still be 2-reached from $N^-_H(N^-_H(a)) \setminus A_k$ (witnessed on $C_3$ with $A_k = \{1, 2\}, a = 2, Q = \{0\}$).

### 1.2 Theorem 3.1 (`Common-Blocker 3-Cycle Elimination`)

**Statement.** Let $D$ be a finite loopless source-free digraph and $k \in V(D)$ such that $H := D - k$ is source-free, $A_k := N^-_D(k)$, $B_k := N^+_D(k) \setminus A_k \subseteq N^-_H(A_k)$, and either $|B_k| \le 1$ or $B_k$ has a common blocker $c_k \in V(H)$ (i.e., $N^-_H[c_k] \cap B_k = \emptyset$ and every $q \in N^-_H[c_k]$ is adjacent in $H$ to every $b \in B_k$). Then $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$.

**Proof.** Given $\mu_H$ satisfying $\mathrm{JSS}(H)$, partition $\mathcal{QK}(H)$ into four disjoint events:
- $E_{\mathrm{cov}} = \{Q \cap A_k \neq \emptyset\}$ (prob $q_{\mathrm{cov}}$): keep $Q$ ($k$ is 1-covered).
- $E_{\mathrm{bad}} = \{Q \cap A_k = \emptyset \land Q \cap B_k \neq \emptyset\}$ (prob $q_{\mathrm{bad}}$): keep $Q$ ($k$ is 2-reached via $B_k \to A_k \to k$). By the common blocker $c_k$ (or $|B_k| \le 1$), $q_{\mathrm{bad}} \le \Pr[Q \cap B_k \neq \emptyset] \le \tfrac{1}{2}$.
- $E_{\mathrm{need}} = \{Q \cap (A_k \cup B_k) = \emptyset \land Q \cap N^-_H(A_k) = \emptyset\}$ (prob $q_{\mathrm{need}}$): add $k$ ($Q \cup \{k\}$). Fixing any $a \in A_k$, $E_{\mathrm{need}} \subseteq \{a \notin N^+_H[Q]\}$, so $q_{\mathrm{need}} \le 1 - c_{\mu_H}(a) \le \tfrac{1}{2}$.
- $E_{\mathrm{opt}} = \{Q \cap (A_k \cup B_k) = \emptyset \land Q \cap N^-_H(A_k) \neq \emptyset\}$ (prob $q_{\mathrm{opt}}$): add $k$ with probability $\theta \in [0, 1]$, else keep $Q$ ($k$ is already 2-reached via $Q \to A_k \to k$).

Set $p_\mu(k) := \min(\tfrac{1}{2}, q_{\mathrm{need}} + q_{\mathrm{opt}})$ (achieved by $\theta = (p_\mu(k) - q_{\mathrm{need}})/q_{\mathrm{opt}} \in [0, 1]$ when $q_{\mathrm{opt}} > 0$). Then $p_\mu(k) \le \tfrac{1}{2}$, and $c_\mu(k) = q_{\mathrm{cov}} + p_\mu(k) \ge \min(q_{\mathrm{cov}} + \tfrac{1}{2}, 1 - q_{\mathrm{bad}}) \ge \tfrac{1}{2}$. All $v \in V(H)$ retain $p_\mu(v) = p_{\mu_H}(v) \le \tfrac{1}{2}$ and $c_\mu(v) \ge c_{\mu_H}(v) \ge \tfrac{1}{2}$. $\square$

---

## Target 2: Two New Unconditional Sparse / $d^\pm = 1$ JSS Reductions

### 2.1 New Theorem A (`2-Step Isolated-Bridge u_1 -> u_2 -> W JSS Reduction`)

**Statement.** Let $D = (V, E)$ be a finite loopless source-free digraph containing an arc $u_1 \to u_2$. Let $W := N^+_D(u_2) \setminus \{u_1\}$, $Z := \{u_1, u_2\} \cup W$, and $H := D[V \setminus Z]$. Suppose:
1. $V(H) \neq \emptyset$ and $H$ is source-free;
2. $N^+_D(u_1) \subseteq Z$ and $N^-_D(u_2) \subseteq Z$ (automatically satisfied whenever $d^+_D(u_1) = d^-_D(u_2) = 1$);
3. $A_1 := N^-_D(u_1) \cap V(H)$ is nonempty, and either $|A_1| = 1$ or $A_1$ has a half-blocker in $H$.

Then $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$ unconditionally.

**Proof.** Let $\mu_H$ satisfy $\mathrm{JSS}(H)$. Partition $\mathcal{QK}(H)$ into three disjoint events:
- $E_0 := \{Q \cap A_1 \neq \emptyset\}$ (prob $a_0$): set $\tilde{Q} = Q \cup \{u_2\}$. By (3), $a_0 \le \tfrac{1}{2}$.
- $E_1 := \{Q \cap A_1 = \emptyset \land Q \cap N^-_H(A_1) \neq \emptyset\}$ (prob $a_1$): set $\tilde{Q} = Q \cup \{u_1\}$ with probability $\theta \in [0, 1]$ and $\tilde{Q} = Q \cup \{u_2\}$ with probability $1 - \theta$.
- $E_2 := \{Q \cap N^-_H[A_1] = \emptyset\}$ (prob $a_2$): set $\tilde{Q} = Q \cup \{u_1\}$. Fixing any $p \in A_1$, $E_2 \subseteq \{p \notin N^+_H[Q]\}$, so $a_2 \le 1 - c_{\mu_H}(p) \le \tfrac{1}{2}$.

*Validity:* Since $N^+_D(u_2) \cup N^-_D(u_2) \subseteq Z$, $u_2$ has no arcs to or from $V(H)$, so $Q \cup \{u_2\}$ is always independent. Since $N^+_D(u_1) \subseteq Z$, $Q \cup \{u_1\}$ is independent whenever $Q \cap A_1 = \emptyset$ (events $E_1, E_2$). For 2-reachability: $V(H)$ is 2-reached by $Q$; $u_1$ is 1-covered on $E_0$, 2-reached via $Q \to A_1 \to u_1$ (or in $\tilde{Q}$) on $E_1$, and in $\tilde{Q}$ on $E_2$; $u_2$ is either in $\tilde{Q}$ or 1-covered by $u_1 \in \tilde{Q}$; every $w \in W$ is 1-covered by $u_2$ when $u_2 \in \tilde{Q}$ and 2-reached via $u_1 \to u_2 \to w$ when $u_1 \in \tilde{Q}$.

*Exact JSS bounds:* Since $a_2 \le \tfrac{1}{2} \le 1 - a_0 = a_2 + a_1$, choosing $\theta := (\tfrac{1}{2} - a_2)/a_1 \in [0, 1]$ (or $0$ if $a_1 = 0$) sets $\alpha := \Pr[u_1 \in \tilde{Q}] = a_2 + \theta a_1 = \tfrac{1}{2}$ exactly. Then:
- $p(u_1) = \tfrac{1}{2}$, $c(u_1) = a_0 + \tfrac{1}{2} \ge \tfrac{1}{2}$;
- $p(u_2) = 1 - \alpha = \tfrac{1}{2}$, $c(u_2) = 1 \ge \tfrac{1}{2}$;
- for every $w \in W$: $p(w) = 0 \le \tfrac{1}{2}$, $c(w) \ge \Pr[u_2 \in \tilde{Q}] = \tfrac{1}{2}$;
- for every $v \in V(H)$: $p(v) = p_{\mu_H}(v) \le \tfrac{1}{2}$, $c(v) \ge c_{\mu_H}(v) \ge \tfrac{1}{2}$. $\square$

### 2.2 New Theorem B (`Unconditional 3-Vertex Subdivision-Path Contraction`)

**Statement.** Let $D = (V, E)$ be any finite loopless source-free digraph containing three distinct vertices $u_1, u_2, u_3$ with $d^-_D(u_i) = d^+_D(u_i) = 1$ ($i = 1, 2, 3$) forming a directed path $p \to u_1 \to u_2 \to u_3 \to w$ with $p \neq w$ and $p, w \notin \{u_1, u_2, u_3\}$. Let $D' := (D - \{u_1, u_2, u_3\}) + (p \to w)$ (adding the arc $p \to w$ if not already present; a digon $p \leftrightarrow w$ is allowed if $w \to p \in E(D)$). Then $D'$ is a loopless source-free digraph with $|V(D')| = |V(D)| - 3$, and $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$ unconditionally.

**Proof.** Every $v \in V(D') \setminus \{w\}$ keeps all its in-neighbors from $D$, and $w$ has in-neighbor $p \in V(D')$, so $D'$ is loopless and source-free. Let $\mu'$ satisfy $\mathrm{JSS}(D')$. Since $p \to w \in E(D')$, no $Q' \in \mathcal{QK}(D')$ contains both $p$ and $w$. Partition $\mathcal{QK}(D')$ into five disjoint events:
- $E_p = \{p \in Q'\}$ (prob $a_0 \le \tfrac{1}{2}$): set $\tilde{Q} = Q' \cup \{u_3\}$.
- $E_{w,\mathrm{in}} = \{w \in Q' \land p \in N^+_{D'}(Q')\}$ (prob $b_1$): set $\tilde{Q} = Q' \cup \{u_1\}$ with prob $\theta_2$, else $Q' \cup \{u_2\}$.
- $E_{w,\mathrm{out}} = \{w \in Q' \land p \notin N^+_{D'}[Q']\}$ (prob $b_2$): set $\tilde{Q} = Q' \cup \{u_1\}$.
- $E_{0,\mathrm{in}} = \{p, w \notin Q' \land p \in N^+_{D'}(Q')\}$ (prob $a_1$): set $\tilde{Q} = Q' \cup \{u_1, u_3\}$ with prob $\theta_1$, else $Q' \cup \{u_2\}$.
- $E_{0,\mathrm{out}} = \{p, w \notin Q' \land p \notin N^+_{D'}[Q']\}$ (prob $a_2$): set $\tilde{Q} = Q' \cup \{u_1\}$.

*Validity:* Every $\tilde{Q}$ is independent in $D$ (adding $p \to w$ only strengthens independence on $V(D')$; $u_1$ is added only when $p \notin Q'$; $u_3$ is added only when $w \notin Q'$; $u_2$ has no arcs to $V(D')$; and $\{u_1, u_3\}$ is independent). Every vertex of $V(D')$ that used $p \to w$ in $D'$ is still covered/2-reached in $D$: on $E_p$, $u_3 \in \tilde{Q}$ 1-covers $w$ and 2-reaches $N^+_D(w)$; on $E_{0,\mathrm{in}}$, either $u_2 \in \tilde{Q}$ (2-reaching $w$) or $u_3 \in \tilde{Q}$ (1-covering $w$); on $E_{0,\mathrm{out}}$, $p \notin N^+_{D'}[Q']$ so $p \to w$ was unused. Moreover, $u_1, u_2, u_3$ are 2-reached in every branch, and $N^+_D[\tilde{Q}] \cap V(D') \supseteq N^+_{D'}[Q']$ pointwise.

*Exact box feasibility:* Let $x := \theta_1 a_1 \in [0, a_1]$ and $y := \theta_2 b_1 \in [0, b_1]$. From $\mathrm{JSS}(D')$, we have $a_0 \le \tfrac{1}{2}$ and $a_2 + b_2 = 1 - c_{\mu'}(p) \le \tfrac{1}{2}$, with $a_0 + a_1 + a_2 + b_1 + b_2 = 1$. The exact marginals are:
- $p(u_1) = (a_2 + b_2) + x + y$, $c(u_1) = a_0 + p(u_1)$;
- $p(u_2) = (a_1 + b_1) - (x + y)$, $c(u_2) = p(u_1) + p(u_2) = 1 - a_0 \ge \tfrac{1}{2}$;
- $p(u_3) = a_0 + x$, $c(u_3) = a_0 + a_1 + b_1 - y$.

All JSS inequalities on $\{u_1, u_2, u_3\}$ reduce to $x \in [0, X_{\max}]$, $y \in [0, Y_{\max}]$, and $L \le x + y \le U$, where:
$$X_{\max} := \min\!\left(a_1,\ \tfrac{1}{2} - a_0\right) \ge 0, \quad Y_{\max} := \min\!\left(b_1,\ \tfrac{1}{2} - (a_2 + b_2)\right) \ge 0,$$
$$L := \tfrac{1}{2} - a_0 - (a_2 + b_2), \quad U := \tfrac{1}{2} - (a_2 + b_2) \ge 0.$$
Since $L \le U$ and all four cases of $X_{\max} + Y_{\max}$ satisfy $X_{\max} + Y_{\max} \ge L$ (using $a_1 + b_1 = 1 - a_0 - (a_2 + b_2)$ and $1 \ge \tfrac{1}{2}$), setting $S := \max(0, L)$, $x := \min(X_{\max}, S)$, $y := S - x$ yields an exact rational solution $(\theta_1, \theta_2) \in [0, 1]^2$. $\square$

### 2.3 Combined Hit-Rate Benchmark ($N = 2000$ per $n$, `screen_combined_l215.cpp`)

| Family | $n$ | Lane 213 Toolkit | Escapers | `+Thm A` | `+Thm B` | `+Thm A\|B` | **Combined Hit Rate** | Remaining |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| OriSC $\Delta^+ \le 2$ | 6 | 100.0% | 1 ($E_6$) | 0 | 0 | 0/1 | **100.0%** | 1 ($E_6$) |
| OriSC $\Delta^+ \le 2$ | 7 | 97.2% | 57 | 15 | 31 | 46/57 (80.7%) | **99.5%** | 11 |
| OriSC $\Delta^+ \le 2$ | 8 | 88.5% | 231 | 65 | 64 | 90/231 (39.0%) | **93.0%** | 141 |
| OriSC $\Delta^+ \le 2$ | 9 | 80.0% | 399 | 109 | 55 | 126/399 (31.6%) | **86.3%** | 273 |
| OriSC $\Delta^+ \le 2$ | 10 | 78.2% | 435 | 119 | 70 | 141/435 (32.4%) | **85.3%** | 294 |
| OriSC $\Delta^+ \le 2$ | 11 | 76.8% | 463 | 174 | 80 | 188/463 (40.6%) | **86.2%** | 275 |
| OriSC $\Delta^+ \le 2$ | 12 | 74.7% | 506 | 181 | 85 | 202/506 (39.9%) | **84.8%** | 304 |
| OriSC $\Delta^\pm \le 3$ | 8 | 98.3% | 33 | 5 | 3 | 8/33 (24.2%) | **98.8%** | 25 |
| OriSC $\Delta^\pm \le 3$ | 9 | 95.9% | 82 | 16 | 4 | 16/82 (19.5%) | **96.7%** | 66 |
| OriSC $\Delta^\pm \le 3$ | 10 | 92.5% | 150 | 38 | 5 | 38/150 (25.3%) | **94.4%** | 112 |
| OriSC $\Delta^\pm \le 3$ | 11 | 91.5% | 171 | 37 | 5 | 37/171 (21.6%) | **93.3%** | 134 |
| OriSC $\Delta^\pm \le 3$ | 12 | 88.5% | 231 | 41 | 7 | 42/231 (18.2%) | **90.5%** | 189 |

*(Note: At $n = 6$, the sole escaper $E_6$ is sealed by Lane 213's `Thm 2.D+` with $|A_i| = 3$, outside the $|A_i| \le 2$ fast screen.)*

---

## Target 3: Exhaustive $\Delta^+ \le 2$ `Strong P` Census (`screen_d2_strongp.cpp` + SA)

| Regime | $n$ | Tested Digraphs | Strong $P$ Failures | Notes |
|---|---:|---:|---:|---|
| Exhaustive General SC $\Delta^+ \le 2$ | 2..5 | 40,450 (1 + 18 + 651 + 39,780) | **0** | $n \le 4$ (670) also exact-verified in Python |
| Exhaustive Oriented SC $\Delta^+ \le 2$ | 6 | 432,000 | **0** | Complete enumeration of all oriented SC $\Delta^+ \le 2$ |
| Random Sampled OriSC + GenSC $\Delta^+ \le 2$ | 7..12 | 38,000 (19,000 ori + 19,000 gen) | **0** | 8k/n for $n=7..10$, 3k/n for $n=11..12$ |
| Adversarial SA Minimization (SC & SF) | 7..12 | 36,000 SA steps (20 restarts $\times$ 300) | **0** | Min Strong-$P$ pairs: $\ge 2$ ($n=7..9$), $\ge 4$ ($n=10..12$) |

**Conclusion:** Just as observed for $\Delta^- \le 2$, $\Delta^+ \le 2$ shows **zero** `Strong P` failures across 510,450+ exhaustive and sampled digraphs and 36,000 adversarial SA steps, providing strong structural evidence that `Strong P` holds universally for $\Delta^+ \le 2$.

---

## Reproducibility

- Exact integer/`Fraction` verification suite: `python3 scratch/sqk-lane-audit-l213-thm2dplus-and-girth4-d2-jss/verify_all.py` (all 5 suites PASS, exit `0`).
- C++17 exploratory/exhaustive screens: `screen_d2_strongp.cpp`, `screen_escapers.cpp`, `screen_new_red.cpp`, `screen_combined_l215.cpp`.
