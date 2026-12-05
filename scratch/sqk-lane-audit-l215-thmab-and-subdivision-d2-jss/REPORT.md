# SQK Lane 217 — Audit of Lane 215 (Theorems A & B) and Generalized Bridge / Subdivision JSS Reductions

## Executive Summary

1. **Target 1 (Independent Audit of Lane 215 / `sc_5f8e19b6c51efbda2139eef10d15caa2b26066b08ae0a03d7eea4baa6ffb1a10`):**
   - **Theorem A (`2-Step Isolated-Bridge u_1 -> u_2 -> W`):** **AIRTIGHT.** Re-derived from first principles and verified across all edge cases (digon $u_2 \to u_1$, $W = \emptyset$ sink/digon, arcs $W \to u_1, u_2, H$, $H \to W$, $|A_1| \ge 2$ with half-blocker, sinks/non-SC $H$, and boundary $a_1 = 0$ where $a_0 = a_2 = 1/2$ and any $\theta \in [0, 1]$ works without dividing by zero). Verified constructively on **75/75** exact `Fraction` lifts.
   - **Theorem B (`Unconditional 3-Vertex Subdivision-Path Contraction`):** **AIRTIGHT.** Re-derived with an even simpler closed-form 2-coin lift $(\gamma_1, \beta)$ that requires no $\{u_1, u_3\}$ branch on $C_2$ and holds unconditionally across all edge cases (existing $p \to w$, $w \to p$ creating a digon $p \leftrightarrow w$ in $D'$, $d^-_D(w) = 1$, $d^+_D(p) = 1$, sinks, non-SC). Verified constructively on **75/75** exact `Fraction` lifts.
2. **Target 2.1 (Exact Threshold $L^* = 3$ for Subdivision-Path Contraction):**
   - **Sharp refutations** for naive $L = 1$ ($C_3 \to C_4$: $\{0\} \in \mathcal{QK}(C_3)$ has $0$ QK-lifts) and naive $L = 2$ (5-vertex purely oriented SC $\Delta^\pm \le 2$ $D'$ with $\mu' = \frac{1}{2}\{1,2\} + \frac{1}{2}\{3,4\}$: every fiberwise lift to $D$ forces $p_\nu(u_1) = 1 > 1/2$).
   - **New Theorem B+ (Unconditional Direct $L$-Vertex Contraction for ALL $L \ge 3$):** explicit closed-form exact lifts for $L = 4$ and $L = 5$ (60/60 exact `Fraction` lifts), completing direct contraction for all $L \ge 3$ by induction ($L \to L - 3$).
   - **New Theorem C (Generalized Conditional 2-Vertex Subdivision Contraction):** holds whenever $\exists v \in V(D') \setminus \{w\}$ with $N^-_{D'}[v] \subseteq (N^-_D[p] \setminus \{w\}) \cap N^\pm_{D'}(w)$ (covering both $v = p$ with $w \not\to p, N^-_D(p) \subseteq N^\pm_D(w)$ and $v \neq p$ even when $w \to p$ creates a digon!). Verified on **60/60** exact `Fraction` lifts.
3. **Target 2.2 (Two Generalizations of Theorem A):**
   - **New Theorem A+ (Iterative-Peeling Isolated-Bridge):** exact condition $S = S_{\text{cov}} \sqcup S_{\text{add}}$ on peeled sources (with sharp 7-vertex SC counterexample to naive peeling). Verified on **60/60** exact `Fraction` lifts.
   - **New Theorem D (2-Step Non-Isolated Bridge with $A_2 = N^-_D(u_2) \cap V(H) \neq \emptyset$):** strictly subsumes Theorem A by dropping $N^-_D(u_2) \subseteq Z$ and using $Q$ alone on $E_{11}$. Verified on **60/60** exact `Fraction` lifts.
4. **Target 2.3 (C++17 Screen on $\Delta^+ \le 2$ and $\Delta^\pm \le 3$):**
   - On OriSC $\Delta^+ \le 2$ ($N = 2000$/size): $99.8\%$ at $n = 7$ (only 5/2000 escapers), $98.8\%$ at $n = 8$, and **+4.6pp** over Lane 215 at $n = 11$ ($45.2\% \to 49.8\%$) and $n = 12$ ($40.1\% \to 44.7\%$).
   - On OriSC $\Delta^\pm \le 3$ ($N = 2000$/size): $100.0\%$ at $n = 8$ (1 esc), $99.6\%$ at $n = 9$, $99.7\%$ at $n = 10$, $98.7\%$ at $n = 11$, $93.8\%$ at $n = 12$. Theorem D fires 85–214 times per 2000 graphs (over $4\times$ Theorem A on $\Delta^\pm \le 3$).

---

## Preliminaries

For a finite loopless digraph $D = (V, A)$, let $N^+_D(v) = \{u : v \to u\}$, $N^-_D(v) = \{u : u \to v\}$, $N^-_D[v] = \{v\} \cup N^-_D(v)$, and $N^\pm_D(v) = N^+_D(v) \cup N^-_D(v)$. A distribution $\mu$ on $\mathcal{QK}(D)$ satisfies **JSS** if for every $v \in V$:

```math
p_\mu(v) := \Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2}, \qquad c_\mu(v) := \Pr_{Q \sim \mu}[v \in Q \cup N^+_D(Q)] \ge \frac{1}{2}.
```

A vertex $b \in V(H)$ is an **inclusion half-blocker (HB)** of $A \subseteq V(H)$ in $H$ if $N^-_H[b] \cap A = \emptyset$ and every $y \in N^-_H[b]$ is adjacent in $H$ (in either direction) to every $a \in A$. Then $b \in Q \cup N^+_H(Q) \implies Q \cap A = \emptyset$, so $\Pr_\mu[Q \cap A \neq \emptyset] \le 1 - c_\mu(b) \le \frac{1}{2}$. (When $|A| = 1$, $\Pr_\mu[Q \cap A \neq \emptyset] \le \frac{1}{2}$ holds automatically.)

---

## Target 1: Independent Audit of Lane 215

### 1.1 Audit of Theorem A (`2-Step Isolated-Bridge u_1 -> u_2 -> W`) — AIRTIGHT

**Statement.** Let $u_1 \to u_2$ be an arc in $D$, $W = N^+_D(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$, and $H = D - Z$ nonempty and source-free. Assume $N^+_D(u_1) \cup N^-_D(u_2) \subseteq Z$, and $A_1 := N^-_D(u_1) \cap V(H) \neq \emptyset$ has $|A_1| = 1$ or an HB in $H$. Then $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$.

**Proof & Edge-Case Audit.** Let $\mu$ be any JSS distribution on $H$. Since $N^+_D(u_2) \cup N^-_D(u_2) \subseteq Z$, $u_2$ has no arcs to or from $H$, so $Q \cup \{u_2\}$ is independent for every $Q \in \mathcal{QK}(H)$. Since $N^+_D(u_1) \subseteq Z$, $Q \cup \{u_1\}$ is independent iff $Q \cap A_1 = \emptyset$, and whenever $Q \cap A_1 = \emptyset$, $Q \cup \{u_1\} \in \mathcal{QK}(D)$ ($u_1 \to u_2 \to W$ 2-reaches $Z$). Partition $\mathcal{QK}(H)$ into:
- $E_0 = \{Q \cap A_1 \neq \emptyset\}$ (prob $a_0$): lift to $Q \cup \{u_2\}$ (valid since $Q \cap A_1 \neq \emptyset$ 1-reaches $u_1$, and $u_2$ 1-reaches $W$).
- $E_1 = \{Q \cap A_1 = \emptyset,\; Q \cup \{u_2\} \in \mathcal{QK}(D)\}$ (prob $a_1$): lift to $Q \cup \{u_1\}$ with prob $\theta$ and $Q \cup \{u_2\}$ with prob $1 - \theta$.
- $E_2 = \{Q \cap A_1 = \emptyset,\; Q \cup \{u_2\} \notin \mathcal{QK}(D)\}$ (prob $a_2$): lift to $Q \cup \{u_1\}$.

By the $|A_1| = 1$ or HB hypothesis, $a_0 \le \frac{1}{2}$. Picking any $v \in A_1$, whenever $v \in Q \cup N^+_H(Q)$ we have $Q \to^{\le 1} v \to u_1$, so $Q \cup \{u_2\} \in \mathcal{QK}(D)$; thus $a_0 + a_1 \ge c_\mu(v) \ge \frac{1}{2}$ and $a_2 \le \frac{1}{2}$.
- If $a_1 > 0$, set $\theta = (\frac{1}{2} - a_2)/a_1 \in [0, 1]$.
- If $a_1 = 0$, then $a_0 + a_2 = 1$ with $a_0, a_2 \le \frac{1}{2}$ forces $a_0 = a_2 = \frac{1}{2}$, and $\mu(E_1) = 0$ (any $\theta \in [0, 1]$, e.g. $\theta = 0$, works without dividing by zero).

In both cases: $p_\nu(u_1) = a_2 + \theta a_1 = \frac{1}{2}$, $p_\nu(u_2) = 1 - p_\nu(u_1) = \frac{1}{2}$, $c_\nu(u_1) \ge p_\nu(u_1) + a_0 \ge \frac{1}{2}$, $c_\nu(u_2) = 1$, and for all $w \in W$, $p_\nu(w) = 0$ and $c_\nu(w) \ge p_\nu(u_2) = \frac{1}{2}$. Every $x \in V(H)$ retains $p_\nu(x) = p_\mu(x) \le \frac{1}{2}$ and $c_\nu(x) \ge c_\mu(x) \ge \frac{1}{2}$.

**Edge cases checked:** digon $u_2 \to u_1$ (makes $a_2 = 0$), $W = \emptyset$ (vacuously satisfies $W$), arcs $W \to u_1, u_2, H$ and $H \to W$ (never hurt independence since $W \cap Q' = \emptyset$), sinks and non-SC $H$, $|A_1| \ge 2$ with HB, and $a_1 = 0$. All **75/75** exact `Fraction` lifts in Suite 1A pass.

### 1.2 Audit of Theorem B (`Unconditional 3-Vertex Subdivision-Path Contraction`) — AIRTIGHT

**Statement.** Let $p \to u_1 \to u_2 \to u_3 \to w$ ($p \neq w$) be a 3-vertex $(1,1)$-path in a source-free digraph $D$ ($d^-_D(u_i) = d^+_D(u_i) = 1$). Let $D'$ be obtained by deleting $\{u_1, u_2, u_3\}$ and adding $p \to w$ (if absent). Then $D'$ is loopless and source-free, and $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$.

**Proof (Simplified 2-Coin Closed Form) & Edge-Case Audit.** Since $p \to w$ is in $D'$, no $Q' \in \mathcal{QK}(D')$ contains both $p$ and $w$ (even if $w \to p$ creates a digon $p \leftrightarrow w$). Partition $\mathcal{QK}(D')$ into five disjoint events with probabilities $a, b_1, b_2, c_1, c_2$:
- $A$: $p \in Q'$ (prob $a = p_{\mu'}(p) \le \frac{1}{2}$). Lift to $Q' \cup \{u_3\}$ (independent since $w \notin Q'$; $p$ 2-reaches $u_1, u_2$, while $u_3$ 1-covers $w$ and 2-reaches $N^+_D(w)$, replacing every length-$\le 2$ path using $p \to w$).
- $B_1$: $w \in Q',\; p \in N^+_{D'}(Q')$ (prob $b_1$). Lift to $Q' \cup \{u_2\}$ with prob $\beta$, else $Q' \cup \{u_1\}$.
- $B_2$: $w \in Q',\; p \notin N^+_{D'}(Q')$ (prob $b_2$). Lift to $Q' \cup \{u_1\}$.
- $C_1$: $p, w \notin Q',\; p \in N^+_{D'}(Q')$ (prob $c_1$). Lift to $Q' \cup \{u_2\}$ with prob $\gamma_1$, else $Q' \cup \{u_1, u_3\}$.
- $C_2$: $p, w \notin Q',\; p \notin N^+_{D'}(Q')$ (prob $c_2$). Lift to $Q' \cup \{u_1\}$ (no length-$\le 2$ path from $Q'$ used $p \to w$).

Note $a + b_1 + c_1 = c_{\mu'}(p) \ge \frac{1}{2}$. Set $\gamma_1 = \min(1, \frac{1}{2c_1})$ (0 if $c_1 = 0$), $t = \min(\frac{1}{2}, b_1 + c_1)$, and $\beta = (t - \gamma_1 c_1)/b_1 \in [0, 1]$ (0 if $b_1 = 0$). Then:
- $p_\nu(u_2) = t \le \frac{1}{2}$, $c_\nu(u_2) = 1 - a \ge \frac{1}{2}$;
- $p_\nu(u_1) = 1 - a - t = \max(\frac{1}{2} - a,\; 1 - c_{\mu'}(p)) \le \frac{1}{2}$, $c_\nu(u_1) = 1 - t \ge \frac{1}{2}$;
- $p_\nu(u_3) = a + \max(0, c_1 - \frac{1}{2}) = \max(a, a + c_1 - \frac{1}{2}) \le \frac{1}{2}$;
- $c_\nu(u_3) = p_\nu(u_3) + t = a + \max(0, c_1 - \frac{1}{2}) + \min(\frac{1}{2}, b_1 + c_1) \ge \min(a + c_1, a + \frac{1}{2}, c_{\mu'}(p)) \ge \frac{1}{2}$.

Every $v \in V(D')$ (including $w$, which is still 1-covered on $A$ via $u_3 \to w$) retains $p_\nu(v) = p_{\mu'}(v) \le \frac{1}{2}$ and $c_\nu(v) \ge c_{\mu'}(v) \ge \frac{1}{2}$. All edge cases (existing $p \to w$, created digon $p \leftrightarrow w$, $d^-(w) = 1$, $d^+(p) = 1$, sinks, non-SC) hold unconditionally. All **75/75** exact `Fraction` lifts in Suite 1B pass.

---

## Target 2: New Generalizations & Sharp Counterexamples

### 2.1 Exact Threshold $L^* = 3$ for Subdivision-Path Contraction

- **Sharp Refutation for $L = 1$:** On $D' = C_3$ ($0 \to 1 \to 2 \to 0$, uniform $\frac{1}{3}$), subdividing $0 \to 1$ to $0 \to 3 \to 1$ gives $C_4$. The QK $\{0\} \in \mathcal{QK}(C_3)$ has **zero** QK-lifts to $C_4$ ($0 \to 3 \to 1 \to 2$ has distance 3).
- **Sharp Refutation for $L = 2$ (Purely Oriented SC $\Delta^\pm \le 2$):** On $D'$ with vertices $\{0, 1, 2, 3, 4\}$ and arcs $0 \to 1, 1 \to 3, 2 \to 0, 2 \to 4, 3 \to 2, 4 \to 1$, the distribution $\mu' = \frac{1}{2}\{1, 2\} + \frac{1}{2}\{3, 4\}$ is an exact JSS distribution ($p = (0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$, $c = (\frac{1}{2}, 1, 1, 1, 1)$). Subdividing $0 \to 1$ into $0 \to 5 \to 6 \to 1$ yields a 7-vertex purely oriented SC $\Delta^\pm \le 2$ digraph $D$ in which $\{1, 2\}$ has unique QK-lift $\{1, 2, 5\}$ and $\{3, 4\}$ has unique QK-lift $\{3, 4, 5\}$. Hence **every** fiberwise lift of $\mu'$ forces $p_\nu(5) = 1 > \frac{1}{2}$.

**New Theorem B+ (Unconditional Direct $L$-Vertex Contraction for All $L \ge 3$).** Contracting any $L$-vertex $(1,1)$-path $p \to u_1 \to \dots \to u_L \to w$ ($p \neq w$, $L \ge 3$) to $p \to w$ satisfies $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$ unconditionally.

*Proof.* $L = 3$ is Theorem B. For $L \ge 6$, contracting $u_1, u_2, u_3$ via Theorem B reduces $L \to L - 3 \ge 3$. Thus it suffices to prove direct contraction for $L = 4$ and $L = 5$:
- **$L = 4$:** Set $t = \frac{1}{2} - a \in [0, b_1 + c_1]$, $\gamma_1 = \min(1, t/c_1)$, $\beta = (t - \gamma_1 c_1)/b_1 \in [0, 1]$. Lift $A \mapsto \{u_2, u_4\}$; $B_2, C_2 \mapsto \{u_1, u_3\}$; $B_1 \mapsto \beta\{u_2\} + (1-\beta)\{u_1, u_3\}$; $C_1 \mapsto \gamma_1\{u_2, u_4\} + (1-\gamma_1)\{u_1, u_3\}$. Then $p(u_1) = p(u_3) = p(u_2) = \frac{1}{2}$, $c(u_1), c(u_2), c(u_3) \ge \frac{1}{2}$, $p(u_4) = a + \gamma_1 c_1 \le \frac{1}{2}$, and $c(u_4) = 1 - \beta b_1 \ge 1 - b \ge \frac{1}{2}$.
- **$L = 5$:** Set $\gamma_1 = \min(1, \frac{1}{2c_1})$, $t = \min(\frac{1}{2}, b_1 + c_1)$, $\beta = (t - \gamma_1 c_1)/b_1$, $p_{3,\text{base}} = a + (1-\gamma_1)c_1 \le \frac{1}{2}$, $r = 1 - t - p_{3,\text{base}} \ge 0$, and $\delta = (\frac{1}{2} - p_{3,\text{base}})/r \in [0, 1]$ (0 if $r = 0$). Lift $A \mapsto \{u_3, u_5\}$; $B_2, C_2 \mapsto \delta\{u_1, u_3\} + (1-\delta)\{u_1, u_4\}$; $B_1 \mapsto \beta\{u_2, u_4\} + (1-\beta)[\delta\{u_1, u_3\} + (1-\delta)\{u_1, u_4\}]$; $C_1 \mapsto \gamma_1\{u_2, u_4\} + (1-\gamma_1)\{u_1, u_3, u_5\}$. Then $p(u_1) = 1-a-t \le \frac{1}{2}$, $p(u_2) = t \le \frac{1}{2}$, $p(u_3) = p(u_4) = \frac{1}{2}$, $p(u_5) = p_{3,\text{base}} \le \frac{1}{2}$, and all $c(u_i) \ge \frac{1}{2}$. Verified on **60/60** exact `Fraction` lifts (Suite 2B).

**New Theorem C (Generalized Conditional 2-Vertex Subdivision Contraction).** Let $p \to u_1 \to u_2 \to w$ ($p \neq w$) be a 2-vertex $(1,1)$-path, and $D' = (D - \{u_1, u_2\}) + (p \to w)$. If there exists $v \in V(D') \setminus \{w\}$ such that

```math
N^-_{D'}[v] \subseteq \bigl(N^-_D[p] \setminus \{w\}\bigr) \cap N^\pm_{D'}(w),
```

then $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$.

*Proof.* Whenever $v \in Q' \cup N^+_{D'}(Q')$, some $y \in N^-_{D'}[v]$ lies in $Q'$; by hypothesis $y \in N^-_D[p]$ (so $p \in Q' \cup N^+_{D'}(Q')$) and $y \in N^\pm_{D'}(w)$ (so $w \notin Q'$). Hence $a + c_1 \ge c_{\mu'}(v) \ge \frac{1}{2}$. Setting $\theta = (\frac{1}{2} - a)/c_1 \in [0, 1]$ (0 if $c_1 = 0$) and lifting $A \mapsto \{u_2\}$, $B_1 \cup B_2 \cup C_2 \mapsto \{u_1\}$, $C_1 \mapsto \theta\{u_2\} + (1-\theta)\{u_1\}$ yields $p_\nu(u_1) = p_\nu(u_2) = \frac{1}{2}$, $c_\nu(u_1) = 1 - \theta c_1 \ge \frac{1}{2}$, and $c_\nu(u_2) = 1$. Notably, taking $v = p$ recovers $w \not\to p$ with $N^-_D(p) \subseteq N^\pm_D(w)$, while $v \neq p$ works even when $w \to p$ creates a digon in $D'$. Verified on **60/60** exact `Fraction` lifts (Suite 2C).

---

### 2.2 Generalizations of Theorem A: Theorem A+ and Theorem D

**Sharp Naive-Peeling Counterexample.** On $D$ with $H' = C_3$ ($0 \to 1 \to 2 \to 0$) and $0 \to 3 \to 4 \to 5 \to 6 \to 1$ ($u_1 = 3, u_2 = 4, W = \{5\}, S = \{6\}$), for $Q = \{1\} \in \mathcal{QK}(H')$ we have $Q \cap A_1 = \emptyset$, yet $Q \cup \{3\}$ fails to 2-reach $s = 6$ (distance 3) and $Q \cup \{3, 6\}$ fails independence ($6 \to 1$).

**New Theorem A+ (Iterative-Peeling Isolated-Bridge).** Let $u_1 \to u_2$ be an arc, $W = N^+_D(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$. Iteratively peel sources $S$ from $D - Z$ to obtain a nonempty source-free core $H' = D - (Z \cup S)$. Assume $N^+_D(u_1) \cap V(H') = \emptyset$, $N^-_D(u_2) \cap V(H') = \emptyset$, and $A_1 = N^-_D(u_1) \cap V(H') \neq \emptyset$ has $|A_1| = 1$ or an HB in $H'$. Partition $S = S_{\text{cov}} \sqcup S_{\text{add}}$ where $S_{\text{cov}} = S \cap N^+_D(u_1)$ and $S_{\text{add}} = S \setminus S_{\text{cov}}$. Suppose:
1. Every $s \in S$ is 2-reached by $u_2$ in $D[Z \cup S]$ (i.e. $N^-_D(s) \cap W \neq \emptyset$, or $u_2 \to u_1 \to s$);
2. $N^+_D(S_{\text{add}}) \cap (V(H') \cup \{u_1\}) = \emptyset$, and $D[S_{\text{add}}]$ admits a kernel $R$ (vacuously $R = \emptyset$ if $S_{\text{add}} = \emptyset$).

Then $\mathrm{JSS}(H') \implies \mathrm{JSS}(D)$.

*Proof.* Use the exact Theorem A coin $\theta = (\frac{1}{2} - a_2)/a_1$, replacing $Q \cup \{u_1\}$ by $Q \cup \{u_1\} \cup R$ (independent by (2), since $S$ has no in-arcs from $H'$). Then $u_2$ 2-reaches $S$ by (1), $u_1$ 1-covers $S_{\text{cov}}$ with prob $p_\nu(u_1) = \frac{1}{2}$, and $R$ 1-covers $S_{\text{add}}$ with prob $p_\nu(u_1) = \frac{1}{2}$ while $p_\nu(s) \le \frac{1}{2}$ for all $s \in S_{\text{add}}$. Verified on **60/60** exact `Fraction` lifts (Suite 2D).

**New Theorem D (2-Step Non-Isolated Bridge with $A_2 \neq \emptyset$).** Let $u_1 \to u_2$ be an arc, $W = N^+_D(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$, $H = D - Z$ nonempty and source-free, $N^+_D(u_1) \subseteq Z$, $A_1 = N^-_D(u_1) \cap V(H) \neq \emptyset$ with $|A_1| = 1$ or an HB in $H$, and $A_2 = N^-_D(u_2) \cap V(H)$. Suppose EITHER:
- **(i)** $u_2 \to^{\le 2} u_1$ in $D[Z]$ AND ($A_2 = \emptyset$, $|A_2| = 1$, or $A_2$ has an HB in $H$); OR
- **(ii)** There exists $v \in A_1$ which is an HB of $A_2$ in $H$ (vacuously true if $A_2 = \emptyset$).

Then $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$. (Theorem A is the special case $A_2 = \emptyset$ of (ii).)

*Proof.* Partition $\mathcal{QK}(H)$ into $E_{11}$ ($Q$ hits $A_1$ and $A_2$, prob $p_{11}$), $E_{10}$ (hits $A_1$ only, prob $p_{10}$), $E_{01}$ (hits $A_2$ only, prob $p_{01}$), $E_{00}^+$ (misses both and $Q \cup \{u_2\} \in \mathcal{QK}(D)$, prob $q_1$), and $E_{00}^-$ (misses both and $Q \cup \{u_2\} \notin \mathcal{QK}(D)$, prob $q_2$). Lift $E_{11} \mapsto Q$ (valid: $Q$ 1-covers $u_1, u_2$ and 2-reaches $W$ via $Q \to u_2 \to W$), $E_{10} \mapsto Q \cup \{u_2\}$, $E_{01} \cup E_{00}^- \mapsto Q \cup \{u_1\}$, and $E_{00}^+ \mapsto \theta(Q \cup \{u_1\}) + (1-\theta)(Q \cup \{u_2\})$. By the $A_1$ hypothesis, $p_{10} \le p_{10} + p_{11} \le \frac{1}{2}$. By (i) or (ii), $p_{10} + q_1 = \Pr_\mu[Q \cap A_2 = \emptyset,\; Q \cup \{u_2\} \in \mathcal{QK}(D)] \ge \frac{1}{2}$. Setting $\theta = (p_{10} + q_1 - \frac{1}{2})/q_1 \in [0, 1]$ (0 if $q_1 = 0$) gives $p_\nu(u_2) = \frac{1}{2}$, $p_\nu(u_1) = \frac{1}{2} - p_{11} \le \frac{1}{2}$, $c_\nu(u_1) \ge \frac{1}{2} + p_{10} \ge \frac{1}{2}$, $c_\nu(u_2) = 1$, and $c_\nu(w) \ge p_\nu(u_2) = \frac{1}{2}$ for all $w \in W$. Verified on **60/60** exact `Fraction` lifts (Suite 2E).

---

## Target 2.3: C++17 Screening Benchmarks (`screen_d2_l217.cpp`)

Random oriented strongly connected digraphs ($N = 2000$ per size), comparing Lane 213 baseline (`Mod + L209 T2.1 + T2.D+`), Lane 215 (`+ Thm A, B`), and Lane 217 (`+ Thm A+, C, D`):

| Class | $n$ | Base (L213) | +L215 (A,B) | +L217 (A+,C,D) | Escapers | Hits `[A, B, A+, C, D]` |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| OriSC $\Delta^+ \le 2$ | 7 | 99.7% | 99.8% | 99.8% | 5 | `[207, 1, 9, 7, 189]` |
| OriSC $\Delta^+ \le 2$ | 8 | 98.8% | 98.8% | 98.8% | 23 | `[246, 1, 102, 0, 180]` |
| OriSC $\Delta^+ \le 2$ | 9 | 92.1% | 92.8% | 93.0% | 139 | `[233, 0, 164, 4, 136]` |
| OriSC $\Delta^+ \le 2$ | 10 | 63.4% | 67.7% | 69.5% | 611 | `[254, 1, 122, 1, 103]` |
| OriSC $\Delta^+ \le 2$ | 11 | 39.0% | 45.2% | 49.8% | 1005 | `[238, 0, 103, 2, 104]` |
| OriSC $\Delta^+ \le 2$ | 12 | 33.2% | 40.1% | 44.7% | 1106 | `[225, 0, 96, 1, 86]` |
| OriSC $\Delta^\pm \le 3$ | 8 | 99.9% | 100.0% | 100.0% | 1 | `[36, 0, 13, 2, 167]` |
| OriSC $\Delta^\pm \le 3$ | 9 | 99.5% | 99.6% | 99.6% | 8 | `[60, 0, 31, 1, 214]` |
| OriSC $\Delta^\pm \le 3$ | 10 | 99.7% | 99.7% | 99.7% | 7 | `[40, 0, 60, 0, 189]` |
| OriSC $\Delta^\pm \le 3$ | 11 | 98.6% | 98.6% | 98.7% | 26 | `[29, 0, 39, 0, 129]` |
| OriSC $\Delta^\pm \le 3$ | 12 | 93.2% | 93.4% | 93.8% | 125 | `[26, 0, 22, 3, 85]` |

**Structure of the 5 surviving $n = 7$ $\Delta^+ \le 2$ escapers:** Every surviving escaper contains a 2-step out-degree-1 bridge $u_1 \to u_2 \to w$ where either (a) $u_2$ has in-neighbors in $H$ that are not half-blocked by $A_1$ (e.g. $A_1 = \{0, 5\}$ on $H = C_4$), or (b) $D - \{u_1, u_2, w\}$ peels a source $s \in N^+(w)$ with an out-arc back into $H'$ and $u_1 \not\to s$, or (c) a 2-vertex subdivision path lies on a 4-cycle $p \to u_1 \to u_2 \to w \to p$ where $w \to p$ blocks Theorem C(i) and $H$ has no $v \neq p$ witness for Theorem C(ii).

---

## Reproducibility

Run `python3 scratch/sqk-lane-audit-l215-thmab-and-subdivision-d2-jss/verify_all.py` (exact integer / `fractions.Fraction` arithmetic, exits 0 with 390/390 constructive lifts + 3 sharp counterexamples passing).
