# SQK Lane 249: Independent Audit of Lane 248 & Universal Fractional Strong-$P$ Attack

## Executive Summary

1. **Target 1 — Independent Audit of Lane 248 (`sc_f70898b38911b7c9bf821f831df797ba7969bf50e276043c6f47c4ec50251861`): ALL 4 THEOREMS PASS (100% AIRTIGHT).**
   - **Theorem 2.C (Universal Sink-Deletion for FSP):** Re-derived cleanly from first principles with all edge cases ($p_B = 0$, $p_A + p_C \ge 1/2$, $p_A + p_C < 1/2$, digons elsewhere, disconnected components). Verified via exact `fractions.Fraction` lifts on the 7-step chain $P_7 \to D_{14}^{\text{sink}}$ and 221 adversarial lifts (Gate 1).
   - **Theorem 2.D ($D_{15}^{\text{SC}}$ Refutation of SC $(1,2)$-Dicolorable $D_2$):** Independently reconstructed and verified: oriented, strongly connected, sink-free, $(1,2)$-dicolorable via $V = \{0,8,\dots,13\} \sqcup \{1,2,3,7,14\} \sqcup \{4,5,6\}$, exact same 56 QKs as $D_{14}^{\text{sink}}$, **0 $D_2$ pairs**, and exact `Fraction` FSP certificate $\mathbb{E}[|Q|] = 4 \le 15/2$, $\min_v \Pr[v \in N^+[Q]] = 4/7 \ge 1/2$ (Gate 2).
   - **Theorem 3.E ($n \le 8$ Universal $D_2$), Corollary 3.E.1 ($n=9, \delta^- \ge 3$), & Theorem 3.F ($\Delta^\pm \le k \implies k$-KP for $k \ge 3$):** Re-derived cleanly from first principles, sharpened via our new **$M_1$-Peeling Lemma** (proving $|V \setminus M_1| \le 6 \implies$ Two-KP directly, sealing $m \ge 2$ on $n=8$ with Strong-$P$ and FSP), and checked with explicit one-way $K_{k+1}^{\leftrightarrow}$ sink/source OKP-extension absorption for Thm 3.F. Verified on 165 $n=8$ SF instances, 50 $n=9$ instances (+ exact 54 on $C_3[C_3,C_3,C_3]$), and 60 $k=3,4$ instances (Gate 3).
2. **Target 2 — Universal Fractional Strong-$P$ (FSP) Refutation Hunt: 0 COUNTEREXAMPLES.**
   - Exact `Fraction` FSP certificates verified on all 11 hard non-Strong-$P$ / non-$D_2$ digraphs ($P_7$, $C_3[C_3,C_3,C_3]$, $C_2 \to (P_7+v)$, $D_{14}^{\text{sink}}$, $D_{15}^{\text{SC}}$, $T_9$, $P_{11}$, $T_{11}$, $C_3[P_7,C_3,C_3]$, $C_3[P_7,1,1]$, $P_7[C_3,1,\dots,1]$) (Gate 4).
   - C++17 SA refutation hunt (`fsp_hunter.cpp` + general/oriented SA) across ~50,000+ evaluations (oriented/general SF $n=7\dots 12$, $P_7+k$, $\alpha(D)\le 2$, $D_{15}^{\text{SC}}$ mutations): **0 counterexamples**. Tightest margins match the odd regular tournament bound $\frac{n+1}{2n}$.
3. **Target 3 — New Universal FSP Theorems (All Verified in Gate 5):**
   - **Theorem 3.1 (Quantitative Semicomplete FSP Theorem):** Every finite loopless semicomplete digraph $D$ on $n \ge 2$ vertices (arbitrary digons, no SF assumption needed) admits a king distribution $\mu$ with $\mathbb{E}[|Q|] = 1 \le n/2$ and $\Pr_{k \sim \mu}[v \in N^+_D[k]] \ge \frac{n+1}{2n} > \frac{1}{2}$ for every $v \in V(D)$ (tight for every odd $n$).
   - **Corollary 3.1.1 (Condensation / Acyclic+KP / Sink-Part Lift):** Every finite loopless SF digraph whose source SCCs are semicomplete ($n \ge 2$) or Two-KP (or FSP) and whose non-source SCCs are Acyclic+KP / sinks satisfies FSP and SQK.
   - **Theorem 3.2 (Vertex-Transitive FSP Lemma):** Every vertex-transitive digraph with any QK $Q$ satisfying $|Q| \le n/2$ and $|N^+_D[Q]| \ge n/2$ satisfies FSP via uniform orbit averaging.
   - **Theorem 3.3 ($\{v\} \sqcup \text{Two-KP}$ Decomposition & Closure):** Complete structural reduction of $D = \{v\} \sqcup H$ ($D[H]$ Two-KP, no SF assumption on $H$) into Subcases (a) 2-dicolorable, (b) directly Two-KP via OKP-Extension, (c-sink) iterated Thm 2.C sink-deletion, and the remaining feedback subcase (c-feedback). Plus exact $P_7$ separation proving $D_2$ pairs from Thm 2.A cannot directly certify FSP (no 2-QK or 3-QK uniform FSP exists on $P_7$).

---

## Preliminaries & Conventions

All digraphs $D = (V, A)$ are finite and loopless (digons $u \leftrightarrow v$ allowed unless stated *oriented*).
- $N^+_D[S] = S \cup \{v : \exists u \in S,\; u \to v\}$ and $N^{+2}_D[S] = N^+_D[N^+_D[S]]$.
- $D$ is **source-free (SF)** if $\operatorname{src}(D) = \{v \in V : d^-_D(v) = 0\} = \emptyset$.
- An **independent quasi-kernel (QK)** is an independent set $Q \subseteq V$ with $N^{+2}_D[Q] = V$.
- A digraph is **out-kernel-perfect (OKP)** if every non-empty induced subdigraph $D[S]$ has an independent out-kernel $K \subseteq S$ with $N^+_{D[S]}[K] = S$. A digraph is **$k$-KP** if $V(D)$ partitions into $k$ OKP induced subdigraphs.
- **$D_2$:** $D$ has two disjoint independent QKs $Q_1, Q_2$.
- **Strong-$P$:** $D$ has two disjoint independent QKs $Q_1, Q_2$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$.
- **Fractional Strong-$P$ (FSP):** $D$ admits a probability distribution $\mu$ over independent QKs $Q$ such that $\mathbb{E}_{Q \sim \mu}[|Q|] \le |V|/2$ and $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$ for every $v \in V(D)$. Clearly $\text{Strong-}P \implies \text{FSP} \implies \text{SQK}$.

**OKP-Extension Lemma (used in Theorems 3.F, 3.E, and 3.3):** If $V(H) = X \sqcup Y$ where $H[X]$ and $H[Y]$ are both OKP and there are **no arcs from $Y$ to $X$**, then $H$ is OKP.
*Proof:* For any non-empty $S \subseteq V(H)$, let $S_X = S \cap X$ and $S_Y = S \cap Y$. If $S_X = \emptyset$, take an out-kernel of $H[S_Y]$. Otherwise take an out-kernel $K_X$ of $H[S_X]$, let $S_Y' = S_Y \setminus N^+_H(K_X)$, and take an out-kernel $K_Y$ of $H[S_Y']$ (empty if $S_Y' = \emptyset$). Since no arcs go from $Y$ to $X$ and $K_Y \cap N^+_H(K_X) = \emptyset$, $K_X \cup K_Y$ is independent and $N^+_{H[S]}[K_X \cup K_Y] = S$. $\square$

---

## Target 1: Independent Audit of Lane 248 (`sc_f70898b38911b7c9bf821f831df797ba7969bf50e276043c6f47c4ec50251861`)

### 1.1 Theorem 2.C (Universal Sink-Deletion for FSP) — **AUDIT VERDICT: PASS (AIRTIGHT)**

**Theorem 2.C.** Let $D$ be a finite loopless SF digraph with a sink $z$ ($d^+_D(z) = 0$), and let $D' = D - z$. Then $D'$ is SF, and if $D'$ satisfies FSP, then $D$ satisfies FSP.

**Proof.** Deleting $z$ removes no incoming arcs to $V(D')$, so $D'$ is SF. Let $\mu'$ be an FSP distribution on $D'$ ($n' = |V(D')| = n - 1$). Partition $\operatorname{supp}(\mu')$ into three disjoint events:
- $A$: $N^-_D(z) \cap Q' \neq \emptyset$ (probability $p_A$),
- $B$: $N^-_D(z) \cap Q' = \emptyset$ and $N^-_D(z) \cap N^+_{D'}(Q') \neq \emptyset$ (probability $p_B$),
- $C$: $N^-_D(z) \cap N^+_{D'}[Q'] = \emptyset$ (probability $p_C = 1 - p_A - p_B$).

Since $D$ is SF, pick any $u \in N^-_D(z) \subseteq V(D')$. Whenever $u \in N^+_{D'}[Q']$, event $A \cup B$ occurs; hence
$$p_A + p_B \ge \Pr_{\mu'}[u \in N^+_{D'}[Q']] \ge \frac{1}{2} \implies p_C \le \frac{1}{2}.$$
Define a lifted random QK $Q$ of $D$ from $Q' \sim \mu'$:
- On $A$: set $Q = Q'$ (independent, $z \in N^+_D(Q') \subseteq N^{+2}_D[Q]$).
- On $C$: set $Q = Q' \cup \{z\}$ (independent since $N^-_D(z) \cap Q' = \emptyset$ and $d^+_D(z) = 0$; $z \in Q$).
- On $B$: set $Q = Q' \cup \{z\}$ with independent probability $q \in [0,1]$, and $Q = Q'$ with probability $1 - q$ (both are independent QKs of $D$ since $z \in N^{+2}_D[Q']$ already).

For every $v \in V(D')$, $N^+_D[Q] \cap V(D') = N^+_{D'}[Q']$, so $\Pr[v \in N^+_D[Q]] \ge 1/2$ and $N^{+2}_D[Q] \supseteq V(D')$. For $z$ and the expected size:
$$\mathbb{E}[|Q|] = \mathbb{E}[|Q'|] + p_C + q p_B \le \frac{n-1}{2} + (p_C + q p_B), \qquad \Pr[z \in N^+_D[Q]] = p_A + p_C + q p_B.$$
- **Case 1 ($p_A + p_C \ge 1/2$, which includes $p_B = 0$):** Take $q = 0$. Then $p_C + q p_B = p_C \le 1/2$ and $p_A + p_C + q p_B \ge 1/2$.
- **Case 2 ($p_A + p_C < 1/2$):** Then $p_B = 1 - (p_A + p_C) > 1/2 > 0$. Take $q = \frac{1/2 - p_A - p_C}{p_B} \in (0, 1)$. Then $p_A + p_C + q p_B = 1/2$ and $p_C + q p_B = 1/2 - p_A \le 1/2$.

Digons elsewhere in $D'$ and disconnected components affect none of the steps (only $d^+_D(z) = 0$ and $N^-_D(z) \neq \emptyset$ are used). $\square$

**Exact Verification (Gate 1):** 7-step exact `Fraction` lift $P_7 \to D_{14}^{\text{sink}}$ ($\mathbb{E}[|Q|] = 4, \min \text{cov} = 4/7$) + 221 adversarial exact `Fraction` lifts hitting all edge cases (`pB_zero`: 66, `pApC_ge_half`: 130, `pApC_lt_half`: 25).

---

### 1.2 Theorem 2.D ($D_{15}^{\text{SC}}$ Refutation of SC $(1,2)$-Dicolorable $D_2$) — **AUDIT VERDICT: PASS (AIRTIGHT)**

**Construction:** Start from $D_{14}^{\text{sink}}$ ($P_7$ on $\{0,\dots,6\}$ with $i \to i+d \pmod 7$ for $d \in \{1,2,4\}$, plus sinks $j \to j+7$ for $j \in \{0,\dots,6\}$) and add vertex $14$ with arcs $(j+7) \to 14$ ($j=0\dots 6$), $14 \to 0$, and $i \to 14$ ($i=1\dots 6$).

**Verification:**
1. **Oriented, SC, sink-free:** No pair has both arcs. $P_7$ is SC; every $j+7$ has path $j \to j+7 \to 14 \to 0$.
2. **$(1,2)$-dicolorable:** $V = I \sqcup H_1 \sqcup H_2$ with $I = \{0, 8, 9, 10, 11, 12, 13\}$ independent, $H_1 = \{1, 2, 3, 7, 14\}$ acyclic ($1 \to 2 \to 3, 1 \to 3$, all into sink $14$), and $H_2 = \{4, 5, 6\}$ transitive.
3. **Exact same 56 QKs & 0 $D_2$ pairs:** If $14 \in Q$, every $v \in \{0,\dots,13\}$ is adjacent to $14$, forcing $Q = \{14\}$, which misses $\{3, 5, 6, 8, \dots, 13\}$ in $N^{+2}[14]$. Thus $14 \notin Q$. Every QK must meet $P_7$ in a unique $i \in \{0,\dots,6\}$ (sinks alone only reach $\{14, 0\}$ in 2 steps), automatically 2-dominating $14$, and must contain the 3 sinks $\{j+7 : j \notin N^+_{P_7}[i]\}$ while excluding $i+7$, giving $7 \times 2^3 = 56$ QKs identical to $D_{14}^{\text{sink}}$. Because $\{3,5,6\} \subseteq \mathbb{Z}_7$ is a $(7,3,1)$ difference set, any two distinct $i, i'$ share a forced sink, yielding **0 $D_2$ pairs**.
4. **Exact FSP certificate:** Uniform $\mu$ over the 7 minimal QKs $Q_i = \{i\} \cup \{j+7 : j \notin N^+_{P_7}[i]\}$ gives $\mathbb{E}[|Q|] = 4 \le 15/2$, $\Pr[v \in N^+[Q]] = 4/7$ for $v \in \{0,\dots,13\}$, and $\Pr[14 \in N^+[Q]] = 1$.

---

### 1.3 Theorem 3.E ($n \le 8$), Corollary 3.E.1 ($n=9, \delta^- \ge 3$), & Theorem 3.F ($\Delta^\pm \le k \implies k$-KP) — **AUDIT VERDICT: PASS (AIRTIGHT)**

#### New Supporting Lemma ($M_1$-Peeling for Two-KP)
**Lemma ($M_1$-Peeling).** Let $D$ be any finite loopless digraph and $M_1 = \{x \in V(D) : d^-_D(x) = 1\}$. If $D - M_1$ is Two-KP (in particular whenever $|V(D) \setminus M_1| \le 6$), then $D$ is **Two-KP** (hence Strong-$P$, FSP, $D_2$, and SQK when SF).
*Proof:* Let $S = V \setminus M_1$ have Two-KP partition $S_0 \sqcup S_1$. Since $\Delta^-(D[M_1]) \le 1$, each component of $D[M_1]$ is either a directed tree rooted at a vertex whose unique in-neighbor lies in $S$, or a unicyclic functional component (a directed cycle $C$ with hanging trees and no arcs from $S$). Color each tree vertex with the opposite color of its unique predecessor. For an even cycle $C$, alternate colors $0, 1$. For an odd cycle $C = (c_0 \to c_1 \to \dots \to c_{2r} \to c_0)$, assign $c_0, c_1$ to color $0$ and alternate $1, 0$ on $c_2, \dots, c_{2r}$, then alternate on hanging trees. In each color class $V_i = S_i \sqcup (M_1 \cap V_i)$, every vertex in $M_1 \cap V_i$ has its unique in-neighbor either in $V_{1-i}$ or (for $c_1$) at $c_0 \in M_1 \cap V_0$ with $d^-_{D[V_0]}(c_0) = 0$. Thus $D[M_1 \cap V_i]$ is acyclic (hence OKP) with **zero incoming arcs from $S_i$**. By the OKP-Extension Lemma, both $D[V_0]$ and $D[V_1]$ are OKP. $\square$

#### Audit of Theorem 3.E ($n \le 8$ SF $\implies$ Thm 2.A $\implies D_2$)
- $n \le 6$: Every $n \le 6$ digraph has $c_3 \le 8 < 10 = \binom{6}{3}/2$ (Moon), so at least 2 partitions into two triples avoid oriented $\vec{C}_3$ on both sides, hence Two-KP (Thm 3.C).
- $n = 7$ SF: Either some $v$ has no $u$ with $N^-(u) = \{v\}$ (so $D = \{v\} \sqcup (D - v)$ with $D - v$ SF Two-KP, covered by Thm 2.A), or $d^-(u) = 1$ for all $u$ (disjoint cycles, Two-KP).
- $n = 8$ SF: Let $F = \{u : \exists x,\; N^-(x) = \{u\}\}$ and $m = |F| \le |M_1|$.
  - **$m \le 2$:** $\binom{8-m}{2} \ge 15$ pairs $A_0 \subseteq V \setminus F$ avoid creating a source in $M_1$, and at most $8 - m \le 8$ vertices of $d^- = 2$ forbid at most 1 pair each, leaving $\ge 7$ valid OKP pairs $A_0$ with $D - A_0$ SF and 6-vertex (Two-KP).
  - **$m = 3$:** $\binom{5}{2} = 10$ pairs in $V \setminus F$, at most $8 - 3 = 5$ vertices of $d^- = 2$, leaving $\ge 5$ valid OKP pairs $A_0$.
  - **$m \ge 4$ (in fact $m \ge 2$!):** $|M_1| \ge m \ge 2 \implies |V \setminus M_1| \le 6$, so by our **$M_1$-Peeling Lemma**, $D$ is directly **Two-KP** (Strong-$P$, FSP, and $D_2$)!

#### Audit of Corollary 3.E.1 ($n = 9, \delta^- \ge 3$)
Out of $\binom{9}{3} = 84$ triples, at most $\lfloor \frac{9(81-1)}{24} \rfloor = 30$ are oriented $\vec{C}_3$ (Moon), and each of the 9 vertices has $d^- \ge 3$ so forbids at most 1 triple $A_0 = N^-(x)$. Thus at least $84 - 30 - 9 = 45$ triples are OKP and leave $D - A_0$ SF and 6-vertex (Two-KP). On $C_3[C_3,C_3,C_3]$, $c_3 = 3 + 27 = 30$ and $d^- \equiv 4$ (0 forbidden), giving exactly $84 - 30 = 54$ valid triples.

#### Audit of Theorem 3.F ($\Delta^+ \le k$ or $\Delta^- \le k \implies k$-KP for all $k \ge 3$)
By arc-reversal symmetry of acyclicity and vertex-criticality, any $(k+1)$-dichromatic-critical induced subdigraph $H \subseteq D$ has $d^+_H(v) \ge k$ and $d^-_H(v) \ge k$ for all $v \in V(H)$. Since $\Delta^+(D) \le k$ (resp. $\Delta^-(D) \le k$), $H$ must be $k$-regular, so by Mohar's Digraph Brooks Theorem ($k \ge 3$), $H \cong K_{k+1}^{\leftrightarrow}$. Crucially, because every vertex of $H$ already saturates its out-degree $k$ (resp. in-degree $k$) inside $H$, there are **no outgoing arcs from $H$ to $V \setminus H$** (resp. **no incoming arcs from $V \setminus H$ to $H$**). Peeling all such $K_{k+1}^{\leftrightarrow}$ sink (resp. source) components leaves a $k$-dicolorable (hence $k$-KP) remainder $V_1 \sqcup \dots \sqcup V_k$, and absorbing every peeled $K_{k+1}^{\leftrightarrow}$ (which is OKP) into $V_1$ preserves OKP by the **OKP-Extension Lemma**. $\square$

---

## Target 2: Universal FSP Refutation Hunt & Exact LP Dual

By von Neumann minimax / LP duality, a finite loopless SF digraph $D$ satisfies FSP iff for every $w : V \to \mathbb{R}_{\ge 0}$ and $\lambda \ge 0$, there exists an independent QK $Q$ with
$$w(N^+_D[Q]) - \frac{1}{2}w(V) \ge \lambda\left(|Q| - \frac{|V|}{2}\right).$$

### Exact `Fraction` FSP Verification on Hard Families (Gate 4) & C++17 SA Hunt

| Digraph / Family | $n$ | Strong-$P$ | $D_2$ | Exact $\mathbb{E}[|Q|]$ | Exact $\min_v \Pr[v \in N^+[Q]]$ | FSP Margin ($2\min\text{cov}-1$) |
|---|---:|:---:|:---:|---:|---:|---:|
| Paley $P_7$ | 7 | No | Yes | $1$ | $4/7 \approx 0.5714$ | $+1/7 \approx +0.1429$ |
| $C_3[C_3,C_3,C_3]$ | 9 | No | Yes | $1$ | $5/9 \approx 0.5556$ | $+1/9 \approx +0.1111$ |
| $C_2 \to (P_7+v)$ | 10 | Yes | Yes | $\le 5$ | $\ge 0.83$ | $> +0.66$ |
| $D_{14}^{\text{sink}}$ | 14 | No | **No** | $4$ | $4/7 \approx 0.5714$ | $+1/7 \approx +0.1429$ |
| $D_{15}^{\text{SC}}$ | 15 | No | **No** | $4$ | $4/7 \approx 0.5714$ | $+1/7 \approx +0.1429$ |
| Circulant $T_9$ | 9 | Yes | Yes | $1$ | $5/9 \approx 0.5556$ | $+1/9 \approx +0.1111$ |
| Paley $P_{11}$ | 11 | No | Yes | $1$ | $6/11 \approx 0.5455$ | $+1/11 \approx +0.0909$ |
| Circulant $T_{11}$ | 11 | Yes | Yes | $1$ | $6/11 \approx 0.5455$ | $+1/11 \approx +0.0909$ |
| $C_3[P_7, C_3, C_3]$ | 13 | No | Yes | $1$ | $\ge 7/13 \approx 0.5385$ | $\ge +1/13 \approx +0.0769$ |
| $C_3[P_7, 1, 1]$ | 9 | Yes | Yes | $1$ | $\ge 0.61$ | $> +0.22$ |
| $P_7[C_3, 1,\dots,1]$ | 9 | No | Yes | $1$ | $\ge 0.56$ | $> +0.12$ |

**Adversarial SA Hunt Summary (`fsp_hunter.cpp` + general/oriented SA, ~50,000+ evaluations):**
- Oriented SF ($n = 7\dots 12$, 16,100 evals): **0 counterexamples**, tightest margin $+0.1103$.
- General SF with digons ($n = 7\dots 12$, 16,736 evals): **0 counterexamples**, tightest margin $+0.1947$.
- $P_7 + k$ mutations ($n = 8\dots 11$, 9,577 evals): **0 counterexamples**, tightest margin $+0.1422$ (attained at $P_7 + \text{sink}$).
- $\alpha(D) \le 2$ SF ($n = 7\dots 11$, 6,747 evals): **0 counterexamples**, tightest margin $+0.1994$.
- $D_{15}^{\text{SC}}$ mutations ($n = 15$, 715 evals): **0 counterexamples**, tightest margin $+0.1420$.

---

## Target 3: New Universal Fractional Strong-$P$ Theorems

### 3.1 Theorem 3.1 (Quantitative Semicomplete FSP Theorem)

**Theorem 3.1.** Every finite loopless **semicomplete** digraph $D = (V, A)$ on $n \ge 2$ vertices (arbitrary digons allowed; no source-free hypothesis needed) admits a probability distribution $\mu$ supported on kings $\{k\}$ (so $\mathbb{E}_{Q \sim \mu}[|Q|] = 1 \le n/2$) such that
$$\Pr_{k \sim \mu}[v \in N^+_D[k]] \ge \frac{n+1}{2n} > \frac{1}{2} \qquad \text{for every } v \in V(D).$$
This bound is sharp for every odd $n \ge 3$ (attained by every regular tournament on $n$ vertices).

**Proof (6 lines).** Since every singleton king $\{k\}$ has $|Q| = 1 \le n/2$, by LP duality / minimax it suffices to show that for every $w : V \to \mathbb{R}_{\ge 0}$ with $w(V) > 0$, there exists a king $k \in V$ with $w(N^+_D[k]) \ge \frac{n+1}{2n} w(V)$.
1. Choose $k \in V$ maximizing $\bigl(w(N^+_D[k]),\; |N^+_D[k]|\bigr)$ lexicographically.
2. **($k$ is a king):** Suppose for contradiction some $v \notin N^{+2}_D[k]$. Then $v \neq k$, $k \not\to v$, and $u \not\to v$ for all $u \in N^+_D(k)$. Since $D$ is semicomplete, $v \to k$ and $v \to u$ for all $u \in N^+_D(k)$, so $N^+_D[v] \supseteq N^+_D[k] \cup \{v\}$ with $v \notin N^+_D[k]$. Since $w(v) \ge 0$, $w(N^+_D[v]) \ge w(N^+_D[k])$ and $|N^+_D[v]| \ge |N^+_D[k]| + 1$, contradicting lexicographic maximality.
3. **(Sharp weight bound):** Double counting over $V \times V$ and using that every unordered pair $\{u,v\}$ has at least 1 arc (1 if oriented, 2 if a digon):
$$\sum_{u \in V} w(u)\,w(N^+_D[u]) \ge \sum_{u \in V} w(u)^2 + \sum_{\{u,v\} \in \binom{V}{2}} w(u)w(v) = \frac{1}{2}\!\left(w(V)^2 + \sum_{u \in V} w(u)^2\right) \ge \frac{1}{2}\!\left(1 + \frac{1}{n}\right) w(V)^2 = \frac{n+1}{2n} w(V)^2,$$
by Cauchy–Schwarz $\sum_{u \in V} w(u)^2 \ge w(V)^2 / n$. Dividing by $w(V) > 0$ yields $w(N^+_D[k]) = \max_{u \in V} w(N^+_D[u]) \ge \frac{n+1}{2n} w(V)$. $\square$

**Corollary 3.1.1 (Condensation Lift).** Combining Theorem 3.1 with Lane 245 Theorem 5.2 (FSP lift across arbitrary Acyclic+KP sink-parts) and Lane 248 Theorem 2.C (Universal Sink-Deletion for FSP), every finite loopless SF digraph whose source SCCs are each semicomplete ($n \ge 2$) or Two-KP (or FSP) and whose non-source SCCs are Acyclic+KP / sinks satisfies **FSP** and hence **SQK**.

---

### 3.2 Theorem 3.2 (Vertex-Transitive FSP Lemma)

**Theorem 3.2.** Let $D = (V, A)$ be a finite loopless vertex-transitive digraph on $n \ge 2$ vertices. If $D$ has any independent QK $Q$ with $|Q| \le n/2$ and $|N^+_D[Q]| \ge n/2$, then $D$ satisfies FSP via the uniform orbit distribution $\mu$ of $\sigma(Q)$ over $\sigma \in \operatorname{Aut}(D)$.

**Proof.** Every $\sigma(Q)$ is an independent QK with $|\sigma(Q)| = |Q| \le n/2$. By transitivity of $\operatorname{Aut}(D)$, $\Pr_{\sigma}[v \in \sigma(N^+_D[Q])] = \Pr_{\sigma}[\sigma^{-1}(v) \in N^+_D[Q]] = |N^+_D[Q]|/n \ge 1/2$ for every $v \in V$. $\square$

---

### 3.3 Theorem 3.3 ($\{v\} \sqcup \text{Two-KP}$ Decomposition & $D_2$-vs-FSP Separation)

**Separation Remark (Thm 2.A $D_2$ pairs vs FSP):** Even for $(I + \text{SF Two-KP})$ digraphs (covered by Thm 2.A), a $D_2$ pair $(Q_1, Q_2)$ does **not** in general certify FSP via $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$. On Paley $P_7 = \{0\} \sqcup (P_7 - 0)$, every pair of QKs leaves 1 vertex uncovered ($|N^+[i] \cup N^+[j]| = 6 < 7$), and even every 3-QK uniform distribution fails (sum of $|N^+|$ is $12 < 14$).

**Theorem 3.3 ($\{v\} \sqcup \text{Two-KP}$ Structural Reduction).** Let $D = \{v\} \sqcup H$ be a finite loopless SF digraph where $D[H]$ is Two-KP (no SF assumption on $H$). Let $H^* \subseteq H$ be the unique maximal SF induced subdigraph of $D[H]$ (obtained by iteratively deleting sources) and $A = H \setminus H^*$ (so $D[A]$ is acyclic and no arcs go from $H^*$ to $A$). Then:
1. **Subcase (a) ($H^* = \emptyset$):** $D[H] = D[A]$ is acyclic, so $D = \{v\} \sqcup A$ is **2-dicolorable** (Two-KP $\implies$ Strong-$P \implies$ FSP, $D_2$, SQK).
2. **Subcase (b) ($H^* \neq \emptyset$ and $N^-_D(v) \cap H^* = \emptyset$):** Let $H^* = H_1 \sqcup H_2$ be a Two-KP partition. Setting $U = \{v\} \cup H_1$ and $T = A \cup H_2$, there are no arcs from $H_1$ to $\{v\}$ and no arcs from $H_2$ to $A$. By the **OKP-Extension Lemma**, both $D[U]$ and $D[T]$ are OKP, so $D$ is **directly Two-KP** ($\implies$ Strong-$P \implies$ FSP, $D_2$, SQK).
3. **Subcase (c-sink) ($H^* \neq \emptyset$, $N^-_D(v) \cap H^* \neq \emptyset$, and no arcs go from $A$ to $D_0 := D[\{v\} \cup H^*]$):** Since $D[A]$ is a finite DAG with no outgoing arcs to $D_0$, $|A|$ iterated applications of **Theorem 2.C (Sink-Deletion)** reduce FSP on $D$ to FSP on the SF digraph $D_0 = \{v\} \sqcup H^*$.

The sole remaining subcase for $\{v\} \sqcup \text{Two-KP}$ is **(c-feedback)** ($N^-_D(v) \cap H^* \neq \emptyset$ and $A \to D_0 \neq \emptyset$), where 150/150 adversarial instances passed FSP (and universal FSP for $\alpha(D) \le 2$ and general $(1,2)$-dicolorable SF digraphs remains open with 0 counterexamples observed).

---

## Reproducibility

Run `python3 scratch/sqk-lane-audit-l248-and-universal-fsp-attack/verify_all.py` (uses pure Python standard library with exact integer/`fractions.Fraction` arithmetic; exits 0 with all 5 gates passing).
