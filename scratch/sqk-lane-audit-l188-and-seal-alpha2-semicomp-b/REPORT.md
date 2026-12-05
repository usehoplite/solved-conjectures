# SQK Lane 189 Report: Independent Audit of Lane 188, Acyclic-One-Way Semicomplete-$B$ & $|B| \le 2$ Closures for $\alpha(D) \le 2$, and Swapped Source-Absorbed $R(u)$ Closure on $\Delta^-(D) \le 3$

## Executive Summary

1. **Independent Audit of Lane 188 (`sc_aca75f177dea96278d3ca68aaae3862e0c249727f958d73aa595067e88b473f1`)**:
   - **1.1 Full-Coverage $S(H)$-Relaxed $\mathrm{JointStrongSim}(H)$ & $H_6$ Catch**: **100% AIRTIGHT.** Independently verified that naive 50/50 recursion without coverage on $S(H_2)$ gives $\Pr[3 \in N^+[Q]] = 1/4 < 1/2$ on $H_6$, while the strengthened Full-Coverage recursive 50/50 proof holds unconditionally (including digons, sinks, empty $S_1$, disconnected/non-SC digraphs). Verified constructively in exact `Fraction` arithmetic on $H_6$ and 40 source-bearing digraphs.
   - **1.2 Theorem A1 & Corollary A2 (Zero-Induction $|V \setminus K(D)| \le 1$ $\alpha(D) \le 2$ Closure)**: **100% AIRTIGHT.** Re-proved cleanly with zero induction (handling $z \in P$, $z \in M$, $\delta^-(D) = 1$, digons, sinks). Verified in exact `Fraction` on 30 $|V \setminus K(D)| = 1$ instances.
   - **1.3 Theorem B (Semicomplete Non-King Obstruction)**: **PARTIAL — 3 PRECISION CATCHES.**
     - *Verified core*: In any $\alpha(D) \le 2$, $\delta^-(D) \ge 2$ minimal counterexample $(D, P, M, w)$ with semicomplete $B = V \setminus K(D)$, we have $w(B \cap P) > w(M)$ (when $w(P \setminus B) > 0$), $w(M) > 0$, and a unique heavy king $v^* \in K(D) \cap M$ with $w(v^*) > w(M)/2$ such that **$V \setminus N[u] = \{v^*\}$** (unique *non-neighbor*) for every $u \in B \cap P$ with $w(N^+[u] \cap P) > w(P)/2$.
     - *Catch B1*: $V \setminus N[u] = \{v^*\}$ does **not** force $U(u) = \{v^*\}$. Explicit exact witnesses (`W8_vstar_in_U_proper` with $U(u) = \{1, 7\}, v^* = 1$ and `W10_vstar_not_in_U` with $U(u) = \{8\}, v^* = 4 \notin U(u)$) are $\alpha(D) \le 2$, $\delta^-(D) \ge 2$, SC, semicomplete-$B$, no-GID, no-GNID.
     - *Catch B2*: The proposed $\{u, z\}$ contradiction ($z \in N^-(v^*) \setminus N^-[u]$) fails in both regimes: when $v^* \in U(u)$ and $V \setminus N[u] = \{v^*\}$, every $z \in N^-(v^*)$ satisfies $z \to u$ so $N^-(v^*) \setminus N^-[u] = \emptyset$ always, and $(v^*, u)$ fails GNID whenever $N(u) \not\subseteq N(v^*)$ (explicit witness `W7_Ueq_noGNID`); when $v^* \notin U(u)$, every $z \in U(u)$ satisfies $z \to u$ and $v^* \to z$.
     - *Catch B3*: The stronger claim $w(B \cap P) > w(P)/2$ does not follow from Weighted IS Domination on $K(D) \cap P$ and $\{u, v^*\}$ alone (which only yield $w(B \cap P) > w(M)$, permitting arbitrarily small $w(B \cap P)/w(P)$ when $D[B \cap P]$ contains a one-way $C_3$).
   - **1.4 Theorems C & C2 (Direct 50/50 Source-Absorbed $R(u)$ Closure & $U^{**}_{\mathrm{peel}}$)**: **100% AIRTIGHT** (with notation clarified: $H'_u = H_u - S_0$, $S_1 = S(H'_u)$, $R(u) \subseteq S_0 \cup N^+_{H'_u}(S_1)$ for Thm C and $R(u) \subseteq N^+_{H_u}(S_0) \cap N^+_{H'_u}(S_1)$ for Thm C2). Verified constructively in exact `Fraction` on 60 Thm C instances (27 with $|R(u)| \ge 2$, 56 with digons) and 30 Thm C2 couplings.

2. **Target 2 — New $\alpha(D) \le 2$ Closures via Weight-Shifting**:
   - **New Theorem 2.1 (Semicomplete-$B$ One-Way-Cycle Obstruction)**: In any $\alpha(D) \le 2$, $\delta^-(D) \ge 2$ minimal counterexample $(D, P, M, w)$ with semicomplete $B = V \setminus K(D)$, the induced subdigraph $D[B \cap P]$ **must contain a directed cycle of strictly one-way arcs** (in particular, $|B \cap P| \ge 3$).
   - **New Corollary 2.2 (Complete Closure of Acyclic-One-Way Semicomplete-$B$ & All Semicomplete $|B| \le 2$ with $\delta^-(D) \ge 2$)**: Every source-free $\alpha(D) \le 2$ digraph with $\delta^-(D) \ge 2$ whose non-king set $B$ is semicomplete with no directed cycle of strictly one-way arcs (including **all $|B| \le 2$ semicomplete-$B$ digraphs**, sealing the $|B| = 2$ semicomplete regime) satisfies $\mathrm{JointStrongSim}(D)$.
   - **New Theorem 2.3 (Zero-Induction Closure of Non-Adjacent $|B| = 2$ with $U(u_1) \cap U(u_2) = \emptyset$)**: Every source-free $\alpha(D) \le 2$ digraph (arbitrary $\delta^-(D) \ge 1$) with $B = \{u_1, u_2\}$ non-adjacent and $U(u_1) \cap U(u_2) = \emptyset$ satisfies $\mathrm{JointStrongSim}(D)$ directly.
   - *Exact remaining obstructions for $\alpha(D) \le 2$*: (i) Semicomplete-$B$ ($\delta^- \ge 2$): only $|B \cap P| \ge 3$ with a strictly one-way directed cycle in $D[B \cap P]$; (ii) $|B| = 2$ ($\delta^- \ge 2$): only non-adjacent $B = \{u_1, u_2\}$ with $U(u_1) \cap U(u_2) \ne \emptyset$.

3. **Target 3 — $\Delta^-(D) \le 3$ Strongly Connected Escaping Digraphs & New Theorem C-Swap**:
   - **Exact Exhaustive Certification ($n \le 4$)**: Across all labeled SC digraphs with $\Delta^-(D) \le 3$ on $n = 2$ (1 SC), $n = 3$ (18 SC), and $n = 4$ (1,606 SC), exactly $0, 0, 42$ escape `{GID, GNID, Thm C, U**_peel}` (and $0$ with $\delta^-(D) \ge 2$ escape at $n \le 4$). Thus the exact smallest escaping SC $\Delta^-(D) \le 3$ digraph has **$n = 4$** ($C_4$, $\delta^- = 1$), and the exact smallest with $\delta^-(D) \ge 2$ has **$n = 5$** ($C_5(1, 2)$, 2-regular circulant).
   - **New Theorem C-Swap (Swapped 50/50 Source-Absorbed $R(u)$ Closure)**: Swapping which branch carries $u$ ($\frac{1}{2}(\{u\} \cup S_0 \cup \mu_1) + \frac{1}{2}(S_1 \cup \mu_2)$) directly proves $\mathrm{JointStrongSim}(D)$ whenever $R(u) \subseteq N^+_{H_u}(S_0)$, $R(u) \cap S_1 \ne \emptyset$, and $S_0 \subseteq N^+_D[S_1] \cup N^+_D(N^+_D(S_1))$. Closes 4.0%–23.9% of random $\Delta^-(D) \le 3$ SC digraphs escaping `{GID, GNID, Thm C, U**_peel}` across $n = 6..10$; constructively verified in exact `Fraction` on 30 instances.

---

## Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless digraph (digons $u \leftrightarrow v$ and sinks permitted unless stated). Denote $N^+(v) = \{w : v \to w\}$, $N^+[v] = \{v\} \cup N^+(v)$, $N^-(v) = \{w : w \to v\}$, $N^-[v] = \{v\} \cup N^-(v)$, $N(v) = N^+(v) \cup N^-(v)$, and $N[v] = \{v\} \cup N(v)$. For any induced subdigraph $H$, $S(H) = \{v \in V(H) : d^-_H(v) = 0\}$. A **quasi-kernel (QK)** of $D$ is an independent set $Q \subseteq V$ with $V = N^+[Q] \cup N^+(N^+[Q])$; $\mathcal{QK}(D)$ is the family of all QKs of $D$.

A source-free digraph $D$ satisfies **$\mathrm{JointStrongSim}(D)$** if there exists a probability distribution $\mu$ on $\mathcal{QK}(D)$ such that $\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2}$ and $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge \frac{1}{2}$ for all $v \in V$. By LP duality (Farkas' Lemma, reducing $\min(a(v), b(v))$ on each vertex), $\mathrm{JointStrongSim}(D)$ fails if and only if there exists a **Farkas witness** $(P, M, w)$ consisting of a partition $V = P \sqcup M$ and weights $w : V \to \mathbb{R}_{\ge 0}$ with $w(V) > 0$ such that every $Q \in \mathcal{QK}(D)$ satisfies:

```math
w(N^+[Q] \cap P) + w(M \setminus Q) < \frac{1}{2} w(P) + \frac{1}{2} w(M) = \frac{1}{2} w(V).
```

Denote $K(D) = \{v \in V : U(v) = \emptyset\}$ where $U(v) = \{x \in V : \mathrm{dist}_D(v, x) \ge 3\}$, and $B = V \setminus K(D)$.

**Lemma 0 (Weighted IS Domination for $\alpha(H) \le 2$, L180/L182).** Let $H$ be any finite loopless digraph with $\alpha(H) \le 2$ and vertex weights $w : V(H) \to \mathbb{R}_{\ge 0}$ with $W = w(V(H)) > 0$. Then there exists a non-empty independent set $I \subseteq \mathrm{supp}(w)$ ($|I| \in \{1, 2\}$) such that $w(N^+_H[I]) > \frac{1}{2} W$.

*Proof.* Restrict to $V^+ = \mathrm{supp}(w)$. For each $x \in V^+$, let $A_x = V^+ \setminus N[x]$; since $\alpha(H) \le 2$, $H[A_x]$ is semicomplete. If $A_x = \emptyset$, set $I_x = \{x\}$; otherwise choose $y_x \in A_x$ maximizing $w(N^+_H[y] \cap A_x)$, which satisfies $w(N^+_H[y_x] \cap A_x) > \frac{1}{2} w(A_x)$ by double counting $\sum_{y \in A_x} w(y) w(N^+_{A_x}[y]) \ge \frac{1}{2} w(A_x)^2 + \frac{1}{2}\sum_{y \in A_x} w(y)^2$, and set $I_x = \{x, y_x\}$. Then

```math
\sum_{x \in V^+} w(x)\, w(N^+_H[I_x]) \ge \sum_{x \in V^+} w(x)\!\left(w(N^+_H[x]) + \frac{1}{2} w(A_x)\right) \ge \frac{1}{2} W^2 + \frac{1}{2} \sum_{x \in V^+} w(x)^2 > \frac{1}{2} W^2,
```

so some $x \in V^+$ satisfies $w(N^+_H[I_x]) > \frac{1}{2} W$, with $I_x \subseteq \mathrm{supp}(w)$. $\blacksquare$

---

## Target 1: Independent Audit of Lane 188 (`sc_aca75f177dea96278d3ca68aaae3862e0c249727f958d73aa595067e88b473f1`)

### 1.1 Full-Coverage $S(H)$-Relaxed $\mathrm{JointStrongSim}(H)$ & $H_6$ Catch — **100% AIRTIGHT**

**$H_6$ Refutation of Naive Recursion.** Let $H_6$ have $V = \{0, 1, 2, 3, 4, 5\}$ and arcs $0 \to 1 \to 2 \to 3 \to 4 \leftrightarrow 5,\ 4 \to 2$. Then $S_0 = S(H_6) = \{0\}$, $H_1 = H_6 - N^+[0] = \{2, 3, 4, 5\}$ (source-free), $H'_6 = H_6 - S_0 = \{1, 2, 3, 4, 5\}$ has $S_1 = \{1\}$, and $H_2 = H'_6 - N^+_{H'_6}[1] = \{3, 4, 5\}$ has $S(H_2) = \{3\}$. If the recursion on $H_2$ only guarantees coverage on $V(H_2) \setminus S(H_2) = \{4, 5\}$ (using $\{4\}$ w.p. $1/2$ and $\{5\}$ w.p. $1/2$), while $H_1$ uses $\{4\}$ w.p. $1/2$ and $\{2, 5\}$ w.p. $1/2$, then the 50/50 mixture on $H_6$ is $\frac{1}{4}\{0,4\} + \frac{1}{4}\{0,2,5\} + \frac{1}{4}\{1,4\} + \frac{1}{4}\{1,5\}$, which gives $\Pr[3 \in N^+[Q]] = \frac{1}{4} < \frac{1}{2}$ even though $3 \notin S(H_6)$.

**Theorem 1.1 (Full-Coverage $S(H)$-Relaxed $\mathrm{JointStrongSim}(H)$).** Assume every source-free induced subdigraph of $H$ satisfies $\mathrm{JointStrongSim}$. Then there exists a distribution $\mu$ over $S(H)$-relaxed QKs of $H$ (independent sets $Q \subseteq V(H)$ that 2-reach $V(H) \setminus S(H)$) such that for **every** $v \in V(H)$ (including $v \in S(H)$):

```math
\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+_H[Q]] \ge \frac{1}{2}.
```

*Proof (induction on $|V(H)|$).* If $S(H) = \emptyset$ (including $V(H) = \emptyset$ with $Q = \emptyset$), $\mathrm{JointStrongSim}(H)$ applies directly. Otherwise $S_0 = S(H) \ne \emptyset$ is independent. Set $H_1 = H - N^+_H[S_0]$, $H' = H - S_0$, $S_1 = S(H') \subseteq N^+_H(S_0)$, and $H_2 = H' - N^+_{H'}[S_1]$. Both $|V(H_1)|, |V(H_2)| < |V(H)|$, so induction gives Full-Coverage relaxed distributions $\mu_1$ on $H_1$ and $\mu_2$ on $H_2$. Set $\mu = \frac{1}{2}(S_0 \cup \mu_1) + \frac{1}{2}(S_1 \cup \mu_2)$.

1. *Independence*: $S_0$ has in-degree 0 in $H$ and $V(H_1) \cap N^+_H[S_0] = \emptyset$, so $S_0 \cup Q_1$ is independent; $S_1$ has in-degree 0 in $H'$ and $V(H_2) \cap N^+_{H'}[S_1] = \emptyset$, so $S_1 \cup Q_2$ is independent.
2. *$S(H)$-relaxed QK*: In Branch 1, $S_0$ 1-reaches $N^+_H[S_0]$ and 2-reaches $S(H_1)$ (every $s \in S(H_1)$ has an $H$-in-neighbor in $N^+_H(S_0)$), while $Q_1$ 2-reaches $V(H_1) \setminus S(H_1)$. In Branch 2, $S_1$ 1-reaches $N^+_{H'}[S_1]$ and 2-reaches $S(H_2)$, while $Q_2$ 2-reaches $V(H_2) \setminus S(H_2)$; thus $S_1 \cup Q_2$ 2-reaches all of $V(H') = V(H) \setminus S_0$. (If $S_1 = \emptyset$, $H_2 = H'$ is source-free and $Q_2$ is a full QK of $H'$.)
3. *Inclusion $\le 1/2$*: For $v \in S_0$, $\Pr = \frac{1}{2}(1 + 0) = \frac{1}{2}$. For $v \in S_1 \subseteq N^+_H(S_0)$, $\Pr = \frac{1}{2}(0 + 1) = \frac{1}{2}$. For $v \in N^+_H(S_0) \setminus S_1$, $\Pr \le \frac{1}{2}(0 + \frac{1}{2}) = \frac{1}{4}$. For $v \in V(H_1)$, $\Pr \le \frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2}$.
4. *Coverage $\ge 1/2$*: For $v \in N^+_H[S_0]$, Branch 1 covers $v$ w.p. 1 ($\Pr \ge \frac{1}{2}$). For $v \in V(H_1) \cap N^+_H(S_1)$, Branch 2 covers $v$ w.p. 1 ($\Pr \ge \frac{1}{2}$). For $v \in V(H_1) \cap V(H_2)$, Full-Coverage induction on both $\mu_1$ and $\mu_2$ (crucially including $S(H_1)$ and $S(H_2)$!) gives $\Pr \ge \frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2}$. $\blacksquare$

### 1.2 Theorem A1 & Corollary A2 (Zero-Induction $|V \setminus K(D)| \le 1$ $\alpha(D) \le 2$ Closure) — **100% AIRTIGHT**

**Theorem A1.** Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ and $|V \setminus K(D)| \le 1$ satisfies $\mathrm{JointStrongSim}(D)$ (with zero induction, arbitrary digons, sinks, and $\delta^-(D) \ge 1$).

*Proof.* Assume for contradiction a Farkas witness $(P, M, w)$ with $w(V) > 0$ fails $(\star)$ for every $Q \in \mathcal{QK}(D)$. If $V = K(D)$, the claim follows from Lemma 0 on $D[P]$ (when $w(P) > 0$) or two distinct kings (when $w(P) = 0$, as $|V| \ge 2$). Now let $V \setminus K(D) = \{u\}$, so $|V| \ge 3$, $|K(D)| \ge 2$, and $U(u) \ne \emptyset$.

1. *$u \in P$ and $w(M) < w(u)$*: If $w(P \setminus \{u\}) = 0$: if $w(P) = 0$, two distinct kings contradict $(\star)$; if $w(P) = w(u) > 0$, pick $x \in N^-(u) \subseteq K(D)$ (source-free). Then $\{x\} \in \mathcal{QK}(D)$ has score $w(u) + w(M \setminus \{x\})$, so $(\star)$ forces $x \in M$ and $w(x) > \frac{1}{2} w(V)$; then any king $y \in K(D) \setminus \{x\}$ has score $\ge w(x) > \frac{1}{2} w(V)$, contradiction. Hence $w(P \setminus \{u\}) > 0$. Lemma 0 on $P \setminus \{u\} \subseteq K(D)$ yields $I' \in \mathcal{QK}(D)$ with $I' \cap M = \emptyset$ and score $> \frac{1}{2} w(P \setminus \{u\}) + w(M)$, so $(\star)$ forces $u \in P$ and $w(M) < w(u)$.
2. *$w(N^+[u] \cap P) > \frac{1}{2} w(V)$ and $N[u] = V$*: Define $w'$ on $P$ by $w'(u) = w(u) - w(M) > 0$ and $w'(v) = w(v)$ for $v \in P \setminus \{u\}$. Lemma 0 on $(D[P], w')$ gives non-empty independent $I \subseteq P$ with $w'(N^+[I] \cap P) > \frac{1}{2}(w(P) - w(M))$. If $I \ne \{u\}$, then $I$ contains a king, so $I \in \mathcal{QK}(D)$, $I \cap M = \emptyset$, and score $\ge w'(N^+[I] \cap P) + w(M) > \frac{1}{2} w(V)$, contradiction. Thus $I = \{u\}$, yielding $w(N^+[u] \cap P) = w'(N^+[u] \cap P) + w(M) > \frac{1}{2} w(V)$. If any $y \in V \setminus \{u\}$ is non-adjacent to $u$, then $Q = \{u, y\} \in \mathcal{QK}(D)$ (as $y \in K(D)$) has score $\ge w(N^+[u] \cap P) > \frac{1}{2} w(V)$, contradiction. Hence $u$ is adjacent to all of $V \setminus \{u\}$.
3. *Contradiction via $z \in U(u)$*: Pick any $z \in U(u) \subseteq K(D)$. Since $u \not\to z$ and $N[u] = V$, $z \to u$; for every $y \in N^-(z)$, $y \notin N^+[u]$ (else $\mathrm{dist}(u, z) \le 2$), so $y \to u$. Thus $N^-[z] \subseteq N^-(u)$. Let $S = (P \setminus \{u\}) \cup \{z\} \subseteq K(D)$, with $w^*(v) = w(v)$ for $v \in P \setminus \{u, z\}$, $w^*(z) = w(z) + w(u)$ if $z \in P$, and $w^*(z) = w(u) - w(z) > 0$ if $z \in M$. Lemma 0 on $(D[S], w^*)$ gives $I \subseteq S \subseteq K(D)$ ($I \in \mathcal{QK}(D)$) with $w^*(N^+_S[I]) > \frac{1}{2}(w(P) - w(z)\mathbf{1}_{z \in M})$. If $z \notin N^+_S[I]$, then $I \cap M = \emptyset$ and score $> \frac{1}{2}(w(P) - w(z)\mathbf{1}_{z \in M}) + w(M) \ge \frac{1}{2} w(V)$. If $z \in N^+_S[I]$, then $N^-[z] \subseteq N^-(u)$ implies $u \in N^+[I] \cap P$; adding $w(M \setminus I) \ge w(M) - w(z)\mathbf{1}_{z \in M}$ again gives score $> \frac{1}{2} w(V)$, contradiction. $\blacksquare$

**Corollary A2.** Every $\alpha(D) \le 2$ minimal counterexample to $\mathrm{JointStrongSim}(D)$ (even without $\delta^-(D) \ge 2$) satisfies $|V \setminus K(D)| \ge 2$.

### 1.3 Theorem B (Semicomplete Non-King Obstruction) — **PARTIAL / 3 PRECISION CATCHES**

**Verified Core of Theorem B.** Let $(D, P, M, w)$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ with $\alpha(D) \le 2$, $\delta^-(D) \ge 2$, and semicomplete $B = V \setminus K(D)$. Then:
1. $w(P) > 0$ (by L184: every source-free $\alpha(D) \le 2$ digraph has two disjoint QKs), and if $w(P \setminus B) > 0$ then $w(B \cap P) > w(M)$ (Lemma 0 on $P \setminus B \subseteq K(D)$).
2. There exists a unique heavy king $v^* \in K(D) \cap M$ with $w(v^*) > \frac{1}{2} w(M)$ (hence $w(M) > 0$) such that for every $u \in B \cap P$ with $w(N^+[u] \cap P) > \frac{1}{2} w(P)$, the set of vertices non-adjacent to $u$ is **exactly** $V \setminus N[u] = \{v^*\}$ (if $y \in V \setminus N[u]$, semicompleteness of $B$ forces $y \in K(D)$, so $\{u, y\} \in \mathcal{QK}(D)$ forces $y \in M$ and $w(y) > \frac{1}{2} w(M)$; if $V \setminus N[u] = \emptyset$, any $z \in U(u)$ gives $z \to u$ and $N^-(z) \subseteq N^-(u)$ with $D - u$ source-free, contradicting no-GID).

**Three Precision Catches:**
- **Catch B1 ($V \setminus N[u] = \{v^*\}$ does NOT imply $U(u) = \{v^*\}$):** A vertex $z \in U(u) \setminus \{v^*\}$ can satisfy $z \to u$ and $v^* \to z$ (preventing GID!). Both $v^* \in U(u) \subsetneq V$ with $|U(u)| \ge 2$ and $v^* \notin U(u)$ occur in $\alpha(D) \le 2$, $\delta^-(D) \ge 2$, SC, semicomplete-$B$, no-GID, no-GNID digraphs:
  - `W8_vstar_in_U_proper` ($n = 8$, $u = 0$, $v^* = 1$, $V \setminus N[0] = \{1\}$, $U(0) = \{1, 7\}$): `adj = [[2,3],[2,5,7],[6],[2,4,5,6],[0,3,6,7],[0,2,3,7],[0,1,5],[0,1,4]]`.
  - `W10_vstar_not_in_U` ($n = 10$, $u = 0$, $v^* = 4$, $V \setminus N[0] = \{4\}$, $U(0) = \{8\}$): `adj = [[3,5,7],[0,2,6,8],[0,4,5,6,8],[1,2,4,6,9],[1,6,7,8],[1,2,3,4,9],[0,1,5,7,8,9],[3,5,6,9],[0,2,4,7],[0,1,4,5]]`.
- **Catch B2 (Why the proposed $\{u, z\}$ contradiction fails):** When $v^* \in U(u)$ and $V \setminus N[u] = \{v^*\}$, every $z \in N^-(v^*)$ satisfies $u \not\to z$ and $z \ne v^*$, hence $z \to u$; thus $N^-(v^*) \subseteq N^-(u)$ and $N^-(v^*) \setminus N^-[u] = \emptyset$ **always**. Moreover, GNID deleting $u$ via dominator $v^*$ requires $N(u) \subseteq N(v^*)$ (the reverse of $N(v^*) \subseteq N(u)$), which fails whenever $v^*$ has a non-neighbor $y \ne u$:
  - `W7_Ueq_noGNID` ($n = 7$, $u = 4$, $v^* = 2$, $V \setminus N[4] = U(4) = \{2\}$, $N^-(2) = \{1,6\} \subseteq \{0,1,6\} = N^-(4)$, $3 \in N(4) \setminus N(2)$): `adj = [[3,4,6],[0,2,3,4],[0,5],[0,5,6],[3,5],[0,1],[1,2,4,5]]`.
- **Catch B3 ($w(B \cap P) > w(P)/2$ is not forced by $K \cap P$ domination + $\{u, v^*\}$):** Lemma 0 on $K \cap P$ only yields $w(B \cap P) > w(M)$. If $B \cap P$ is a one-way $C_3$ of weights $(1, 1, 1)$, $w(M) = w(v^*) = 2.9$, and $K \cap P$ is a large regular tournament of total weight $100$ (so $w(B \cap P) = 3 \ll 51.5 = w(P)/2$), every $I' \subseteq K \cap P$ has score $\approx 50 + 2.9 = 52.9 < 52.95 = w(V)/2$ and every $\{u_i, v^*\}$ has score $< 52.95$.

### 1.4 Theorems C & C2 (Direct 50/50 Source-Absorbed $R(u)$ Closure & $U^{**}_{\mathrm{peel}}$) — **100% AIRTIGHT**

For any vertex $u \in V(D)$ in a source-free digraph $D$, set $H_u = D - N^+[u]$, $R(u) = N^-(u) \setminus N^+(u) \subseteq V(H_u)$, $S_0 = S(H_u)$, $H_1 = H_u - N^+_{H_u}[S_0]$, $H'_u = H_u - S_0$ (denoted $H_2$ in Lane 188's Thm C/C2), $S_1 = S(H'_u)$, and $H_2 = H'_u - N^+_{H'_u}[S_1]$. Assuming every proper source-free induced subdigraph satisfies $\mathrm{JointStrongSim}$, Theorem 1.1 provides Full-Coverage relaxed distributions $\mu_1$ on $H_1$ and $\mu_2$ on $H_2$.

- **Theorem C:** If $R(u) \cap S_0 \ne \emptyset$ and $R(u) \subseteq S_0 \cup N^+_{H'_u}(S_1)$, then $\mu = \frac{1}{2}(S_0 \cup \mu_1) + \frac{1}{2}(\{u\} \cup S_1 \cup \mu_2)$ satisfies $\mathrm{JointStrongSim}(D)$: Branch 1 is independent and 1-covers $u$ (hence 2-reaches $N^+(u)$) via $r \in R(u) \cap S_0$; Branch 2 is independent because $(S_1 \cup V(H_2)) \cap (S_0 \cup N^+_{H'_u}(S_1)) = \emptyset$, and $u$ 2-reaches $S_0$ (as $D$ is source-free); marginals on $V(H_u)$ match Theorem 1.1, while $u$ has $\Pr[u \in Q] = \frac{1}{2}, \Pr[u \in N^+[Q]] = 1$ and $N^+(u)$ has $\Pr[\in Q] = 0, \Pr[\in N^+[Q]] \ge \frac{1}{2}$.
- **Theorem C2:** If $R(u) \subseteq N^+_{H_u}(S_0) \cap N^+_{H'_u}(S_1)$ (including $R(u) = \emptyset$), then $Q_H \sim \mu_{H_u}$ avoids $R(u)$ with probability $q_u = 1$, so $\mu_u = \{u\} \cup \mu_{H_u}$ is a distribution over full QKs of $D$. For any adjacent $u, v \in U^{**}_{\mathrm{peel}}(D)$ (say $u \to v$), $v \notin Q$ w.p. 1 in $\mu_u$ and $u \notin Q$ w.p. 1 in $\mu_v$ (whether $v \to u$ or $u \in R(v)$), so $\frac{1}{2}\mu_u + \frac{1}{2}\mu_v$ directly proves $\mathrm{JointStrongSim}(D)$. Hence $U^{**}_{\mathrm{peel}}(D)$ is independent in any minimal counterexample.

---

## Target 2: New $\alpha(D) \le 2$ Closures (Acyclic-One-Way Semicomplete-$B$ & $|B| \le 2$)

### New Theorem 2.1 (Semicomplete-$B$ One-Way-Cycle Obstruction)
Let $(D, P, M, w)$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ with $\alpha(D) \le 2$, $\delta^-(D) \ge 2$, and semicomplete non-king set $B = V \setminus K(D)$. Then the induced subdigraph $D[B \cap P]$ **contains a directed cycle of strictly one-way arcs** (in particular, $|B \cap P| \ge 3$).

*Proof.* Suppose for contradiction that the strictly one-way arc relation $x \prec y$ ($x \to y$ and $y \not\to x$) on $B_P = B \cap P$ is acyclic. Then $\prec$ extends to a linear order $u_1, u_2, \dots, u_k$ of $B_P$ such that for all $1 \le i < j \le k$, $u_j \not\prec u_i$; since $B$ is semicomplete, this implies **$u_i \to u_j$ for all $1 \le i < j \le k$**.

- **Case 1: $w(P \setminus B) = 0$.** Since $w(P) > 0$ (L184), $w(B_P) = w(P) > 0$. By $u_1 \to u_j$ for all $j > 1$, $w(N^+[u_1] \cap P) = w(P) > \frac{1}{2} w(P)$, so by Theorem B (verified core), $V \setminus N[u_1] = \{v^*\}$ with $v^* \in K(D) \cap M$. Thus $Q_1 = \{u_1, v^*\} \in \mathcal{QK}(D)$ has score $\ge w(P) + w(M) - w(v^*)$. By L184 (two disjoint QKs exist), there exists $Q_2 \in \mathcal{QK}(D)$ with $v^* \notin Q_2$, giving score $\ge w(M \setminus Q_2) \ge w(v^*)$. Summing yields $\mathrm{score}(Q_1) + \mathrm{score}(Q_2) \ge w(P) + w(M) = w(V)$, contradicting $(\star)$.
- **Case 2: $w(P \setminus B) > 0$.** By Theorem B (verified core), $w(B_P) > w(M)$. Let $m \in \{1, \dots, k\}$ be the largest index such that $\sum_{j=m}^k w(u_j) > w(M)$. Define modified weights $w'$ on $P$ by:
  - $w'(v) = w(v)$ for all $v \in (K(D) \cap P) \cup \{u_1, \dots, u_{m-1}\}$,
  - $w'(u_j) = 0$ for all $j > m$,
  - $w'(u_m) = \sum_{j=m}^k w(u_j) - w(M) > 0$.

  Then $0 \le w' \le w$ pointwise on $P$, and $w'(P) = w(P) - w(M) > 0$. Apply Lemma 0 to $(D[P], w')$ to obtain a non-empty independent set $I \subseteq \mathrm{supp}(w')$ with $w'(N^+[I] \cap P) > \frac{1}{2}(w(P) - w(M))$.
  - If $I$ contains a king, then $I \in \mathcal{QK}(D)$ and $I \cap M = \emptyset$, so $w(N^+[I] \cap P) + w(M) \ge w'(N^+[I] \cap P) + w(M) > \frac{1}{2} w(V)$, contradicting $(\star)$.
  - Otherwise $I \subseteq B_P \cap \mathrm{supp}(w') \subseteq \{u_1, \dots, u_m\}$. Since $B$ is semicomplete, $I = \{u_i\}$ for some $i \le m$. Because $u_i \to u_j$ for all $j > i$, the entire set $\{u_m, u_{m+1}, \dots, u_k\}$ lies in $N^+[u_i] \cap P$. Since $w - w'$ is supported entirely on $\{u_m, \dots, u_k\}$ with total mass $w(M)$,
    ```math
    w(N^+[u_i] \cap P) = w'(N^+[u_i] \cap P) + w(M) > \frac{1}{2}(w(P) - w(M)) + w(M) = \frac{1}{2} w(V) \ge \frac{1}{2} w(P).
    ```
    By Theorem B (verified core), $V \setminus N[u_i] = \{v^*\}$ with $v^* \in K(D) \cap M$, so $Q = \{u_i, v^*\} \in \mathcal{QK}(D)$ has score $\ge w(N^+[u_i] \cap P) > \frac{1}{2} w(V)$, contradicting $(\star)$. $\blacksquare$

### New Corollary 2.2 (Complete Closure of Acyclic-One-Way Semicomplete-$B$ & All Semicomplete $|B| \le 2$, $\delta^-(D) \ge 2$)
Every source-free $\alpha(D) \le 2$ digraph $D$ with $\delta^-(D) \ge 2$ whose non-king set $B = V \setminus K(D)$ is semicomplete and has no directed cycle of strictly one-way arcs (in particular, **every semicomplete-$B$ digraph with $|B| \le 2$**) satisfies $\mathrm{JointStrongSim}(D)$.

### New Theorem 2.3 (Zero-Induction Closure of Non-Adjacent $|B| = 2$ with $U(u_1) \cap U(u_2) = \emptyset$)
Every source-free $\alpha(D) \le 2$ digraph $D$ (arbitrary $\delta^-(D) \ge 1$) with $B = \{u_1, u_2\}$ non-adjacent and $U(u_1) \cap U(u_2) = \emptyset$ satisfies $\mathrm{JointStrongSim}(D)$ directly.

*Proof.* Here $Q^* = \{u_1, u_2\} \in \mathcal{QK}(D)$. Assume a Farkas witness $(P, M, w)$ fails $(\star)$; by L184, $w(P) > 0$.
- If $|B \cap P| = 0$: Lemma 0 on $P \subseteq K(D)$ contradicts $(\star)$.
- If $|B \cap P| = 2$: Lemma 0 on $D[P]$ gives non-empty independent $I \subseteq P$ with $w(N^+[I] \cap P) > \frac{1}{2} w(P)$. If $I$ contains a king, $I \in \mathcal{QK}(D)$ contradicts $(\star)$; if $I \subseteq \{u_1, u_2\}$, then $Q^* \supseteq I$ has $Q^* \cap M = \emptyset$ and score $> \frac{1}{2} w(P) + w(M) \ge \frac{1}{2} w(V)$, contradiction.
- If $|B \cap P| = 1$ (WLOG $u_1 \in P, u_2 \in M$): if $w(P \setminus \{u_1\}) = 0$, $Q^*$ has score $\ge w(P) + w(M) - w(u_2)$ while a QK $Q_2$ avoiding $u_2$ (L184) has score $\ge w(u_2)$, summing to $\ge w(V)$. If $w(P \setminus \{u_1\}) > 0$, Lemma 0 on $P \setminus \{u_1\}$ gives $w(M) < w(u_1)$; shifting $w'(u_1) = w(u_1) - w(M) > 0$ and applying Lemma 0 to $(D[P], w')$ forces $I = \{u_1\}$ and $w(N^+[u_1] \cap P) > \frac{1}{2} w(V)$, so $Q^* = \{u_1, u_2\}$ has score $> \frac{1}{2} w(V)$, contradiction. $\blacksquare$

---

## Target 3: $\Delta^-(D) \le 3$ Strongly Connected Digraphs & New Theorem C-Swap

### Exhaustive Small-$n$ Certification ($n \le 4$) & Minimal Escaping Witnesses
Exhaustive enumeration over all labeled strongly connected digraphs with $\Delta^-(D) \le 3$ on $n \in \{2, 3, 4\}$ certifies:

| $n$ | Labeled SC ($\Delta^- \le 3$) | Escape `{GID, GNID, Thm C, U**_peel}` | Escape with $\delta^-(D) \ge 2$ |
|---:|---:|---:|---:|
| 2 | 1 | 0 | 0 |
| 3 | 18 | 0 | 0 |
| 4 | 1,606 | 42 | 0 |

- **Exact smallest escaping SC $\Delta^-(D) \le 3$ digraph**: $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$, $n = 4$, $\delta^- = \Delta^- = 1$).
- **Exact smallest escaping SC $\Delta^-(D) \le 3$ digraph with $\delta^-(D) \ge 2$**: $C_5(1, 2)$ ($i \to i+1, i+2 \pmod 5$, $n = 5$, $\delta^- = \Delta^- = 2$).

### New Theorem C-Swap (Swapped 50/50 Source-Absorbed $R(u)$ Closure)
Let $D$ be a source-free digraph whose proper source-free induced subdigraphs all satisfy $\mathrm{JointStrongSim}$. If there exists $u \in V(D)$ such that (with $H_u = D - N^+[u]$, $S_0 = S(H_u)$, $H'_u = H_u - S_0$, $S_1 = S(H'_u)$):
1. $R(u) \subseteq N^+_{H_u}(S_0)$,
2. $R(u) \cap S_1 \ne \emptyset$, and
3. $S_0 \subseteq N^+_D[S_1] \cup N^+_D(N^+_D(S_1))$ (every $s_0 \in S_0$ is at distance $\le 2$ from $S_1$ in $D$),

then $\mu = \frac{1}{2}(\{u\} \cup S_0 \cup \mu_1) + \frac{1}{2}(S_1 \cup \mu_2)$ directly proves $\mathrm{JointStrongSim}(D)$.

*Proof.* In Branch 1, $S_0 \cup Q_1$ is disjoint from $N^+_{H_u}(S_0) \supseteq R(u)$ and is a full QK of $H_u$, so $\{u\} \cup S_0 \cup Q_1$ is an independent full QK of $D$. In Branch 2, $S_1 \cup Q_2$ is independent, 2-reaches $V(H_u) \setminus S_0$ in $H_u$, 2-reaches $S_0$ in $D$ by (3), and 1-covers $u$ (hence 2-reaches $N^+(u)$) via $r \in R(u) \cap S_1$. Marginals on $V(H_u)$ match Theorem 1.1; $u$ has $\Pr[\in Q] = \frac{1}{2}, \Pr[\in N^+[Q]] = 1$; $N^+(u)$ has $\Pr[\in Q] = 0, \Pr[\in N^+[Q]] \ge \frac{1}{2}$. $\blacksquare$

**Random $\Delta^-(D) \le 3$ SC Benchmark (4,000 trials per $n$, seed 2026):**

| $n$ | SC | No-GID/GNID | Escape `{GID, GNID, C, U**}` | Closed by **New Thm C-Swap** | Rescue rate |
|---:|---:|---:|---:|---:|---:|
| 6 | 2,614 | 237 | 46 | 11 | 23.9% |
| 7 | 2,300 | 413 | 149 | 23 | 15.4% |
| 8 | 1,968 | 507 | 215 | 23 | 10.7% |
| 9 | 1,711 | 513 | 258 | 18 | 7.0% |
| 10 | 1,481 | 546 | 346 | 14 | 4.0% |

---

## Exact Verification Receipt

Run `python3 scratch/sqk-lane-audit-l188-and-seal-alpha2-semicomp-b/verify_all.py`: all 3 suites pass in 100% exact integer and `fractions.Fraction` arithmetic (exit code 0), and `git status --short` confirms zero tracked repository or Lean files were modified.
