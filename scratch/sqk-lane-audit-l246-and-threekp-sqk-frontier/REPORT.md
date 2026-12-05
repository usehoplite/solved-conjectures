# SQK Lane 248: Independent Audit of Lane 246 & The Three-KP / Fractional Strong-$P$ Frontier

## Executive Summary

This report delivers:
1. **Independent First-Principles Audit of Lane 246 (`thr_59853cda7dec4417ba026e2d212b2fc2`)** — all three headline results (Theorem 2.A, Theorem 2.B, and Lemma 3.B / Theorems 3.A & 3.C) are **VERIFIED (PASS)** with complete line-by-line proofs, edge-case checks (digons, sinks, non-strongly-connected digraphs, $A_k \cap B_k = \emptyset$, and cross-arcs $A_k \leftrightarrow B_k$), and exact-arithmetic verification in `verify_all.py`.
2. **New Theorem 2.C (Universal Sink-Deletion for Fractional Strong-$P$)** — a 5-line exact probabilistic lift proving that Fractional Strong-$P$ reduces 100% to **sink-free** digraphs (and for any hereditary class such as $(1,2)$-dicolorable or Three-KP digraphs).
3. **New Theorem 2.D ($D_{15}^{\text{SC}}$ Refutation)** — an explicit 15-vertex **oriented, strongly connected, sink-free, $(1,2)$-dicolorable** digraph with 56 independent quasi-kernels, **0 disjoint QK pairs** (refuting universal $D_2$ even for strongly connected $(1,2)$-dicolorable digraphs), yet satisfying **Fractional Strong-$P$** ($\mathbb{E}[|Q|] = 4 \le 15/2$, $\min_v \Pr[v \in N^+[Q]] = 4/7 \ge 1/2$). Combined with 520 exact-`Fraction` witnesses on $(1,2)$-dicolorable SF digraphs with $\operatorname{src}(H) \neq \emptyset$ (0 failures), this establishes **Fractional Strong-$P$** (rather than $D_2$) as the right universal target when $\operatorname{src}(H) \neq \emptyset$.
4. **New Theorem 3.E (Universal Zero-Induction $D_2$ for ALL $n \le 8$ SF Digraphs)**, **Corollary 3.E.1** ($n = 9$ with $\delta^-(D) \ge 3$, including the non-Two-KP digraph $C_3[C_3,C_3,C_3]$), and **New Theorem 3.F** ($\Delta^+(D) \le 3$ or $\Delta^-(D) \le 3 \implies D$ is Three-KP, generalizing to $\Delta^\pm \le k \implies k$-KP for all $k \ge 3$).

> **Epistemic Hygiene Note:** Universal theorems (2.A, 2.C, 3.A, 3.C, 3.E, Cor. 3.E.1, 3.F) are established by the **complete mathematical proofs** below; `verify_all.py` independently tests their constructive algorithms and invariants on sampled adversarial instances. Refutations (2.B, 2.D) are proved both **algebraically** and by **exhaustive exact integer / `fractions.Fraction` verification** over all independent quasi-kernels. The 520-instance Fractional Strong-$P$ sweep is **exact-witness computational evidence**, not a proof of the universal $(1,2)$-dicolorable Fractional Strong-$P$ conjecture, which remains open.

---

## Summary Table of Audited & New Results

| ID | Statement | Status | Proof / Verification Basis |
|---|---|---|---|
| **L246 Thm 2.A** | $D = I \sqcup H$, $D[I]$ OKP, $D[H]$ SF & Two-KP, $I \subseteq N^+(H) \implies D_2$ & SQK | **AUDIT PASS** | Complete proof below + 260 adversarial instances (incl. multi-step absorption) |
| **L246 Thm 2.B** | $D_{14}^{\text{sink}}$: oriented, SF, $\Delta^-=3, \Delta^+=4$, $(1,2)$-dicol, 0 $D_2$ pairs, FSP holds | **AUDIT PASS** | Algebraic proof + exhaustive 56-QK & exact `Fraction` FSP check |
| **L246 Thm 3.A** | $\Delta^+(D) \le 2$ or $\Delta^-(D) \le 2 \implies D$ is Two-KP | **AUDIT PASS** | Complete proof (2-line vertex-criticality + Brooks + OKP Closure) + 100 instances |
| **L246 Thm 3.C** | Every digraph on $n \le 6$ vertices is Two-KP; sharp at $P_7$ | **AUDIT PASS** | 4-line Moon's formula proof ($c_3 \le 8 < 10$) + 180 instances + exhaustive $P_7$ |
| **NEW Thm 2.C** | Sink-deletion preserves Fractional Strong-$P$ (reduces FSP to sink-free digraphs) | **PROVED** | 5-line exact probabilistic lift + 112 exact `Fraction` lifts (incl. $P_7 \to D_{14}^{\text{sink}}$) |
| **NEW Thm 2.D** | $D_{15}^{\text{SC}}$: 15v oriented, SC, sink-free, $(1,2)$-dicol, 0 $D_2$ pairs, FSP holds | **PROVED** | Algebraic proof + exhaustive 56-QK & exact `Fraction` FSP check (+ $D_{16}^{\text{sf}}$) |
| **NEW Thm 3.E** | Every SF digraph on $n \le 8$ vertices is covered by Thm 2.A ($\implies D_2$ & SQK) | **PROVED** | Complete case-split proof ($m \le 2$, $m = 3$, $m \ge 4$) + 210 adversarial $n=8$ instances |
| **NEW Cor 3.E.1** | Every $n = 9$ digraph with $\delta^-(D) \ge 3$ (incl. $C_3[C_3,C_3,C_3]$) is covered by Thm 2.A | **PROVED** | Moon's formula proof ($84 - 9 - 30 = 45$ valid triples) + $C_3[C_3,C_3,C_3]$ + 50 instances |
| **NEW Thm 3.F** | $\Delta^+(D) \le k$ or $\Delta^-(D) \le k \implies D$ is $k$-KP (in particular $\Delta^\pm \le 3 \implies$ Three-KP) | **PROVED** | Complete proof (vertex-criticality + Digraph Brooks + OKP Closure) + 80 instances |
| **Frontier 2A** | Does every $(1,2)$-dicolorable SF digraph satisfy Fractional Strong-$P$? | **OPEN** | 520/520 exact `Fraction` FSP witnesses with $\operatorname{src}(H) \neq \emptyset$ (0 failures) |

---

## Preliminaries & Notation

All digraphs $D = (V, E)$ are finite and loopless (digons $u \leftrightarrow v$ are allowed unless $D$ is stated to be *oriented*).
- $N^+(v) = \{w : v \to w\}$, $N^+[v] = \{v\} \cup N^+(v)$, $N^-(v) = \{u : u \to v\}$.
- $D$ is **source-free (SF)** if $d^-(v) \ge 1$ for all $v \in V$; **sink-free** if $d^+(v) \ge 1$ for all $v \in V$.
- An **out-kernel** $K \subseteq V$ is an independent set with $N^+[K] = V$. A digraph $D$ is **out-kernel-perfect (OKP)** if every induced subdigraph of $D$ has an out-kernel. (Every independent set, acyclic digraph, odd-cycle-free digraph, and symmetric digraph is OKP; OKP is hereditary.)
- $D$ is **$k$-KP** if $V(D)$ can be partitioned into $k$ subsets $P_1 \sqcup \dots \sqcup P_k$ such that each $D[P_i]$ is OKP.
- $D$ is **$(1, 2)$-dicolorable** if $V = I \sqcup U \sqcup T$ with $I$ independent and $D[U], D[T]$ acyclic (a special case of Three-KP).
- An **independent quasi-kernel (QK)** $Q \subseteq V$ is an independent set with $N^+[N^+[Q]] = V$.
- **$D_2$**: $D$ has two disjoint independent QKs $Q_1, Q_2$ (which immediately implies SQK: $2\min(|Q_1|, |Q_2|) \le |V|$).
- **Strong-$P$**: $D$ has two disjoint independent QKs $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V$.
- **Fractional Strong-$P$ (FSP)**: there is a probability distribution $\mu$ over independent QKs of $D$ such that $\mathbb{E}_{Q \sim \mu}[|Q|] \le |V|/2$ and $\Pr_{Q \sim \mu}[v \in N^+[Q]] \ge 1/2$ for every $v \in V$. (Strong-$P$ implies FSP via the uniform distribution on $\{Q_1, Q_2\}$; FSP implies SQK by averaging.)

### Helper Lemma (OKP Closure Lemma)
> **Lemma 1 (OKP Closure).** Let $D[X \sqcup Y]$ be a loopless digraph such that $D[X]$ is OKP, $D[Y]$ is OKP, and there are **no arcs from $X$ to $Y$**. Then $D[X \cup Y]$ is OKP.

*Proof.* Let $W \subseteq X \cup Y$ be non-empty, and write $W_X = W \cap X$, $W_Y = W \cap Y$. Since $D[Y]$ is OKP, $D[W_Y]$ has an out-kernel $K_Y$ (taking $K_Y = \emptyset$ if $W_Y = \emptyset$). Set $W_X' = W_X \setminus N^+_D(K_Y)$. Since $D[X]$ is OKP, $D[W_X']$ has an out-kernel $K_X$. Let $K = K_X \cup K_Y$.
- *Independence:* $K_X$ and $K_Y$ are independent; there are no arcs $K_Y \to K_X$ by definition of $W_X'$; there are no arcs $K_X \to K_Y$ because there are no arcs $X \to Y$.
- *Out-domination:* Every $y \in W_Y$ lies in $N^+_{D[W_Y]}[K_Y] \subseteq N^+_{D[W]}[K]$. Every $x \in W_X$ lies either in $N^+_D(K_Y)$ or in $W_X' \subseteq N^+_{D[W_X']}[K_X] \subseteq N^+_{D[W]}[K]$.

Thus $K$ is an out-kernel of $D[W]$, so $D[X \cup Y]$ is OKP. $\square$

---

## Target 1: Independent Audit of Lane 246

### 1.1 Audit of Lane 246 Theorem 2.A (Iterated OKP-Absorption $\implies$ Universal $D_2$ & SQK)

> **Theorem 2.A (Lane 246).** Let $D = (V, E)$ be a finite loopless digraph with a partition $V = I \sqcup H$ such that:
> 1. $D[H]$ is source-free and Two-KP ($H = U_0 \sqcup T_0$ with $D[U_0], D[T_0]$ OKP),
> 2. $D[I]$ is OKP,
> 3. every $v \in I$ has an in-neighbor in $H$ (i.e., $I \subseteq N^+(H)$).
>
> Then $D$ has a pair of disjoint independent quasi-kernels $(Q_1, Q_2)$ (hence $D_2$ and SQK).

**Independent Proof & Edge-Case Audit.**
Maintain a partition $V = H_k \sqcup R_k$ with $H_k = U_k \sqcup T_k$ satisfying three invariants:
- (I1) $H \subseteq H_k$ and $R_k \subseteq I$ (so $D[R_k]$ is OKP by heredity),
- (I2) $D[H_k]$ is source-free,
- (I3) $D[U_k]$ and $D[T_k]$ are both OKP.

At $k = 0$, $(H_0, R_0, U_0, T_0) = (H, I, U_0, T_0)$ satisfies (I1)–(I3).

At step $k$, apply Lane 243 Theorem 2.2 (Two-KP $\implies$ Strong-$P$) to the source-free Two-KP digraph $D[H_k]$ with initial partition $(U_k, T_k)$. This yields a refined Two-KP partition $H_k = U_k^* \sqcup T_k^*$ (both OKP) and disjoint independent QKs $Q_1, Q_2$ of $D[H_k]$ such that:
```math
T_k^* \subseteq N^+_{D[H_k]}[Q_1], \qquad U_k^* \subseteq N^+_{D[H_k]}[Q_2].
```
Define the two absorption sets:
```math
A_k = \{v \in R_k : N^-_D(v) \cap U_k^* = \emptyset\}, \qquad B_k = \{v \in R_k : N^-_D(v) \cap T_k^* = \emptyset\}.
```
- **Edge Case 1 ($A_k \cap B_k = \emptyset$):** If $v \in A_k \cap B_k$, then $N^-_D(v) \cap H_k = N^-_D(v) \cap (U_k^* \cup T_k^*) = \emptyset$. Since $H \subseteq H_k$, this implies $N^-_D(v) \cap H = \emptyset$, contradicting hypothesis (3). Hence $A_k \cap B_k = \emptyset$ always.
- **Termination Case ($A_k = B_k = \emptyset$):** Every $v \in R_k$ has an in-neighbor $u \in U_k^* \subseteq N^+_{D[H_k]}[Q_2]$ and an in-neighbor $t \in T_k^* \subseteq N^+_{D[H_k]}[Q_1]$. Thus every $v \in R_k$ is within distance $2$ of both $Q_1$ and $Q_2$. Since $Q_1, Q_2 \subseteq H_k$ are already disjoint independent QKs of $D[H_k]$, they are disjoint independent QKs of all of $D$.
- **Absorption Case ($A_k \cup B_k \neq \emptyset$):** Set $U_{k+1} = U_k^* \cup A_k$, $T_{k+1} = T_k^* \cup B_k$, $H_{k+1} = H_k \cup A_k \cup B_k$, and $R_{k+1} = R_k \setminus (A_k \cup B_k)$.
  - *Disjointness & (I1):* Since $A_k \cap B_k = \emptyset$ and $(A_k \cup B_k) \cap H_k = \emptyset$, $U_{k+1} \sqcup T_{k+1} = H_{k+1}$ is a valid partition, $H \subseteq H_{k+1}$, and $|R_{k+1}| < |R_k|$.
  - *(I2) Source-freeness:* Every $h \in H_k$ already has an in-neighbor in $H_k \subseteq H_{k+1}$; every $v \in A_k \cup B_k \subseteq I$ has an in-neighbor in $H \subseteq H_{k+1}$.
  - **Edge Case 2 (Cross-arcs between $A_k$ and $B_k$, digons, sinks) & (I3) OKP:** Arcs between $A_k$ and $B_k$ do not affect either $D[U_{k+1}]$ or $D[T_{k+1}]$ because $U_{k+1} \cap B_k = \emptyset$ and $T_{k+1} \cap A_k = \emptyset$. By definition of $A_k$, there are **zero arcs from $U_k^*$ to $A_k$**, and $D[A_k]$ is OKP (hereditary from $D[I]$). By Lemma 1 (OKP Closure), $D[U_k^* \cup A_k]$ is OKP. Symmetrically, there are **zero arcs from $T_k^*$ to $B_k$**, and $D[B_k]$ is OKP, so $D[T_k^* \cup B_k]$ is OKP.

Since $|R_k|$ strictly decreases at each absorption step, the process terminates in at most $|I|$ absorption steps (at most $|I| + 1$ calls to Theorem 2.2). $\square$

**Verdict:** **PASS (100% rigorous).** Exercised in `verify_all.py` Gate 1 on 260 adversarial instances across 5 families (independent $I$, acyclic $I$, digon-rich symmetric $I$, forced multi-step absorption, and disconnected/sink-rich instances), including verified multi-step absorption instances.

---

### 1.2 Audit of Lane 246 Theorem 2.B ($D_{14}^{\text{sink}}$ Refutation)

> **Theorem 2.B (Lane 246).** Let $D_{14}^{\text{sink}}$ be the 14-vertex digraph obtained from the Paley tournament $P_7$ on $\{0,\dots,6\}$ (arcs $i \to (i+d) \bmod 7$ for $d \in \{1, 2, 4\}$) by attaching 7 pendant sinks $i \to i + 7$ ($i \in \{0,\dots,6\}$). Then $D_{14}^{\text{sink}}$ is oriented, source-free, has $\Delta^- = 3$, $\Delta^+ = 4$, is $(1,2)$-dicolorable, has exactly 56 independent QKs and **0 disjoint QK pairs**, yet satisfies SQK ($|Q_{\min}| = 4 \le 7$) and Fractional Strong-$P$.

**Independent Algebraic Proof.**
- *$(1,2)$-dicoloring:* $I = \{0, 8, 9, 10, 11, 12, 13\}$ (independent), $U = \{1, 2, 3, 7\}$ (acyclic: $1 \to 2 \to 3$, $1 \to 3$, $7$ isolated in $U$), $T = \{4, 5, 6\}$ (acyclic: $4 \to 5 \to 6$, $4 \to 6$).
- *Complete QK characterization:* Let $Q$ be any independent QK of $D_{14}^{\text{sink}}$. Since $\{7,\dots,13\}$ are sinks, $Q \cap \{0,\dots,6\} \neq \emptyset$; since $P_7$ is a tournament, $|Q \cap \{0,\dots,6\}| = 1$, say $Q \cap \{0,\dots,6\} = \{i\}$.
  In $P_7$, $N^+_{P_7}[i] = \{i, i+1, i+2, i+4\} \pmod 7$, so the 3 sinks $\{j+7 : j \in M_i\}$ where $M_i = \{i+3, i+5, i+6\} \pmod 7$ are at distance $3$ from $i$ and **must** lie in $Q$. Meanwhile $i + 7 \notin Q$ (as $i \to i+7$), and each of the 3 remaining sinks $\{j+7 : j \in \{i+1, i+2, i+4\}\}$ can be independently included or excluded ($7 \times 2^3 = 56$ independent QKs).
- *Zero $D_2$ pairs:* Take any two independent QKs $Q_1, Q_2$ with $Q_1 \cap P_7 = \{i\}$ and $Q_2 \cap P_7 = \{j\}$. If $i = j$, then $i \in Q_1 \cap Q_2$. If $i \neq j$, since $M_0 = \{3, 5, 6\}$ is a $(7, 3, 1)$-difference set in $\mathbb{Z}_7$, the two distinct translates $M_i$ and $M_j$ intersect in a unique element $k \in \mathbb{Z}_7$, so $k + 7 \in Q_1 \cap Q_2$. Hence $Q_1 \cap Q_2 \neq \emptyset$ for all pairs!
- *SQK & Fractional Strong-$P$:* The 7 minimal QKs $Q_i = \{i\} \cup \{j+7 : j \in M_i\}$ have $|Q_i| = 4 \le 7$. Under the uniform distribution $\mu$ on $\{Q_0, \dots, Q_6\}$, $\mathbb{E}[|Q|] = 4 \le 7$, and every vertex $v \in V(D_{14}^{\text{sink}})$ satisfies $\Pr[v \in N^+[Q]] = 4/7 \ge 1/2$ (each $v \in P_7$ lies in $N^+[i]$ for 4 choices of $i$; each sink $k+7$ lies in $Q_i$ for 3 choices of $i$ and in $N^+(Q_k)$ for $i = k$). $\square$

**Verdict:** **PASS (100% rigorous).** Exhaustively confirmed in `verify_all.py` Gate 2.

---

### 1.3 Audit of Lane 246 Theorem 3.A & Theorem 3.C

> **Theorem 3.A (Lane 246).** Every finite loopless digraph $D$ with $\Delta^+(D) \le 2$ or $\Delta^-(D) \le 2$ is Two-KP.

**Independent Proof.**
Let $S \subseteq V(D)$ be the union of all symmetric odd cycles $C_{2r+1}^{\leftrightarrow}$ ($r \ge 1$) in $D$. Since $\Delta^+(D) \le 2$ (resp. $\Delta^-(D) \le 2$), every vertex $s \in S$ uses all $2$ of its out-arcs (resp. in-arcs) inside its symmetric odd cycle. Thus:
1. Distinct components of $S$ have no arcs between them, so $D[S]$ is symmetric and hence OKP.
2. There are **zero arcs from $S$ to $V \setminus S$** (if $\Delta^+ \le 2$) or **zero arcs from $V \setminus S$ to $S$** (if $\Delta^- \le 2$).
3. Claim: $D' = D - S$ is 2-dicolorable. Indeed, let $H$ be any vertex-critical 3-dichromatic subdigraph of $D'$. Every $v \in V(H)$ must have $d^+_H(v) \ge 2$ (else 2-dicolor $H - v$ and give $v$ a color different from its $\le 1$ out-neighbor) and $d^-_H(v) \ge 2$ (else avoid its $\le 1$ in-neighbor). Since $\sum d^-_H = \sum d^+_H \le 2|V(H)|$, we get $d^+_H(v) = d^-_H(v) = 2$ for all $v \in V(H)$. By Digraph Brooks' Theorem (Harutyunyan & Mohar, *SIAM J. Discrete Math.* 25(1), 2011, Cor. 2.3), the only connected 3-dichromatic digraphs with $\Delta^+, \Delta^- \le 2$ are symmetric odd cycles $C_{2r+1}^{\leftrightarrow}$, contradicting $H \subseteq D - S$.

Hence $V(D') = U_0 \sqcup T_0$ with $D[U_0], D[T_0]$ acyclic (OKP). By Lemma 1 (OKP Closure, applied with no arcs $S \to T_0$ or no arcs $T_0 \to S$), $D[T_0 \cup S]$ is OKP. Thus $(U_0, T_0 \cup S)$ is a Two-KP partition of $D$. $\square$

> **Theorem 3.C (Lane 246).** Every loopless digraph $D$ on $n \le 6$ vertices is Two-KP, and this is sharp at $P_7$.

**Independent Proof.**
Since Two-KP is hereditary, it suffices to prove $n = 6$.
1. Every loopless digraph on $\le 2$ vertices is OKP. A 3-vertex loopless digraph $D[A]$ fails to be OKP iff it has no out-kernel, which requires $d^-(u) \ge 1$ and $d^+(u) \le 1$ for every $u \in A$, i.e., $d^-(u) = d^+(u) = 1$ for all $u \in A$: $D[A] \cong \vec{C}_3$ (an induced oriented 3-cycle with no digons).
2. Complete $D$ to a 6-vertex tournament $T$ by replacing each digon with one arbitrary arc and orienting each non-edge arbitrarily. Every induced $\vec{C}_3$ of $D$ remains a directed 3-cycle of $T$. By Moon's formula (1968),
```math
c_3(D) \le c_3(T) = \binom{6}{3} - \sum_{v=1}^6 \binom{d^+_T(v)}{2} \le 20 - \left(3\binom{2}{2} + 3\binom{3}{2}\right) = 20 - 12 = 8.
```
3. There are $\frac{1}{2}\binom{6}{3} = 10$ complementary 3-set partitions $\{A, V \setminus A\}$. Each induced $\vec{C}_3$ ruins at most one pair, so at least $10 - 8 = 2$ pairs $\{A, B\}$ have neither $D[A]$ nor $D[B]$ equal to $\vec{C}_3$, yielding a Two-KP partition.
4. *Sharpness at $P_7$:* In any partition $V(P_7) = U \sqcup T$, one part has size $\ge 4$. Every 4-vertex subtournament of $P_7$ contains a $\vec{C}_3$ (a transitive 4-tournament would have a vertex whose 3 out-neighbors in $P_7$ induce a transitive 3-tournament, contradicting $N^+_{P_7}(v) \cong \vec{C}_3$). Thus $P_7$ is not Two-KP. $\square$

**Verdict:** **PASS (100% rigorous).** Exercised in `verify_all.py` Gate 3 on 100 $\Delta^\pm \le 2$ instances, 180 arbitrary $n=6$ digraphs (with digons and non-edges), and exhaustive $P_7$ verification.

---

## Target 2: Universal Fractional Strong-$P$ & The $(1, 2)$-Dicolorable / Three-KP Frontier

### 2.1 New Theorem 2.C: Universal Sink-Deletion for Fractional Strong-$P$

> **Theorem 2.C (Universal Sink-Deletion for FSP).** Let $D = (V, E)$ be a finite loopless source-free digraph on $n$ vertices, and let $z \in V$ be a sink ($d^+_D(z) = 0$). If $D - z$ satisfies Fractional Strong-$P$, then $D$ satisfies Fractional Strong-$P$.

*Proof.* Since $z$ is a sink, $D - z$ is source-free. Let $\mu$ be an FSP distribution on $D - z$, so $\mathbb{E}_{Q \sim \mu}[|Q|] \le (n - 1)/2$ and $\Pr_\mu[v \in N^+_{D-z}[Q]] \ge 1/2$ for every $v \in V \setminus \{z\}$. Since $D$ is SF, pick an in-neighbor $u \in N^-_D(z) \subseteq V \setminus \{z\}$. Partition the support of $\mu$ into three disjoint events:
- $E_1 = \{Q : Q \cap N^-_D(z) \neq \emptyset\}$ (probability $p_1$),
- $E_2 = \{Q : Q \cap N^-_D(z) = \emptyset \text{ and } N^+_{D-z}(Q) \cap N^-_D(z) \neq \emptyset\}$ (probability $p_2$),
- $E_3 = \{Q : N^+_{D-z}[Q] \cap N^-_D(z) = \emptyset\}$ (probability $p_3$).

Then $p_1 + p_2 + p_3 = 1$, and $Q \in E_3 \implies u \notin N^+_{D-z}[Q]$, so $p_3 \le 1 - \Pr_\mu[u \in N^+_{D-z}[Q]] \le 1/2$.
Define $\mu'$ on $D$ from $Q \sim \mu$ by outputting $Q$ on $E_1$, $Q \cup \{z\}$ on $E_3$, and on $E_2$ outputting $Q \cup \{z\}$ with probability $\alpha$ and $Q$ with probability $1 - \alpha$, where
```math
\alpha = \begin{cases} 0 & \text{if } p_1 + p_3 \ge \frac{1}{2}, \\ \dfrac{\frac{1}{2} - (p_1 + p_3)}{p_2} & \text{if } p_1 + p_3 \lt \frac{1}{2}. \end{cases}
```
When $p_1 + p_3 < 1/2$, we have $p_2 = 1 - (p_1 + p_3) > 1/2 > 1/2 - (p_1 + p_3) > 0$, so $0 < \alpha < 1$.
- *Valid independent QK:* Because $z$ is a sink, $Q \cup \{z\}$ is independent for all $Q \in E_2 \cup E_3$, and adding $z$ never shrinks $N^+[Q] \cap (V \setminus \{z\})$. On $E_1$, $z \in N^+_D(Q)$; on $E_2$, $z \in N^+_D(N^+_D(Q))$; on $E_3$, $z \in Q \cup \{z\}$.
- *Coverage:* Every $v \in V \setminus \{z\}$ keeps $\Pr_{\mu'}[v \in N^+_D[Q']] \ge \Pr_\mu[v \in N^+_{D-z}[Q]] \ge 1/2$. For $z$, $\Pr_{\mu'}[z \in N^+_D[Q']] = p_1 + p_3 + \alpha p_2 = \max(p_1 + p_3, 1/2) \ge 1/2$.
- *Expected size:* $\Pr_{\mu'}[z \in Q'] = p_3 + \alpha p_2 = p_3 \le 1/2$ if $p_1 + p_3 \ge 1/2$, and $1/2 - p_1 \le 1/2$ otherwise. Hence $\mathbb{E}_{\mu'}[|Q'|] = \mathbb{E}_\mu[|Q|] + \Pr_{\mu'}[z \in Q'] \le (n-1)/2 + 1/2 = n/2$. $\square$

> **Corollary 2.C.1.** Universal Fractional Strong-$P$ (for all SF digraphs, or for any hereditary class such as $(1,2)$-dicolorable or Three-KP SF digraphs) reduces 100% to **sink-free** digraphs.

Verified constructively in `verify_all.py` Gate 4 on 112 exact `Fraction` sink lifts (including the 7-step exact lift from $P_7$ to $D_{14}^{\text{sink}}$).

---

### 2.2 New Theorem 2.D: $D_{15}^{\text{SC}}$ Refutes Universal $D_2$ for Oriented Strongly Connected $(1,2)$-Dicolorable Digraphs

Question 2A asked whether $D_{14}^{\text{sink}}$ only broke $D_2$ because of its pendant sinks — i.e., whether every **sink-free** or **strongly connected** $(1,2)$-dicolorable digraph satisfies $D_2$. The answer is **NO**.

> **Theorem 2.D ($D_{15}^{\text{SC}}$ Refutation).** Let $D_{15}^{\text{SC}}$ be the 15-vertex digraph obtained from $D_{14}^{\text{sink}}$ by adding a vertex $14$ with arcs:
> - $(j + 7) \to 14$ for all $j \in \{0, \dots, 6\}$,
> - $14 \to 0$,
> - $i \to 14$ for all $i \in \{1, \dots, 6\}$.
>
> Then $D_{15}^{\text{SC}}$ is **oriented**, **strongly connected** (hence source-free and sink-free), **$(1,2)$-dicolorable**, has exactly **56 independent QKs** and **0 disjoint QK pairs**, yet satisfies **SQK** ($|Q_{\min}| = 4 \le 15/2$) and **Fractional Strong-$P$** ($\mathbb{E}[|Q|] = 4$, $\min_v \Pr[v \in N^+[Q]] = 4/7 \ge 1/2$).

*Proof.*
- *Oriented & Strongly Connected:* Vertex $14$ has exactly one arc to/from every vertex in $\{0,\dots,13\}$, so $D_{15}^{\text{SC}}$ is oriented. Since $P_7$ is strongly connected and $i \to i+7 \to 14 \to 0$ connects every sink $i+7$ and $14$ into $P_7$ and back, $D_{15}^{\text{SC}}$ is strongly connected.
- *$(1,2)$-dicoloring:* $I = \{0, 8, 9, 10, 11, 12, 13\}$ is independent; $U = \{1, 2, 3, 7, 14\}$ is acyclic ($1 \to 2 \to 3$, $1 \to 3$, $1,2,3,7 \to 14$); $T = \{4, 5, 6\}$ is acyclic ($4 \to 5 \to 6$, $4 \to 6$).
- *Exact QK identity with $D_{14}^{\text{sink}}$:* Since $14$ is adjacent to every other vertex of $D_{15}^{\text{SC}}$, if $14 \in Q$ then $Q = \{14\}$, whose 2-step out-neighborhood is $\{14, 0, 1, 2, 4, 7\} \neq V$. Thus $14 \notin Q$ for every independent QK $Q$. If $Q \subseteq \{7,\dots,13\}$, then $N^+[N^+[Q]] \subseteq \{7,\dots,14, 0\}$, missing $\{1,\dots,6\}$. Hence $|Q \cap P_7| = 1$, say $Q \cap P_7 = \{i\}$. Because $14$ has no arcs to $\{7,\dots,13\}$ and any path from $Q$ through $14$ to $7$ has length $\ge 3$, the distance-2 coverage condition on $\{7,\dots,13\}$ is identical to $D_{14}^{\text{sink}}$, while $14 \in N^+(Q)$ automatically (via $M_i + 7 \to 14$). Therefore the independent QKs of $D_{15}^{\text{SC}}$ are **identical** to the 56 independent QKs of $D_{14}^{\text{sink}}$, giving **0 disjoint QK pairs** by Theorem 2.B.
- *Fractional Strong-$P$:* The uniform distribution over the 7 minimal QKs $Q_i$ of size $4$ satisfies $\mathbb{E}[|Q|] = 4 \le 15/2$, $\Pr[14 \in N^+[Q]] = 1$, and $\Pr[v \in N^+[Q]] = 4/7 \ge 1/2$ for all $v \in \{0,\dots,13\}$. $\square$

*(Remark: `verify_all.py` Gate 5 also verifies a 16-vertex sink-free variant $D_{16}^{\text{sf}}$ where all 7 sinks of $D_{14}^{\text{sink}}$ point to a symmetric digon $C_2^{\leftrightarrow}$ on $\{14, 15\}$; it likewise has 0 disjoint QK pairs.)*

### 2.3 Computational Evidence on the $(1,2)$-Dicolorable FSP Frontier

In `verify_all.py` Gate 5, we generated **520** $(1,2)$-dicolorable SF digraphs ($n \in \{7, \dots, 11\}$) specifically filtered to have $\operatorname{src}(H) \neq \emptyset$ (the regime outside Lane 246 Theorem 2.A). Every single one (**520/520**) has an exact `fractions.Fraction` Fractional Strong-$P$ distribution verified by `verify_fsp`. Thus while $D_2$ fails even for strongly connected $(1,2)$-dicolorable digraphs (Theorem 2.D), **Fractional Strong-$P$ remains unbroken** across all tested $(1,2)$-dicolorable SF digraphs and is the sharpest surviving universal strengthening toward SQK.

---

## Target 3: Exact Order Bound for Theorem 2.A & The $k$-KP Hierarchy

### 3.1 New Theorem 3.E: Universal Zero-Induction $D_2$ for ALL $n \le 8$ SF Digraphs

> **Theorem 3.E (Universal Zero-Induction $D_2$ for $n \le 8$).** Every finite loopless source-free digraph $D$ on $n \le 8$ vertices admits a partition $V(D) = I \sqcup H$ satisfying the hypotheses of Lane 246 Theorem 2.A (with $|I| \le 2$), and therefore satisfies **$D_2$ and SQK** without induction.

*Proof.* For $n \le 6$, $D$ is Two-KP by Theorem 3.C (take $I = \emptyset$). For $n \in \{7, 8\}$, let $W_1 = \{v \in V(D) : d^-(v) = 1\}$ and $m = n - |W_1| = |\{v : d^-(v) \ge 2\}|$.

**Case 1: $m \le 2$ (holds for any $n$).**
We show $D$ is 2-dicolorable (hence Two-KP; take $I = \emptyset$). Give the $\le 2$ vertices of $H_{\text{high}} = V \setminus W_1$ distinct colors in $\{0, 1\}$. For each $v \in W_1$, let $p(v)$ be its unique in-neighbor. The map $p : W_1 \to V$ decomposes $W_1$ into:
- out-trees rooted at vertices of $H_{\text{high}}$: color each $v \in W_1$ alternately by $c(v) = 1 - c(p(v))$;
- unicyclic components inside $W_1$ (a directed cycle $C$ of length $\ge 2$ with hanging out-trees): color one vertex $v_0 \in C$ with $0$, all other vertices of $C$ with $1$, and alternate $c(v) = 1 - c(p(v))$ down the hanging out-trees.

Suppose for contradiction that a directed cycle $C'$ is monochromatic. It cannot lie inside $H_{\text{high}}$ (since each color appears at most once in $H_{\text{high}}$), so $C'$ contains some $v \in W_1$. Its predecessor on $C'$ must be $p(v)$, so $c(p(v)) = c(v)$. This is impossible in any tree rooted at $H_{\text{high}}$ or hanging off a cycle $C$, and on a cycle $C$ walking backward along $p$ hits $v_0$ (color $0$) whose predecessor has color $1$, so $C$ is not monochromatic. Thus both color classes are acyclic.

**Case 2: $n = 7$ and $m \ge 3$.**
Let $F = \{p(w) : w \in W_1\}$ be the set of unique in-neighbors of vertices in $W_1$. Then $|F| \le |W_1| = 7 - m \le 4$, so $A = V \setminus F$ satisfies $|A| \ge 3 \ge 1$. Pick any $a \in A$ and set $I = \{a\}$, $H = V \setminus \{a\}$. Then $|H| = 6$ (Two-KP by Theorem 3.C), $I$ is OKP, $a$ has an in-neighbor in $H$ (since $D$ is loopless & SF), and every $w \in H$ has an in-neighbor in $H$ (if $w \in W_1$, $p(w) \in F \subseteq H$; if $d^-(w) \ge 2$, removing $a$ leaves $\ge 1$ in-neighbor in $H$). Theorem 2.A applies.

**Case 3: $n = 8$ and $m \ge 3$.**
Again let $F = \{p(w) : w \in W_1\}$ and $A = V \setminus F$. Then $|F| \le |W_1| = 8 - m$, so $|A| \ge m$.
For any 2-vertex set $I = \{a, b\} \subseteq A$ with $H = V \setminus I$:
- $D[I]$ is OKP (every 2-vertex digraph is OKP) and $|H| = 6$ (Two-KP by Theorem 3.C).
- $a$ has an in-neighbor in $H$: otherwise $N^-(a) = \{b\}$, forcing $a \in W_1$ and $b = p(a) \in F$, contradicting $b \in A$. Symmetrically, $b$ has an in-neighbor in $H$.
- Every $w \in W_1 \cap H$ has $p(w) \in F \subseteq H$, and every $w \in H$ with $d^-(w) \ge 3$ has $|N^-(w) \cap H| \ge 1$.
- Thus $D[H]$ is source-free **if and only if** $\{a, b\} \neq N^-(w)$ for every vertex $w$ of in-degree $2$.

Let $m_2 = |\{w \in V(D) : d^-(w) = 2\}| \le m$. There are $\binom{|A|}{2} \ge \binom{m}{2}$ candidate pairs in $A$ and at most $m_2$ forbidden pairs.
- If $m \ge 4$, then $\binom{|A|}{2} \ge \binom{m}{2} > m \ge m_2$, so a valid pair $I = \{a, b\} \subseteq A$ exists and Theorem 2.A applies.
- If $m = 3$ and either $|A| \ge 4$ or $m_2 \le 2$, then $\binom{|A|}{2} > m_2$, so again a valid pair $I = \{a, b\} \subseteq A$ exists and Theorem 2.A applies.
- Otherwise $m = 3$, $|A| = 3$, and $m_2 = 3$. Then every vertex of $V \setminus W_1$ has in-degree exactly $2$, so $\Delta^-(D) \le 2$. By Theorem 3.A, $D$ is Two-KP, so Theorem 2.A applies with $I = \emptyset$. $\square$

### 3.2 New Corollary 3.E.1: $n = 9$ with $\delta^-(D) \ge 3$ (Including $C_3[C_3,C_3,C_3]$)

> **Corollary 3.E.1.** Every loopless digraph $D$ on $n = 9$ vertices with minimum in-degree $\delta^-(D) \ge 3$ (in particular the non-Two-KP blow-up $C_3[C_3, C_3, C_3]$) admits at least $45$ partitions $V(D) = I \sqcup H$ with $|I| = 3$, $|H| = 6$ satisfying Theorem 2.A, and hence satisfies **$D_2$ and SQK**.

*Proof.* Among the $\binom{9}{3} = 84$ triples $I \subseteq V(D)$:
- At most $9$ triples equal $N^-(v)$ for some $v \in V(D)$ (the only way any $v \in V$ can lose all in-neighbors in $H = V \setminus I$ when $\delta^-(D) \ge 3$).
- By Moon's formula on a 9-vertex tournament completion $T$ of $D$, the number of induced oriented $\vec{C}_3$'s in $D$ is at most
```math
c_3(D) \le c_3(T) = \binom{9}{3} - \sum_{v=1}^9 \binom{d^+_T(v)}{2} \le 84 - 9\binom{4}{2} = 30.
```
Hence at least $84 - 9 - 30 = 45$ triples $I$ have $D[I]$ OKP, $D[H]$ SF and Two-KP ($|H| = 6$, Theorem 3.C), and $I \subseteq N^+(H)$. Theorem 2.A applies. $\square$

### 3.3 New Theorem 3.F: $\Delta^+(D) \le k$ or $\Delta^-(D) \le k \implies D$ is $k$-KP

> **Theorem 3.F ($k$-KP Brooks Lifting).** For every integer $k \ge 3$, every finite loopless digraph $D$ with $\Delta^+(D) \le k$ or $\Delta^-(D) \le k$ is **$k$-KP**. In particular, every digraph with $\Delta^+(D) \le 3$ or $\Delta^-(D) \le 3$ is **Three-KP**.

*Proof.* Let $S \subseteq V(D)$ be the union of all symmetric $(k+1)$-cliques $K_{k+1}^{\leftrightarrow}$ in $D$. Since every vertex in a $K_{k+1}^{\leftrightarrow}$ already has $k$ symmetric neighbors, distinct $K_{k+1}^{\leftrightarrow}$'s are vertex-disjoint and have no arcs between them, so $D[S]$ is symmetric (hence OKP). Moreover, there are **zero arcs from $S$ to $V \setminus S$** (if $\Delta^+ \le k$) or **zero arcs from $V \setminus S$ to $S$** (if $\Delta^- \le k$).

Let $D' = D - S$, and suppose $H \subseteq D'$ is a vertex-critical $(k+1)$-dichromatic subdigraph. Then every $v \in V(H)$ must satisfy $d^+_H(v) \ge k$ (else $k$-dicolor $H - v$ and give $v$ a color avoiding its $\le k - 1$ out-neighbors) and $d^-_H(v) \ge k$ (else avoid its $\le k - 1$ in-neighbors). Since $\sum d^-_H = \sum d^+_H \le k |V(H)|$, we have $d^+_H(v) = d^-_H(v) = k$ for all $v \in V(H)$. By Digraph Brooks' Theorem (Harutyunyan & Mohar 2011, Cor. 2.3), for $k \ge 3$ the only connected $(k+1)$-dichromatic digraph with $\Delta^+, \Delta^- \le k$ is $K_{k+1}^{\leftrightarrow}$, contradicting $H \subseteq D - S$.

Thus $\vec{\chi}(D') \le k$: write $V(D') = P_1 \sqcup \dots \sqcup P_{k-1} \sqcup P_k'$ with each part acyclic (OKP). By Lemma 1 (OKP Closure, using zero arcs $S \to P_k'$ or $P_k' \to S$), $D[P_k' \cup S]$ is OKP. Hence $(P_1, \dots, P_{k-1}, P_k' \cup S)$ is a $k$-KP partition of $D$. $\square$

---

## Reproducibility & Verification Receipt

Run from the repository root:
```bash
python3 scratch/sqk-lane-audit-l246-and-threekp-sqk-frontier/verify_all.py
```
All 6 gates use exact integer bitmask arithmetic and exact `fractions.Fraction` verification (no floating-point acceptance criteria):
- **Gate 1:** Lane 246 Theorem 2.A audited on 260 adversarial instances (5 families, incl. multi-step absorption).
- **Gate 2:** Lane 246 Theorem 2.B ($D_{14}^{\text{sink}}$) exhaustively verified (56 QKs, 0 $D_2$ pairs, exact `Fraction` FSP $\mathbb{E}=4, \min\text{cov}=4/7$).
- **Gate 3:** Lane 246 Theorem 3.A (100 $\Delta^\pm \le 2$ instances) & Theorem 3.C (180 $n=6$ instances, all $c_3 \le 8 < 10$; $P_7$ $c_3 = 14$ non-Two-KP).
- **Gate 4:** NEW Theorem 2.C (112 exact `Fraction` sink lifts, incl. 7-step $P_7 \to D_{14}^{\text{sink}}$).
- **Gate 5:** NEW Theorem 2.D ($D_{15}^{\text{SC}}$ exhaustively verified: 56 QKs, 0 $D_2$ pairs, exact `Fraction` FSP; $D_{16}^{\text{sf}}$: 0 $D_2$ pairs) + 520/520 $(1,2)$-dicolorable SF $\operatorname{src}(H) \neq \emptyset$ exact `Fraction` FSP witnesses.
- **Gate 6:** NEW Theorem 3.E (210 adversarial $n=8$ SF instances across all 3 cases), Corollary 3.E.1 ($C_3[C_3,C_3,C_3]$ + 50 $n=9$ $\delta^- \ge 3$ instances), & NEW Theorem 3.F (80 $\Delta^\pm \le 3$ instances).
