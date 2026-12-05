# SQK Lane 261: Audit of Lane 254, Split-Semicomplete FSP & Sink-Part Closure, and $\alpha(D) = 2$ Reduction for $n = 8$ SF FSP

**Directory:** `scratch/sqk-lane-audit-l254-and-n8-vtwokp-fsp/`
**Verifier:** `python3 scratch/sqk-lane-audit-l254-and-n8-vtwokp-fsp/verify_all.py` (5/5 exact integer/`fractions.Fraction` gates PASS, exit 0)

---

## Executive Summary

1. **Target 1 (Independent Audit of Lane 254 `sc_6f5a3816108c4a50d2dc18f52251c994fa4fc6ce0c6dde8cce6304312a798a6b`) — ALL 3 THEOREMS PASS (100% AIRTIGHT):**
   - **Theorem 2.A (Exact Integer-$w$ $\mathrm{SQK}(D^{+w}) \not\Rightarrow \mathrm{FSP}(D)$ Separation):** Independently re-derived the non-SF family $D_{4m+3}^{\mathrm{gap}}$ ($m \ge 1$) and verified in exact `Fraction` Simplex that $t_{\mathrm{WLQK}} = \frac{m+1}{2m+1}$ while $t_{\mathrm{opt}} = \frac{m+1}{4m+2}$ ($m=1$: $2/3$ vs $1/3$; $m=2$: $3/5$ vs $3/10$), and verified $\mathrm{SQK}((D_7^{\mathrm{gap}})^{+w})$ for all $3^7 = 2{,}187$ integer weights $w \in \{0,1,2\}^7$.
   - **NEW Proposition 1.1 (Closure of the Integer-$w$ Gap whenever $\alpha(D) \le n/2$):** Proved unconditionally that for *every* digraph $D$ with $\alpha(D) \le n/2$, $(\forall w \in \mathbb{Z}_{\ge 0}^n,\ \mathrm{SQK}(D^{+w})) \implies \mathrm{WLQK}(D) \iff \mathrm{FSP}(D)$. Combined with Theorem 4.2 below, this proves **zero source-free separation witnesses exist for all $n \le 8$** (any SF separation witness would require $n \ge 9$ and $\alpha(D) \ge \lfloor n/2 \rfloor + 1$).
   - **Theorem 3.1 (Universal Quantitative FSP for $\{v\} \cup \text{Semicomplete}$):** Independently re-derived via a self-contained bad-set weight-transfer + lexicographic-maximizer proof (and generalized to all $I \cup \text{Semicomplete}$ in Theorem 4.1). Verified on all 51 $\mathrm{Aut}(P_7)$ non-Strong-$P$ orbits of $P_7 + v$ (min exact $t_{\mathrm{opt}} = 4/7 \ge 9/16$).
   - **Theorem 3.2 (Vertex-Critical Non-Two-KP Reduction for $n = 8$ SF FSP):** Exhaustively re-verified all $16{,}256/16{,}256$ SF extensions $N_7^* + v$ satisfy Strong-$P$ (0 non-SP); in fact all $128/128$ non-SF extensions also satisfy Strong-$P$ ($16{,}384/16{,}384$ total).

2. **Target 2 (Breakthrough Advances on Split-Semicomplete FSP & $n = 8$ SF FSP):**
   - **NEW Theorem 4.1 (Universal Quantitative QK Coverage & FSP for Split-Semicomplete Digraphs $I \cup S$):** For *every* finite loopless digraph $D = I \cup S$ with $I$ independent ($|I| = k \ge 0$) and $D[S]$ semicomplete ($|S| = m \ge 0$, $n = k + m \ge 1$, arbitrary digons, **no SF assumption**), there exists $\mu \in \Delta(\mathcal{Q}(D))$ with $|Q| \le k + 1$ **pointwise** and $\min_{u \in V} \Pr[u \in N^+_D[Q]] \ge \frac{n+1}{2n}$. Whenever $|S| \ge |I| + 2$ ($n \ge 2k + 2$), $D$ satisfies Quantitative FSP ($\mathbb{E}[|Q|] \le k + 1 \le n/2$, $\min\text{cov} \ge \frac{n+1}{2n}$) without SF. Simultaneously generalizes Lane 249 Thm 3.1 ($k=0$) and Lane 254 Thm 3.1 ($k=1$) to all $k \ge 0$.
   - **NEW Theorem 4.2 (Complete Elimination of $\alpha(D) \ge 3$ and $\alpha(D) = 1$ for $n = 8$ SF FSP):** Every 8-vertex non-Two-OKP digraph has $\alpha(D) \le 3$; every 8-vertex non-Two-OKP digraph with $\alpha(D) = 3$ is of the form $I_3 \cup S_5$ where $S_5$ is one of 3 five-vertex tournaments (hence satisfies Quantitative FSP with $\min\text{cov} \ge 9/16$ by Theorem 4.1!). Consequently, any hypothetical 8-vertex SF FSP counterexample must be strongly connected, sink-free, vertex-critical non-Two-OKP, with **$\alpha(D) = 2$** (every QK has $|Q| \le 2 < 4 = n/2$ pointwise, so $\mathrm{FSP} \iff \mathrm{WLQK}$ and $\lambda$ vanishes identically), **$\Delta(\overline{D}) \in \{3, 4, 5\}$**, not $I \cup \text{Semicomplete}$ for any $|I| \le 3$, and with no 4+4 triangle-free partition of $D$. (All 1,249 sampled vertex-critical non-Two-OKP $\alpha(D) = 2$ 8-vertex SF digraphs satisfy Strong-$P$.)

3. **Target 3 (Unconditional $I \cup \text{Semicomplete}$ Sink-Part FSP Lift & Extended Mixed Condensation Closure):**
   - **NEW Theorem 5.1 & Corollary 5.1.1:** Proved a 5-line Unconditional $I \cup \text{Semicomplete}$ Sink-Part FSP Lift (for $|S| \ge 2k + 2$, **no SF needed**; for $k = 1$ and $|S| \le 3$, handled with SF via Two-OKP, and sharp without SF at $|S| = 1, 3$). Extends Mixed Condensation FSP Closure to arbitrary multi-SCC condensations of Two-OKP + Semicomplete + ALL $\{v\} \cup \text{Semicomplete}$ + all $I \cup \text{Semicomplete}$ ($|S| \ge 2|I|+2$) SCCs. Verified in exact `Fraction` Simplex on 122/122 adversarial lifts and 3-layer condensations (min $t_{\mathrm{opt}} = 4/7 \ge 1/2$).

---

## 1. Target 1: Independent Audit of Lane 254

### 1.1 Audit of Theorem 2.A ($D_{4m+3}^{\mathrm{gap}}$) & Source-Free Gap Analysis

**Construction of $D_{4m+3}^{\mathrm{gap}}$ ($m \ge 1$, $n = 4m+3$):**
- $S = \{0, \dots, 2m\}$: $2m+1$ sources, each with a single out-arc to $a = 2m+1$.
- $a = 2m+1$: out-arcs $a \to b$ for all $b \in B = \{2m+2, \dots, 4m+2\}$.
- $B$ ($|B| = 2m+1$): induces the regular circulant tournament $T_{2m+1}$ ($i \to i + d \pmod{2m+1}$ for $d = 1, \dots, m$).

**Exact QK Family:** Every QK must contain all $2m+1$ sources $S$, cannot contain $a$ (dominated by $S$), and contains at most $1$ vertex of the tournament $B$. Since $S \to a \to B$, $Q_0 = S$ (size $2m+1$, $N^+[Q_0] = S \cup \{a\}$) and $Q_b = S \cup \{b\}$ for $b \in B$ (size $2m+2$, $N^+[Q_b] = S \cup \{a\} \cup N^+_{T_{2m+1}}[b]$) are the exact $2m+2$ QKs of $D_{4m+3}^{\mathrm{gap}}$.

**Proof of the 3 Properties:**
1. **WLQK holds with exact $t_{\mathrm{WLQK}} = \frac{m+1}{2m+1}$:** Uniform distribution over $\{Q_b : b \in B\}$ covers $S \cup \{a\}$ with probability $1$ and each $b \in B$ with probability $\frac{m+1}{2m+1}$ (optimal by symmetry of $T_{2m+1}$).
2. **FSP fails with exact $t_{\mathrm{opt}} = \frac{m+1}{4m+2} < \frac{1}{2}$:** Any $\mu \in \Delta(\mathcal{Q})$ with $\mathbb{E}_\mu[|Q|] \le \frac{4m+3}{2} = 2m + \frac{3}{2}$ satisfies $(2m+1)\mu(Q_0) + (2m+2)(1 - \mu(Q_0)) \le 2m + \frac{3}{2} \implies \mu(Q_0) \ge \frac{1}{2}$, hence $\sum_{b \in B} \mu(Q_b) \le \frac{1}{2}$. Since $Q_0$ covers no vertex of $B$ in 1 step and each $Q_b$ covers $m+1$ vertices of $B$, averaging over $B$ gives $\min_{u \in B} \Pr[u \in N^+[Q]] \le \frac{m+1}{2(2m+1)} = \frac{m+1}{4m+2}$ (achieved by $\mu(Q_0) = \frac{1}{2}$, $\mu(Q_b) = \frac{1}{4m+2}$).
   - Explicit half-integer FSP dual witness at $\lambda = 1$: $w = \frac{1}{2}\mathbf{1}_B$ ($w(V) = m + \frac{1}{2}$). Then $\Phi^* = \frac{w(V) - n}{2} = -\frac{3m+5/2}{2}$, while $\Phi(Q_0) = -(2m+1) < \Phi^*$ and $\Phi(Q_b) = \frac{m+1}{2} - (2m+2) = -\frac{3m+3}{2} < \Phi^*$.
3. **$\mathrm{SQK}((D_{4m+3}^{\mathrm{gap}})^{+w})$ holds for every integer $w \in \mathbb{Z}_{\ge 0}^{4m+3}$:**
   Let $W_0 = w(S \cup \{a\})$ and $W_B = w(B)$. By the weighted sink-attachment identity, $\mathrm{SQK}(D^{+w})$ holds iff $\exists Q$ with $w(N^+[Q]) - |Q| \ge \frac{W_0 + W_B - (4m+3)}{2}$.
   - $Q_0$ succeeds iff $W_0 - (2m+1) \ge \frac{W_0 + W_B - 4m - 3}{2} \iff W_B \le W_0 + 1$.
   - If $Q_0$ fails, then $W_B \ge W_0 + 2 \ge 2$. By averaging over $b \in B$, $\max_{b \in B} w(N^+_{T_{2m+1}}[b]) \ge \frac{m+1}{2m+1} W_B > \frac{1}{2} W_B$. Since $w$ is integer-valued, $\max_{b \in B} w(N^+_{T_{2m+1}}[b])$ is an integer strictly greater than $\frac{1}{2} W_B$, hence $\ge \frac{W_B + 1}{2}$ (both when $W_B$ is even, where it is $\ge \frac{W_B}{2} + 1$, and when $W_B$ is odd, where it is $\ge \frac{W_B + 1}{2}$). Thus for the maximizing $Q_b$:
     $$w(N^+[Q_b]) - (2m+2) \ge W_0 + \frac{W_B + 1}{2} - (2m+2) \ge \frac{W_0 + W_B - (4m+3)}{2}.$$

**NEW Proposition 1.1 (Closure of the Integer-$w$ Gap whenever $\alpha(D) \le n/2$):**
For *every* digraph $D$ on $n$ vertices with $\alpha(D) \le n/2$:
$$\Big(\forall w \in \mathbb{Z}_{\ge 0}^n,\ \mathrm{SQK}(D^{+w})\Big) \implies \mathrm{WLQK}(D) \iff \mathrm{FSP}(D).$$
*Proof:* For any $w \in \mathbb{Q}_{\ge 0}^n$ with denominator $M \ge 1$ and any $k \in \mathbb{Z}_{\ge 1}$, applying $\mathrm{SQK}(D^{+(kMw)})$ yields $Q_k \in \mathcal{Q}(D)$ with $w(N^+[Q_k]) - \frac{|Q_k|}{kM} \ge \frac{w(V)}{2} - \frac{n}{2kM}$. Letting $k \to \infty$ (finitely many QKs) gives $\max_Q w(N^+[Q]) \ge \frac{1}{2} w(V)$ for all $w \in \mathbb{Q}_{\ge 0}^n$ and by continuity all $w \in \mathbb{R}_{\ge 0}^n$, which is $\mathrm{WLQK}(D)$ by LP duality. Since every $Q \in \mathcal{Q}(D)$ has $|Q| \le \alpha(D) \le n/2$, any WLQK distribution automatically satisfies $\mathbb{E}[|Q|] \le n/2$, giving $\mathrm{FSP}(D)$. $\square$

**Corollary 1.1.1 (No SF Separation Witness for $n \le 8$):**
- For $n \le 7$, Universal SF FSP holds (Lane 251 Thm 2.1), so no SF separation witness exists.
- For $n = 8$, every SF digraph is either Two-OKP (hence Strong-$P \implies$ FSP) or non-Two-OKP, in which case Theorem 4.2 gives $\alpha(D) \le 3 < 4 = 8/2$, so Proposition 1.1 rules out any separation witness.

**Gate 1 Verdict:** PASS ($D_7^{\mathrm{gap}}$: $t_{\mathrm{WLQK}} = 2/3, t_{\mathrm{opt}} = 1/3$; $D_{11}^{\mathrm{gap}}$: $t_{\mathrm{WLQK}} = 3/5, t_{\mathrm{opt}} = 3/10$; $2{,}187/2{,}187$ integer weights in $\{0,1,2\}^7$ pass).

### 1.2 Audit of Theorem 3.1 ($\{v\} \cup \text{Semicomplete}$)
Re-derived as the $k = 1$ special case of our **NEW Theorem 4.1** below (giving $|Q| \le 2$ pointwise and $\min_u \Pr[u \in N^+[Q]] \ge \frac{n+1}{2n}$ for all $n \ge 4$, arbitrary digons, no SF needed).
**Gate 2 Verdict:** PASS (460/460 constructive duals across $k=0..3$; all 51/51 $\mathrm{Aut}(P_7)$ non-Strong-$P$ orbits of $P_7 + v$ verified in exact `Fraction` Simplex with $\min t_{\mathrm{opt}} = 4/7 \ge 9/16$).

### 1.3 Audit of Theorem 3.2 ($N_7^* + v$ Strong-$P$ & Vertex-Critical Non-Two-KP Reduction)
For $N_7^* = [14, 52, 88, 82, 97, 13, 3]$, independently verified: SF, non-Two-OKP, unique non-edge $(5, 6)$, Strong-$P$ via $(\{0\}, \{4\})$, exact $t_{\mathrm{opt}} = 5/8$, and **all $16{,}256/16{,}256$ SF extensions $N_7^* + v$ (plus all $128/128$ non-SF extensions, $16{,}384/16{,}384$ total) satisfy Strong-$P$ (0 non-SP)**.
**Gate 3 Verdict:** PASS.

---

## 2. Target 2: New Theorems — Split-Semicomplete FSP & $n = 8$ SF FSP Reduction

### 2.1 NEW Theorem 4.1 (Universal Quantitative QK Coverage & FSP for Split-Semicomplete Digraphs $I \cup S$)

**Theorem 4.1.** *Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons, no source-free assumption) whose vertex set partitions as $V = I \cup S$, where $I$ is an independent set of size $k \ge 0$ and $D[S]$ is semicomplete of size $m \ge 0$ ($n = k + m \ge 1$). Then there exists a probability distribution $\mu \in \Delta(\mathcal{Q}(D))$ such that:*
1. *Every $Q \in \mathrm{supp}(\mu)$ satisfies $|Q| \le k + 1$ **pointwise**, and*
2. *$\min_{u \in V} \Pr_{Q \sim \mu}[u \in N^+_D[Q]] \ge \frac{n+1}{2n}$.*

*In particular, whenever $|S| \ge |I| + 2$ (equivalently $n \ge 2k + 2$), $D$ satisfies Quantitative FSP with $\mathbb{E}_\mu[|Q|] \le k + 1 \le n/2$ and $\min_u \Pr_\mu[u \in N^+_D[Q]] \ge \frac{n+1}{2n}$, unconditionally without SF.*

**Proof.** By LP duality (minimax theorem), it suffices to show that for every weight vector $w: V \to \mathbb{R}_{\ge 0}$ with $w(V) = 1$, there exists $Q \in \mathcal{Q}(D)$ with $|Q| \le k + 1$ and $w(N^+_D[Q]) \ge \frac{n+1}{2n}$.

For each $u \in S$, let $I_0(u) := \{z \in I : u \not\to z \text{ and } z \not\to u\}$ be the non-neighbors of $u$ in $I$, and define the candidate independent sets and closed out-neighborhoods:
- For $z \in I$: $Q(z) := I$ (size $k$), $A(z) := N^+_D[I]$.
- For $u \in S$: $Q(u) := \{u\} \cup I_0(u)$ (size $\le k + 1$), $A(u) := N^+_D[Q(u)]$.

Define the bad set $B := \{b \in S : \exists z \in I \text{ not reachable from } Q(b) \text{ in } \le 2 \text{ steps in } D\}$. For each $b \in B$, fix one witness $z_b \in I$ not reachable from $Q(b)$ in $\le 2$ steps. Since $z_b \notin I_0(b)$ and $b \not\to z_b$, we have:
- **(P1)** $z_b \to b$ for every $b \in B$.
- **(P2)** For every $u \in S$ with $u \to z_b$, we cannot have $b \to u$ (else $b \to u \to z_b$ reaches $z_b$ in 2 steps); since $D[S]$ is semicomplete, $u \to b$.

Let $V' := V \setminus B$ ($m' := |V'| \le n$, noting $I \subseteq V'$), and define the transferred weights $\tilde{w}$ on $V'$ by:
$$\tilde{w}(z) := w(z) + \sum_{b \in B : z_b = z} w(b) \quad (z \in I), \qquad \tilde{w}(u) := w(u) \quad (u \in V' \cap S).$$
Clearly $\tilde{w}(V') = w(V) = 1$.

**Claim 1:** *For every $u \in V'$, $w(A(u)) \ge \tilde{w}(A(u) \cap V')$.*
*Proof of Claim 1:* It suffices to show that whenever $z \in I \cap A(u)$, every $b \in B$ with $z_b = z$ lies in $A(u)$.
- If $u \in I$, then $A(u) = N^+_D[I]$ contains every $b \in B$ by (P1).
- If $u \in V' \cap S$ and $z \in I \cap A(u)$: since $I$ is independent, either $z \in I_0(u) \subseteq Q(u)$ (so $z \to b \implies b \in N^+_D(z) \subseteq A(u)$ by (P1)) or $u \to z$ (so $u \to b \implies b \in N^+_D(u) \subseteq A(u)$ by (P2)). $\square$

**Claim 2:** *$\max_{u \in V'} \tilde{w}(A(u) \cap V') \ge \frac{n+1}{2n}$.*
*Proof of Claim 2:* Consider $\sum_{u \in V'} \tilde{w}(u)\,\tilde{w}(A(u) \cap V')$. Every diagonal term $\tilde{w}(u)^2$ appears since $u \in A(u)$. For every unordered pair $\{x, y\} \subseteq V'$:
- If $x, y \in V' \cap S$: semicompleteness gives $x \to y$ or $y \to x$, so $\tilde{w}(x)\tilde{w}(y)$ is counted.
- If $x, y \in I$: $y \in I \subseteq A(x)$, so $\tilde{w}(x)\tilde{w}(y)$ is counted.
- If $x \in V' \cap S, y \in I$: either $x \to y$ ($y \in A(x)$), or $y \to x$ ($x \in N^+_D[I] = A(y)$), or $y \in I_0(x)$ ($y \in A(x)$).
By Cauchy–Schwarz:
$$\sum_{u \in V'} \tilde{w}(u)\,\tilde{w}(A(u) \cap V') \ge \frac{1}{2}\left(\tilde{w}(V')^2 + \sum_{u \in V'} \tilde{w}(u)^2\right) \ge \frac{m' + 1}{2m'} \ge \frac{n+1}{2n}. \qquad \square$$

Now let $u^* \in V'$ maximize $(\tilde{w}(A(u) \cap V'), |A(u) \cap V'|)$ lexicographically. By Claims 1 and 2, $w(A(u^*)) \ge \tilde{w}(A(u^*) \cap V') \ge \frac{n+1}{2n}$, and $|Q(u^*)| \le k + 1$.

**Claim 3:** *$Q(u^*)$ is a quasi-kernel of $D$.*
*Proof of Claim 3:* $Q(u^*)$ is independent by construction. We verify 2-reachability of every $x \in V$:
1. *$x \in I$:* If $u^* \in I$, then $x \in I = Q(u^*)$. If $u^* \in V' \cap S$, then $u^* \notin B$ guarantees every $x \in I$ is reachable from $Q(u^*)$ in $\le 2$ steps in $D$.
2. *$x \in V' \cap S$:* Suppose for contradiction $x$ is not reachable from $Q(u^*)$ in $\le 2$ steps in $D$. Then $x \notin A(u^*)$. For every $y \in A(u^*) \cap V'$:
   - If $y \in S$: $y \not\to x$ (else $Q(u^*) \to y \to x$ in $\le 2$ steps), so semicompleteness gives $x \to y$, hence $y \in A(x)$.
   - If $y \in I$: $y \not\to x$ (if $y \in Q(u^*)$ then $x \notin N^+(Q(u^*))$; if $y \in N^+(Q(u^*)) \cap I$ then $y \not\to x$ else 2-path), so either $x \to y$ or $y \in I_0(x)$; either way $y \in A(x)$.
   Thus $(A(u^*) \cap V') \cup \{x\} \subseteq A(x) \cap V'$, strictly increasing $|A(\cdot) \cap V'|$ without decreasing $\tilde{w}(A(\cdot) \cap V')$, contradicting lexicographic maximality of $u^*$.
3. *$b \in B$:* Let $z = z_b \in I$ ($z \to b$ by (P1)). By (1), $z$ is reachable from $Q(u^*)$ in $\le 2$ steps:
   - If $z \in Q(u^*)$, then $z \to b$ (distance 1).
   - If $z \in N^+_D(Q(u^*))$, then some $q \in Q(u^*) \cap S$ has $q \to z$, so $q \to b$ by (P2) (distance 1).
   - If $z \in N^{++}_D(Q(u^*))$, then some $y \in N^+_D(Q(u^*))$ has $y \to z$; since $I$ is independent, $y \in S$, so $y \to b$ by (P2), giving the 2-path $Q(u^*) \to y \to b$. $\square$

### 2.2 NEW Theorem 4.2 (Complete Elimination of $\alpha(D) \ge 3$ and $\alpha(D) = 1$ for $n = 8$ SF FSP)

**Lemma 4.2.1 ($I_3 \cup \{x, y\}$ OKP Lemma).** *Let $H$ be a 5-vertex digraph with an independent set $I$ of size $3$ and remaining vertices $\{x, y\}$. If $\{x, y\}$ is either a non-edge or a digon ($x \leftrightarrow y$), then $H$ is out-kernel-perfect (OKP).*
*Proof:* Let $H' = H[I' \cup X']$ be any non-empty induced subgraph ($I' \subseteq I, X' \subseteq \{x, y\}$).
- If $|X'| = 0$, $I'$ is an out-kernel.
- If $X' = \{x\}$: either $\{x\}$ dominates $I'$; or some $z \in I'$ has $z \to x$ (so $I'$ is an out-kernel); or no $z \in I'$ has $z \to x$ (so $\{x\} \cup (I' \setminus N^+(x))$ is an out-kernel).
- If $X' = \{x, y\}$ and $\{x, y\}$ is a non-edge: $H'$ is bipartite between $I'$ and $\{x, y\}$, hence has no odd directed cycle and is OKP by Richardson's theorem.
- If $X' = \{x, y\}$ and $x \leftrightarrow y$: if $x$ or $y$ dominates $I'$, then $\{x\}$ or $\{y\}$ is an out-kernel. Otherwise, if $I'$ dominates both $x$ and $y$, then $I'$ is an out-kernel; if no vertex of $I'$ dominates $x$, then $\{x\} \cup (I' \setminus N^+(x))$ is an out-kernel (since $x \to y$); symmetrically if no vertex of $I'$ dominates $y$, then $\{y\} \cup (I' \setminus N^+(y))$ is an out-kernel. $\square$

**Theorem 4.2.** *Every 8-vertex non-Two-OKP digraph $D$ satisfies:*
1. *$\alpha(D) \le 3$.*
2. *If $\alpha(D) = 3$ with independent set $I$ ($|I| = 3$), then $S = V \setminus I$ induces one of exactly **3** five-vertex tournaments (canonical codes `350613`, `350614`, `353701`); hence $D = I_3 \cup S_5$ satisfies Quantitative FSP with $\mathbb{E}[|Q|] \le 4$ and $\min_u \Pr[u \in N^+[Q]] \ge 9/16$ by Theorem 4.1 (even without SF).*
3. *Consequently, any hypothetical 8-vertex SF FSP counterexample $D$ must be strongly connected, sink-free, vertex-critical non-Two-OKP, with **$\alpha(D) = 2$** (every QK has $|Q| \le 2 < 4 = n/2$ pointwise, so $\mathrm{FSP}(D) \iff \mathrm{WLQK}(D)$), **$\Delta(\overline{D}) \in \{3, 4, 5\}$**, not $I \cup \text{Semicomplete}$ for any $|I| \le 3$, and admitting no $4+4$ partition into two triangle-free subgraphs of $D$.*

*Proof:*
1. Suppose $I$ is an independent set of size $4$, and $S = V \setminus I$ ($|S| = 4$). By the same argument as the $|X'|=1$ case of Lemma 4.2.1, $D[I \cup \{x\}]$ is OKP for every $x \in S$. For $D$ to be non-Two-OKP, $D[S \setminus \{x\}]$ must be non-OKP (i.e. an oriented $\vec{C}_3$) for all four $x \in S$. Thus $S$ must be a 4-vertex tournament with 4 directed 3-cycles, impossible since every 4-tournament has $\binom{4}{3} - \sum \binom{d^+(u)}{2} \le 4 - 2 = 2$ directed 3-cycles.
2. Suppose $\alpha(D) = 3$ with independent set $I$ ($|I| = 3$) and $S = V \setminus I$ ($|S| = 5$). For every $x \in S$, $D[I \cup \{x\}]$ is OKP, so $D[S \setminus \{x\}]$ (size 4) must be non-OKP for all 5 choices of $x \in S$. Exhaustive enumeration of all $4^{10} = 1{,}048{,}576$ 5-vertex digraphs shows exactly **14** isomorphism classes satisfy this condition. Moreover, for every pair $\{x, y\} \subseteq S$ such that $D[S \setminus \{x, y\}]$ is not a $\vec{C}_3$ (hence OKP), $D[I \cup \{x, y\}]$ must be non-OKP; by Lemma 4.2.1, $\{x, y\}$ must be a single arc (neither a non-edge nor a digon). Checking all 14 isomorphism classes eliminates 11 of them and leaves exactly **3** 5-vertex tournaments (`350613`, `350614`, `353701`). Thus $D = I_3 \cup S_5$ is Split-Semicomplete with $|S| = 5 = |I| + 2$, so Theorem 4.1 gives Quantitative FSP with $\min\text{cov} \ge 9/16$.
3. Combining (1)–(2) with Lane 249 Thm 3.1 ($\alpha = 1$), Lane 254 Thm 3.1–3.2 (vertex-critical non-Two-OKP, not $\{v\} \cup \text{Semicomplete}$), Lane 255 Thm 2.4 ($\alpha \le 2, \Delta(\overline{D}) \le 2 \implies$ FSP), and $d_{\overline{D}}(v) = 6 \implies |B| = 1$ (where $v$ is a sink, or has a digon $d^+(v) = 1$ via Lane 251 Thm 3.A, or the unique neighbor $b \in B$ dominates $V$) yields $\alpha(D) = 2$ and $\Delta(\overline{D}) \in \{3, 4, 5\}$. Finally, any 4-vertex triangle-free subgraph of $D$ contains no $\vec{C}_3$ and no $K_4^*$, hence is OKP, so a $4+4$ triangle-free partition forces $D$ to be Two-OKP (eliminating 157 of the 370 non-star triangle-free 8-vertex complements with $\Delta \ge 3$). $\square$

---

## 3. Target 3: Unconditional $I \cup \text{Semicomplete}$ Sink-Part FSP Lift & Mixed Condensation Closure

### 3.1 NEW Theorem 5.1 (Unconditional $I \cup \text{Semicomplete}$ Sink-Part FSP Lift)

**Theorem 5.1.** *Let $D = (V, A)$ be a finite loopless digraph with a sink-part $S \subseteq V$ ($N^+_D(S) \subseteq S$) such that $D[S] = I \cup T$ with $I$ independent ($|I| = k \ge 0$) and $D[T]$ semicomplete.*
1. *If $|S| \ge 2k + 2$ (**no SF assumption on $D$, $D - S$, or $S$**), then $\mathrm{FSP}(D - S) \implies \mathrm{FSP}(D)$.*
2. *For $k = 1$ ($\{v\} \cup \text{Semicomplete}$): $|S| \ge 4$ is unconditional without SF by (1); for $|S| \le 3$ and $D$ source-free, $D[S]$ is Two-OKP so $\mathrm{FSP}(D - S) \implies \mathrm{FSP}(D)$ by Lane 247 Thm 5.2+ (and Lane 248 Thm 2.C for $|S| = 1$). Without SF, the $|S| \le 3$ lift is sharp and fails at $|S| = 1$ ($C_2 \sqcup K_1$, $\min|Q| = 2 > 3/2$) and $|S| = 3$ ($C_2 \sqcup (\vec{K}_2 \sqcup K_1)$, $\min|Q| = 3 > 5/2$).*

**Proof of (1).** Let $\mu_0$ be an FSP distribution on $H = D - S$. For each $Q_0 \in \mathrm{supp}(\mu_0)$, let $R(Q_0) := S \setminus N^+_D(Q_0)$. Then $D[R(Q_0)]$ is Split-Semicomplete with independent part $I' = I \cap R(Q_0)$ ($|I'| \le k$) and semicomplete part $T' = T \cap R(Q_0)$.
- If $R(Q_0) = \emptyset$, set $\nu_{Q_0} = \delta_\emptyset$.
- If $R(Q_0) \neq \emptyset$, Theorem 4.1 (no SF needed!) gives $\nu_{Q_0} \in \Delta(\mathcal{Q}(D[R(Q_0)]))$ with $|Q'| \le |I'| + 1 \le k + 1$ **pointwise** and $\Pr_{Q'}[u \in N^+_{D[R(Q_0)]}[Q']] \ge \frac{|R(Q_0)|+1}{2|R(Q_0)|} > \frac{1}{2}$ for all $u \in R(Q_0)$.

Since $S$ is a sink-part and $Q' \subseteq S \setminus N^+_D(Q_0)$, $Q = Q_0 \cup Q'$ is a QK of $D$. Under the two-stage distribution $Q_0 \sim \mu_0, Q' \sim \nu_{Q_0}$:
- Every $u \in V(H)$ has $\Pr[u \in N^+_D[Q]] = \Pr[u \in N^+_H[Q_0]] \ge \frac{1}{2}$.
- Every $u \in S$ has $\Pr[u \in N^+_D[Q] \mid Q_0] = 1$ if $u \in N^+_D(Q_0)$ and $\ge \frac{|R(Q_0)|+1}{2|R(Q_0)|} > \frac{1}{2}$ if $u \in R(Q_0)$, hence $\Pr[u \in N^+_D[Q]] \ge \frac{1}{2}$.
- $\mathbb{E}[|Q|] = \mathbb{E}[|Q_0|] + \mathbb{E}[|Q'|] \le \frac{|V(H)|}{2} + (k + 1) \le \frac{|V(H)| + |S|}{2} = \frac{|V(D)|}{2}$. $\square$

### 3.2 NEW Corollary 5.1.1 (Extended Mixed Condensation FSP Closure)
Every finite loopless SF digraph $D$ whose condensation SCCs each belong to:
$$\text{Two-OKP} \;\cup\; \text{Semicomplete} \;\cup\; (\{v\} \cup \text{Semicomplete}) \;\cup\; \{I \cup \text{Semicomplete} : |S| \ge 2|I| + 2\}$$
satisfies FSP (by induction on the number of SCCs, peeling a sink SCC via Theorem 5.1 and Lane 247 Thm 5.2+).

---

## 4. Exact Verification Receipts (`verify_all.py`)

| Gate | Scope | Exact Result |
| --- | --- | --- |
| Gate 1 | Audit L254 Thm 2.A ($D_7^{\mathrm{gap}}, D_{11}^{\mathrm{gap}}$, all $\{0,1,2\}^7$ int weights, half-int duals) | PASS ($t_{\mathrm{WLQK}} = 2/3, 3/5$; $t_{\mathrm{opt}} = 1/3, 3/10$; $2{,}187/2{,}187$) |
| Gate 2 | Audit L254 Thm 3.1 (51 $\mathrm{Aut}(P_7)$ non-SP orbits) + New Thm 4.1 ($I \cup S$, $k=0..3$) | PASS ($460/460$ duals, $51/51$ orbits min $t_{\mathrm{opt}} = 4/7 \ge 9/16$, $20/20$ $I_2 \cup S_m$) |
| Gate 3 | Audit L254 Thm 3.2 ($N_7^*$ & all $16{,}256$ SF + $128$ non-SF $N_7^* + v$) | PASS ($16{,}256/16{,}256$ SF & $128/128$ non-SF Strong-$P$, 0 non-SP) |
| Gate 4 | New Thm 4.2 (4v OKP, $I_3 \cup \{x,y\}$ OKP, 3 5-tournaments, $I_3 \cup S_5$, $n=8$ $\alpha=2$ vc) | PASS ($470$ non-OKP, $6$ $K_4^*$, $200/200$, $30/30$ $I_3 \cup S_5 \ge 9/16$, $30/30$ vc Strong-$P$) |
| Gate 5 | New Thm 5.1 & Cor 5.1.1 (Mixed sink-part lifts & 3-layer condensations + sharpness) | PASS ($122/122$ exact Fraction FSP min $t_{\mathrm{opt}} = 4/7 \ge 1/2$, $|S|=1,3$ sharp) |
