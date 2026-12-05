# SQK Lane 254 Report: Independent Audit of Lane 251, Exact SQK–FSP Duality Separation, and Universal $\{v\} \sqcup \text{Semicomplete}$ / $n = 8$ SF FSP Reduction

**Scope:** Scratch research package under `scratch/sqk-lane-audit-l251-and-n8-fsp-duality/` (no tracked repository or Lean files modified). All computational verifications are exact integer / `fractions.Fraction` checks in `verify_all.py`.

---

## 1. Independent Audit of Lane 251 (`sc_d15aacc65faa292c37b0b6583b0bc8726307be7da038249ee66544cc580d5676`) — **ALL PASS** (with 2 Sharp Scope/Hypothesis Clarifications)

Every theorem of Lane 251 was re-derived from first principles and checked in exact arithmetic (`verify_all.py`, Gates 1–3) plus independent C++17 exhaustive enumeration.

| Lane 251 Result | Verdict | Independent Verification Summary |
|---|---|---|
| **Thm 2.1** (Universal $n \le 7$ SF FSP via unique $N_7^*$) | **PASS (100% Airtight)** | Exhaustive $4^6 = 4{,}096$ 4v OKP check (470 non-OKP; 6 non-OKP without induced $\overrightarrow{C_3}$, unique iso class $K_4^* = [6,9,10,5]$); exhaustive $4^{10} = 1{,}048{,}576$ 5v blocking-core scan (1,444 labeled, 14 iso classes); exhaustive 7v non-semicomplete completion confirms unique $N_7^* = [14,52,88,82,97,13,3] \cong [6,28,104,49,37,67,26]$ with Strong-$P$ via $(\{0\},\{4\})$ and exact $t_{\mathrm{opt}} = 5/8$; 160/160 adversarial $n \le 7$ SF FSP PASS (Gate 1). |
| **Thm 2.2** (`{v} + Two-KP` 1-Covering Strong-$P$ Lift) | **PASS (100% Airtight)** | Re-derived for both Core Case and Subcase (c-back): $R = H \setminus N^+_D[v]$ is Two-KP (hereditary), lifting any QK $S$ of $D[R]$ to $S$ (if $S \cap N^-(v) \ne \emptyset$) or $S \cup \{v\}$ (if disjoint) always 1-covers $v$; when $d^+(v) \ge 1$, $D[R]$ is SF, and $\ge 1$ of $(S_1, S_2)$ avoids $N^-(v)$, $(\tilde{S}_1, \tilde{S}_2)$ has size $\le (n - 1 - d^+(v)) + 2 \le n$ and 1-covers $V(D)$. Verified 120/120 (Gate 2). |
| **Thm 2.3** (Case-A 4-QK LP-Dual Bound) | **PASS (100% Airtight)** | Re-derived: $\Phi(Q_1)+\Phi(Q_2)+\Phi(S_1)+\Phi(S_2) \ge 2w(V) - w(N^+(v)) - \lambda(2n - d^+(v) - 2) = 4\Phi^* + \lambda(d^+(v)+2) - w(N^+(v))$, so any Case-A dual counterexample requires both $w(v) > \lambda$ and $w(N^+(v)) > \lambda(d^+(v)+2)$. Verified 100/100 exact `Fraction` (Gate 2). |
| **Thm 2.4** ($n = 8$ SF FSP Reduction) | **PASS (Airtight + Strengthened in Thm 3.2)** | Every $n = 8$ FSP CE must be non-semicomplete, sink-free, SF, non-Two-KP, with $\le 1$ vertex of $\min(d^-, d^+) = 1$ and no digon $d^+(v) = 1$. *Clarification:* when applying Thm 3.A to a digon $v \leftrightarrow u$ with $d^+(v) = 1$, $D - v$ is SF iff $d^-(u) \ge 2$; in Thm 2.4, $d^-(u) = 1$ is automatically excluded by the $\le 1$ vertex of $\min(d^-, d^+) = 1$ condition (since both $u$ and $v$ would have $\min(d^-, d^+) = 1$). |
| **Thm 3.A** (Digon $d^+(v) = 1$ FSP Lift) | **PASS (100% Airtight)** | 6-line exact probabilistic lift (`FSP(D - v) => FSP(D)`) verified across both branches ($p_{B_2} \le 1/2$ and $p_{B_2} > 1/2$ with $\theta = (\frac{1}{2} - (p_A+p_{B_1}+p_{C_1}+p_{C_2}))/p_{B_2} \in (0,1)$): 120/120 exact `Fraction` lifts (Gate 3). |
| **Thm 3.A'** (Conditional Ori $d^+(v) = 1$ 3-Cycle Lift) & 3 Obstructions | **PASS with Sharpness Note** | Lifting $B_1 = \{Q' : u \notin Q', Q' \cap N^-(v) = \emptyset\}$ to $Q' \cup \{v\}$ requires **both** $p_{B_1} \le 1/2$ (size budget) **and** $p_A = \Pr[u \in Q'] \le 1/2$ (so $v$ gets coverage $1 - p_A \ge 1/2$). Explicit 4v witness ($K_3^\leftrightarrow$ + $v=3$ with $3 \to 0, 1 \to 3$, $\mu' = \delta_{\{0\}}$) has $p_{B_1} = 0 \le 1/2$ yet $p_A = 1 > 1/2$ and 0 coverage of $v$. Verified 100/100 lifts + 3 sharp 5v black-box obstructions (all FSP) (Gate 3). |
| **Thm 3.B** (Weighted Sink-Attachment Duality) | **PASS (100% Airtight)** | For any finite loopless $D$ and $w \in \mathbb{Z}_{\ge 0}^V$, $\mathrm{SQK}(D^{+w}) \iff \exists Q \in \mathcal{Q}(D),\; w(N^+[Q]) - |Q| \ge \frac{1}{2}(w(V) - n)$. Scaling $w \mapsto Mw$ ($M > n$) yields `Universal SF SQK => Universal SF WLQK`. Verified 100/100 + 4v `W4_sep` ($t_{\mathrm{opt}} = 0$, failing already at $w = e_3$) (Gate 3). |

---

## 2. Target 2: Exact Duality Analysis — Integer-Weight Sink-Attachment SQK vs. Full FSP

By positive homogeneity of the FSP LP dual
$$w(N^+_D[Q]) - \lambda |Q| \ge \frac{1}{2}\big(w(V) - \lambda n\big) \qquad (\star_{w,\lambda}),$$
setting $u = w / \lambda$ (for $\lambda > 0$) shows:
- **$\mathrm{SQK}(D^{+u})$ for all $u \in \mathbb{Z}_{\ge 0}^V$** $\iff$ $(\star_{u, 1})$ holds for all **integer** vectors $u \in \mathbb{Z}_{\ge 0}^V$ (which by $u \mapsto M u$ also covers $\lambda = 1/M \in (0, 1]$ on integer weights and $\lambda = 0$, i.e. WLQK).
- **$\mathrm{FSP}(D)$** $\iff$ $(\star_{u, 1})$ holds for all **real (equivalently rational)** vectors $u \in \mathbb{R}_{\ge 0}^V$ (including $u \in (0, 1)^V$, i.e., $\lambda > 1$ for unit/small integer weights!).

### Theorem 2.A (NEW — Sharp Exact Separation: All-Integer-$w$ $\mathrm{SQK}(D^{+w}) \not\Rightarrow \mathrm{FSP}(D)$)

**Statement.** For every integer $m \ge 1$, let $s = 2m + 1$ and define the $(4m + 3)$-vertex digraph $D_{4m+3}^{\mathrm{gap}}$ on $V = S \sqcup \{x\} \sqcup T$ where:
- $S = \{0, \dots, s-1\}$ is an independent set of $s$ sources, each with arc $i \to x$;
- $x$ has arcs to every vertex of $T = \{s+1, \dots, 2s\}$;
- $D[T] \cong T_{2m+1}$ is the $m$-regular tournament on $s = 2m + 1$ vertices ($j \to (j + d) \bmod s$ for $1 \le d \le m$).

Then $D_{4m+3}^{\mathrm{gap}}$ satisfies ALL THREE of:
1. **$\mathrm{SQK}\big((D_{4m+3}^{\mathrm{gap}})^{+w}\big)$ holds for EVERY integer weight vector $w \in \mathbb{Z}_{\ge 0}^{4m+3}$** (hence $(\star_{w, 1})$ holds on all of $\mathbb{Z}_{\ge 0}^{4m+3}$, including $\mathrm{SQK}$ at $w = 0$);
2. **$\mathrm{WLQK}(D_{4m+3}^{\mathrm{gap}})$ holds** with exact optimal coverage $t_{\mathrm{WLQK}} = \frac{m+1}{2m+1} > \frac{1}{2}$;
3. **$\mathrm{FSP}(D_{4m+3}^{\mathrm{gap}})$ STRICTLY FAILS**, with exact optimal FSP coverage
   $$t_{\mathrm{opt}}(D_{4m+3}^{\mathrm{gap}}) = \frac{m+1}{4m+2} \longrightarrow \frac{1}{4} < \frac{1}{2}$$
   (for $m = 1$, $D_7^{\mathrm{gap}}$ has $t_{\mathrm{opt}} = \frac{1}{3}$ and $t_{\mathrm{WLQK}} = \frac{2}{3}$; for $m = 2$, $D_{11}^{\mathrm{gap}}$ has $t_{\mathrm{opt}} = \frac{3}{10}$ and $t_{\mathrm{WLQK}} = \frac{3}{5}$).

**Proof.**
Because every $i \in S$ is a source, every independent QK of $D = D_{4m+3}^{\mathrm{gap}}$ must contain $S$ and avoid $x$. Since $T_{2m+1}$ is a tournament (clique), an independent set contains at most one vertex of $T$, and $S$ already 2-covers $T$ via $x$. Hence $\mathcal{Q}(D)$ consists of **exactly $s + 1$** independent QKs:
- $Q_0 = S$ of size $|Q_0| = s = \frac{n - 1}{2}$, with $N^+_D[Q_0] = S \cup \{x\}$;
- $Q_j = S \cup \{j\}$ ($j \in T$) of size $|Q_j| = s + 1 = \frac{n + 1}{2}$, with $N^+_D[Q_j] = S \cup \{x\} \cup N^+_{T}[j]$ ($|N^+_T[j]| = m + 1$).

1. **All integer weights $w \in \mathbb{Z}_{\ge 0}^n$ satisfy $(\star_{w, 1})$:**
   Let $a = w(S \cup \{x\}) \in \mathbb{Z}_{\ge 0}$ and $b_j = w(j) \in \mathbb{Z}_{\ge 0}$ ($j \in T$), with $B = \sum_{j \in T} b_j$.
   Suppose for contradiction that all $s + 1$ QKs fail $(\star_{w, 1})$.
   - $Q_0$ fails $\iff a - s < \frac{1}{2}(a + B - (2s + 1)) \iff B - a > 1$.
   - Each $Q_j$ ($j \in T$) fails $\iff a + \sum_{u \in N^+_T[j]} b_u - (s + 1) < \frac{1}{2}(a + B - (2s + 1)) \iff a + 2\sum_{u \in N^+_T[j]} b_u - B < 1$.
   Because $a, b_j$ are **integers**, the strict inequality $< 1$ forces
   $$a + 2\sum_{u \in N^+_T[j]} b_u - B \le 0 \qquad \forall j \in T.$$
   Summing over all $s = 2m + 1$ vertices $j \in T$ (each $u \in T$ lies in $N^+_T[j]$ for exactly $m + 1$ choices of $j$):
   $$s \cdot a + \big(2(m + 1) - (2m + 1)\big) B = s \cdot a + B \le 0.$$
   Since $a, B \ge 0$, this forces $a = B = 0$, contradicting $B - a > 1$. $\square$

2. **WLQK holds:** The uniform distribution over $\{Q_j : j \in T\}$ covers $S \cup \{x\}$ with probability $1$ and each $u \in T$ with probability $\frac{m+1}{2m+1} > \frac{1}{2}$.

3. **FSP fails with exact $t_{\mathrm{opt}} = \frac{m+1}{4m+2}$:**
   Any distribution $\mu$ with $\mathbb{E}[|Q|] \le \frac{n}{2} = s + \frac{1}{2}$ must assign probability $p_0 \ge \frac{1}{2}$ to $Q_0$, leaving $\sum_{j \in T} p_j \le \frac{1}{2}$. Averaging coverage over $T$ gives $\min_{u \in T} \Pr[u \in N^+[Q]] \le \frac{1}{2} \cdot \frac{m+1}{2m+1} = \frac{m+1}{4m+2}$ (achieved by $\frac{1}{2}\delta_{Q_0} + \frac{1}{2s}\sum_{j \in T} \delta_{Q_j}$). Equivalently, $w = (0,\dots,0, 2,\dots,2)$ ($2$ on $T$) and $\lambda = 3$ (i.e., rational weight $u = w/\lambda = \frac{2}{3}$ on $T$, strictly inside $(0, 1)$) violate $(\star_{w, \lambda})$ for every $Q \in \mathcal{Q}(D)$:
   - $Q_0$: $-3s < \frac{2s - 3(2s+1)}{2} \iff 2s > 3$ (true for all $m \ge 1$);
   - $Q_j$: $2(m+1) - 3(s+1) < \frac{2s - 3(2s+1)}{2} \iff 2 < 3$ (true for all $m \ge 1$). $\blacksquare$

### Remark 2.B (Obstructions to Lifting `Universal SF SQK => Universal SF FSP`)
Note that $D_{4m+3}^{\mathrm{gap}}$ is **non-SF** (having $2m+1$ sources in $S$), as any separation must be if Universal SF FSP holds. Theorem 2.A is strictly sharper than Lane 251's 4-vertex `W4_sep` (which fails $\mathrm{SQK}(D^{+w})$ already at the unit integer weight $w = (0,0,0,1)$): it proves that even for digraph QK families satisfying $\mathrm{SQK}(D^{+w})$ at **every** integer weight $w \in \mathbb{Z}_{\ge 0}^n$ (plus WLQK), the purely algebraic implication `$(\star_{w,1})$ on all $\mathbb{Z}_{\ge 0}^n \implies \mathrm{FSP}$` is **false**. Moreover, natural local constructions fail to amplify $\lambda = 1$ to rational $\lambda = q \ge 2$:
- **Single-vertex sink-part gadgets $H_v$:** To multiply $|Q|$ by $q \ge 2$ at the $\frac{1}{2}$ threshold, a sink-part $H_v$ on $m$ vertices (all sources in $S = N^+(v) \cap H_v$) must satisfy $c_0 - c_1 = q \ge 2$ and $c_0 + c_1 \ge m + 1$. Exhaustive search over all $m \le 4$ digraphs finds **0** such gadgets (even $c_0 - c_1 \ge 2$ never occurs for $m \le 4$), and for general $m$, $c_0 - 1 \le |V(H_v) \setminus N^+_{H_v}[S]|$ forces $c_1 \ge |N^+_{H_v}[S]|$.
- **Lexicographic blow-up $D[\overline{K}_q]$:** A single vertex $u_1 \in H_u$ 1-covers all $q$ copies of $N^+_D(u)$ at cost $1$ rather than $q$.
- **Disjoint copies $D^{(1)} \sqcup \dots \sqcup D^{(q)}$:** Each copy independently selects its own $Q^{(i)}$ tailored to its local integer sink counts.

Thus `Universal SF SQK => Universal SF FSP` remains a genuinely stronger frontier than sink-attachment duality alone.

---

## 3. Target 3: Universal Quantitative FSP for $\{v\} \sqcup \text{Semicomplete}$ and Strengthened $n = 8$ SF FSP Reduction

### Theorem 3.1 (NEW — Universal Quantitative FSP for ALL $D = \{v\} \sqcup S$ with $S$ Semicomplete, $n \ge 4$)

**Statement.** Let $D = \{v\} \sqcup S$ be ANY finite loopless digraph on $n \ge 4$ vertices such that $D[S]$ is semicomplete (arbitrary digons allowed; **no source-free assumption required**). Then $D$ admits a probability distribution $\mu$ over independent QKs of size $\le 2$ satisfying:
$$\mathbb{E}_{Q \sim \mu}[|Q|] \le 2 \le \frac{n}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}\big[u \in N^+_D[Q]\big] \ge \frac{n + 1}{2n} > \frac{1}{2} \quad \forall u \in V(D).$$

**Proof (15 lines, self-contained).**
Since $D[S]$ is semicomplete, $\alpha(D) \le 2 \le \frac{n}{2}$ for $n \ge 4$, so every independent QK $Q$ of $D$ automatically satisfies $|Q| \le 2 \le \frac{n}{2}$. By LP duality, it suffices to show that for every weight $w : V(D) \to \mathbb{R}_{\ge 0}$ with $w(V) > 0$, there exists an independent QK $Q$ of $D$ (with $|Q| \le 2$) such that $w(N^+_D[Q]) \ge \frac{n+1}{2n} w(V)$.

Partition $S$ into $N^-_D(v)$, $S_0 = S \setminus (N^+_D(v) \cup N^-_D(v))$ (non-neighbors of $v$), and $N^+_D(v) \setminus N^-_D(v)$. Define the "bad" set of vertices in $S$ that fail to 2-cover $v$:
$$B = \big\{x \in N^+_D(v) \setminus N^-_D(v) : N^+_S[x] \cap N^-_D(v) = \emptyset\big\}, \qquad V' = V(D) \setminus B.$$
For each $x \in V'$, define an independent set $C(x)$ (of size $\le 2$) and its closed 1-neighborhood $A(x) = N^+_D[C(x)]$:
- $C(v) = \{v\}$;
- $C(x) = \{x, v\}$ if $x \in S_0$;
- $C(x) = \{x\}$ if $x \in (S \setminus B) \setminus S_0$.

**Claim 1 (Lexicographic maximizer in $V'$ is ALWAYS a QK of $D$).** Let $x^* \in V'$ maximize $(w(A(x)), |A(x)|)$ lexicographically. Suppose for contradiction some $y \in V(D)$ is not 2-covered by $C(x^*)$:
- $y \ne v$: If $x^* \in \{v\} \cup S_0 \cup N^-_D(v)$, then $v \in A(x^*)$; if $x^* \in (N^+_D(v) \setminus N^-_D(v)) \setminus B$, then $\exists u \in N^+_S(x^*) \cap N^-_D(v)$, so $x^* \to u \to v$ 2-covers $v$.
- $y \notin B$: If $x^* \in \{v\} \cup S_0$, then $B \subseteq N^+_D(v) \subseteq A(x^*)$ (1-covered); if $x^* \in N^-_D(v)$, then $x^* \to v \to y$ (2-covered); if $x^* \in (N^+_D(v) \setminus N^-_D(v)) \setminus B$, take $u \in N^+_S(x^*) \cap N^-_D(v)$: since $y \in B$ has $u \notin N^+_S[y]$ and $S$ is semicomplete, $u \to y$, so $x^* \to u \to y$ (2-covered).
- $y \notin S \setminus B$: Since $y$ is not 2-covered by $C(x^*)$ and $S$ is semicomplete, $y \to z$ for every $z \in A(x^*) \cap S$, so $A(x^*) \cap S \subseteq N^+_S(y) \subseteq A(y)$. Moreover, if $v \in A(x^*)$, then $v \not\to y$ (else $y$ is 2-covered), so either $y \to v$ (giving $v \in N^+_D[y] = A(y)$) or $y \in S_0$ (giving $v \in C(y) \subseteq A(y)$). Thus $A(x^*) \subsetneq \{y\} \cup A(x^*) \subseteq A(y)$ with $y \in V'$, contradicting lexicographic maximality of $x^*$ in $V'$.

Hence $C(x^*)$ is an independent QK of $D$ of size $\le 2$.

**Claim 2 (Quantitative Coverage Bound via Modified Cauchy–Schwarz).** Define $\tilde{w}$ on $V'$ by $\tilde{w}(v) = w(v) + w(B)$ and $\tilde{w}(x) = w(x)$ for $x \in V' \setminus \{v\}$, so $\tilde{w}(V') = w(V(D))$.
- For every $x \in V'$, **$w(A(x)) \ge \tilde{w}(A(x) \cap V')$**: indeed, if $v \notin A(x)$ this is trivial; if $v \in A(x)$ (which holds for $x \in \{v\} \cup S_0 \cup N^-_D(v)$), then $B \subseteq A(x)$ (for $x \in \{v\} \cup S_0$, $B \subseteq N^+_D(v) \subseteq A(x)$; for $x \in N^-_D(v)$ and $b \in B$, $x \notin N^+_S[b]$ and semicompleteness of $S$ give $x \to b \implies b \in A(x)$), so $w(A(x)) = w(A(x) \cap V') + w(B) = \tilde{w}(A(x) \cap V')$.
- For every distinct $x, y \in V'$, either $y \in A(x) \cap V'$ or $x \in A(y) \cap V'$ (by semicompleteness of $S$ for $x, y \in S \setminus B$; by adjacency to $v$ for $x \in (S \setminus B) \setminus S_0$; and by $v \in C(x) \subseteq A(x)$ for $x \in S_0$).

Therefore, by double counting and Cauchy–Schwarz:
$$\sum_{x \in V'} \tilde{w}(x)\, w(A(x)) \ge \sum_{x \in V'} \tilde{w}(x)\, \tilde{w}(A(x) \cap V') \ge \frac{1}{2}\tilde{w}(V')^2 + \frac{1}{2}\sum_{x \in V'} \tilde{w}(x)^2 \ge \frac{|V'| + 1}{2|V'|} w(V)^2 \ge \frac{n + 1}{2n} w(V)^2.$$
Dividing by $\tilde{w}(V') = w(V) > 0$ gives $w(A(x^*)) \ge \max_{x \in V'} w(A(x)) \ge \frac{n+1}{2n} w(V)$. $\blacksquare$

### Theorem 3.2 (NEW — Vertex-Critical Non-Two-KP Reduction for $n = 8$ SF FSP)

**Statement.** Every hypothetical 8-vertex SF counterexample $D$ to FSP must satisfy ALL conditions of Lane 251 Theorem 2.4 **AND** be **vertex-critical non-Two-KP**:
$$\forall v \in V(D), \quad D - v \text{ is Two-KP}.$$
In particular, $D$ is $\{v\} \sqcup \text{Two-KP}$ for **every** choice of $v \in V(D)$, and $D$ contains no 7-vertex semicomplete subdigraph and no copy of $N_7^*$.

**Proof.**
Suppose $D$ is an 8-vertex SF digraph with a vertex $v \in V(D)$ such that $D - v$ is **not** Two-KP. By Lane 251 Theorem 2.1 (re-verified in Gate 1), $D - v$ is either:
1. **$D - v \cong N_7^*$:** Exhaustive verification over all $4^7 = 16{,}384$ attachments of $v$ to $N_7^*$ (16,256 SF) in Gate 6 proves **100% (16,256/16,256) of SF extensions $N_7^* + v$ satisfy Strong-$P$** (hence FSP).
2. **$D - v$ is semicomplete:** Then $D = \{v\} \sqcup (D - v)$ satisfies Quantitative FSP ($\mathbb{E}[|Q|] \le 2 \le 4$, $\min_u \Pr[u \in N^+[Q]] \ge 9/16$) unconditionally by **Theorem 3.1** (independently confirmed on all 16,256 SF extensions of $P_7$ — 51/51 $\mathrm{Aut}(P_7)$-orbits of the 799 non-Strong-$P$ extensions pass exact `Fraction` FSP at $t = 9/16$ in Gate 5 — plus 40 extensions of all 4 non-Two-KP 7v tournaments in Gate 6). $\blacksquare$

---

## 4. Exact Verification Receipts (`verify_all.py`)

All 6 gates in `scratch/sqk-lane-audit-l251-and-n8-fsp-duality/verify_all.py` use exact integer and `fractions.Fraction` arithmetic (zero floating-point tolerance) and exit 0:
- **Gate 1:** 4v OKP ($4^6 = 4{,}096 \implies 470$ non-OKP, $6$ $K_4^*$), $N_7^*$ isomorphism + Strong-$P$ + exact $t_{\mathrm{opt}} = 5/8$, 160/160 adversarial $n \le 7$ SF FSP.
- **Gate 2:** 120/120 Thm 2.2 1-covering lifts & Strong-$P$ closures; 100/100 Thm 2.3 Case-A 4-QK exact `Fraction` dual bounds.
- **Gate 3:** 120/120 Thm 3.A digon $d^+=1$ exact lifts (both branches); 100/100 Thm 3.A' lifts + $p_A = 1$ sharpness witness; 3 sharp 5v black-box obstructions; 100/100 Thm 3.B `SQK(D^{+w})` checks + `W4_sep`.
- **Gate 4:** Thm 2.A exact separation on $D_7^{\mathrm{gap}}$ ($t_{\mathrm{opt}} = 1/3$, $t_{\mathrm{WLQK}} = 2/3$, all $3^7$ integer $w \in \{0,1,2\}^7$ pass) & $D_{11}^{\mathrm{gap}}$ ($t_{\mathrm{opt}} = 3/10$, $t_{\mathrm{WLQK}} = 3/5$).
- **Gate 5:** Thm 3.1 exact `Fraction` dual checks on 300/300 $\{v\} \sqcup \text{Semicomplete}$ digraphs ($n = 4..10$, arbitrary digons/sources) + 51/51 $\mathrm{Aut}(P_7)$-orbits of all 799 non-Strong-$P$ $P_7 + v$ extensions (all $\ge 9/16$).
- **Gate 6:** Thm 3.2 exhaustive check of all 16,256/16,256 SF $N_7^* + v$ extensions (0 non-Strong-$P$) + 150/150 adversarial $n = 8$ SF FSP (including all 4 non-Two-KP 7v tournaments $+ v$).
