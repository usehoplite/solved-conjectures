# SQK Lane 270: Audit of Lane 267, Universal 4-Colorable & $|H| \le 5$ Two-OKP Strong-$P$, Inductive 2A/2C FSP Lift, and $n = 9$ SF FSP Reduction

**Workspace directory:** `scratch/sqk-lane-audit-l267-and-4color-2layer-fsp/`
**Verification suite:** `verify_all.py` (7/7 exact integer & `fractions.Fraction` gates, exit 0)
**Scope:** All finite loopless source-free (SF) digraphs $D = (V, A)$ allowing arbitrary digons, sinks, and disconnected/non-strongly-connected components unless explicitly noted.

---

## 1. Target 1 — Independent Audit of Lane 267 (`sc_f5fe82a9bab6103e18fdab39d576a8e10b549bcbeedc4c539f73f0d4a4840f18`): ALL AIRTIGHT

Every theorem, hierarchy separation, and Strong-$P$ refutation of Lane 267 was independently re-derived from first principles and verified in exact integer and `fractions.Fraction` arithmetic.

### 1.1. Corollary D.1 (Universal 3-Colorable Strong-$P$ & FSP) — AIRTIGHT
**Statement.** Every finite loopless SF digraph $D = (V, A)$ with $\chi(\mathrm{undir}(D)) \le 3$ satisfies Strong-$P$ (hence FSP and SQK).

**Proof & Edge-Case Audit.**
Partition $V = I_1 \sqcup I_2 \sqcup I_3$ into three (possibly empty) independent sets and set $I := I_3$, $H := I_1 \sqcup I_2$.
- Every directed cycle in $D[H]$ alternates between $I_1$ and $I_2$, so it has **even** length; in particular, a digon $u \leftrightarrow v$ has length $2$ (even). Thus $D[H]$ has no odd directed cycles, even with arbitrary digons, sinks, or disconnected components.
- By Richardson's Theorem (1953) applied to $D[H]^{\mathrm{rev}}$, $D[H]$ admits an out-kernel $K \subseteq H$.
- Applying Theorem D to $D = I \sqcup H$ (which requires only finiteness, looplessness, and SF) produces a Strong-$P$ pair $(Q_0^{**}, Q_1)$ with $N^+_D[Q_0^{**}] \cup N^+_D[Q_1] = V$ and $|Q_0^{**}| + |Q_1| \le |V|$. $\square$

*Verification (Gate 1):* 200/200 diverse 3-colorable SF digraphs (180 with digons, 131 with sinks, 50 disconnected) pass constructively.

### 1.2. Exact Inclusion Hierarchy & Strong-$P$ Refutations — AIRTIGHT
Define the five structural classes of finite loopless SF digraphs:
- $\mathbf{OK}$: $D$ admits an out-kernel $K$.
- $(I \sqcup \mathbf{OK})$: $V = I \sqcup H$ with $I$ independent and $D[H]$ admitting an out-kernel $K$.
- $\mathbf{2C} = (I_1, I_2, \mathbf{OK})$: $V = I_1 \sqcup I_2 \sqcup H$ with $I_1, I_2$ independent and $D[H]$ admitting an out-kernel $K$ (equivalently, $\exists$ independent $K$ with $D - N^+_D[K]$ bipartite).
- $\mathbf{2A}$ (2-Layer Out-Kernel): $\exists$ independent $K_1$ such that $D - N^+_D[K_1]$ admits an out-kernel $K_2$.
- $\mathbf{2B}$ (Two-OK-Admitting): $V = V_1 \sqcup V_2$ where both $D[V_1]$ and $D[V_2]$ admit out-kernels.

**Exact Chain:** $\mathbf{OK} \subsetneq (I \sqcup \mathbf{OK}) \subsetneq \mathbf{2C} \subsetneq \mathbf{2A} \subsetneq \mathbf{2B}$.
- $\mathbf{2C} \subseteq \mathbf{2A}$ holds because $D - N^+_D[K]$ bipartite has no odd directed cycles, hence admits an out-kernel $K_2$ by Richardson's Theorem.
- All other inclusions are immediate; all four strict separations and all three Strong-$P$ refutations are certified in Gate 2:

| Witness | $n$ | Class Membership `(OK, I+OK, 2C, 2A, 2B)` | Strong-$P$ | Exact FSP $t^*$ | Adjacency Bitmasks (`adj[0..n-1]`) |
|---|---:|---|---|---:|---|
| $\vec{C}_3$ | 3 | `(F, T, T, T, T)` | True | $1/2$ | `[2, 4, 1]` |
| `10v_2C_CE` | 10 | `(F, F, T, T, T)` | **False** | $4/7$ | `I1={0}, I2={1}, K={2}, M=P_7={3..9}`; only 1 QK `{1}` in `{0,1,2}` |
| `9v_2A_CE` | 9 | `(F, F, F, T, T)` | **False** | $4/7$ | `[14, 168, 98, 292, 1, 449, 283, 93, 135]` (`#QKs=11`, $\chi=8$) |
| `10v_2A_CE` | 10 | `(F, F, F, T, T)` | **False** | $4/7$ | `[526, 168, 98, 292, 513, 961, 795, 605, 647, 14]` (`#QKs=11`) |
| `8v_2B_not_2A` | 8 | `(F, F, F, F, T)` | True | $\ge 1/2$ | `[30, 116, 184, 210, 225, 73, 133, 35]` |

### 1.3. Theorems E1 & E2 (2-Layer Out-Kernel Strong-$P$) — AIRTIGHT
Let $D \in \mathbf{2A}$ be SF with $V = K_1 \sqcup M_1 \sqcup K_2 \sqcup M_2$ ($K_1, K_2$ independent, $M_1 = N^+_D(K_1)$, no arcs $K_1 \to K_2 \cup M_2$, $M_2 = (K_2 \cup M_2) \cap N^+_D(K_2)$), and let $K_{1,2} := K_1 \cap N^+_D(K_2)$.
In all cases, $Q_1 := (K_1 \setminus K_{1,2}) \cup K_2$ is an independent QK 1-covering $K_1 \cup K_2 \cup M_2$.

- **Theorem E1 ($A_2$-Avoidance):** Suppose $S_2 \subseteq K_2$ satisfies $M_2 \subseteq N^+_D(S_2)$ and $|S_2| \le |M_2|$, and with $A_2 := K_1 \cap N^+_D(S_2) \subseteq K_{1,2}$, every $m \in M_1 \setminus N^+_D(S_2)$ has an in-neighbor $k_1(m) \in K_1 \setminus A_2$. Then
  $Q_0 := \{k_1(m) : m \in M_1 \setminus N^+_D(S_2)\} \cup (K_{1,2} \setminus A_2) \cup S_2$
  is independent (even with digons), 1-covers $M_1 \cup M_2 \cup A_2$, 2-covers $K_2 \setminus S_2$ (via $M_1 \cup M_2$ by SF and no $K_1 \to K_2$) and $K_1 \setminus Q_0$ (via $M_1 \cup M_2$ or $S_2$), and satisfies $|Q_0| + |Q_1| \le |V| - |A_2| \le |V|$.
- **Theorem E2 ($M_1$-Feedback):** Suppose every $v \in (K_1 \setminus K_{1,2}) \cup K_2 \cup M_2$ has an in-neighbor in $M_1$. Choosing one $k_1(m) \in K_1 \cap N^-_D(m)$ per $m \in M_1$, the set $Q_0^{**} := \{k_1(m) : m \in M_1\} \cup K_{1,2} \subseteq K_1$ is an independent QK 1-covering $M_1 \cup K_{1,2}$ with exact slack $|Q_0^{**}| + |Q_1| \le |V| - |M_2|$.

*Verification (Gate 3):* 150/150 instances for Theorem E1 and 150/150 instances for Theorem E2 (including digons and sinks) pass constructively.

### 1.4. Proposition 3.1 (Exact Theorem D Reformulation) — AIRTIGHT
$D \in (I \sqcup \mathbf{OK}) \iff \exists$ independent $K \subseteq V$ such that $V \setminus N^+_D[K]$ is independent. Consequently, any minimal Strong-$P$/FSP counterexample satisfies $\Delta^+(D) \le n - 3$, $\chi(\mathrm{undir}(D)) \ge 4$ (upgraded to $\ge 5$ below), and for $\alpha(D) \le 2$ every independent pair $\{a, b\}$ has $|N^+_D[a] \cup N^+_D[b]| \le n - 2$ with non-independent complement.

*Verification (Gate 3):* 100/100 exact equivalence checks pass.

---

## 2. Target 2 — New Universal Theorems (4-Colorable, $|H| \le 4$, Non-Semicomplete $|H| = 5$, and Inductive 2A/2C FSP Lift)

### 2.1. NEW Corollary D.2 (Universal 4-Colorable Strong-$P$ & FSP)
**Theorem (Corollary D.2).** Every finite loopless SF digraph $D = (V, A)$ with $\chi(\mathrm{undir}(D)) \le 4$ (arbitrary digons, sinks, disconnected components) is **Two-OKP**, hence satisfies **Strong-$P$**, **FSP**, and **SQK** unconditionally. Consequently, every minimal Strong-$P$, FSP, or SQK counterexample satisfies
$$\chi(\mathrm{undir}(D)) \ge 5.$$

**Proof.**
1. Partition $V = I_1 \sqcup I_2 \sqcup I_3 \sqcup I_4$ into four (possibly empty) independent sets, and group them into two bipartite subdigraphs $B_1 := I_1 \sqcup I_2$ and $B_2 := I_3 \sqcup I_4$.
2. For every subset $S \subseteq B_1$, the induced subdigraph $D[S]$ is bipartite with bipartition $(S \cap I_1) \sqcup (S \cap I_2)$. Every directed cycle in $D[S]$ alternates between the two parts and therefore has even length (in particular, digons have length $2$, which is even). Hence $D[S]$ has no odd directed cycles.
3. By Richardson's Theorem applied to $D[S]^{\mathrm{rev}}$, $D[S]$ admits an out-kernel. Therefore $D[B_1]$ is **out-kernel-perfect (OKP)**; identically, $D[B_2]$ is OKP.
4. Thus $V = B_1 \sqcup B_2$ is a **Two-OKP** partition of $D$. By the Two-OKP Strong-$P$ Theorem (Lane 243 Theorem 2.2, via Cross-In-Cover initialization, OKP Closure Lemma, and Block-Swap), $D$ admits a **disjoint** Strong-$P$ pair $(Q_0, Q_1)$ with $N^+_D[Q_0] \cup N^+_D[Q_1] = V$ and $|Q_0| + |Q_1| \le |V|$. $\square$

*Verification (Gate 4):* 300/300 diverse 4-colorable SF digraphs (250 with digons, 196 with sinks, 75 disconnected) pass constructive Two-OKP Block-Swap with disjoint Strong-$P$ pairs and zero `No-U->T->U` violations.

### 2.2. NEW Theorem 2.1 (Corollary D.3 — Universal $|H| \le 4$ / $\alpha(D) \ge n - 4$ Two-OKP Strong-$P$ & FSP)
**Theorem 2.1.** Let $D = (V, A)$ be any finite loopless SF digraph with $V = I \sqcup H$ where $I$ is independent (of arbitrary size) and $|H| \le 4$ (arbitrary digons, sinks, disconnected components). Then $D$ is **Two-OKP**, hence satisfies **Strong-$P$**, **FSP**, and **SQK**. In particular, every SF digraph with $\alpha(D) \ge n - 4$ satisfies Strong-$P$.

**Proof.**
1. If $|H| \le 3$, then $\chi(\mathrm{undir}(D)) \le 1 + 3 = 4$, closed by Corollary D.2.
2. Suppose $|H| = 4$. Note that the unique 3-vertex non-OKP digraph is the oriented 3-cycle $\vec{C}_3$ (any 3-vertex digraph with a non-edge is bipartite hence OKP; any 3-vertex semicomplete digraph with a digon or transitive orientation has an out-kernel and all $\le 2$-vertex subgraphs are OKP).
3. We claim there exists $a \in H$ such that $D[H \setminus \{a\}]$ is OKP. Otherwise, all four 3-vertex induced subgraphs of $D[H]$ would be oriented $\vec{C}_3$'s, so $D[H]$ would be a 4-vertex tournament in which every vertex $v \in H$ has out-degree $1$ in each of the $3$ triples containing $v$. Since each out-arc of $v$ in $H$ lies in $2$ triples, $2 d^+_H(v) = 3$, a contradiction.
4. Choose $a \in H$ with $B_2 := H \setminus \{a\}$ OKP, and set $B_1 := I \cup \{a\}$. Since $I$ is independent, $D[B_1]$ is bipartite ($I \sqcup \{a\}$), hence OKP by Richardson's Theorem (even with arbitrary digons). Thus $V = B_1 \sqcup B_2$ is Two-OKP $\implies$ Strong-$P$. $\square$

### 2.3. NEW Theorem 2.2 (Corollary D.4 — Universal Non-Semicomplete $|H| = 5$ Strong-$P$ & FSP)
**Theorem 2.2.** Let $D = (V, A)$ be any finite loopless SF digraph with $V = I \sqcup H$ where $I$ is independent (of arbitrary size), $|H| = 5$, and $D[H]$ is **not semicomplete** (arbitrary digons, sinks, disconnected components). Then $D$ satisfies **Strong-$P$**, **FSP**, and **SQK**.

**Proof.**
1. If $D[H]$ admits an out-kernel $K$, then $D = I \sqcup H$ satisfies Strong-$P$ by Theorem D.
2. Otherwise $D[H]$ is OK-free and contains a non-adjacent pair $\{a, b\} \subseteq H$.
3. Set $B_1 := I \cup \{a, b\}$ and $B_2 := H \setminus \{a, b\}$. Since $I$ and $\{a, b\}$ are independent, $D[B_1]$ is bipartite, hence OKP by Richardson's Theorem. If $D[B_2]$ is OKP, then $V = B_1 \sqcup B_2$ is Two-OKP $\implies$ Strong-$P$.
4. Otherwise $|B_2| = 3$ and $D[B_2]$ is an oriented 3-cycle $\vec{C}_3 = (x \to y \to z \to x)$ (no digons inside $\{x, y, z\}$).
5. Because $D[H]$ is OK-free, the independent set $\{a, b\}$ is not an out-kernel of $D[H]$, so some vertex of $\{x, y, z\}$—without loss of generality $x$—has **no in-neighbor in $\{a, b\}$**.
6. Consider $B_2' := H \setminus \{z\} = \{a, b, x, y\}$. In $D[B_2']$, $x$ has no in-neighbor in $\{a, b\}$ and no in-neighbor $y$ (since $\{x, y, z\} \cong \vec{C}_3$ has only $x \to y$), so $x$ is a **source** of $D[B_2']$. For every nonempty $S \subseteq B_2'$:
   - If $x \notin S$, then $S \subseteq \{a, b, y\}$ is bipartite ($\{a, b\} \sqcup \{y\}$), hence admits an out-kernel by Richardson's Theorem.
   - If $x \in S$, then $S \setminus N^+_{D[S]}[x] \subseteq \{a, b\}$ (since $x \to y$), which is independent and has no arcs to $x$ (as $x$ is a source) and no arcs from $x$ (by definition); hence $\{x\} \cup (S \setminus N^+_{D[S]}[x])$ is an out-kernel of $D[S]$.
   Therefore $D[B_2']$ is **OKP**.
7. Setting $B_1' := I \cup \{z\}$ (bipartite, hence OKP), $V = B_1' \sqcup B_2'$ is a Two-OKP partition of $D$ $\implies$ Strong-$P$. $\square$

*Verification (Gate 6):* 150/150 constructive $|H| = 4$ (Theorem 2.1), 150/150 constructive non-$K_5$ $|H| = 5$ (Theorem 2.2), plus exhaustive check over all $3^{10} = 59{,}049$ oriented 5-vertex digraphs confirming **0 non-$K_5$ survivors** (only 184 $K_5$ tournaments survive, with score sequences `(1,2,2,2,3)` and `(2,2,2,2,2)`).

### 2.4. NEW Theorem F1 (Inductive $M_1$-Lifted FSP for 2A/2C) & 5-Colorable Investigation
**Theorem F1.** Let $D \in \mathbf{2A}$ be SF with $V = K_1 \sqcup M_1 \sqcup K_2 \sqcup M_2$ such that:
1. $K_1 \subseteq N^+_D(K_2)$ (the exact obstruction breaking Theorem E1 when $K_1$ is hit by $K_2$),
2. $D[M_1]$ admits an FSP distribution $\mu_{M_1}$ ($\mathbb{E}_{\mu_{M_1}}[|Q_M|] \le |M_1|/2$, $\min_{m \in M_1} \Pr[m \in N^+_{M_1}[Q_M]] \ge 1/2$) such that every $Q_M \in \mathrm{supp}(\mu_{M_1})$ satisfies $K_2 \subseteq N^+_D(Q_M)$, and
3. There exists an independent set $S \subseteq M_2$ with no arcs to/from $\bigcup_{Q_M \in \mathrm{supp}(\mu_{M_1})} Q_M$ such that $M_2 \cup K_1 \subseteq N^+_D[S]$.

Then $D$ satisfies **FSP** via $\mu := \frac{1}{2}\mu_{M_1} + \frac{1}{2}(\mu_{M_1} \oplus S)$ (placing weight $\frac{1}{2}\mu_{M_1}(Q_M)$ on $Q_M$ and $\frac{1}{2}\mu_{M_1}(Q_M)$ on $Q_M \cup S$).

**Proof.**
- For each $Q_M \in \mathrm{supp}(\mu_{M_1})$, $Q_M$ is independent, 2-covers $M_1$, 1-covers $K_2$, and hence 2-covers $M_2 \cup K_1 \subseteq N^+_D(K_2)$, so $Q_M$ is a valid QK of $D$.
- By (3), $Q_M \cup S$ is independent and still 2-covers $V$, so $Q_M \cup S$ is also a valid QK of $D$.
- Coverage under $\mu$: every $m \in M_1$ is 1-covered with probability $\Pr_{\mu_{M_1}}[m \in N^+_{M_1}[Q_M]] \ge 1/2$; every $k \in K_2$ is 1-covered with probability $1$; every $v \in M_2 \cup K_1$ is 1-covered with probability $\ge 1/2$ (by $Q_M \cup S$).
- Expected size: $\mathbb{E}_\mu[|Q|] = \mathbb{E}_{\mu_{M_1}}[|Q_M|] + \frac{|S|}{2} \le \frac{|M_1|}{2} + \frac{|M_2|}{2} < \frac{|V|}{2}$ (for arbitrary $|M_2|$!). $\square$

Theorem F1 directly closes `10v_2C_CE` ($S = \{0\}$, $\mu_{M_1} = \mathrm{Unif}(P_7)$) and generalizes it to arbitrary $|K_1|, |K_2|, |M_1|, |M_2|$.

**5-Colorable SF Digraphs:** Every 5-colorable SF digraph $V = I_1 \sqcup (I_2 \sqcup I_3) \sqcup (I_4 \sqcup I_5)$ is $(1, 2)$-dicolorable ($I_1 \sqcup \text{Two-OKP}$). In Gate 5, 75/75 adversarial 2C ($M = P_7$, min exact $t^* = 4/7$) and 75/75 5-colorable SF digraphs (min exact $t^* = 2/3$) pass exact `Fraction` FSP; additionally, 720,000 C++17 SA steps on $\chi = 5$ ($n = 9..12$) found 0 Strong-$P$ failures (minimum 3 Strong-$P$ pairs).

---

## 3. Target 3 — Exact Surviving $n = 9$ SF FSP Counterexample Classes

**NEW Theorem 3.1 (Complete Elimination of $\alpha(D) = 1$ and ALL $\alpha(D) \ge 4$ for $n = 9$ SF FSP).**
Every 9-vertex finite loopless SF digraph $D$ with $\alpha(D) = 1$ or $\alpha(D) \ge 4$ satisfies **FSP** (and SQK).

**Proof.**
1. **$\alpha(D) = 1$:** $D$ is semicomplete, hence satisfies FSP with $\mathbb{E}|Q| = 1 \le 9/2$ and $\min_v \Pr[v \in N^+_D[Q]] \ge 5/9 > 1/2$ (Lane 249 Thm 3.1).
2. **$\alpha(D) \ge 5$:** Taking an independent set $I$ of size $\ge 5$ leaves $|H| = |V \setminus I| \le 4$, so $D$ is Two-OKP $\implies$ Strong-$P$ $\implies$ FSP by **Theorem 2.1**.
3. **$\alpha(D) = 4$:** Let $I$ be a maximum independent set ($|I| = 4$) and $H := V \setminus I$ ($|H| = 5$).
   - If $D[H]$ is **not semicomplete**, then $D$ satisfies Strong-$P$ $\implies$ FSP by **Theorem 2.2**.
   - If $D[H]$ **is semicomplete**, then $D = I \sqcup H$ is Split-Semicomplete. Because $\alpha(D) = 4$, **every** independent set (hence every QK) $Q$ of $D$ satisfies $|Q| \le \alpha(D) = 4 < 9/2$ **pointwise**. By Split-Semicomplete QK Half-Coverage (Lane 261 Thm 4.1), $D$ admits a QK distribution $\mu$ with $\min_v \Pr[v \in N^+_D[Q]] \ge \frac{9+1}{18} = \frac{5}{9} > \frac{1}{2}$ and $\mathbb{E}_\mu[|Q|] \le 4 < 9/2$, establishing FSP unconditionally! $\square$

*Verification (Gate 7):* 100/100 adversarial $n = 9, \alpha = 4$ Split-Semicomplete SF digraphs ($|I|=4, |S|=5$, covering both OK-free 5-tournament score sequences and digons) pass exact `Fraction` Simplex with $|Q| \le 4$ pointwise and $\min t^* = 3/5 \ge 5/9$.

### Exact Surviving $n = 9$ SF FSP Frontier
Any hypothetical 9-vertex SF FSP counterexample $D$ must satisfy ALL of:
1. **$\alpha(D) \in \{2, 3\}$** (by Theorem 3.1),
2. **$\chi(\mathrm{undir}(D)) \ge 5$** (by Corollary D.2) and **non-Two-OKP** (Lane 243 Thm 2.2),
3. **Strongly connected** and **sink-free** (Condensation + Sink-Deletion Thm 2.C),
4. **$D - I$ is OK-free for every independent set $I$** (Theorem D / Prop 3.1), forcing $\Delta^+(D) \le 6$,
5. **Stratum $\alpha(D) = 3$:** For every independent 3-set $I$, $H = D - I$ is a 6-vertex OK-free Two-OKP digraph (Lane 246 Thm 3.C) with $\chi(\mathrm{undir}(H)) \ge 4$; hence $D = I \sqcup H$ is $(1, 2)$-dicolorable.
6. **Stratum $\alpha(D) = 2$:** $|Q| \le 2 < 9/2$ pointwise (so $\mathrm{FSP} \iff \mathrm{WLQK}$), and every independent pair $\{a, b\}$ satisfies $|N^+_D[a] \cup N^+_D[b]| \le 7$ with non-independent complement and OK-free 7-vertex $D - \{a, b\}$.
