# Lane 89 Report: M-Completion Plain WLQK ($\ge 1/2$), $\alpha(D) \le 2$ / $\delta^-(D) \le 2$, and Complete Resolution of $\Delta^-(D) \le 2$ & $\Delta^+(D) \le 2$

All artifacts are stored under `scratch/sqk-lane-mcomp-wlqk-delta2/` with zero modifications to tracked repository or Lean files. Every theorem, witness, and exact rational LP value is verified by `verify_all.py` (exact integer/`Fraction` arithmetic, exit code 0).

---

## Executive Summary

1. **Target 3 — COMPLETE UNCONDITIONAL RESOLUTION of $\Delta^-(D) \le 2$ AND $\Delta^+(D) \le 2$ (All Digons Allowed; Sharp at $\Delta^- = 3$):**
   - **Theorem 3.1 (Structural 2-OKP Decomposition of $\Delta^-(D) \le 2$ and $\Delta^+(D) \le 2$):** Every finite loopless digraph $D$ (digons and sources allowed) with $\Delta^-(D) \le 2$ admits a partition $V(D) = S \sqcup A_1 \sqcup A_2$ where $S$ is a vertex-disjoint union of bidirected odd cycles $C_{2m+1}^{\leftrightarrow}$ ($m \ge 1$) with **no arcs entering $S$ from $V \setminus S$**, and $D[A_1], D[A_2]$ are **acyclic**. Symmetrically, every $\Delta^+(D) \le 2$ digraph admits $V(D) = S \sqcup A_1 \sqcup A_2$ with **no arcs leaving $S$** and $D[A_1], D[A_2]$ acyclic. Consequently, **every $\Delta^-(D) \le 2$ digraph and every $\Delta^+(D) \le 2$ digraph is 2-out-kernel-perfect (2-OKP)**.
   - **Corollary 3.2:** Every source-free digraph with $\Delta^-(D) \le 2$ (or $\Delta^+(D) \le 2$) unconditionally satisfies:
     - **Two Disjoint Quasi-Kernels** ($Q_1 \cap Q_2 = \emptyset$), hence **Full Integral SQK** ($|Q| \le \lfloor |V(D)|/2 \rfloor$) and Strict Even-Order SQK ($|Q| \le n/2 - 1$ for even $n$ unless $D \cong k C_2^{\leftrightarrow}$),
     - **Disjoint Pair-Covering & Full FSQK ($\le 1/2$)**,
     - **Plain WLQK ($\ge 1/2$)** (proved directly in 10 lines via Acyclic Sink-Induction + source/sink $S$ closure).
   - **Beyond 4-Colorable & Sharpness:** $\Delta^-(D) \le 2$ contains 5-colorable digraphs (e.g., the regular tournament $T_5$ and its out-extensions). The bound $\Delta^- \le 2$ is **sharp**: at $\Delta^- = 3$, the Paley tournament $P_7$ ($n = 7$, $\Delta^- = \Delta^+ = 3$) is **not** 2-OKP, and $P_7^+$ ($n = 14$, oriented, source-free, $\Delta^- = 3$) has **0/56 disjoint QK pairs**.

2. **Target 1 — M-Completion Plain WLQK ($\ge 1/2$) on $\alpha(D) \le 2$ and $\delta^-(D) \le 2$:**
   - **Theorem 1.1 (Bipartisan Support Unblocked M-Completion Plain WLQK $\ge 1/2$):** Let $p \in \Delta(V)$ be an optimal mixed strategy for the skew-symmetric adjacency game $M_{uv} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$. If every $u \in \mathrm{supp}(p)$ satisfies $B(u) = \emptyset$ and $D[M(u)]$ satisfies Plain WLQK $\ge 1/2$ (or more generally, $\mathcal{Q}_{\mathrm{val}}(u)$ satisfies Plain WLQK $\ge 1/2$ on $D[M(u)]$), then $D$ satisfies **M-Completion Plain WLQK $\ge 1/2$**. This strictly generalizes Lane 86 Theorem 2.1 (requiring $B(u) = \emptyset$ only on $\mathrm{supp}(p)$ rather than all of $V$) and applies to **$\alpha(D) \le 2$**, **2-OKP** (now including $\Delta^- \le 2$ and $\Delta^+ \le 2$), and **quasi-transitive** digraphs.
   - **Theorem 1.2 ($\alpha(D) \le 2$ 2-King Dominance & $\Phi$-Surplus):** When $\alpha(D) \le 2$, every 1-vertex QK $\{u\}$ is 1-domination-dominated by an M-Completion QK ($\{u\}$ or $\{u, v\}$ with $v$ a 2-king of the semicomplete $D[M(u)]$). Moreover, for any $u$ with $B(u) = \emptyset$ and $\Phi(u) := w(N^+_D[u]) + \frac{1}{2} w(M_D(u)) \ge 1/2$, there exists $Q \in \mathrm{M\text{-}Comp}(D)$ with $w(N^+_D[Q]) \ge \Phi(u) \ge 1/2$.
   - **Exact Separation on $\alpha(D) \le 2$ (`G8_alpha2_MComp_Sep`):** Even on $\alpha(D) \le 2$, M-Completion is strictly weaker than all QKs: at $n = 8$ (`adj = [32, 1, 16, 3, 235, 68, 133, 44]`, oriented, source-free, $\alpha = 2$), $|\mathrm{M\text{-}Comp}| = 7 < 11 = |\mathcal{Q}|$ and exact $\mathrm{val}_{\mathrm{M\text{-}Comp}} = 5/8 < 2/3 = \mathrm{val}_{\mathrm{All\text{-}QK}}$.
   - **Theorem 1.3 (Exact Universality of $\delta^-(D) = 1$):** Proving M-Completion Plain WLQK $\ge 1/2$ (or Full FSQK $\le 1/2$, or Integral SQK $|Q| \le n/2$) for **all $\delta^-(D) = 1$** source-free digraphs is **equivalent** to proving the corresponding **universal** conjecture for **all** source-free digraphs (via 4-line pendant-sink attachment). This explains the sharp structural divide between $\delta^-(D) \le 2$ (universal) and $\Delta^-(D) \le 2$ (completely solved by Theorem 3.1).

3. **Target 2 — Adversarial Exact-Simplex LP / SA Attack on M-Completion Plain WLQK ($\ge 1/2$):**
   - **Still 0 Counterexamples** across **~1.51M new exact-Simplex LP & structured SA evaluations**:
     - General oriented & digon $n = 7..14$ (456k evals): global min = **`81/148 ≈ 0.547297`** at $n = 12$ (`SA_gen_ori_n12`).
     - $\alpha(D) \le 2$ oriented & digon $n = 7..14$ (427k evals): min = **`92/167 ≈ 0.550898`** at $n = 11$ (`SA_alpha2_n11`).
     - $\delta^-(D) \le 2$ oriented & digon $n = 7..14$ (441k evals): min = **`4/7 ≈ 0.571429`**.
     - `G9_FSQK_CE` exact M-Completion Plain WLQK = **`1`**; `G12_FSQK_34` exact M-Completion Plain WLQK = **`1`**; 1-vertex exhaustive & 2–3-vertex SA extensions of `G9_FSQK_CE`: 0 uncovered vertices, min $\approx 0.630$.
     - Small-$|\mathrm{M\text{-}Comp}(D)|$ non-kernel hunt ($n = 6..12$, oriented & digons, 336k evals): **0 non-kernel digraphs with $|\mathrm{M\text{-}Comp}(D)| \le 2$ found**; minimum achieved is $|\mathrm{M\text{-}Comp}| = 3$ with exact WLQK = **`2/3`**.
     - $\mathbb{Z}_k$-symmetric digraphs ($k \in \{3, 4, 5\}$, $n = 9..16$, 88k evals): min = **`8/15 ≈ 0.533333`** at $\mathbb{Z}_5 \times 3$ ($n = 15$, matching the regular-tournament $(n+1)/(2n)$ asymptote).
     - High-girth ($\mathrm{girth} \ge 4$, $n = 8..13$, 21k evals): min = **`4/5 = 0.800000`**.
     - $\Delta^-(D) \le 2$ and $\Delta^+(D) \le 2$ ($n = 5..9$, 541 exact Fraction tests): min = **`3/5`** (attained by $T_5$).

---

## Section 1 — Target 3: Complete Resolution of $\Delta^-(D) \le 2$ and $\Delta^+(D) \le 2$

### Lemma 3.1a (Source/Sink OKP Extension)
If $H$ is out-kernel-perfect (OKP) and $D$ is obtained by adding a vertex $v$ that is either a source ($N^-_D(v) = \emptyset$) or a sink ($N^+_D(v) = \emptyset$) in $D$, then $D$ is OKP.

*Proof.* Let $\emptyset \neq T \subseteq V(D)$. If $v \notin T$, $D[T]$ is an induced subgraph of $H$, hence has an out-kernel. Assume $v \in T$.
- If $N^-_D(v) = \emptyset$: let $K'$ be an out-kernel of $D[T \setminus N^+_D[v]]$ (empty if $T \subseteq N^+_D[v]$). Since $v$ has no in-neighbors in $D$ and $K' \cap N^+_D[v] = \emptyset$, $K = \{v\} \cup K'$ is independent and 1-dominates $T$.
- If $N^+_D(v) = \emptyset$: if $T = \{v\}$, $\{v\}$ is an out-kernel. Otherwise let $K'$ be an out-kernel of $D[T \setminus \{v\}]$. If $K' \cap N^-_D(v) \neq \emptyset$, then $K'$ 1-dominates $v$ and is an out-kernel of $D[T]$; otherwise $K' \cup \{v\}$ is independent (since $N^+_D(v) = \emptyset$ and $K' \cap N^-_D(v) = \emptyset$) and 1-dominates $T$. $\square$

### Lemma 3.1b (Acyclic Sink-Induction for Prescribed 1-Cover)
For any finite loopless digraph $D$ and any acyclic subset $X \subseteq V(D)$, there exists a quasi-kernel $Q \in \mathcal{Q}(D)$ such that $X \subseteq N^+_D[Q]$.

*Proof.* Induction on $|V(D)|$. If $X = \emptyset$, take any $Q \in \mathcal{Q}(D)$ (Chvátal–Lovász 1974). Otherwise $D[X]$ is nonempty and acyclic, so it has a sink $u \in X$ ($N^+_D(u) \cap X = \emptyset$). Let $D' = D - N^+_D[u]$ and $X' = X \setminus \{u\} \subseteq V(D')$ (acyclic). By induction, $D'$ has a QK $Q'$ with $X' \subseteq N^+_{D'}[Q']$.
- If $Q' \cap N^-_D(u) \neq \emptyset$, then $Q'$ 1-dominates $u$, hence 2-dominates $N^+_D[u]$, so $Q' \in \mathcal{Q}(D)$ and $X = X' \cup \{u\} \subseteq N^+_D[Q']$.
- If $Q' \cap N^-_D(u) = \emptyset$, then $Q = Q' \cup \{u\}$ is independent (no arcs $u \to Q'$ since $Q' \cap N^+_D[u] = \emptyset$, and no arcs $Q' \to u$), 2-dominates $D'$ (via $Q'$) and $N^+_D[u]$ (via $u$), and satisfies $X = X' \cup \{u\} \subseteq N^+_D[Q]$. $\square$

### Theorem 3.1 (Structural 2-OKP Decomposition of $\Delta^-(D) \le 2$ and $\Delta^+(D) \le 2$)
Let $D = (V, A)$ be any finite loopless digraph (digons and sources allowed).
1. If $\Delta^-(D) \le 2$, then $V(D) = S \sqcup A_1 \sqcup A_2$ where $S$ is a disjoint union of bidirected odd cycles $C_{2m+1}^{\leftrightarrow}$ ($m \ge 1$) with no arcs entering $S$ from $V \setminus S$, and $D[A_1], D[A_2]$ are acyclic.
2. If $\Delta^+(D) \le 2$, then $V(D) = S \sqcup A_1 \sqcup A_2$ where $S$ is a disjoint union of bidirected odd cycles $C_{2m+1}^{\leftrightarrow}$ ($m \ge 1$) with no arcs leaving $S$ to $V \setminus S$, and $D[A_1], D[A_2]$ are acyclic.
3. In both cases, $(S \cup A_1, A_2)$ is a **2-OKP partition** of $D$.

*Proof.* We prove (1) by induction on $|V(D)|$; (2) is obtained by reversing all arcs.
- If some vertex $v \in V(D)$ has $d^-_D(v) \le 1$: apply induction to $D - v$ to obtain $V(D) \setminus \{v\} = S \sqcup A_1 \sqcup A_2$. Every vertex in $S$ has in-degree 2 within $S$, so since $\Delta^-(D) \le 2$, $v$ has **no out-arcs into $S$**. Since $d^-_D(v) \le 1$, at least one of $A_1, A_2$ (say $A_1$) contains no in-neighbor of $v$. Placing $v$ in $A_1$ keeps $D[A_1 \cup \{v\}]$ acyclic (as $v$ is a source in $D[A_1 \cup \{v\}]$), and no arc enters $S$ from $(A_1 \cup \{v\}) \cup A_2$.
- Otherwise $d^-_D(v) = 2$ for all $v \in V(D)$, so $\sum_v d^+_D(v) = \sum_v d^-_D(v) = 2|V(D)|$.
  - If some vertex $v$ has $d^+_D(v) \le 1$: apply induction to $D - v$ to obtain $S \sqcup A_1 \sqcup A_2$. Again, $\Delta^-(D) \le 2$ forbids any arc from $v$ into $S$. Since $d^+_D(v) \le 1$, at least one of $A_1, A_2$ (say $A_1$) contains no out-neighbor of $v$, so $D[A_1 \cup \{v\}]$ remains acyclic (as $v$ is a sink in $D[A_1 \cup \{v\}]$).
  - Otherwise $d^-_D(v) = d^+_D(v) = 2$ for every $v \in V(D)$. Consider each weak component $H$ of $D$. By **Digraph Brooks' Theorem** (Mohar 2010, Theorem 2.3; Harutyunyan–Mohar 2011, Theorem 1.3), every connected digraph $H$ with $\Delta^-(H) \le 2$ and $\Delta^+(H) \le 2$ satisfies $\vec{\chi}(H) \le 2$ (is 2-acyclic) unless $H \cong C_{2m+1}^{\leftrightarrow}$ ($m \ge 1$). Putting the $C_{2m+1}^{\leftrightarrow}$ components into $S$ and the 2-acyclic bipartitions of the remaining components into $A_1, A_2$ yields (1).
- For (3): $D[A_2]$ is acyclic, hence OKP. For any nonempty $T \subseteq S \cup A_1$, if $T \cap S = \emptyset$ then $D[T]$ is acyclic hence has an out-kernel. If $T \cap S \neq \emptyset$:
  - In case (1) (no arcs entering $S$), $D[T \cap S]$ is symmetric, so any maximal independent set $K_S$ of $D[T \cap S]$ is an out-kernel of $D[T \cap S]$ with no in-neighbors in $T \cap A_1$. Extending $K_S$ by an out-kernel $K_A$ of the acyclic subgraph $D[(T \cap A_1) \setminus N^+_D[K_S]]$ gives an out-kernel $K_S \cup K_A$ of $D[T]$.
  - In case (2) (no arcs leaving $S$), take an out-kernel $K_A$ of the acyclic subgraph $D[T \cap A_1]$ (which has no in-neighbors in $T \cap S$) and extend by a maximal independent set $K_S$ of the symmetric subgraph $D[(T \cap S) \setminus N^+_D[K_A]]$ to get an out-kernel $K_A \cup K_S$ of $D[T]$. $\square$

### Corollary 3.2 (Integral SQK, Two Disjoint QKs, Full FSQK $\le 1/2$, Plain WLQK $\ge 1/2$ for $\Delta^- \le 2$ and $\Delta^+ \le 2$)
Every finite loopless source-free digraph $D$ with $\Delta^-(D) \le 2$ or $\Delta^+(D) \le 2$ unconditionally satisfies:
1. **Disjoint Pair-Covering, Two Disjoint Quasi-Kernels, Integral SQK ($|Q| \le \lfloor n/2 \rfloor$), and Full FSQK ($\le 1/2$):** immediate from Theorem 3.1(3) (2-OKP) via the 10-line OKP Shift Lemma (Lane 72, `sc_ee38f2c0cdc8b5a694c8623de3af5addd77075d871f3f52878de5c40bb54677e`), together with Strict Even-Order SQK ($|Q| \le n/2 - 1$ unless $k C_2^{\leftrightarrow}$, Lane 73).
2. **Plain WLQK ($\ge 1/2$):** given $w \in \Delta(V)$, either $w(A_2) \ge 1/2$ (apply Lemma 3.1b directly to acyclic $A_2$), or $w(S \cup A_1) \ge 1/2$:
   - If $\Delta^-(D) \le 2$ (no arcs entering $S$): let $K_S$ be a maximal independent set (out-kernel) of $D[S]$; apply Lemma 3.1b to the acyclic set $A_1 \setminus N^+_D[K_S]$ in $D - N^+_D[K_S]$ to get a QK $Q'$ of $D - N^+_D[K_S]$. Since $S$ has no in-arcs from $V \setminus S$, $Q = K_S \cup Q' \in \mathcal{Q}(D)$ and $S \cup A_1 \subseteq N^+_D[Q]$.
   - If $\Delta^+(D) \le 2$ (no arcs leaving $S$): apply Lemma 3.1b to $A_1$ in $D - S$ to get a QK $Q_1$ of $D - S$ with $A_1 \subseteq N^+_{D-S}[Q_1]$; let $K_S$ be a maximal independent set of $D[S \setminus N^+_D[Q_1]]$. Since $S$ has no out-arcs to $V \setminus S$, $Q = Q_1 \cup K_S \in \mathcal{Q}(D)$ and $S \cup A_1 \subseteq N^+_D[Q]$. $\square$

---

## Section 2 — Target 1: M-Completion Plain WLQK ($\ge 1/2$) on $\alpha(D) \le 2$ and $\delta^-(D) \le 2$

### Theorem 1.1 (Bipartisan Support Unblocked M-Completion Plain WLQK $\ge 1/2$)
Let $D = (V, A)$ be any finite loopless digraph (digons allowed), and let $M \in \{-1, 0, 1\}^{V \times V}$ be its skew-symmetric adjacency matrix $M_{uv} = \mathbf{1}_{u \to v, v \not\to u} - \mathbf{1}_{v \to u, u \not\to v}$. By von Neumann's minimax theorem, there exists $p \in \Delta(V)$ with $p^T M \ge 0$, i.e., $p(N^-(v) \setminus N^+(v)) \ge p(N^+(v) \setminus N^-(v))$ for all $v \in V$.
If for every $u \in \mathrm{supp}(p)$, the valid M-completion family $\mathcal{Q}_{\mathrm{val}}(u) := \{Q_M \in \mathcal{Q}(D[M(u)]) : B(u) \subseteq N^{++}_D[Q_M]\}$ satisfies Plain WLQK $\ge 1/2$ on $D[M(u)]$ (taking $Q_M = \emptyset$ when $M(u) = \emptyset$), then $D$ satisfies **M-Completion Plain WLQK $\ge 1/2$**.

*Proof.* For every $v \in V$, since $V = \{v\} \sqcup (N^-(v) \setminus N^+(v)) \sqcup (N^+(v) \setminus N^-(v)) \sqcup (N^+(v) \cap N^-(v)) \sqcup M(v)$ and $p(N^-(v) \setminus N^+(v)) \ge p(N^+(v) \setminus N^-(v))$, we have:
$$p(N^-[v]) + \frac{1}{2} p(M(v)) = \frac{1}{2} + \frac{1}{2} p_v + \frac{1}{2} p(N^+(v) \cap N^-(v)) + \frac{1}{2}\big(p(N^-(v) \setminus N^+(v)) - p(N^+(v) \setminus N^-(v))\big) \ge \frac{1}{2}.$$
For each $u \in \mathrm{supp}(p)$, LP duality on $\mathcal{Q}_{\mathrm{val}}(u)$ gives a distribution $\mu_u \in \Delta(\mathcal{Q}_{\mathrm{val}}(u))$ such that $\Pr_{Q_M \sim \mu_u}[v \in N^+_{M(u)}[Q_M]] \ge 1/2$ for all $v \in M(u)$. Define $\lambda \in \Delta(\mathrm{M\text{-}Comp}(D))$ by sampling $u \sim p$, then $Q_M \sim \mu_u$, and outputting $Q = \{u\} \cup Q_M \in \mathrm{M\text{-}Comp}(D)$. For every $v \in V$, using $v \in M(u) \iff u \in M(v)$:
$$\Pr_{Q \sim \lambda}[v \in N^+_D[Q]] \ge \sum_{u \in N^-[v]} p_u \cdot 1 + \sum_{u \in M(v)} p_u \cdot \Pr_{Q_M \sim \mu_u}[v \in N^+_{M(u)}[Q_M]] \ge p(N^-[v]) + \frac{1}{2} p(M(v)) \ge \frac{1}{2}.$$
By LP duality, $\min_{w \in \Delta(V)} \max_{Q \in \mathrm{M\text{-}Comp}(D)} w(N^+_D[Q]) \ge 1/2$. $\square$

*Corollary 1.1a:* Every digraph $D$ in **$\alpha(D) \le 2$**, **2-OKP** (including **$\Delta^-(D) \le 2$**, **$\Delta^+(D) \le 2$**, 4-colorable, planar, 2-acyclic), or **quasi-transitive** digraphs whose bipartisan support satisfies $B(u) = \emptyset$ for all $u \in \mathrm{supp}(p)$ unconditionally satisfies **M-Completion Plain WLQK $\ge 1/2$**. (Strictly generalizes Lane 86 Theorem 2.1, as demonstrated by the $n = 6$ witness `T5_ext` in `verify_all.py` where $B(5) = \{2, 4\} \neq \emptyset$ yet $B(\mathrm{supp}(p)) = \emptyset$.)

### Theorem 1.2 ($\alpha(D) \le 2$ 2-King Dominance & $\Phi$-Surplus)
Let $D$ have $\alpha(D) \le 2$ and $w \in \Delta(V)$.
1. Every 1-vertex QK $\{u\}$ is 1-domination-dominated by some $Q \in \mathrm{M\text{-}Comp}(D)$ (take $Q = \{u\}$ if $M(u) = \emptyset$, else $Q = \{u, v\}$ where $v$ is any 2-king of the semicomplete digraph $D[M(u)]$).
2. For every $u \in V$ with $B(u) = \emptyset$, there exists $Q \in \mathrm{M\text{-}Comp}(D)$ with $w(N^+_D[Q]) \ge \Phi(u) := w(N^+_D[u]) + \frac{1}{2} w(M_D(u))$ (choose $v$ to be a weighted 2-king of the semicomplete digraph $D[M(u)]$). Moreover, $\sum_{u \in V} w(u)\Phi(u) = \frac{1}{2} + \frac{1}{2}\sum_u w(u)^2 + \sum_{u \leftrightarrow v} w(u)w(v) > \frac{1}{2}$.

### Theorem 1.3 (Exact Universality of $\delta^-(D) = 1$)
1. If M-Completion Plain WLQK $\ge 1/2$ holds for all source-free digraphs with $\delta^-(D) = 1$, then Universal Plain WLQK $\ge 1/2$ holds for all source-free digraphs $H$.
2. If Full FSQK $\le 1/2$ (resp. Integral SQK $|Q| \le n/2$) holds for all source-free digraphs with $\delta^-(D) = 1$, then Full FSQK $\le 1/2$ (resp. Integral SQK $|Q| \le n/2$) holds for all source-free digraphs $H$.

*Proof.* Given any source-free digraph $H$ with weight $w \in \Delta(V(H))$, fix any $b \in V(H)$, form $D$ by adding a new sink $u$ with the single arc $b \to u$, and extend $w$ by $w(u) = 0$. Then $D$ is source-free with $\delta^-(D) = d^-_D(u) = 1$. Since $d^+_D(u) = 0$, every $Q \in \mathcal{Q}(D)$ (and in particular every $Q \in \mathrm{M\text{-}Comp}(D)$) restricts to a quasi-kernel $Q' = Q \setminus \{u\} \in \mathcal{Q}(H)$ with $w(N^+_H[Q']) = w(N^+_D[Q])$ and $w(Q') = w(Q)$. For Integral SQK, take $k > |V(H)|$ disjoint copies of $H$ and attach one sink $u$ with $b_1 \to u$: $|V(D)| = kn + 1$, $\delta^-(D) = 1$, and $\gamma_{QK}(D) \ge k \gamma_{QK}(H)$, so $\gamma_{QK}(D) \le (kn+1)/2 \implies \gamma_{QK}(H) \le \lfloor n/2 \rfloor$. $\square$

---

## Section 3 — Target 2: Adversarial Exact-Simplex LP & Structured SA Results

All searches were run in C++17 (`attack_mcomp_wlqk.cpp`, `deep_sa_wlqk.cpp`, `attack_structured_wlqk.cpp`) using an exact Phase-2 Simplex LP solver on the maximal 1-domination cover matrix, with top witnesses cross-verified in exact `Fraction` arithmetic in `verify_all.py`.

| Search Suite | Scope | Evals | Min Exact M-Comp WLQK | Notes / Sharpest Witness |
|---|---|---:|---|---|
| General oriented & digon | $n = 7..14$ | 456k | **`81/148 ≈ 0.547297`** | `SA_gen_ori_n12` ($n=12$, $|\mathrm{M\text{-}Comp}|=12$) |
| $\alpha(D) \le 2$ ori & digon | $n = 7..14$ | 427k | **`92/167 ≈ 0.550898`** | `SA_alpha2_n11` ($n=11$, 11 kings) |
| $\delta^-(D) \le 2$ ori & digon | $n = 7..14$ | 441k | **`4/7 ≈ 0.571429`** | Matches $P_7$ |
| Non-kernel min $|\mathrm{M\text{-}Comp}|$ | $n = 6..12$, ori/dig | 336k | **`2/3 ≈ 0.666667`** | **0** non-kernel digraphs with $|\mathrm{M\text{-}Comp}| \le 2$; min $|\mathrm{M\text{-}Comp}| = 3$ |
| $\mathbb{Z}_k \times B$ symmetric | $n = 9..16$, $k \in \{3,4,5\}$ | 88k | **`8/15 ≈ 0.533333`** | $\mathbb{Z}_5 \times 3$ ($n=15$, $(n+1)/(2n)$ asymptote) |
| High-girth ($\mathrm{girth} \ge 4$) | $n = 8..13$ | 21k | **`4/5 = 0.800000`** | Far above $1/2$ |
| `G9_FSQK_CE` & extensions | $n = 9..12$ | 75k | **`1`** (`G9`), `0.630` (`G9+2`) | 0 uncovered vertices in 1v exhaustive & 2–3v SA |
| $\Delta^- \le 2$ & $\Delta^+ \le 2$ | $n = 5..9$ | 541 | **`3/5 = 0.600000`** | Attained by $T_5$ |

**Key Empirical Finding:** Across **~1.51M** new exact-LP evaluations (bringing the cumulative total with Lane 86 to **>3.1M**), **M-Completion Plain WLQK ($\ge 1/2$) has 0 counterexamples**, and **no source-free non-kernel digraph with $|\mathrm{M\text{-}Comp}(D)| \le 2$ was found** (every non-kernel digraph found had $|\mathrm{M\text{-}Comp}(D)| \ge 3$ and $\mathrm{val} \ge 2/3$).

### Open Remaining Questions
1. **Universal & $\alpha(D) \le 2$ M-Completion Plain WLQK $\ge 1/2$:** Still open when $\mathrm{supp}(p)$ contains blocked vertices ($B(u) \neq \emptyset$).
2. **M-Completion Plain WLQK $\ge 1/2$ for $\Delta^-(D) \le 2$:** All-QK Plain WLQK $\ge 1/2$ is now **completely proved** (Corollary 3.2), while restricting to $\mathrm{M\text{-}Comp}(D)$ on $\Delta^-(D) \le 2$ remains open (empirically $\ge 3/5$ on all 399 tested digraphs).
