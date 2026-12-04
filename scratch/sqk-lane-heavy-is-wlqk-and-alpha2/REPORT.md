# SQK Lane 159 — Universal Heavy-Independent-Set Reductions, $\alpha(D) \le 2$ Closure Analysis, and Homomorphic-to-$\rho \le 1$ Plain WLQK

**Workspace scope:** `scratch/sqk-lane-heavy-is-wlqk-and-alpha2/` (zero tracked repository or Lean modifications).  
**Exact verification:** `python3 scratch/sqk-lane-heavy-is-wlqk-and-alpha2/verify_all.py` (100% exact Python `int` and `fractions.Fraction`, exit `0`).  
**Empirical search scripts (strictly separated from proved theorems):** `probe_a2_heavy_is.cpp`, `probe_a2_deep.cpp`.

---

## 1. Target 1 — Independent Audit of Lane 156 (`sc_b2246ecdd014375fd982ca8d863e7cb7b123fb12f025f3a39bedc04ca167c265`)

**File-access disclosure:** Each swarm thread executes in an isolated workspace, so `scratch/sqk-lane-normgreedy-repair-and-alpha2/REPORT.md` and `verify_all.py` are not present in this checkout. A line-by-line file audit of Lane 156's scripts could not be performed. Instead, we independently audited every theorem statement, proof mechanism, and edge case from Lane 156's published specification (`sc_b2246ecdd014375fd982ca8d863e7cb7b123fb12f025f3a39bedc04ca167c265` / thread `thr_795cff2062bb44e892414238736f91f9`), and verified each independently in `verify_all.py` Suite 1.

| Lane 156 Result | Independent Mathematical Audit Verdict | Edge Cases Checked | Exact Checks (`verify_all.py`) |
| --- | --- | --- | --- |
| Lex tie-break catch on Lane 154 Thm 2.1 | **Confirmed airtight** | $w = 0$ on non-king in $T_3$ at $w=(0,1,0)$ | Exact $T_3$ check |
| Thm 2.1 (Universal Heavy-Vertex Reduction: $w(N^+(z)) \le w(z)$) | **Confirmed airtight** (note base case $V(D') = \emptyset$ gives $Q = \{z\}$, cov $W$) | Empty $D'$, $W'=0$, zero weights, digons, sinks, $C_3$ $F$-sharpness at $w=(1,1,0)$ | `300` randomized + $C_3$ exact |
| Thm 2.2 (King-Partner Closure for $\alpha \le 2$, no H1/H2) | **Confirmed airtight** (note $k(v)$ only needs $w(N^+_{D[M(v)]}[k(v)]) \ge w(M(v))/2$, since $v \in S_{\mathrm{ok}}$ already 2-reaches $V$) | $M(v) = \emptyset$, zero weights, digons, exact equivalence $\Phi(v) < W/2 \iff w(N^+[v]) < w(N^-_{\mathrm{only}}(v))$ | `150` SC $\alpha \le 2$ exact |
| Thm 3.1 (Semicomplete $\alpha = 1$ Zero-Loss CL-Repair) | **Confirmed airtight**: every $b \in B(x)$ satisfies $N^+[x] \subseteq N^+(b) \subsetneq N^+[b]$ | Digons, zero weights, pointwise $N^+[I] \subseteq N^+[Q(I)]$ | `100` exact checks |
| Thm 3.2 (Non-MIS `NormGreedy` + CL-Repair breaks) | **Mechanism confirmed** ($C_4$ exact 4-cycle $\{0\} \to \{3\} \to \{2\} \to \{1\} \to \{0\}$ at $w=(1,0,0,0)$); specific arc lists of $W_4^{\mathrm{CL}}, W_5^{\mathrm{CL},\alpha 2}$ not in this workspace | Zero weights, cycling | Exact $C_4$ cycle |
| Thm 3.3 (`MIS-NormGreedy` + CL-Repair breaks $\to 0$) | **Not file-audited** (arc lists of $W_6^{\mathrm{NGR}}, W_7^{\mathrm{NGR},\alpha 3}$ not in this workspace) | — | — |
| Thm 3.4 (`RandCL` on $T_4$ and general digraphs) | **Valid-QK & $T_4$ mechanism confirmed**; specific arc lists of $R_6, R_7$ not in this workspace | Valid QK invariant, exact `Fraction` expectation | `30` randomized + $T_4$ sink exact |

---

## 2. Target 2 — Universal Heavy-IS Reductions & $\alpha(D) \le 2$ Closure Analysis

Throughout, $D = (V, A)$ is a finite loopless digraph (arbitrary digons and sinks allowed), $w: V \to \mathbb{R}_{\ge 0}$, $W = w(V)$, $N^+(S) = \{u \in V \setminus S : \exists s \in S,\, (s,u) \in A\}$, $N^+[S] = S \cup N^+(S)$, and $F_D(w) = \frac{W}{2} + \frac{\sum_{v \in V} w(v)^2}{2W}$ (for $W > 0$).

### 2.1 Proved Universal Reductions (All Digraphs, Any $\alpha$)

#### Theorem 2.1 (Universal Heavy-Independent-Set Reduction)
*Let $D = (V, A)$ be any finite loopless digraph, $w: V \to \mathbb{R}_{\ge 0}$, and let $S \subseteq V$ be any nonempty independent set with $w(N^+_D(S)) \le w(S)$. Let $D' = D - N^+_D[S]$ with weight $W' = w(V(D'))$.*
1. *If $V(D') = \emptyset$, then $Q = S$ is a QK of $D$ with $w(N^+_D[Q]) = W \ge W/2$.*
2. *If $V(D') \ne \emptyset$ and $Q'$ is any QK of $D'$ with $w(N^+_{D'}[Q']) \ge W'/2$, then $Q := Q' \cup (S \setminus N^+_D(Q'))$ is a QK of $D$ with*

```math
w(N^+_D[Q]) \ge \frac{W}{2} + \frac{w(S) - w(N^+_D(S))}{2} \ge \frac{W}{2}.
```

**Proof.**
If $V(D') = \emptyset$, then $V = N^+_D[S]$, so $S$ is an independent 1-dominating set (hence QK) covering $W$.
Suppose $V(D') \ne \emptyset$.
- *Independence:* $Q' \subseteq V(D')$ and $S \setminus N^+_D(Q') \subseteq S$ are each independent. There is no arc from $S$ to $V(D') = V \setminus N^+_D[S]$, and by definition no arc from $Q'$ to $S \setminus N^+_D(Q')$. (Any digon $(q, s), (s, q)$ is impossible because $q \notin N^+_D(S)$; any arc $(q, s)$ excludes $s$ from $Q$.) Hence $Q$ is independent.
- *2-domination:* Every vertex of $V(D')$ is 2-reached by $Q' \subseteq Q$ inside $D'$. Every $s \in S$ is either in $Q$ (0-reached) or in $N^+_D(Q')$ (1-reached), so $S \subseteq N^{\le 1}_D[Q]$. Consequently every $u \in N^+_D(S)$ is 2-reached by $Q$. Since $V = V(D') \cup S \cup N^+_D(S)$, $Q$ is a QK of $D$.
- *Weight bound:* $N^+_{D'}[Q'] \subseteq V(D')$ and $S$ are disjoint, and both are contained in $N^+_D[Q]$ (every $s \in S$ is either in $Q$ or in $N^+_D(Q')$). Therefore

```math
w(N^+_D[Q]) \ge w(N^+_{D'}[Q']) + w(S) \ge \frac{W - w(S) - w(N^+_D(S))}{2} + w(S) = \frac{W}{2} + \frac{w(S) - w(N^+_D(S))}{2} \ge \frac{W}{2}. \qquad \square
```

**Corollary 2.1a (Minimum-Counterexample Law & Weighted Independence Bound).** On any hereditary class $\mathcal{C}$ of digraphs, every minimum-order counterexample $(D, w)$ to Plain WLQK $\ge 1/2$ satisfies $w(N^+_D(S)) > w(S)$ for every nonempty independent set $S \subseteq V(D)$. In particular, $\alpha_w(D) < W/2$ (for if $w(S) \ge W/2$, then $w(N^+(S)) \le W - w(S) \le w(S)$), which gives a 2-line proof of Plain WLQK $\ge 1/2$ for all 2-colorable (bipartite) digraphs with arbitrary digons and sinks.

#### Theorem 2.2 (Safe-Out-Neighborhood Heavy-IS Reduction)
*Under the setup of Theorem 2.1, define the protected subset $S_{\mathrm{safe}} := \{s \in S : N^-_D(s) \subseteq N^+_D[S]\}$ (vertices of $S$ with no in-neighbor in $V(D')$), $U_{\mathrm{safe}} := N^+_D(S_{\mathrm{safe}})$, and $U_{\mathrm{risk}} := N^+_D(S) \setminus U_{\mathrm{safe}}$. If*

```math
w(U_{\mathrm{risk}}) \le w(S) + w(U_{\mathrm{safe}}),
```

*then lifting any QK $Q'$ of $D' = D - N^+_D[S]$ with $w(N^+_{D'}[Q']) \ge W'/2$ to $Q = Q' \cup (S \setminus N^+_D(Q'))$ gives a QK of $D$ satisfying*

```math
w(N^+_D[Q]) \ge \frac{W}{2} + \frac{w(S) + w(U_{\mathrm{safe}}) - w(U_{\mathrm{risk}})}{2} \ge \frac{W}{2}.
```

**Proof.** Since $Q' \subseteq V(D')$ and $N^-_D(S_{\mathrm{safe}}) \cap V(D') = \emptyset$, no vertex of $S_{\mathrm{safe}}$ lies in $N^+_D(Q')$, so $S_{\mathrm{safe}} \subseteq Q$ and hence $U_{\mathrm{safe}} = N^+_D(S_{\mathrm{safe}}) \subseteq N^+_D[Q]$. The three sets $N^+_{D'}[Q'] \subseteq V(D')$, $S$, and $U_{\mathrm{safe}} \subseteq N^+_D(S)$ are pairwise disjoint subsets of $N^+_D[Q]$, and $W' = W - w(S) - w(U_{\mathrm{safe}}) - w(U_{\mathrm{risk}})$. Substituting gives the claimed bound. $\square$

**Corollary 2.2a (Immediate Source / Digon-Only In-Neighbor Reduction).** Taking $S = \{z\}$: whenever $N^-_D(z) \subseteq N^+_D(z)$ (including every source and every vertex whose in-neighbors are all digon neighbors), $S_{\mathrm{safe}} = \{z\}$ and $U_{\mathrm{risk}} = \emptyset$, so $z$ is unconditionally reducible with **no** weight hypothesis. Thus every vertex in a minimum counterexample has $N^-_{\mathrm{only}}(z) := N^-_D(z) \setminus N^+_D(z) \ne \emptyset$.

#### Theorem 2.3 (Locked-2-Reach Reduction)
*Let $S \subseteq V$ be any nonempty independent set in $D$, let $B(S) := V \setminus N^{\le 2}_D[S]$, and let $N^2_{\mathrm{only}}(S) := N^{\le 2}_D[S] \setminus N^+_D[S]$. Suppose $N^-_D(S) \cap B(S) = \emptyset$ (no arc from $B(S)$ into $S$) and $w(N^2_{\mathrm{only}}(S)) \le w(N^+_D[S])$. If $B(S) = \emptyset$, then $S$ is a QK covering $\ge W/2$; otherwise, for any QK $Q_B$ of $D[B(S)]$ with $w(N^+_{D[B(S)]}[Q_B]) \ge w(B(S))/2$, the union $Q := Q_B \cup S$ is a QK of $D$ with*

```math
w(N^+_D[Q]) \ge \frac{W}{2} + \frac{w(N^+_D[S]) - w(N^2_{\mathrm{only}}(S))}{2} \ge \frac{W}{2}.
```

**Proof.** No arc goes from $S$ to $B(S)$ (by definition of $B(S)$) or from $B(S)$ to $S$ (by hypothesis), so $Q_B \cup S$ is independent. $Q_B$ 2-reaches $B(S)$ and $S$ 2-reaches $N^{\le 2}_D[S]$, so $Q$ is a QK of $D$. Since $N^+_{D[B(S)]}[Q_B] \subseteq B(S)$ and $N^+_D[S] \subseteq N^{\le 2}_D[S]$ are disjoint and $w(B(S)) = W - w(N^+_D[S]) - w(N^2_{\mathrm{only}}(S))$, the bound follows. $\square$

---

### 2.2 Structure of $\alpha(D) \le 2$ Minimum Counterexamples & Open Frontier

For any vertex $v \in V$, $V = N^+_D[v] \sqcup M(v) \sqcup N^-_{\mathrm{only}}(v)$ is an exact partition, where $M(v) = V \setminus (N^+_D[v] \cup N^-_D(v))$ and $N^-_{\mathrm{only}}(v) = N^-_D(v) \setminus N^+_D(v)$. Hence for $\Phi(v) := w(N^+_D[v]) + \frac{1}{2}w(M(v))$,

```math
\Phi(v) < \frac{W}{2} \iff w(N^+_D[v]) < w(N^-_{\mathrm{only}}(v)).
```

#### Theorem 2.4 (Global $\Phi$-Existence & $B(I^*)$-In-Domination for $\alpha(D) \le 2$)
*Let $D = (V, A)$ have $\alpha(D) \le 2$ and $w: V \to \mathbb{R}_{\ge 0}$ with $W > 0$.*
1. *(Exact Digon Identity)* $\sum_{v \in V} w(v)\bigl(w(N^+_D[v]) - w(N^-_{\mathrm{only}}(v))\bigr) = \sum_{v \in V} w(v)^2 + \sum_{\substack{(u,v) \in A \\ (v,u) \in A}} w(u)w(v) > 0$.
2. *(Global $\Phi$-Maximizer)* Consequently, $v^* \in \arg\max_{v \in V} \Phi(v)$ satisfies $\Phi(v^*) \ge F_D(w) > W/2$.
3. *(Heavy Independent Set $I^*$ & Strict In-Domination of $B(I^*)$)* Let $I^* = \{v^*\}$ if $M(v^*) = \emptyset$, or $I^* = \{v^*, k(v^*)\}$ where $k(v^*)$ is a lexicographic weighted king of the semicomplete subdigraph $D[M(v^*)]$. Then $I^*$ is independent with $w(N^+_D[I^*]) \ge \Phi(v^*) \ge F_D(w) > W/2$. If $I^*$ is not a QK of $D$, then every $b \in B(I^*) := V \setminus N^{\le 2}_D[I^*]$ satisfies $b \in N^-_{\mathrm{only}}(v^*)$ (in particular $b \to v^*$), and $w(B(I^*)) \le W - \Phi(v^*) < W/2$.

**Proof.**
1. Expanding $\sum_v w(v) w(N^+(v)) = \sum_{(u,v) \in A} w(u)w(v)$ and $\sum_v w(v) w(N^-_{\mathrm{only}}(v)) = \sum_{(u,v) \in A,\, (v,u) \notin A} w(u)w(v)$ leaves precisely the diagonal terms $\sum_v w(v)^2$ plus the digon terms.
2. Since $2\Phi(v) - W = w(N^+_D[v]) - w(N^-_{\mathrm{only}}(v))$, dividing (1) by $2W$ yields $\sum_v \frac{w(v)}{W} \Phi(v) \ge \frac{W}{2} + \frac{\sum w(v)^2}{2W} = F_D(w)$.
3. Since $k(v^*)$ is a king of $D[M(v^*)]$, $M(v^*) \subseteq N^{\le 2}_D[k(v^*)] \subseteq N^{\le 2}_D[I^*]$. Clearly $N^+_D[v^*] \subseteq N^{\le 2}_D[I^*]$. Thus $B(I^*) \subseteq V \setminus (N^+_D[v^*] \cup M(v^*)) = N^-_{\mathrm{only}}(v^*)$, and $B(I^*)$ is disjoint from $N^+_D[I^*]$, giving $w(B(I^*)) \le W - w(N^+_D[I^*]) \le W - \Phi(v^*)$. $\square$

**Relationship to $\mathrm{Sim}(D)$:** For $\alpha(D) \le 2$ and $n \ge 4$, every QK $Q$ automatically satisfies $2|Q| \le 4 \le n$, so Plain WLQK $\ge 1/2$ is equivalent to $\mathrm{Sim}(D)$ for all $n \ge 4$ (and holds trivially for source-free $n \in \{2, 3\}$).

#### Sharp Obstruction to Pure Local-Reduction Closure & Empirical SA Frontier
Combining Lane 154 Thm 2.1, Lane 156 Thm 2.2, and Theorems 2.1–2.4 above, any minimum-order counterexample to $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ must be strongly connected, have $n \ge 9$, satisfy Heavy-IS, Safe Heavy-IS, Proper Locked-2-Reach, and $\Phi(v) < W/2$ for all $v \in S_{\mathrm{ok}}$ (forcing $v^* \notin S_{\mathrm{ok}}$).

However, **these four proper reductions do not by themselves eliminate all strongly connected $\alpha(D) \le 2$ weighted digraphs.** In particular, our exact witness $W_8^{\alpha 2}$ ($n = 8$, 17 arcs, strictly oriented, SC, $\alpha = 2$, $w = [4, 11, 7, 13, 10, 10, 4, 5]$, $W = 64$) has **$S_{\mathrm{ok}} = \emptyset$** (zero 1-QKs) and satisfies **all four** proper reductions simultaneously, while its best 2-QK achieves $\frac{50}{64} = \frac{25}{32} = 0.78125 > F_D(w)/W = \frac{4692}{8192} \approx 0.57275 > \frac{1}{2}$ (verified exactly in `verify_all.py` Suite 2).

**Empirical C++17 SA summary (`probe_a2_deep.cpp`, NOT a proof):**

| $n$ | Surviving SC $\alpha \le 2$ hits (all 4 proper reductions) | $\min \max_Q w(N^+[Q])/W$ under all 4 | $\min \max_Q w(N^+[Q])/W$ (SC any) | $\min (\max_Q w(N^+[Q]) - F_D(w))/W$ |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 23 | 1.00000 | 0.60000 | 0.00000 |
| 7 | 20 | 1.00000 | 0.59322 | 0.00000 |
| 8 | 24 | 0.78125 | 0.58594 | 0.00000 |
| 9 | 16 | 0.72941 | 0.58333 | 0.00000 |
| 10 | 15 | 0.69333 | 0.58475 | 0.00000 |
| 12 | 0 | — | 0.62360 | 0.02822 |
| 14 | 0 | — | 0.65385 | 0.06451 |

Unconditional closure of strongly connected $\alpha(D) \le 2$ digraphs with $S_{\mathrm{ok}} = \emptyset$ (or $v^* \notin S_{\mathrm{ok}}$) remains **open**, with zero empirical failures of Plain WLQK $\ge F_D(w) > W/2$.

---

## 3. Target 3 — Generalizing Heavy-IS to All Digraphs

### 3.1 Proved Generalizations

#### Theorem 3.1 (Farkas-Dual Fractional Heavy-IS Criterion — All Digraphs, Any $\alpha$)
*For any finite loopless digraph $D = (V, A)$, there exists no weight vector $w \in \mathbb{R}_{\ge 0}^V$ satisfying $w(N^+_D(S)) > w(S)$ for all nonempty independent sets $S \in \mathcal{I}(D)$ if and only if there exists a probability distribution $\mu$ on $\mathcal{I}(D)$ such that for every $u \in V$,*

```math
\Pr_{S \sim \mu}[u \in N^+_D(S)] \le \Pr_{S \sim \mu}[u \in S].
```

*Whenever every digraph in a hereditary class $\mathcal{C}$ admits such a distribution $\mu$, Plain WLQK $\ge 1/2$ holds unconditionally for all $D \in \mathcal{C}$ and all $w \in \mathbb{R}_{\ge 0}^V$.*

**Proof.** Let $M \in \{-1, 0, +1\}^{\mathcal{I}(D) \times V}$ have entries $M_{S, u} = +1$ if $u \in N^+(S)$, $-1$ if $u \in S$, and $0$ otherwise. Heavy-IS holds for $w \ge 0$ iff $Mw > 0$. By Gordan's / Farkas' alternative, $Mw > 0, w \ge 0$ is infeasible iff there exists $\mu \ge 0, \mu \ne 0$ (normalized to $\sum_S \mu(S) = 1$) with $\mu^T M \le 0$, which is $\Pr[u \in N^+(S)] \le \Pr[u \in S]$ for all $u \in V$. Given such $\mu$, for every $w \ge 0$ we have $\mathbb{E}_{S \sim \mu}[w(N^+(S)) - w(S)] \le 0$, so some $S \in \mathrm{supp}(\mu)$ satisfies $w(N^+(S)) \le w(S)$, and Theorem 2.1 completes the induction on $|V|$. $\square$

#### Theorem 3.2 (Homomorphic-to-$\rho \le 1$ / Cyclic-Blowup Closure for Plain WLQK $\ge 1/2$)
*Let $D = (V, A)$ be any finite loopless digraph admitting a digraph homomorphism $\varphi: D \to H$ into any loopless digraph $H$ with adjacency spectral radius $\rho(A(H)) \le 1$ (equivalently, every SCC of $H$ is a singleton or a directed cycle $C_k$, $k \ge 2$). Then $(D, w)$ satisfies Plain WLQK $\ge 1/2$ for every $w: V \to \mathbb{R}_{\ge 0}$.*

**Proof.** We induct on $|V(D)|$. For $|V(D)| \le 1$ the claim is trivial. Otherwise let $H_0 = H[\varphi(V(D))]$. Since $A(H_0)$ is a principal submatrix of the nonnegative matrix $A(H)$, $\rho(A(H_0)) \le \rho(A(H)) \le 1$, so every SCC of $H_0$ is a singleton or a directed cycle. Let $C$ be a sink SCC of $H_0$ (no arcs in $H_0$ leave $C$). Because $H$ is loopless, each fiber $V_x := \varphi^{-1}(x)$ ($x \in C$) is a nonempty independent set of $D$.
- If $C = \{x\}$, then $N^+_D(V_x) = \emptyset$, so $w(N^+_D(V_x)) = 0 \le w(V_x)$.
- If $C = (x_0 \to x_1 \to \dots \to x_{k-1} \to x_0)$ is a directed $k$-cycle, then $N^+_D(V_{x_i}) \subseteq V_{x_{i+1 \bmod k}}$ for all $i$, so

```math
\sum_{i=0}^{k-1} w(N^+_D(V_{x_i})) \le \sum_{i=0}^{k-1} w(V_{x_{i+1 \bmod k}}) = \sum_{i=0}^{k-1} w(V_{x_i}),
```

hence some $i$ satisfies $w(N^+_D(V_{x_i})) \le w(V_{x_i})$.

Applying Theorem 2.1 to $S = V_{x_i}$ reduces $(D, w)$ to the induced subdigraph $D' = D - N^+_D[S]$, on which $\varphi|_{V(D')}: D' \to H$ remains a homomorphism. By induction, Plain WLQK $\ge 1/2$ holds. $\square$

**Unified scope of Theorem 3.2:**
1. All acyclic digraphs ($H = D$, $\rho = 0$).
2. All bipartite / 2-colorable digraphs with arbitrary digons ($H = C_2 = \vec{K}_2$, $\rho = 1$).
3. All digraphs with $\rho(A(D)) \le 1$ (every SCC is a singleton or cycle, including all functional / $\Delta^+ \le 1$ / $\Delta^- \le 1$ / DAG-of-cycles digraphs; $H = D$).
4. All cyclically $k$-partite digraphs / $C_k$-blowups ($H = C_k$, $\rho = 1$) and all DAGs of directed-cycle blowups.

### 3.2 Sharp Boundaries of Heavy-IS (Weighted Hall & 3-Colorable Digraphs)

#### Theorem 3.3 (4-Vertex Separation Between Heavy-IS and Weighted Hall Matching)
*Satisfying Heavy-IS ($w(N^+(S)) > w(S)$ for all nonempty independent sets $S$) does **not** imply the weighted Hall / fractional-matching condition $w\bigl(\bigcup_{x \in X} N^+(x)\bigr) \ge w(X)$ for arbitrary subsets $X \subseteq V$.*

**Proof (exact 4-vertex witness).** Let $D$ on $\{0, 1, 2, 3\}$ have arcs $(0,1),(0,2),(1,2),(2,1),(1,3),(2,3),(3,0),(3,1),(3,2)$ and weights $w = (10, 8, 8, 1)$. Then $D$ is strongly connected and semicomplete ($\alpha(D) = 1$), so the only nonempty independent sets are singletons, with $w(N^+(0)) = 16 > 10$, $w(N^+(1)) = 9 > 8$, $w(N^+(2)) = 9 > 8$, $w(N^+(3)) = 26 > 1$. Yet for $X = \{0, 1, 2\}$, $\bigcup_{x \in X} N^+(x) = \{1, 2, 3\}$ has weight $17 < 26 = w(X)$. $\square$

#### Proposition 3.4 (6-Vertex Strictly Oriented 3-Colorable Heavy-IS Survival)
*Unlike 2-colorable or cyclically 3-partite digraphs, general strictly oriented 3-colorable digraphs are **not** closed by Heavy-IS alone.*

**Proof (exact 6-vertex witness).** Partition $\{0,1,2,3,4,5\}$ into $A = \{0,1\}, B = \{2,3\}, C = \{4,5\}$ with the 12 arcs of three directed 4-cycles between pairs of classes: $(0,2),(2,1),(1,3),(3,0)$; $(2,4),(4,3),(3,5),(5,2)$; $(4,0),(0,5),(5,1),(1,4)$, and uniform weights $w = (1,1,1,1,1,1)$. This digraph is strictly oriented, strongly connected, and properly 3-colored; its 9 nonempty independent sets are the 6 singletons (each with $w(N^+(v)) = 2 > 1$) and the 3 color classes (each with $w(N^+(S)) = 4 > 2$). Plain WLQK $\ge 1/2$ still holds (e.g., $Q = \{0,1\}$ covers all 6 vertices). $\square$
