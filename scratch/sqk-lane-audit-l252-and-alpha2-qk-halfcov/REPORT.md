# SQK Lane 255: Independent Audit of Lane 252, $\alpha(D) \le 2$ QK Half-Coverage Proof Attack, and Iterated $Y_i$-Bridge-with-Drop

## Executive Summary

| Target | Result | Verdict / Status | Exact Verification |
| :--- | :--- | :--- | :--- |
| **Target 1.1** | Audit of Lane 252 Theorem 5.3 & Corollary 5.3.1 (Semicomplete Sink-Part FSP Lift + Mixed Two-KP & Semicomplete Condensation FSP Closure) | **AIRTIGHT** | Gates 1–2: $P_7 \to P_7$, $C_3[C_3,C_3,C_3] \to P_7$, $C_3[C_3,C_3,C_3] \to P_7 \to \text{Two-KP}$, + 145 adversarial exact `Fraction` lifts |
| **Target 1.2** | Audit of Lane 252 Theorem 5.4 & Lemma 5.4.1 ($\alpha(S) \le 2$ Sink-Part FSP Lift + Source-in-$\alpha \le 2$ Lemma) | **AIRTIGHT** | Gate 3: 60/60 source-$\alpha \le 2$ + 40/40 $\alpha(S) \le 2$ lifts in exact `Fraction` |
| **Target 1.3** | Audit of Lane 252 Theorem 6.3 ($Y_i$-Bridge-with-Drop) & $W_9^{\text{all3}}$ | **AIRTIGHT** | Gate 4: Independent 9v minimal all-3-fail witness $W_9^{\text{all3}}$ + 100/100 stressed $k=3$ SF-$W$ |
| **Target 2** | **NEW Theorems 2.1–2.4** for $\alpha(D) \le 2$ QK Half-Coverage: (2.1) Unconditional Non-SC $\to$ SC Reduction; (2.2) Quantitative $\Psi$-Potential $\ge \frac{n+1}{2n}$; (2.3) Uncovered-Set Semicompleteness & Master $C_3$-Obstruction Lemma; (2.4) **Unconditional Quantitative QK Half-Coverage ($\ge \frac{n+1}{2n}$), FSP, & Sink-Part FSP Lifting for ALL $C_3$-Free-$N_G$ and $\Delta(\overline{D}) \le 2$ Digraphs** + exact 8v $\Delta(\overline{D})=3$ sharpness witness | **PROVED** | Gate 5: 60 non-SC + 250 Thms 2.2–2.3 + 120 Thm 2.4 exact `Fraction` LP + 8v SC sharpness witness + 21,117 SA evals (0 fails) |
| **Target 3** | **NEW Lemma 6.4** (Iterated $Y_i$-Bridge-with-Drop Invariants I1–I4 & Monotone Termination) + C++17 stress hunt over 1,162,930 $k=3$ SF-$W$ digraphs ($n = 8..14$) | **PROVED + 0 FAILS / 0 CYCLES** | Gate 6: $W_9^{\text{all3}}$ + 100/100 stressed + 13/13 all-3-fail closed (0 cycles, 0 failures) |

All 6 gates in `verify_all.py` pass with exit code `0` using exact integer and `fractions.Fraction` arithmetic. Zero tracked repository or Lean files were modified.

---

## Preliminaries

Let $D = (V, A)$ be a finite loopless digraph with $n = |V|$. For $S \subseteq V$, let $N^+_D(S) = \{v \in V \setminus S : \exists u \in S,\ u \to v\}$, $N^+_D[S] = S \cup N^+_D(S)$, and $N^{+2}_D[S] = N^+_D[S] \cup N^+_D(N^+_D[S])$. An **independent quasi-kernel (QK)** is an independent set $Q \subseteq V$ with $N^{+2}_D[Q] = V$. A **small quasi-kernel (SQK)** is an independent QK with $2|Q| \le n$.

A digraph $D$ satisfies **Fractional Strong-$P$ (FSP)** if there exists a probability distribution $\mu$ over independent QKs of $D$ such that:
1. $\mathbb{E}_{Q \sim \mu}[|Q|] \le n/2$, and
2. $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$ for every $v \in V(D)$.

A digraph $D$ satisfies **QK Half-Coverage** if for every weight function $w : V(D) \to \mathbb{R}_{\ge 0}$, there exists an independent QK $Q$ of $D$ with $w(N^+_D[Q]) \ge \frac{1}{2} w(V(D))$. By von Neumann minimax / LP duality, QK Half-Coverage is equivalent to the existence of a probability distribution $\nu$ over independent QKs of $D$ with $\Pr_{Q \sim \nu}[v \in N^+_D[Q]] \ge 1/2$ for every $v \in V(D)$.

For an $\alpha(D) \le 2$ digraph $D$, let $G = \overline{D}$ denote its undirected **non-edge graph** ($uv \in E(G)$ iff neither $u \to v$ nor $v \to u$ is in $D$), and let $N_G(u) = \{v \in V \setminus \{u\} : uv \in E(G)\}$. Since $\alpha(D) \le 2$, $G$ is **triangle-free**, so $D[N_G(u)]$ is **semicomplete** for every $u \in V(D)$.

---

## Target 1: Independent Audit of Lane 252 (`sc_14bb6a3739cb17ce065dd63f260ba2a849a80eb3665020c2b78ab2d5d0bec850`)

### 1.1 Theorem 5.3 (5-Line Semicomplete Sink-Part FSP Lift) & Corollary 5.3.1 — **AIRTIGHT**

**Lemma 1.1 (Quantitative Semicomplete King Coverage, 3-Line Proof).**
*Every finite loopless semicomplete digraph $T$ on $r \ge 1$ vertices (arbitrary digons, sinks, or non-SC structure allowed) admits a probability distribution $\nu$ over singleton kings $\{k\}$ such that $\Pr_{k \sim \nu}[v \in N^+_T[k]] \ge \frac{r+1}{2r}$ for every $v \in V(T)$.*

*Proof.* By LP duality, it suffices to show that for every $w : V(T) \to \mathbb{R}_{\ge 0}$ with $\sum_v w(v) = 1$, there exists a king $k$ of $T$ with $w(N^+_T[k]) \ge \frac{r+1}{2r}$. Choose $k \in V(T)$ maximizing $(w(N^+_T[k]), |N^+_T[k]|)$ lexicographically. First, $k$ is a king: if $u \notin N^{+2}_T[k]$, then $k \not\to u$ and $x \not\to u$ for all $x \in N^+_T(k)$, so semicompleteness forces $u \to x$ for all $x \in N^+_T[k]$, giving $N^+_T[u] \supseteq N^+_T[k] \sqcup \{u\}$, contradicting maximality. Second, by Cauchy–Schwarz,
```math
\max_{u \in V(T)} w(N^+_T[u]) \ge \sum_{u \in V(T)} w(u)\, w(N^+_T[u]) = \sum_u w(u)^2 + \sum_{\{u,v\}} w(u)w(v)(\mathbf{1}_{u\to v} + \mathbf{1}_{v\to u}) \ge \frac{1}{2}\Bigl(1 + \sum_u w(u)^2\Bigr) \ge \frac{r+1}{2r}.
```
Thus $w(N^+_T[k]) \ge \frac{r+1}{2r}$. $\blacksquare$

**Theorem 5.3 (Semicomplete Sink-Part FSP Lift).**
*Let $D$ be a finite loopless digraph partitioned as $V(D) = H \sqcup S$ with no arcs from $S$ to $H$, where $D[H]$ satisfies FSP (via $\mu_H$) and $D[S]$ is semicomplete (arbitrary digons, sinks, or non-SC structure allowed). Assume either $|S| \ge 2$, or $|S| = 1$ with $N^-_D(S) \cap H \neq \emptyset$ (automatic when $D$ is source-free). Then $D$ satisfies FSP.*

*Re-derived Proof (5 lines for $|S| \ge 2$ + Stage-1 for $|S| = 1$):*
- **Case $|S| \ge 2$:** For each $Q_H \sim \mu_H$, let $R = S \setminus N^+_D(Q_H)$ (which is semicomplete as an induced subdigraph of $D[S]$). Sample an independent QK $Q'$ of $D[R]$:
  - if $|R| = 0$, set $Q' = \emptyset$;
  - if $|R| = 1$ ($R = \{w\}$), set $Q' = \{w\}$;
  - if $|R| \ge 2$, sample $Q' = \{k\} \sim \nu_R$ from Lemma 1.1.
  Set $Q = Q_H \cup Q'$. Since no arcs go $S \to H$ and $Q' \subseteq S \setminus N^+_D(Q_H)$, $Q$ is an independent QK of $D$ with $|Q'| \le 1 \le |S|/2$ **pointwise**, so $\mathbb{E}[|Q|] \le |H|/2 + 1 \le (|H|+|S|)/2$. For every $v \in H$, $\Pr[v \in N^+_D[Q]] = \Pr[v \in N^+_H[Q_H]] \ge 1/2$; for every $v \in S$, conditionally on $Q_H$, $\Pr[v \in N^+_D[Q] \mid Q_H]$ is $1$ if $v \notin R$ or $|R| = 1$, and $\ge \frac{|R|+1}{2|R|} > 1/2$ if $|R| \ge 2$.
- **Case $|S| = 1$ ($S = \{s\}$, $u \in N^-_D(s) \cap H$):** Let $p_1 = \Pr[s \in N^+_D(Q_H)]$, $p_2 = \Pr[s \in N^{+2}_D(Q_H) \setminus N^+_D(Q_H)]$, and $p_0 = \Pr[s \notin N^{+2}_D(Q_H)]$. Since $u \in N^+_H[Q_H] \implies s \in N^{+2}_D(Q_H)$, we have $p_1 + p_2 \ge 1/2$ and hence $p_0 \le 1/2$. Keep $Q_H$ on event $E_1$, take $Q_H \cup \{s\}$ on $E_0$, and on $E_2$ add $s$ with probability $\lambda = 0$ if $p_0 + p_1 \ge 1/2$, else $\lambda = \frac{1/2 - p_0 - p_1}{p_2} \in (0, 1/2]$. Then $\mathbb{E}[|Q|] - \mathbb{E}[|Q_H|] = p_0 + \lambda p_2 \le 1/2$ and $\Pr[s \in N^+_D[Q]] = p_0 + p_1 + \lambda p_2 = \max(1/2, p_0 + p_1) \ge 1/2$. $\blacksquare$

**Corollary 5.3.1 (Mixed Two-KP + Semicomplete Condensation FSP Closure):** Inducting along a topological ordering of the condensation DAG of any source-free digraph whose SCCs are each either Two-KP (Lane 247 Thm 5.2+) or semicomplete (Thm 5.3, with $|S|=1$ handled by Stage-1 since $D$ is source-free) immediately yields FSP. **Verdict: AIRTIGHT.** (Gates 1–2 pass in exact `Fraction`.)

---

### 1.2 Theorem 5.4 ($\alpha(S) \le 2$ Sink-Part FSP Lift) & Lemma 5.4.1 — **AIRTIGHT**

**Lemma 5.4.1 (Source-in-$\alpha \le 2$ Lemma, 4 Lines).**
*If $G$ has $\alpha(G) \le 2$ and a source $s \in V(G)$, then $R = G - N^+_G[s]$ is semicomplete, and $G$ satisfies QK Half-Coverage via independent QKs of size $\le 2$.*

*Proof.* Every $u \in R$ is non-adjacent to $s$ (no arc $s \to u$ by definition of $R$, and no arc $u \to s$ because $s$ is a source). If $u, v \in R$ were non-adjacent, $\{s, u, v\}$ would be an independent set of size $3$, contradicting $\alpha(G) \le 2$. Hence $G[R]$ is semicomplete. If $R = \emptyset$, take $Q = \{s\}$; otherwise sample $\{k\} \sim \nu_R$ (Lemma 1.1) and take $Q = \{s, k\}$, which is an independent QK of $G$ covering $N^+_G[s]$ with probability $1$ and $R$ with probability $\ge \frac{|R|+1}{2|R|} > 1/2$. $\blacksquare$

**Theorem 5.4 ($\alpha(S) \le 2$ Sink-Part FSP Lift).**
- If $|S| \le 3$, $S$ is unconditionally Two-KP (partition $S = \{v\} \sqcup (S \setminus \{v\})$; every $\le 2$-vertex digraph is OKP), so Lane 247 Thm 5.2+ applies (when $D$ is SF).
- If $|S| \ge 4$, for each $Q_H \sim \mu_H$, $R = S \setminus N^+_D(Q_H)$ has $\alpha(D[R]) \le 2$, so every independent QK $Q'$ of $D[R]$ satisfies $|Q'| \le 2 \le |S|/2$ **pointwise**. By Lemma 5.4.1, every source-containing $D[R]$ unconditionally admits a QK half-coverage distribution $\nu_R$; thus the $|S| \ge 4$ lift reduces completely to source-free $\alpha \le 2$ QK Half-Coverage. **Verdict: AIRTIGHT.** (Gate 3 passes in exact `Fraction`.)

---

### 1.3 Theorem 6.3 ($Y_i$-Bridge-with-Drop) & $W_9^{\text{all3}}$ — **AIRTIGHT**

For a $k=3$ SF-$W$ digraph $D$ ($V(D) = W \sqcup V_3$, $D[W]$ 2-dicolorable SF with Strong-$P$ pair $(Q_W^{(1)}, Q_W^{(2)})$, $D[V_3]$ acyclic with every $v \in V_3$ having an in-neighbor in $W$), the uncovered sets $M_i = V \setminus N^{+2}_D[Q_W^{(i)}] \subseteq V_3$ are disjoint, so $\min_i(|Q_W^{(i)}| + |K_{M_i}|) \le \lfloor n/2 \rfloor$. On a budget-feasible side $i$, deleting $B_i = Q_W^{(i)} \cap N^+_D(K_{M_i})$ gives independent $\widehat{Q}_i = (Q_W^{(i)} \setminus B_i) \cup K_{M_i}$. If $R_i = V \setminus N^{+2}_D[\widehat{Q}_i] \neq \emptyset$, the bridge set $Y_i = \{y \in N^+_D(B_i) : N^+_D(y) \cap R_i \neq \emptyset\}$ satisfies $R_i \subseteq N^+_D(Y_i)$ and zero arcs $K_{M_i} \leftrightarrow Y_i$ and $(Q_W^{(i)} \setminus B_i) \to Y_i$.

In **Theorem 6.3 ($Y_i$-Bridge-with-Drop)**, for any independent out-kernel (or QK) $K_{Y_i}$ of $D[Y_i]$, dropping $C_i = (Q_W^{(i)} \setminus B_i) \cap N^+_D(K_{Y_i})$ produces $Q'_i = (\widehat{Q}_i \setminus C_i) \cup K_{Y_i}$, which is **always independent** (no arcs inside any piece, no $K_{M_i} \leftrightarrow K_{Y_i}$, no $(Q_W^{(i)} \setminus B_i) \to K_{Y_i}$, and no $K_{Y_i} \to Q_W^{(i)} \setminus (B_i \cup C_i)$ by definition of $C_i$).

**Independently Constructed 9-Vertex Minimal All-3-Fail Witness $W_9^{\text{all3}}$:**
- Vertices $V = \{0,\dots,8\}$, $W = \{0,\dots,6\}$ ($V_1 = \{0, 1\}$, $V_2 = \{2, 3, 4, 5, 6\}$), $V_3 = \{7, 8\}$.
- Out-neighbor bitmasks: `adj = [270, 24, 160, 2, 34, 65, 2, 40, 103]`.
- Strong-$P$ pair on $D[W]$: $Q_W^{(1)} = \{1, 5\}$, $Q_W^{(2)} = \{2, 3, 4, 6\}$.
- Side 2 fails the size budget ($|Q_W^{(2)}| + |K_{M_2}| = 5 > 4$). Side 1 has budget $2 + 2 = 4 \le 4$, is blocked ($B_1 \neq \emptyset$), fails one-shot Drop ($R_1 \neq \emptyset$), and fails conflict-free 1-step $Y_1$-Bridge; **Theorem 6.3 (1-Step Bridge-with-Drop)** closes Side 1 directly to the valid SQK $\{0, 7\}$ of size $2 \le 4$. **Verdict: AIRTIGHT.** (Gate 4 passes.)

---

## Target 2: Proof Attack on Universal Source-Free $\alpha(D) \le 2$ QK Half-Coverage

### Theorem 2.1 (Unconditional Reduction to Strongly Connected $\alpha(D) \le 2$)

**Theorem 2.1.** *If every strongly connected digraph $D$ with $\alpha(D) \le 2$ satisfies QK Half-Coverage, then EVERY finite loopless digraph $D$ with $\alpha(D) \le 2$ satisfies QK Half-Coverage.*

*Proof.* Let $w : V(D) \to \mathbb{R}_{\ge 0}$, and consider the source-SCCs of the condensation DAG of $D$:
1. **Singleton source-SCC $C_1 = \{s\}$ ($s$ is a source):** Closed unconditionally by Lemma 5.4.1.
2. **At least two disjoint source-SCCs $C_1, C_2$:** Since no arcs cross between $C_1$ and $C_2$, $\alpha(D) \le 2$ forces both $D[C_1]$ and $D[C_2]$ to be semicomplete. Pick $w$-best kings $k_1$ of $D[C_1]$ and $k_2$ of $D[C_2]$ (Lemma 1.1). Then $Q = \{k_1, k_2\}$ is independent. Every $v \in V \setminus (C_1 \cup C_2)$ has no arc into $C_1 \cup C_2$ (source-SCCs) and cannot be non-adjacent to both $k_1, k_2$ ($\alpha(D) \le 2$), so $v \in N^+_D(Q)$. Hence $Q$ is an independent QK with $w(N^+_D[Q]) \ge \frac{1}{2} w(C_1) + \frac{1}{2} w(C_2) + w(V \setminus (C_1 \cup C_2)) \ge \frac{1}{2} w(V)$.
3. **Unique source-SCC $C_1$ ($|C_1| \ge 2$) and $R = V \setminus C_1 \neq \emptyset$:** Apply the hypothesis to the strongly connected digraph $D[C_1]$ with weights $w|_{C_1}$ to obtain an independent QK $Q_1$ of $D[C_1]$ with $w(N^+_{D[C_1]}[Q_1]) \ge \frac{1}{2} w(C_1)$.
   - If $|Q_1| = 2$: every $v \in R$ has no arc into $C_1$ and cannot be non-adjacent to both vertices of $Q_1$, so $R \subseteq N^+_D(Q_1)$; thus $Q_1$ is an independent QK of $D$ with $w(N^+_D[Q_1]) \ge \frac{1}{2} w(C_1) + w(R) \ge \frac{1}{2} w(V)$.
   - If $|Q_1| = 1$ ($Q_1 = \{a\}$): let $R_0 = R \setminus N^+_D(a) = R \cap N_G(a)$, which is semicomplete. If $R_0 = \emptyset$, take $Q = \{a\}$; else pick a $w$-best king $k$ of $D[R_0]$ (Lemma 1.1) and take $Q = \{a, k\}$, an independent QK of $D$ with $w(N^+_D[Q]) \ge \frac{1}{2} w(C_1) + w(R \setminus R_0) + \frac{1}{2} w(R_0) \ge \frac{1}{2} w(V)$. $\blacksquare$

---

### Theorem 2.2 (Quantitative $\Psi$-Potential Independent-Set Half-Coverage)

**Theorem 2.2.** *For every digraph $D$ with $\alpha(D) \le 2$ and every $w : V(D) \to \mathbb{R}_{\ge 0}$, define $\Psi(u) = w(N^+_D[u]) + \frac{1}{2} w(N_G(u))$. Then:*
```math
\max_{u \in V(D)} \Psi(u) \ge \frac{n+1}{2n}\, w(V(D)),
```
*and taking $u^* \in \arg\max_u \Psi(u)$ together with a $w$-best king $k^*$ of the semicomplete digraph $D[N_G(u^*)]$ (or $\emptyset$ if $N_G(u^*) = \emptyset$) yields an independent set $S = \{u^*, k^*\}$ with $w(N^+_D[S]) \ge \Psi(u^*) \ge \frac{n+1}{2n}\, w(V(D))$.*

*Proof (3 lines).* Normalize $w(V) = 1$. Since every pair $\{u, v\}$ is either adjacent in $D$ ($\mathbf{1}_{u\to v} + \mathbf{1}_{v\to u} \ge 1$) or a non-edge in $G$ (contributing $\frac{1}{2} + \frac{1}{2} = 1$ across $\Psi(u)$ and $\Psi(v)$),
```math
\sum_{u \in V} w(u)\,\Psi(u) \ge \sum_u w(u)^2 + \sum_{\{u,v\}} w(u)w(v) = \frac{1}{2}\Bigl(1 + \sum_u w(u)^2\Bigr) \ge \frac{n+1}{2n}.
```
Since $D[N_G(u^*)]$ is semicomplete, Lemma 1.1 gives a king $k^*$ with $w(N^+_{D[N_G(u^*)]}[k^*]) \ge \frac{1}{2} w(N_G(u^*))$, so $w(N^+_D[\{u^*, k^*\}]) \ge w(N^+_D[u^*]) + \frac{1}{2} w(N_G(u^*)) = \Psi(u^*) \ge \frac{n+1}{2n}$. $\blacksquare$

---

### Theorem 2.3 (Uncovered-Set Semicompleteness & Master $C_3$-Obstruction Lemma)

**Theorem 2.3.** *Let $D$ be any digraph with $\alpha(D) \le 2$, $w : V(D) \to \mathbb{R}_{\ge 0}$, and let $S$ be an independent set ($|S| \le 2$) maximizing $(w(N^+_D[S]), |N^+_D[S]|)$ lexicographically among all independent sets of $D$. Let $U = V(D) \setminus N^{+2}_D[S]$. Then:*
1. *(Uncovered-Set Semicompleteness)* $D[U]$ is **semicomplete**.
2. *(Master Out-Kernel / $C_3$ Obstruction)* For every $u \in U$, $N^+_D[S] \subseteq N^+_D(u) \sqcup N_G(u)$, and the semicomplete subdigraph $D[N_G(u) \cap N^+_D[S]]$ has **no dominating vertex** (no out-kernel of size $1$); in particular, $D[N_G(u) \cap N^+_D[S]]$ contains a **directed 3-cycle $C_3$**, so $|N_G(u) \cap N^+_D[S]| \ge 3$.

*Proof.*
1. Suppose for contradiction that $u_1, u_2 \in U$ are non-adjacent in $D$, so $T = \{u_1, u_2\}$ is independent. For every $x \in N^+_D[S]$, since $u_1, u_2 \notin N^{+2}_D[S]$, we have $x \notin \{u_1, u_2\}$, $x \not\to u_1$, and $x \not\to u_2$. Because $\{u_1, u_2\} \in E(G)$ and $G$ is triangle-free, $x$ cannot be non-adjacent to both $u_1$ and $u_2$; hence $u_1 \to x$ or $u_2 \to x$. Thus $N^+_D[T] \supseteq N^+_D[S] \sqcup \{u_1, u_2\}$, strictly beating $(w(N^+_D[S]), |N^+_D[S]|)$, a contradiction.
2. Fix $u \in U$. For every $x \in N^+_D[S]$, $u \notin N^{+2}_D[S]$ implies $x \neq u$ and $x \not\to u$, so $x \in N^+_D(u) \sqcup N_G(u)$. Let $B_u = N_G(u) \cap N^+_D[S] \subseteq N_G(u)$ (which is semicomplete). If $B_u = \emptyset$, then $N^+_D[u] \supseteq N^+_D[S] \sqcup \{u\}$, contradicting maximality of $S$. If $D[B_u]$ has a dominating vertex $k \in B_u$ (i.e. $B_u \subseteq N^+_D[k]$), then $T = \{u, k\}$ is independent and $N^+_D[T] \supseteq \{u\} \cup (N^+_D[S] \setminus B_u) \cup B_u = N^+_D[S] \sqcup \{u\}$, again strictly beating $S$. Finally, any finite loopless $C_3$-free semicomplete digraph $T$ (arbitrary digons allowed) has a dominating vertex: take $v \in V(T)$ of maximum out-degree $d^+_T(v)$; if some $z \notin N^+_T[v]$, then $z \to v$ (and $v \not\to z$), and since $d^+_T(z) \le d^+_T(v)$ with $v \in N^+_T(z) \setminus N^+_T(v)$, there exists $x \in N^+_T(v) \setminus N^+_T(z)$, forcing $x \to z$ and hence the directed 3-cycle $v \to x \to z \to v$, contradiction. Thus $D[B_u]$ must contain a directed 3-cycle $C_3$ and $|B_u| \ge 3$. $\blacksquare$

---

### Theorem 2.4 (Unconditional Quantitative QK Half-Coverage, FSP, & Sink-Part FSP Lifting for $C_3$-Free-$N_G$ and $\Delta(\overline{D}) \le 2$)

**Theorem 2.4.** *Let $\mathcal{C}$ be the hereditary class of all finite loopless $\alpha(D) \le 2$ digraphs (arbitrary digons allowed) in which $D[N_G(u)]$ is $C_3$-free for every $u \in V(D)$ — in particular, $\mathcal{C}$ contains **every** $\alpha(D) \le 2$ digraph with maximum non-edge degree $\Delta(\overline{D}) \le 2$ (where $\overline{D}$ is any disjoint union of isolated vertices, edges, paths, and cycles $C_\ell$, $\ell \ge 4$). Then for every $D \in \mathcal{C}$:*
1. *(Quantitative QK Half-Coverage)* For every $w : V(D) \to \mathbb{R}_{\ge 0}$, every $(w(N^+_D[S]), |N^+_D[S]|)$-maximizing independent set $S$ is **automatically a QK** of $D$ with $w(N^+_D[S]) \ge \frac{n+1}{2n}\, w(V(D))$; equivalently, $D$ admits a distribution $\nu$ over independent QKs of size $\le 2$ with $\Pr_{Q \sim \nu}[v \in N^+_D[Q]] \ge \frac{n+1}{2n} > 1/2$ for all $v \in V(D)$.
2. *(Universal FSP)* Every source-free $D \in \mathcal{C}$ satisfies **FSP** (and hence SQK).
3. *(Unconditional Sink-Part FSP Lifting)* Every sink-part $S \in \mathcal{C}$ unconditionally lifts FSP across $H \to S$ (and closes under condensation with Two-KP and semicomplete SCCs).

*Proof.* (1) Immediate from Theorem 2.3(2) (which forces $U = \emptyset$) and Theorem 2.2. (2) For $|V| \le 3$, $D$ is Two-KP (hence FSP); for $|V| \ge 4$, every independent QK has $|Q| \le 2 \le |V|/2$ pointwise, so $\nu$ from (1) is an FSP distribution. (3) Since $\mathcal{C}$ is hereditary under induced subdigraphs, $D[R(Q)] \in \mathcal{C}$ for every $Q \sim \mu_H$, so Theorem 5.4 applies unconditionally. $\blacksquare$

**Exact Sharpness at $\Delta(\overline{D}) = 3$:**
Theorem 2.3(2) is sharp at $\Delta(\overline{D}) = 3$. In `verify_all.py` (Gate 5), we construct an explicit 8-vertex strongly connected $\alpha(D) = 2$ digraph $D_8$ with $\Delta(\overline{D_8}) = 3$ (non-edges $\{0, 1\}, \{7, 2\}, \{7, 3\}, \{7, 4\}$ and directed 3-cycle $2 \to 3 \to 4 \to 2$ inside $N_G(7)$) and weights $w = (1, 1, 10, 10, 10, 0, 1, 1)$ where the unique IS-maximizer $S = \{0, 1\}$ ($w(N^+[S]) = 33/34$) fails to be a QK with $U = \{7\}$ — yet $D_8$ still satisfies exact QK Half-Coverage with minimax value $3/4 \ge 1/2$.

**Empirical Status of the Remaining $\Delta(\overline{D}) \ge 3$ Frontier:**
Across **21,117** simulated-annealing Simplex evaluations on strongly connected $\alpha(D) \le 2$ digraphs ($n = 7..12$, including $\overline{\text{Petersen}}$, $\overline{\text{Grötzsch}}$, $C_5$-blowups, and bipartite complements), we found **0** counterexamples to QK Half-Coverage (global minimum $4/7$ on $P_7$). Even stronger, restricting to QKs of the form $\{u, k\}$ ($k$ a king of $D[N_G(u)]$) yielded **0/4,734** failures (minimum $3/5$), and the $\text{Good}(D)$ $\Psi$-coverage LP yielded **0/31,599** failures (minimum $0.501167 > 1/2$).

---

## Target 3: Iterated $Y_i$-Bridge-with-Drop on $k=3$ SF-$W$ Digraphs

### Lemma 6.4 (Iterated $Y_i$-Bridge-with-Drop Invariants & Monotone Termination)

Start from $Q^{(0)} = \widehat{Q}_i = (Q_W^{(i)} \setminus B_i) \cup K_{M_i}$ with $C^{(-1)} = B_i$. At each step $t \ge 0$, while $R^{(t)} = V(D) \setminus N^{+2}_D[Q^{(t)}] \neq \emptyset$, define $Y^{(t)} = \{y \in N^+_D(C^{(t-1)}) : N^+_D(y) \cap R^{(t)} \neq \emptyset\}$, pick an independent out-kernel $K^{(t)}$ of $D[Y^{(t)}]$, set $C^{(t)} = Q^{(t)} \cap N^+_D(K^{(t)})$, and update $Q^{(t+1)} = (Q^{(t)} \setminus C^{(t)}) \cup K^{(t)}$.

**Lemma 6.4.** *At every step $t \ge 0$ where $R^{(t)} \subseteq N^+_D(Y^{(t)})$ and $D[Y^{(t)}]$ has an out-kernel $K^{(t)}$:*
- **(I1) Universal Independence:** Zero arcs go $Q^{(t)} \to Y^{(t)}$ (otherwise $Q^{(t)} \to y \to r \in R^{(t)}$ contradicts $r \notin N^{+2}_D[Q^{(t)}]$) and zero arcs go $K^{(t)} \to Q^{(t)} \setminus C^{(t)}$, so $Q^{(t+1)}$ is **always independent**.
- **(I2) Disjoint Residual & Inductive Bridge Propagation:** Since $K^{(t)}$ 1-dominates $Y^{(t)}$ and $R^{(t)} \subseteq N^+_D(Y^{(t)})$, we have $R^{(t)} \subseteq N^{+2}_D[K^{(t)}]$ and $C^{(t)} \cup N^+_D(C^{(t)}) \subseteq N^{+2}_D[K^{(t)}]$. Hence $R^{(t+1)} \cap R^{(t)} = \emptyset$, and every $r' \in R^{(t+1)}$ has a path $c \to y' \to r'$ with $c \in C^{(t)}$, so $R^{(t+1)} \subseteq N^+_D(Y^{(t+1)})$ propagates inductively.
- **(I3) Exact Size Evolution:** $|Q^{(t+1)}| = |Q^{(t)}| + |K^{(t)}| - |C^{(t)}|$.
- **(I4) Monotone Termination:** If $C^{(t)} \subseteq Q_W^{(i)}$ at every step $t \ge 0$, then $|Q^{(t)} \cap Q_W^{(i)}|$ strictly decreases whenever $C^{(t)} \neq \emptyset$ (and $C^{(t)} = \emptyset$ terminates immediately with $R^{(t+1)} = \emptyset$), guaranteeing **cycle-free termination in at most $|Q_W^{(i)} \setminus B_i| \le \lfloor n/2 \rfloor - 1$ steps**.

### C++17 Stress Hunt ($n = 8..14$)

Across two biased C++17 searches (`hunt_bwd_deep.cpp` + initial screen) totaling **1,162,930** valid stressed $k=3$ SF-$W$ digraphs ($n = 8..14$):
- **36,044** instances were both-blocked;
- **13** instances failed Direct, One-Shot Drop, AND Conflict-Free 1-Step $Y_i$-Bridge on **both** sides (including the minimal 9-vertex witness $W_9^{\text{all3}}$);
- **13/13 (100%)** closed via Bridge-with-Drop (all 13 in 1 step on at least one side), with **0** total failures and **0** cycles. (One non-$Q_W$ drop event was observed on the non-winning branch of a depth-$\ge 2$ exploration, confirming that $C^{(t)} \subseteq Q_W^{(i)}$ in (I4) is the sharp structural condition for monotone termination.)

---

## Verification

Run:
```bash
python3 scratch/sqk-lane-audit-l252-and-alpha2-qk-halfcov/verify_all.py
```
All 6 gates pass with exit code `0`.
