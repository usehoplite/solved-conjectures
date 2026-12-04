# Oriented `A5-pruned(opt-IS)` Refutation & Kernel-Covered / Iterated Blocker-Avoidance Lifts

All theorems, proofs, exact `Fraction` counterexamples, and constructive checks in this report are verified in `scratch/sqk-lane-oriented-a5-proof/verify_all.py` (using exact integer and `fractions.Fraction` arithmetic).

---

## Executive Summary

1. **Target 1 — Oriented `A5-pruned(opt-IS) <= 1/2` SHARPLY REFUTED (even on tournament-core sink-$Q$ digraphs $T^+$):**
   - Although oriented `A5-pruned(opt-IS)` survived 27,000+ oriented digraphs up to $n = 22$ (Lanes 51, 56, 58), it is **FALSE** even on finite loopless oriented source-free tournament-core sink-$Q$ digraphs $(T')^+$.
   - **Mechanism (Theorem 1.1 — Bipartisan-Blowup Refutation):** By Lane 58's Tournament Sink-$Q$ Cancellation Identity (Prop 2.2), for any source-free tournament $T$ and $w' \in \Delta(V(T))$,
     $$\operatorname{val}_{A5\text{-pruned}}(T^+, Q, w) = 1 - \max_{x \in K_{\mathrm{in}}(T)} w'(N^+_T[x]),$$
     where $K_{\mathrm{in}}(T) := \bigcup_{u \in V(T)} K_2(T[N^-_T(u)])$. If a base source-free tournament $T_0$ has a vertex $z \notin K_{\mathrm{in}}(T_0)$ whose in-neighborhood beats less than half of the unique Bipartisan Set $p_K$ of $T_0[K_{\mathrm{in}}(T_0)]$ ($p_K(N^-_{T_0}(z)) < 1/2$), then blowing up the active vertices of $K_{\mathrm{in}}(T_0)$ into regular circulant tournaments $C_m$ (odd $m$) preserves $z \notin K_{\mathrm{in}}(T_0^{(m)})$ while shrinking the self-coverage slack $+p(x)/2$ to $+p(x)/(2m)$, driving $\max_{x \in K_{\mathrm{in}}} w'(N^+[x]) < 1/2$ and hence `A5-pruned(opt-IS)` $> 1/2$.
   - **Smallest verified counterexample (`T32_A5_CE`, 62 vertices: $|U|=32$ tournament core, $|Q|=30$ sink copies):** Heterogeneous blowup `[1, 1, 5, 5, 1, 1, 5, 5, 3, 5]` of the 10-vertex source-free tournament $T_{10}$ (`adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]`, $z = 4 \notin K_{\mathrm{in}}(T_{10})$). Verified directly over all 32 choices of $S = \{u\}$ and all 284 $(u, x)$ 2-king lifts with exact `Fraction` arithmetic:
     $$\operatorname{val}_{A5\text{-pruned}}((T_{32})^+, Q, w) = \mathbf{\frac{443}{884} \approx 0.501131 > \frac{1}{2}}, \qquad \text{while } \mathrm{val}_{\mathrm{FSQK}} \le \mathbf{\frac{72}{221} \approx 0.325792 < \frac{1}{2}}.$$
   - **Uniform $m=5$ infinite family (`T34_A5_CE`, 65 vertices, $|U|=34$, $|Q|=31$):** Exact `A5-pruned(opt-IS)` $= \mathbf{115/229 \approx 0.502183 > 1/2}$ ($\mathrm{val}_{\mathrm{FSQK}} \le 75/229$), converging as $m \to \infty$ to $\mathbf{18/35 \approx 0.514286 > 1/2}$.
   - **Smallest base tournament (`T8_Base`, $n_0 = 8$):** `adj0 = [162, 148, 81, 103, 9, 86, 19, 124]`, $z = 6 \notin K_{\mathrm{in}}(T_8)$, exact Bipartisan Set $p_K = (1/5, 1/5, 0, 1/5, 1/5, 0, 1/5)$ on $K_{\mathrm{in}}(T_8)$ with $p_K(N^-(6)) = \mathbf{2/5 < 1/2}$ and asymptotic `A5-pruned(opt-IS)` $\to \mathbf{58/115 > 1/2}$ (crossing $1/2$ at $m = 23$).

2. **Target 2 — Unconditional Kernel-Covered & Iterated Blocker-Avoidance Lifts (incl. Digons) & Sharp $|B|=3$ Boundary:**
   - **Theorem 2.2 (Kernel-Covered Blocker-Avoidance Theorem, incl. digons and sources):** For ANY finite loopless digraph $H$ (sources and digons allowed) and ANY $B \subseteq V(H)$, whenever there exists $T \subseteq V(H) \setminus B$ with $B \subseteq N^+_H(T)$ such that $H[T]$ is **kernel-perfect** (every induced subdigraph of $H[T]$ has a kernel), $H$ admits a $B$-avoiding quasi-kernel $Q' \in \mathcal{Q}(H)$.
   - **Corollary 2.2A (Universal $|B(S)| \le 2$ Blocker-Avoidance Lift, strictly extending Lane 58's Theorem 1.2A):** Since every $\le 2$-vertex digraph (IS, arc, or digon) is kernel-perfect, for ANY finite loopless digraph $D$ (digons allowed) and Lemma-1 IS $S \subseteq U$, whenever **$|B(S)| \le 2$ and $B(S) \subseteq N^+_{H_2}(V(H_2) \setminus B(S))$**, there exists $Q' \in \mathcal{Q}(H_2)$ avoiding $B(S)$, yielding $F = S \cup Q' \in \mathcal{Q}(D)$ with **$w(F \cap Q) < 1/2$**.
   - **Theorem 2.1 (Iterated $k$-Step Blocker-Avoidance Lift, incl. digons):** Iterating 2-step absorption $B_j \subseteq N^{++}_{H^{(j)}}(S_j)$ for $j = 1, \dots, k-1$ and terminating in a kernel-covered (or empty) blocker set $B_k$ yields $F = S_0 \cup \dots \cup S_{k-1} \cup Q^{(k)} \in \mathcal{Q}(D)$ with $w(F \cap Q) < 1/2$. Separated from Lane 58's Theorem 1.2A on 10-vertex oriented source-free `G10_IterLift` (**0/3** lifts for Theorem 1.2A vs **3/3** lifts with exact weight $1/3 < 1/2$ for Theorems 2.1 & 2.2; also verified with digon $8 \leftrightarrow 9$).
   - **Sharpness & Smallest Failure Boundaries:**
     - **Sharp at $|B| = 3$:** On 6-vertex source-free $C_3^+$ ($0 \to 1 \to 2 \to 0$, $i \to i+3$), $B = \{3, 4, 5\}$ satisfies $B \subseteq N^+_H(V(H) \setminus B)$ yet **0/6** quasi-kernels avoid $B$ (since $T = C_3$ is not kernel-perfect).
     - **Exhaustive $n = 4$ (all 4,096 digraphs incl. digons):** **0** failures for $U = V \setminus Q$; exact minimum for $U = N^-_D(Q)$ is **$n = 4$** (216 instances, e.g. oriented $C_4$ with $|Q| = 1$, and $n = 5$ `G5_PL1` for $|Q| = 2$). For $U = V \setminus Q$, Lane 58's oriented strongly connected `G6_PL1` ($n = 6$) has 0 $B(S)$-avoiding Lemma-1 lifts.

---

## 1. Target 1 — Exact Refutation of Oriented `A5-pruned(opt-IS) <= 1/2`

### 1.1 Proposition 1.2 (In-King Dominance Lemma for Tournaments)
For any tournament $T$, any $z \in V(T) \setminus K_{\mathrm{in}}(T)$, and any $u \in N^+_T(z)$, there exists $x_u \in K_{\mathrm{in}}(T) \cap N^-_T(z)$ such that $x_u \to \{z, u\} \cup (N^+_T(z) \cap N^-_T(u))$.

**Proof.** Since $z \notin K_{\mathrm{in}}(T)$ and $u \in N^+_T(z)$, $z$ is not a 2-king of $T[N^-_T(u)]$. Hence the set $M_u := \{y \in N^-_T(u) \cap N^-_T(z) : y \to (N^+_T(z) \cap N^-_T(u))\}$ is nonempty. Let $x_u$ be any 2-king of the nonempty tournament $T[M_u]$. Every $v \in M_u$ is within distance 2 of $x_u$ inside $M_u$; every $v \in \{z\} \cup (N^+_T(z) \cap N^-_T(u))$ is in $N^+_T(x_u)$; and every $v \in (N^-_T(u) \cap N^-_T(z)) \setminus M_u$ loses to some $w \in N^+_T(z) \cap N^-_T(u)$, giving the 2-path $x_u \to w \to v$ in $T[N^-_T(u)]$. Thus $x_u$ is a 2-king of $T[N^-_T(u)]$, so $x_u \in K_{\mathrm{in}}(T)$. $\blacksquare$

### 1.2 Theorem 1.1 (Bipartisan-Blowup Refutation of Oriented `A5-pruned(opt-IS) <= 1/2`)
Let $T_0$ be a finite source-free tournament with $z \in V(T_0) \setminus K_{\mathrm{in}}(T_0)$ such that the unique Bipartisan Set $p_K \in \Delta(K_{\mathrm{in}}(T_0))$ of $T_0[K_{\mathrm{in}}(T_0)]$ satisfies $p_K(N^-_{T_0}(z)) < 1/2$. For any odd $m \ge 1$, let $T_0^{(m)}$ be obtained by replacing each $v \in K_{\mathrm{in}}(T_0)$ with a regular circulant tournament $C_m$ (keeping $z$ as a single vertex). Then:
1. **$z \notin K_{\mathrm{in}}(T_0^{(m)})$:** For any $u \in N^+_{T_0}(z)$ and any copy $u_i$ of $u$, by Proposition 1.2 there is $y \in N^-_{T_0}(u) \cap N^-_{T_0}(z)$ beating $z$ and $N^+_{T_0}(z) \cap N^-_{T_0}(u)$. Since $y \to u$, every copy $y_j$ of $y$ beats all copies of $u$ (including $N^-_{C_m}(u_i)$), $z$, and all copies of $N^+_{T_0}(z) \cap N^-_{T_0}(u)$. Hence $z$ cannot reach $y_j$ in $\le 2$ steps inside $T_0^{(m)}[N^-_{T_0^{(m)}}(u_i)]$, so $z \notin K_{\mathrm{in}}(T_0^{(m)})$.
2. **Shrinking self-coverage slack:** For any $p \in \Delta(K_{\mathrm{in}}(T_0^{(m)}))$, letting $P(v) := \sum_{i=1}^m p(v_i)$, averaging $p(N^-_{T_0^{(m)}}[v_i])$ over $i \in \{1, \dots, m\}$ gives $\sum_{y \to v} P(y) + \frac{m+1}{2m} P(v)$. As $m \to \infty$, $\min_{u \in V(T_0^{(m)})} p(N^-_{T_0^{(m)}}[u]) \ge 1/2$ forces $P \to p_K$, which violates $P(N^-_{T_0}(z)) \ge 1/2$ since $p_K(N^-_{T_0}(z)) < 1/2$. By von Neumann minimax, for all sufficiently large odd $m$, there exists $w' \in \Delta(V(T_0^{(m)}))$ with $\max_{x \in K_{\mathrm{in}}(T_0^{(m)})} w'(N^+_{T_0^{(m)}}[x]) < 1/2$, hence $\operatorname{val}_{A5\text{-pruned}}((T_0^{(m)})^+, Q, w) > 1/2$. $\blacksquare$

### 1.3 Verified Exact Witnesses
- **Base $T_{10}$:** `adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]`, $K_{\mathrm{in}}(T_{10}) = V(T_{10}) \setminus \{4\}$, asymptotic quotient LP value $17/35 \implies$ `A5-pruned` $\to \mathbf{18/35}$.
- **Compact `T32_A5_CE`:** Blowup sizes `[1, 1, 5, 5, 1, 1, 5, 5, 3, 5]` ($|U| = 32$, $|Q| = 30$, $|V(D)| = 62$), block weights `[0, 5/884, 155/884, 95/884, 63/442, 0, 155/884, 40/221, 45/442, 49/442]` split uniformly inside each $C_{m_v}$. Direct enumeration of all 32 singletons $S = \{u\}$ and all 284 2-king lifts confirms exact `A5-pruned(opt-IS)` $= \mathbf{443/884 > 1/2}$ (while $F^* = \{12\} \cup \{q_v : v \to 12\} \in \mathcal{Q}(D)$ has weight $\mathbf{72/221 < 1/2}$).
- **Uniform `T34_A5_CE` ($m = 5$):** Blowup sizes `[1, 1, 5, 5, 1, 1, 5, 5, 5, 5]` ($|U| = 34$, $|Q| = 31$, $|V(D)| = 65$), block weights `[0, 0, 40/229, 25/229, 34/229, 0, 40/229, 40/229, 25/229, 25/229]`. Direct enumeration of all 310 lifts confirms exact `A5-pruned(opt-IS)` $= \mathbf{115/229 > 1/2}$ ($\mathrm{val}_{\mathrm{FSQK}} \le 75/229$).

---

## 2. Target 2 — Kernel-Covered & Iterated Blocker-Avoidance Lifts (incl. Digons)

### 2.1 Theorem 2.2 (Kernel-Covered Blocker-Avoidance Theorem)
Let $H$ be any finite loopless digraph (sources and digons allowed) and $B \subseteq V(H)$. Suppose there exists $T \subseteq V(H) \setminus B$ with $B \subseteq N^+_H(T)$ such that $H[T]$ is **kernel-perfect** (every induced subdigraph of $H[T]$ has a kernel). Then $H$ has a quasi-kernel $Q' \in \mathcal{Q}(H)$ with $Q' \cap B = \emptyset$.

**Proof.** Let $H^* := H - N^+_H[T]$ and take any $Q_0 \in \mathcal{Q}(H^*)$. Set $T_{\mathrm{rem}} := T \setminus N^+_H(Q_0)$. Since $H[T]$ is kernel-perfect, $H[T_{\mathrm{rem}}]$ admits a kernel $K \subseteq T_{\mathrm{rem}}$ (an independent set with $T_{\mathrm{rem}} \subseteq N^+_H[K]$). Define $Q' := Q_0 \cup K$.
- *Independent set:* $Q_0$ and $K$ are independent; there are no arcs $K \to Q_0$ since $Q_0 \cap N^+_H[T] = \emptyset$; and no arcs $Q_0 \to K$ since $K \subseteq T \setminus N^+_H(Q_0)$.
- *2-absorbing:* $Q_0$ 2-dominates $H^*$. Every $t \in T \cap N^+_H(Q_0)$ satisfies $N^+_H[t] \subseteq N^{++}_H[Q_0]$; every $t \in T_{\mathrm{rem}}$ lies in $N^+_H[K]$ so $N^+_H[t] \subseteq N^{++}_H[K]$. Hence $Q'$ 2-dominates $H^* \cup N^+_H[T] = V(H)$.
- *Avoids $B$:* $Q_0 \subseteq V(H) \setminus N^+_H[T]$ is disjoint from $B \subseteq N^+_H(T)$, and $K \subseteq T \subseteq V(H) \setminus B$. $\blacksquare$

**Corollary 2.2A (Universal $|B(S)| \le 2$ Lift, incl. digons):** Every $\le 2$-vertex digraph is kernel-perfect. Hence for any finite loopless digraph $D$ (digons allowed), Lemma-1 IS $S \subseteq U$, $H_2 := D - N^{++}_D[S]$, and $B(S) := N^-_D(S) \setminus N^{++}_D[S]$: whenever $|B(S)| \le 2$ and $B(S) \subseteq N^+_{H_2}(V(H_2) \setminus B(S))$, Theorem 2.2 yields $Q' \in \mathcal{Q}(H_2)$ avoiding $B(S)$, and hence $F := S \cup Q' \in \mathcal{Q}(D)$ with $w(F \cap Q) < 1/2$.

### 2.2 Theorem 2.1 (Iterated $k$-Step Blocker-Avoidance Lift, incl. digons)
With $S_0 \subseteq U$ a Lemma-1 IS, $H^{(1)} := D - N^{++}_D[S_0]$, $B_1 := N^-_D(S_0) \cap V(H^{(1)})$: if there exist independent sets $S_1, \dots, S_{k-1}$ with $S_j \subseteq V(H^{(j)}) \setminus B_j$ and $B_j \subseteq N^{++}_{H^{(j)}}(S_j)$ (defining $H^{(j+1)} := H^{(j)} - N^{++}_{H^{(j)}}[S_j]$ and $B_{j+1} := N^-_{H^{(j)}}(S_j) \cap V(H^{(j+1)})$) such that $H^{(k)}$ admits a $B_k$-avoiding QK $Q^{(k)}$ (e.g., $B_k = \emptyset$ or $B_k$ is kernel-covered by Theorem 2.2), then by backward induction $F := S_0 \cup \dots \cup S_{k-1} \cup Q^{(k)} \in \mathcal{Q}(D)$ and $w(F \cap Q) < 1/2$.
