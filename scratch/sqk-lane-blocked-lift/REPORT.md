# Blocked-Lift Generalization of Lane 56's Weighted Independent 1-Domination Engine & Oriented `A5-pruned(opt-IS)`

All theorems, refutations, and obstructions below are verified in exact `Fraction` / integer arithmetic by `scratch/sqk-lane-blocked-lift/verify_all.py`.

---

## Executive Summary

1. **Target 1.1 (`Pruned-Lemma1`) — Sharply Refuted (Oriented, Source-Free):**
   - **Existence collapse at $n = 5$ (`G5_PL1`):** On the 5-vertex oriented source-free digraph `G5_PL1` (`0->{1,3}, 1->{4}, 2->{0}, 3->{}, 4->{2}`, $Q=\{3,4\}$, $w=(1/2,1/2)$), the unique Lemma-1 lift $S = \{0\}$ produces $S_{\mathrm{keep}} \cup Q' \cup R = \{2, 4\}$, which contains **zero** valid quasi-kernels of $D$ (while $\mathrm{val}_{\mathrm{FSQK}}(G_{5,PL1}; Q) = 0$).
   - **Exact weight refutation at $n = 6$ (`G6_PL1`):** On the 6-vertex oriented, strongly connected, 3-symmetric digraph $C_3^+$ with cyclic back-arcs $q_i \to (i+1)\bmod 3$ and uniform $w = (1/3)^3$, every pushback map, Lemma-1 IS $S \subseteq U$, $Q' \in \mathcal{Q}(D - N^{++}_D[S])$, and repaired quasi-kernel $F \subseteq S_{\mathrm{keep}} \cup Q' \cup R$ (even with optimal subset pruning) has exact weight **$2/3 > 1/2$** (while $\mathrm{val}_{\mathrm{FSQK}} = 1/3$, achieved by `A5-pruned(opt-IS)`). Higher-order oriented witnesses: $C_5(1,2)^+$ with `back=[3]` ($n = 10$, exact $3/5 > 1/2$) and $\mathrm{Paley}_7^+$ with `back=[3]` ($n = 14$, exact $5/7$ strict, $4/7$ pruned/any).

2. **Target 1.2 — Unconditional Extensions of Lane 56's Theorem B2 (Digons Allowed) & Exact Obstructions:**
   - **Theorem 1.2A (Blocker-Avoidance Lift):** For any finite loopless digraph $D$ (digons allowed), IS $Q$, $w \in \Delta(Q)$, in-cover $U \subseteq V \setminus Q$ with pushforward $w'$, and Lemma-1 IS $S \subseteq U$ ($w'(N^+_U[S]) > 1/2$), let $H_2 := D - N^{++}_D[S]$ and $B(S) := N^-_D(S) \setminus N^{++}_D[S] \subseteq V(H_2)$. Whenever there exists an independent set $T \subseteq V(H_2) \setminus B(S)$ with $B(S) \subseteq N^+_D(T)$ (in particular, whenever $|B(S)| \le 1$ and the unique blocker is not a source of $H_2$), taking $Q' := L_T(Q'') \in \mathcal{Q}(H_2)$ (for any $Q'' \in \mathcal{Q}(H_2 - N^+_{H_2}[T])$) yields $Q' \cap B(S) = \emptyset$, so $F := S \cup Q' \in \mathcal{Q}(D)$ has **$w(F \cap Q) < 1/2$**.
   - **Strict separation from Theorem B2 (`G12_ZeroKing`):** Exhibited a 12-vertex oriented source-free digraph with **$K(D) = \emptyset$ (zero local-in-kings)** where Theorem B2 is vacuous, yet Theorem 1.2A constructs $F \in \mathcal{Q}(D)$ with $w(F \cap Q) = 0 < 1/2$. Verified on `G12_ZeroKing` + 39 blocked random lifts (including digons).
   - **Theorem 1.2B (Local-In-King Lexicographic Substitution Closure):** If $D$ is local-in-king-covered and for every $u \in K(D)$ either $H_u$ contains a local-in-king (e.g. any tournament, sourceful digraph, unblocked or digon-covered digraph) or $u$ lies on a digon in $D$, then $D[\{H_v\}]$ is still local-in-king-covered, hence unconditionally satisfies Full FSQK ($\le 1/2$) and Full Integral SQK ($2|Q| \le |V|$).
   - **Theorem 1.2C (Sharp Obstructions):** (i) Naive blocker-penalized quadratic forms on $D[U]$ fail uniformly on $\mathrm{Paley}_7^+$ with `back=[3,5,6]` (Lemma-1 surplus $1/7$ vs blocker weight $3/7$, net $-2/7 < 0$ at every $u \in U$); (ii) even with $|X| = |V \setminus N^+_D(K(D))| = 1$, the pessimistic $K$-only 2-step avoidance bound hits **$3/5 > 1/2$** on $\mathrm{Paley}_7 + (0 \to u_x \to x)$.

3. **Target 2 — Oriented `A5-pruned(opt-IS)`: Exact Mechanism & Deep Adversarial Survival (0 Counterexamples):**
   - **Proposition 2.1 (Oriented Out-Weight Lemma):** On any oriented $H = D[U]$ with $w' \in \Delta(U)$, $\sum_{u \in U} w'(u) w'(N^+_H(u)) \le \frac{1}{2}(1 - \sum_u w'(u)^2) < 1/2$, so $\exists u \in U$ with $w(Q_{\mathrm{src}}(u)) \le w'(N^+_H(u)) < 1/2$. This unconditionally blocks the digon `G6_A5` ($2/3$) mechanism where $K_3^*$ forces $w'(N^+_U(u)) = 2/3$ for every $u$.
   - **Proposition 2.2 (Tournament Sink-$Q$ Pruning Cancellation Identity):** On any sink-$Q$ tournament lift $T^+$ with arbitrary $w \in \Delta(Q)$, for any $u \in T$ and any 2-king $x$ of $T[N^-_T(u)]$, even though $x \to u$ drops $u$ from $L_{\{u\}}(Q')$, optimal subset pruning recovers $F = \{x\} \cup \{q_v : v \notin N^+_T[x]\} \subseteq L_{\{u\}}(Q')$ of exact weight **$1 - w'(N^+_T[x])$**. Exact LP checks across 1,160 random source-free tournaments ($m = 3..9$) confirm $\max_{w'} \min_{x \in K_{\mathrm{sub}}(T)} (1 - w'(N^+_T[x])) \le 3/7 < 1/2$ with 0 violations.
   - **Proposition 2.3 (Exact Oriented Gap Witness `Gap7`, $n = 7$):** Oriented `A5-pruned(opt-IS)` can strictly lose to `val_FSQK`: on `Gap7` ($n = 7$, $|Q| = 3$), $\mathrm{val}_{A5\text{-pruned}} = 1/3 > 0 = \mathrm{val}_{\mathrm{FSQK}}$ (6/9 QKs reachable; weight-0 QK $\{1, 3\}$ is missed because $H_{\{1,3\}} = \{4, 6\}$ drops both $1$ and $3$).
   - **Adversarial C++17 Sweep (0 Counterexamples, Uniform & LP-Optimal Non-Uniform $w$):** Survived all **1,664 exhaustive circulant back-arc masks** on 5 regular tournaments up to $n = 22$ ($C_7(1,2,3)^+$ max $3/7$, $\mathrm{Paley}_7^+$ max $3/7$, $C_9(1,2,3,4)^+$ max $4/9$, $C_9(1,2,4,6)^+$ max $4/9$, $\mathrm{Paley}_{11}^+$ max $5/11$), seeded `opt-w` SA ($n = 7..18$, max $4/9$), gap-maximizing SA ($n = 6..11$, max gap $1/3$), `C_3[C_3]^+` ($n = 18$, max $4/9$), `G6_A5` $C_3$-subdivision ($n = 9$, max $1/3$), non-tournament high-blocker cores ($n = 14..20$, max $1/3$), and random non-symmetric tournaments $T_m^+$ ($m = 7..10$, max $3/7$). Oriented `A5-pruned(opt-IS)` remains **open**.

---

## Detailed Proofs

### Theorem 1.2A (Blocker-Avoidance Lift)
Let $D$ be a finite loopless digraph, $Q \subseteq V(D)$ an independent set, $w \in \Delta(Q)$, $u: Q \to U \subseteq V \setminus Q$ an in-cover map with $u(q) \to q$, and $w'(v) := \sum_{q: u(q)=v} w(q)$. By Lane 56's Lemma 1, there exists an independent set $S \subseteq U$ with $w'(N^+_U[S]) > 1/2$. Let $H_2 := D - N^{++}_D[S]$ and $B(S) := N^-_D(S) \setminus N^{++}_D[S] \subseteq V(H_2)$.

Suppose there exists an independent set $T \subseteq V(H_2) \setminus B(S)$ with $B(S) \subseteq N^+_D(T)$. By Chvátal–Lovász, choose $Q'' \in \mathcal{Q}(H_2 - N^+_{H_2}[T])$, and set
$$Q' := L_T(Q'') = Q'' \cup \bigl(T \setminus N^+_{H_2}(Q'')\bigr).$$
1. By Lane 51's Generalized Set-Pivot CL Lemma inside $H_2$, $Q' \in \mathcal{Q}(H_2)$ and $Q' \cap N^+_{H_2}(T) = \emptyset$. Since $T \cap B(S) = \emptyset$ and $B(S) \subseteq N^+_{H_2}(T)$, we have $Q' \cap B(S) = \emptyset$.
2. Hence $Q'$ has no arcs to $S$ (since $Q' \cap B(S) = \emptyset$ and $Q' \subseteq V \setminus N^{++}_D[S]$) and no arcs from $S$ (since $N^+_D(S) \subseteq N^{++}_D[S]$). Thus $F := S \cup Q'$ is independent, and 2-dominates $N^{++}_D[S]$ (via $S$) and $V(H_2)$ (via $Q'$), so $F \in \mathcal{Q}(D)$.
3. Since $S \subseteq V \setminus Q$ and $Q' \cap N^{++}_D[S] = \emptyset$, $F$ avoids every $q \in Q$ with $u(q) \in N^+_U[S]$, giving $w(F \cap Q) \le 1 - w'(N^+_U[S]) < 1/2$. $\square$

### Theorem 1.2B (Local-In-King Lexicographic Substitution Closure)
Let $D$ be local-in-king-covered ($V(D) = N^+_D(K(D))$), and let $D^* = D[\{H_v\}_{v \in V(D)}]$ be a lexicographic blowup with each $H_v$ nonempty. For any $u \in K(D)$:
- If $u$ lies on a digon $u \leftrightarrow w$ in $D$, then every $x \in V(H_u)$ 2-reaches all of $V(H_u)$ via $x \to y \to x'$ ($y \in V(H_w)$) and 2-reaches all of $\bigcup_{z \in N^-_D(u)} V(H_z)$ since $N^-_D(u) \subseteq N^{++}_D[u]$. Thus every $x \in V(H_u)$ is a local-in-king of $D^*$.
- Otherwise, if $H_u$ contains a local-in-king $x \in K(H_u)$, then $x$ 2-reaches $N^-_{H_u}(x)$ inside $H_u$ and 2-reaches all external in-neighbors via $N^-_D(u) \subseteq N^{++}_D[u]$. Thus $x \in K(D^*)$.
In either case, every $H_u$ ($u \in K(D)$) contains a local-in-king of $D^*$, which beats every vertex of $H_v$ for all $v \in N^+_D(u)$. Since $V(D) = N^+_D(K(D))$, $D^*$ is local-in-king-covered, and Lane 56's Theorem B2 yields $\mathrm{val}_{\mathrm{FSQK}}(D^*) \le 1/2$ and Full Integral SQK. $\square$

### Proposition 2.1 (Oriented Out-Weight Lemma) & Proposition 2.2 (Tournament Sink-$Q$ Cancellation)
For any oriented digraph $H = (U, A)$ and $w' \in \Delta(U)$, every unordered pair $\{u, v\} \subseteq U$ contributes at most one arc, so
$$\sum_{u \in U} w'(u)\, w'(N^+_H(u)) = \sum_{(u,v) \in A} w'(u)w'(v) \le \sum_{\{u,v\}} w'(u)w'(v) = \frac{1}{2}\Bigl(1 - \sum_{u \in U} w'(u)^2\Bigr) < \frac{1}{2}.$$
Hence $\exists u \in U$ with $w(Q_{\mathrm{src}}(u)) \le w'(N^+_H(u)) < 1/2$.

For Proposition 2.2, let $T$ be a tournament on $U$, $D = T^+$ ($N^+_D(Q) = \emptyset$), $u \in U$, and $x$ a 2-king of $T[N^-_T(u)]$. Then $Q' := \{x\} \cup \{q_v : v \in N^+_T(u)\} \cup \{q_v : v \in N^-_T(u) \setminus N^+_T[x]\} \in \mathcal{Q}(D - N^+_D[u])$. Although $x \to u$ drops $u$ from $L_{\{u\}}(Q') = Q'$, $x$ already 1-dominates $u$, 2-dominates $q_u$ and all of $N^+_T(u)$ via $x \to u$, 2-dominates all of $N^-_T(u)$ (being a 2-king of $T[N^-_T(u)]$), and 2-dominates every $q_v$ with $v \in N^+_T(x) \cap N^+_T(u)$ via $x \to v \to q_v$. Since $Q$ has no out-arcs, pruning $\{q_v : v \in N^+_T(x) \cap N^+_T(u)\}$ from $Q'$ preserves 2-domination of $D$, leaving $F = \{x\} \cup \{q_v : v \notin N^+_T[x]\} \in \mathcal{Q}(D)$ with $w(F \cap Q) = 1 - w'(N^+_T[x])$. $\square$

---

## Remaining Open Mechanism for Oriented `A5-pruned(opt-IS)`
The exact missing case for a universal proof of Oriented `A5-pruned(opt-IS)` is when $u \in U$ is dropped by $Q' \cap Q_{\mathrm{src}}(u)$ and back-arcs from $Q_{\mathrm{src}}(u)$ eliminate all vertices of $N^-_U(u)$ from $Q'$ via 2-domination (so no $x \in Q' \cap N^-_U(u)$ is present to trigger Proposition 2.2's cancellation) while leaving $Q' \cap Q_{\mathrm{rem}}(u) \neq \emptyset$ with $w(Q_{\mathrm{src}}(u)) + w(Q' \cap Q_{\mathrm{rem}}(u)) > 1/2$. In every tested oriented digraph (1,664 circulant masks up to $n = 22$ plus SA and 4 adversarial families up to $n = 20$), either another IS $S \subseteq V \setminus Q$ or back-arc pruning among $Q_{\mathrm{src}}(u)$ drops the weight to $\le 1/2$.
