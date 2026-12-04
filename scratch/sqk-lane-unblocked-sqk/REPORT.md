# Unblocked & Local-In-King-Covered SQK / FSQK, Iterated Peeling $\Delta^*$, and Oriented `A5-pruned(opt-IS)`

## Executive Summary

1. **Lead B — UNCONDITIONAL PROOF OF FULL FSQK AND FULL INTEGRAL SQK FOR ALL UNBLOCKED DIGRAPHS (AND ALL LOCAL-IN-KING-COVERED DIGRAPHS, INCLUDING DIGONS):**
   We prove unconditionally (in 15 lines total, with digons allowed) that **every** finite loopless digraph $D = (V, A)$ in which every vertex $v \in V$ has at least one in-neighbor $u \in N^-_D(v)$ that is a **local in-king** ($N^-_D(u) \subseteq N^{++}_D[u]$) satisfies:
   - **Strict IS-support FSQK:** $\mathrm{val}_{\mathrm{FSQK}}(D; Q) < 1/2$ for every independent set $Q \subseteq V(D)$;
   - **Full FSQK:** $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$;
   - **Full Integral SQK:** $\exists Q \in \mathcal{Q}(D)$ with $|Q| \le \lfloor |V(D)|/2 \rfloor$.

   In particular, this **completely resolves Full FSQK and Full Integral SQK for ALL finite loopless source-free unblocked digraphs** ($N^-_D(v) \subseteq N^{++}_D[v]$ for all $v \in V$, i.e., every arc lies in a directed 2-cycle or 3-cycle), with no restriction on $\chi(D)$, $\alpha(D)$, digons, or in-domination. The key new ingredient is a **6-line Weighted Independent 1-Domination Lemma** (holding for *all* finite loopless digraphs $H$, including sources and digons) which strictly relaxes Plain WLQK by dropping the requirement that $S$ be a quasi-kernel of $D[U]$, paired with the 2-step unblocked lift and the 3-line arc-peeling IS-support reduction.

2. **Lead A — Iterated Peeling $\Delta^*(\{v\}) \le 1 - (n \bmod 2)$ on Unblocked Digraphs:**
   While Full Integral SQK for all unblocked digraphs is now proved via Lead B, we stress-tested the stronger structural conjecture $\min_{v \in V} \Delta^*(\{v\}) \le 1 - (n \bmod 2)$ across SA ($n = 6..24$, dense- and sparse-3-cycle-initialized, oriented and general), $U_{C_9(1,4,7), r}$ ($n \le 108$), 200 random $\mathrm{Paley}_7$ blowups, circulant-twin sweeps ($m = 5..21$), and 200+ pair-in-neighborhood unblocked gadgets ($n \le 189$). **Zero counterexamples** were found. Notably, the pair-in-neighborhood gadget ($m = 15, J = \{1,4,7,10,13\}, P_0 = \{1,4\}, r = 8, n = 135$) achieves $\Delta(\{b\}) = \Delta^*(\{b\}) = +5 > 0$ on every $b \in B$ (eliminating the peeling cascade on $B$ via $|N^-(b)| = 2$), yet $a \in A$ still collapses from $\Delta(\{a\}) = +7$ to $\Delta^*(\{a\}) = -45$.

3. **Lead C — Decisive Stress-Test of Oriented `A5-pruned(opt-IS)`:**
   Across all 336 circulant back-arc masks on $C_5(1,2)^+$ ($n=10$, max $2/5$), $\mathrm{Paley}_7^+$ ($n=14$, max $3/7$), and $\mathrm{RegT}_9(1,2,3,4)^+$ ($n=18$, max $4/9$), 6,000 random non-symmetric back-arc perturbations, targeted sparse-matching and $H^+$-seeded SA ($n = 6..14$), and 19,000 random general-topology oriented source-free digraphs ($n = 6..11$), **zero counterexamples** were found. Oriented `A5-pruned(opt-IS)` remains unrefuted and matches exact $\mathrm{val}_{\mathrm{FSQK}}$ on $C_5^+$ ($2/5$) and $\mathrm{Paley}_7^+$ ($3/7$, vs unpruned $4/7$).

---

## 1. Lead B: Complete Proof of Full FSQK & Integral SQK for Unblocked and Local-In-King-Covered Digraphs

### Lemma 1 (Weighted Independent 1-Domination)
For every finite loopless digraph $H = (V_H, A_H)$ (digons and sources allowed) and every nonnegative weight function $w : V_H \to \mathbb{R}_{\ge 0}$, there exists an independent set $S \subseteq V_H$ such that

```math
w\bigl(N^+_H[S]\bigr) \ge \frac{1}{2}\, w(V_H),
```

with strict inequality whenever $w(V_H) > 0$.

**Proof.** By strong induction on $\lvert V_H \rvert$. If $V_H = \emptyset$ or $w(V_H) = 0$, take $S = \emptyset$. Otherwise $w(V_H) > 0$. Consider

```math
\Sigma := \sum_{v \in V_H} w(v)\Bigl(w\bigl(N^+_H[v]\bigr) - w\bigl(N^-_H(v) \setminus N^+_H[v]\bigr)\Bigr).
```

Each vertex $v$ contributes $+w(v)^2$ to the diagonal. For each unordered pair $\{u, v\} \subseteq V_H$ ($u \neq v$):
- if there is no arc between $u$ and $v$, it contributes $0$;
- if there is a single arc $u \to v$, it contributes $+w(u)w(v)$ from $u$ and $-w(v)w(u)$ from $v$, cancelling to $0$;
- if $u \leftrightarrow v$ is a digon, it contributes $+2w(u)w(v) \ge 0$.

Hence

```math
\Sigma = \sum_{v \in V_H} w(v)^2 + 2\sum_{\{u,v\} \text{ digon}} w(u)w(v) > 0.
```

Since $w \ge 0$, there exists $v^* \in V_H$ with $w(v^*) > 0$ and $w(N^+_H[v^*]) > w(N^-_H(v^*) \setminus N^+_H[v^*])$. Let $B := N^+_H[v^*] \cup N^-_H(v^*)$ and $H' := H - B$. By the induction hypothesis on $(H', w\vert_{V(H')})$, there is an independent set $S' \subseteq V(H')$ with $w(N^+_{H'}[S']) \ge \frac{1}{2} w(V(H'))$. Set $S := \{v^*\} \cup S'$. Since $V(H') \cap (N^+_H(v^*) \cup N^-_H(v^*)) = \emptyset$, $S$ is independent in $H$, and $N^+_H[v^*]$ is disjoint from $N^+_{H'}[S'] \subseteq V(H')$. Because $B = N^+_H[v^*] \sqcup (N^-_H(v^*) \setminus N^+_H[v^*])$,

```math
w\bigl(N^+_H[S]\bigr) \ge w\bigl(N^+_H[v^*]\bigr) + w\bigl(N^+_{H'}[S']\bigr)
\ge w\bigl(N^+_H[v^*]\bigr) + \frac{1}{2}\Bigl(w(V_H) - w\bigl(N^+_H[v^*]\bigr) - w\bigl(N^-_H(v^*) \setminus N^+_H[v^*]\bigr)\Bigr)
> \frac{1}{2}\, w(V_H). \qquad \square
```

### Theorem B1 (5-Line Unblocked Bridge: WLQK & IS-1-Domination $\implies$ Full FSQK)
Let $D = (V, A)$ be a finite loopless digraph (digons allowed), $Q \subseteq V$ an independent set, and $U \subseteq V \setminus Q$ an in-cover of $Q$ ($Q \subseteq N^+_D(U)$) consisting of **local in-kings** ($N^-_D(u) \subseteq N^{++}_D[u]$ for all $u \in U$). Then:
1. Every independent set $S \subseteq U$ is unblocked ($N^-_D(S) \subseteq N^{++}_D[S]$), so for any $Q' \in \mathcal{Q}(D - N^{++}_D[S])$, $F(S) := S \cup Q' \in \mathcal{Q}(D)$ avoids $N^{++}_D[S] \setminus S$.
2. Consequently,

```math
\mathrm{val}_{\mathrm{FSQK}}(D; Q) \le 1 - \mathrm{val}_{\mathrm{WLQK}}(D[U]) \quad\text{and}\quad \mathrm{val}_{\mathrm{FSQK}}(D; Q) \le 1 - \mathrm{val}_{\mathrm{IS\text{-}1dom}}(D[U]) \lt \frac{1}{2}.
```

**Proof.** For any $w \in \Delta(Q)$, assign each $q \in Q$ to one in-neighbor $p(q) \in N^-_D(q) \cap U$ and set $w'(u) := \sum_{p(q) = u} w(q)$ for $u \in U$. For any independent set $S \subseteq U$, $N^-_D(S) = \bigcup_{s \in S} N^-_D(s) \subseteq \bigcup_{s \in S} N^{++}_D[s] = N^{++}_D[S]$, so $Q' \in \mathcal{Q}(D - N^{++}_D[S])$ has no arcs to or from $S$, making $F(S) := S \cup Q' \in \mathcal{Q}(D)$ with $F(S) \cap (N^{++}_D[S] \setminus S) = \emptyset$. Every $q \in Q$ with $p(q) \in N^+_{D[U]}[S]$ lies in $N^{++}_D[S] \setminus S$ (as $S \subseteq U \subseteq V \setminus Q$), so $w(F(S) \cap Q) \le 1 - w'(N^+_{D[U]}[S])$. Averaging over an optimal WLQK (or IS-1-domination) distribution on $D[U]$ gives the first (and second) bound, and Lemma 1 yields $w'(N^+_{D[U]}[S]) > 1/2$ for some independent set $S \subseteq U$. $\square$

### Theorem B2 (Full FSQK & Full Integral SQK for All Local-In-King-Covered and All Unblocked Digraphs)
Let $D = (V, A)$ be any finite loopless digraph (digons allowed) in which every vertex $v \in V$ has at least one local-in-king in-neighbor $u \in N^-_D(v)$ (in particular, **any finite loopless source-free unblocked digraph**). Then:
1. $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ (Full FSQK), and $\mathrm{val}_{\mathrm{FSQK}}(D; Q) < 1/2$ for every independent set $Q \subseteq V$.
2. $D$ has a quasi-kernel $Q \in \mathcal{Q}(D)$ with $\lvert Q \rvert \le \lfloor \lvert V \rvert / 2 \rfloor$ (Full Integral SQK).

**Proof.** Suppose for contradiction that $\mathrm{val}_{\mathrm{FSQK}}(D) > 1/2$. By von Neumann minimax / LP duality, there exists $w \in \Delta(V)$ with $w(F) > \frac{1}{2} w(V)$ for every $F \in \mathcal{Q}(D)$. Repeatedly pick any arc $(u, v) \in A$ with $w(u), w(v) > 0$, set $\varepsilon := \min(w(u), w(v)) > 0$, and subtract $\varepsilon$ from both $w(u)$ and $w(v)$. Since every $F \in \mathcal{Q}(D)$ is independent, $\mathbf{1}_{u \in F} + \mathbf{1}_{v \in F} \le 1$, so $w(F) - \frac{1}{2} w(V)$ is nondecreasing and stays strictly positive; hence $w(V) > 0$ throughout. Termination yields $w^\sharp \ge 0$ with $w^\sharp(V) > 0$ whose support $Q := \mathrm{supp}(w^\sharp)$ is a nonempty independent set and $\min_{F \in \mathcal{Q}(D)} w^\sharp(F \cap Q) > \frac{1}{2} w^\sharp(Q)$. Since $Q$ is independent and every $q \in Q$ has a local-in-king in-neighbor in $V \setminus Q$, Theorem B1 yields $F \in \mathcal{Q}(D)$ with $w^\sharp(F \cap Q) < \frac{1}{2} w^\sharp(Q)$, contradiction. Finally, applying $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ to the uniform distribution on $V$ yields $\mu \in \Delta(\mathcal{Q}(D))$ with $\mathbb{E}_{F \sim \mu}[\lvert F \rvert] \le \lvert V \rvert / 2$, so some $F \in \mathcal{Q}(D)$ has $\lvert F \rvert \le \lfloor \lvert V \rvert / 2 \rfloor$. $\square$

---

## 2. Lead A: Iterated Source-Peeling $\Delta^*(\{v\})$ on Unblocked Digraphs

We tested $\min_{v \in V} \Delta^*(\{v\}) \le 1 - (n \bmod 2)$ across:
- **Dense-init & sparse-3-cycle-init SA (`sa_unblocked_deltastar.cpp`, `sa_unblocked_deltastar_v2.cpp`):** $n = 6..24$, both oriented and general (digons allowed): **0 counterexamples** (all `min_ds <= -1`).
- **Structured families (`sa_unblocked_deltastar.cpp`, `test_leadA_pair_gadgets.cpp`):**
  - $U_{C_9(1,4,7), r}$ ($r = 2..11$, $n = 27..108$): $\min_v \Delta(\{v\}) = r - 5 \to +\infty$, yet $\Delta^*(\{a\}) = -3r - 3$ and $\Delta^*(\{b\}) = -7r + 5$ (exact: $r=6 \implies A=(1,-21), B=(4,-37)$; $r=7 \implies A=(2,-24), B=(5,-44)$).
  - $U_{\text{3back}}$, $U_{\text{tourn}}$, $U_{\mathrm{Paley}_7}$, 200 random $\mathrm{Paley}_7$ blowups, circulant-twin sweeps ($m = 5..21$): **0 counterexamples**.
  - **Pair-in-neighborhood unblocked gadgets** ($H = C_m(J)$ with $P_0 \subseteq J$ of size 2, $N^-(B_i) = i + P_0$, $N^+(B_i) = \{i\}$): on $m = 15, J = \{1,4,7,10,13\}, P_0 = \{1,4\}$, $r = 6$ ($n=105$, thr $=0$) gives $A=(3,-35), B=(3,3)$ and $r = 8$ ($n=135$, thr $=0$) gives $A=(7,-45), B=(5,5)$. Having $\lvert N^-(b) \rvert = 2$ completely eliminates the peeling cascade on $B$ ($\Delta^*(\{b\}) = \Delta(\{b\}) = r - 3 \to +\infty$), yet $A$ still triggers covered-source cascades in $F(a)$.

---

## 3. Lead C: Stress-Test of Oriented `A5-pruned(opt-IS)`

We stress-tested oriented `A5-pruned(opt-IS)` (`sa_oriented_a5.cpp`, `sa_oriented_a5_v2.cpp`, `attack_oriented_a5_deep.cpp`):
- **Exact validation against Lane 51 (`verify_all.py`):** Confirmed `G6_A5` (6v digons) gives exact $2/3 > 1/2$, while oriented $C_5(1,2)^+$ gives $2/5$ (unpruned $2/5$) and $\mathrm{Paley}_7^+$ gives $3/7$ (unpruned $4/7$).
- **Exhaustive circulant back-arc sweeps:** All $2^4 = 16$ masks on $C_5(1,2)^+$ (max $2/5$), all $2^6 = 64$ masks on $\mathrm{Paley}_7^+$ (max $3/7$), and all $2^8 = 256$ masks on $\mathrm{RegT}_9(1,2,3,4)^+$ (max $4/9$) — **0 counterexamples**.
- **Random back-arc perturbations & targeted SA:** 6,000 random non-symmetric back-arc perturbations of $C_5^+$ and $\mathrm{Paley}_7^+$, sparse 1-to-1 matching SA ($n = 6..14$), $H^+$-seeded SA ($n = 10, 14$), and 19,000 random general-topology oriented source-free digraphs ($n = 6..11$) — **0 counterexamples**.

---

## 4. Exact-Arithmetic Verification

All claims, constructions, and exact `Fraction` / integer checks are reproducibly verified by `python3 scratch/sqk-lane-unblocked-sqk/verify_all.py`.
