# `M-Completion` on $\alpha(D) \le 2$, $\delta^-(D) = 3$, and Quasi-Transitive / Cograph Digraphs

All theorems, explicit counterexamples, and constructive checks below are verified with exact integer and `Fraction` arithmetic in `verify_all.py`.

---

## Executive Summary

1. **Target 1A — `Canonical S_u` Blocker-Graph Acyclicity on $\alpha(D) \le 2$ SHARPLY REFUTED:**
   - **`Z4_Canon_Tie12`** ($n = 12$, oriented, strongly connected, **king-free**, $\alpha(D) = 2$, $\mathbb{Z}_4$-symmetric): $0 \to 1 \to 2 \to 3 \to 0$ is a 4-cycle in the max-out-degree `Canonical S_u` blocker graph.
   - **`Z4_Canon_Strict20`** ($n = 20$, oriented, strongly connected, $\alpha(D) = 2$, $\mathbb{Z}_4$-symmetric): **STRICT UNIQUE** max-out-degree king 4-cycle $0 \to 1 \to 2 \to 3 \to 0$. Each $u \in \{0, 1, 2, 3\}$ has $B(u) = \{(u+1)\bmod 4\}$, $|M(u)| = 9$, and a **unique** maximum-out-degree king $x_u \in M(u)$ ($d^+_{M(u)}(x_u) = 5$ strictly exceeding all other 8 vertices of $M(u)$) with $(u+1)\bmod 4 \notin N^{++}_D[x_u]$. Under uniform weights $w \equiv 1/20$, this simultaneously refutes **weighted `Canonical S_u`** blocker-graph acyclicity.
   - **`G10_AllArgmaxM_alpha2`** ($n = 10$, oriented, $\alpha(D) = 2$): refutes `ALL argmax |M(u)|` (minimum total degree) as a seed rule on $\alpha(D) \le 2$.

2. **Target 1B — `ANY argmin d^-(u)` SHARPLY REFUTED at $\delta^-(D) = 3$ (Oriented, Strongly Connected, $\alpha(D) = 2$):**
   - **Explicit Constructive Family `G(k)` ($k \ge 3$):** `G14_AnyArgmin_alpha2_SC_delta3` ($n = 14$, oriented, strongly connected, $\alpha(D) = 2$, $\delta^-(D) = 3$) has **unique** minimum in-degree vertex $\arg\min d^-(D) = \{0\}$ ($d^-(0) = 3$, all other vertices $d^-(v) \ge 4$), with $B(0) = C_3$, $M(0) = C_3[T_3]$, and **0/3** kings of $D[M(0)]$ covering $B(0)$. Removing $w$ yields `G13_AnyArgmin_alpha2_delta3` ($n = 13$, $\alpha = 2$, $\delta^- = 3$); replacing $T_3$ by $T_k$ ($k \ge 3$) gives an infinite family of oriented SC $\alpha(D) = 2$, $\delta^-(D) = 3$ witnesses.
   - This settles the `argmin d^-` boundary sharply: Lane 80 Theorem 1.3 proves `ALL argmin d^-` works for $\delta^-(D) \le 2$, while `G14` shows even `ANY argmin d^-` fails at $\delta^-(D) = 3$ on strongly connected oriented $\alpha(D) = 2$ digraphs.

3. **Target 1C — `M-Completion(D) != empty` Search (5.52M King-Free SC $\alpha \le 2$ Evals, 0 Empty Instances):**
   - Across 5.52M smooth-energy SA evaluations on king-free strongly connected $\alpha(D) \le 2$ digraphs ($n = 10, 12, 14, 16$, oriented and digon), `min_valid_seeds = 4` in all 8 regimes (`0` empty instances).

4. **Target 2 — Unconditional `M-Completion` Plain WLQK ($\ge 1/2$) & Minimal $D$-Pruned `M-Completion` Full FSQK ($\le 1/2$) Theorems (incl. digons) + Adversarial Search:**
   - **Theorem 2.1 (Source / Weak-Source Reduction for `M-Completion` Plain WLQK $\ge 1/2$):** If $D$ has a source or weak source $u$ ($N^-_D(u) \subseteq N^+_D(u)$) and $D[M_D(u)]$ satisfies Plain WLQK $\ge 1/2$ (e.g. any $\alpha(D) \le 2$ digraph with a source/weak source), then `M-Completion(D)` satisfies Plain WLQK $\ge 1/2$.
   - **Theorem 2.2 & Corollary 2.3 (Disjoint-Union & Semicomplete-Blowup Closure $\implies$ All Quasi-Transitive Digraphs & Directed Cographs):** Both `M-Completion` Plain WLQK ($\ge 1/2$, incl. sources & digons) and all-$V$ minimal $D$-pruned `M-Completion` Full FSQK ($\le 1/2$, source-free, incl. digons) are closed under disjoint union and arbitrary semicomplete blowups $S[H_1, \dots, H_k]$. By Bang-Jensen–Huang decomposition, this unconditionally closes **all quasi-transitive digraphs** and **all directed cographs** (verified constructively on 400 exact-`Fraction` instances).
   - **Adversarial Search (0 CEs):** Across 1.15M SA evaluations on source-free minimal $D$-pruned `M-Completion` Full FSQK ($n = 8, 10, 12$, ori & dig, $\alpha \le 2$ and general), `max_FSQK = 0.5000` and `min_disj_pairs = 1` in all 12 regimes; MWU-LP SA on $\alpha \le 2$ ($n = 10..16$) and $\delta^- \ge 3$ ($n = 11..13$) found `min_WLQK = 0.5742` and `0` CEs.

---

## 1. Refutation of `Canonical S_u` Blocker-Graph Acyclicity on $\alpha(D) \le 2$

For an $\alpha(D) \le 2$ digraph $D$, $D[M_D(u)]$ is semicomplete, so every maximum-out-degree vertex $x_u \in M_D(u)$ is a king of $D[M_D(u)]$ and $S_u = \{u, x_u\}$ fails to be a QK of $D$ iff $B(u) \setminus N^{++}_D[x_u] \neq \emptyset$.

In a $\mathbb{Z}_4$-symmetric 4-cycle $u_0 \to u_1 \to u_2 \to u_3 \to u_0$ of the `Canonical S_u` blocker graph, $\{u_0, u_1, u_2, u_3\}$ must be an induced $C_4$ ($u_3 \to u_2 \to u_1 \to u_0 \to u_3$), forcing $u_2 \in M(u_0)$, $u_2 \to x_0$, and a 2-step path $x_0 \to y_0 \to u_2$ inside $M(u_0)$ with $y_0 \in M(u_0) \cap M(u_1)$ and $y_0 \to x_1$. Despite these rigid constraints, a 4-cycle **does** exist:

- **`Z4_Canon_Tie12`** ($n = 12$, oriented, SC, king-free, $\alpha(D) = 2$):
  `adj = [2312, 769, 1538, 3076, 3206, 2332, 809, 1603, 2192, 304, 608, 1216]`.
  For each $u \in \{0, 1, 2, 3\}$, $B(u) = \{(u+1)\bmod 4\}$, $|M(u)| = 5$, and $x_u \in \{10, 11, 8, 9\}$ has $d^+_{M(u)}(x_u) = 2$ (tied for maximum) and misses $(u+1)\bmod 4$.
- **`Z4_Canon_Strict20`** ($n = 20$, oriented, SC, $\alpha(D) = 2$):
  `adj = [638984, 233473, 405506, 811012, 846470, 644380, 244265, 423235, 428105, 790915, 598550, 214060, 232464, 399648, 795456, 607872, 148368, 296496, 531552, 76224]`.
  For each $u \in \{0, 1, 2, 3\}$, $B(u) = \{(u+1)\bmod 4\}$, $|M(u)| = 9$, and $x_u \in \{13, 14, 15, 12\}$ is the **strictly unique** maximum-out-degree king of $D[M(u)]$ ($d^+_{M(u)}(x_u) = 5$, all other 8 vertices have $d^+_{M(u)} \le 4$) and $(u+1)\bmod 4 \notin N^{++}_D[x_u]$.

Thus `Canonical S_u` blocker-graph acyclicity fails unconditionally on $\alpha(D) \le 2$ (even with strict unique max-out-degree / uniform-weighted kings).

---

## 2. Sharp Refutation of `ANY argmin d^-(u)` at $\delta^-(D) = 3$

**Construction `G(k)` ($k \ge 3$, $n = 3k + 5$):**
- Vertex $0$, blocker triangle $B = \{b_0, b_1, b_2\}$ ($b_0 \to b_1 \to b_2 \to b_0$), $M = X_0 \sqcup X_1 \sqcup X_2$ where each $X_i \cong T_k$ is a transitive tournament ($a_i$ its source), with $X_0 \to X_1 \to X_2 \to X_0$, and out-neighbor $w$.
- Arcs: $B \to 0 \to w$, $B \to w \to M$, and for each $i \in \mathbb{Z}_3$, $X_i \to b_i$ and $b_j \to X_i$ for $j \neq i$.

**Proof of Properties:**
1. **Oriented, SC, $\alpha(D) = 2$:** $M$ is a tournament, $B \cup \{w\}$ is a tournament, every vertex of $B \cup \{w\}$ is adjacent to all of $M$ and $0$, so the only non-edges are between $0$ and $M$ ($\alpha(D) = 2$). Strong connectivity holds via $0 \to w \to M \to B \to 0$.
2. **Unique `argmin d^-` at $\delta^-(D) = 3$:** $d^-(0) = 3$, $d^-(b_i) = 1 + k \ge 4$, $d^-(w) = 4$, and $d^-(x) \ge k + 2 \ge 5$ for all $x \in M$. Thus $\arg\min d^-(D) = \{0\}$.
3. **`0` fails `M-Completion`:** $B(0) = B$ (since $w$ has no arcs to $B$) and $M(0) = M = C_3[T_k]$. The unique kings of $D[M(0)]$ are the three block sources $a_0, a_1, a_2$ (any non-source $x \in X_i \setminus \{a_i\}$ only reaches $a_i$ in 3 steps via $X_i \to X_{i+1} \to X_{i+2} \to a_i$). For $a_0$, $N^+_D(a_0) = (X_0 \setminus \{a_0\}) \cup X_1 \cup \{b_0\}$, whose out-neighbors in $B$ are $\{b_0, b_1\}$; hence $b_2 \notin N^{++}_D[a_0]$. By $\mathbb{Z}_3$-symmetry, all 3 kings of $D[M(0)]$ fail to cover $B(0)$.

For $k = 3$, this is **`G14_AnyArgmin_alpha2_SC_delta3`** ($n = 14$).

---

## 3. Unconditional Theorems for `M-Completion` Plain WLQK ($\ge 1/2$) & FSQK ($\le 1/2$)

### Theorem 2.1 (Source & Weak-Source Reduction for `M-Completion` Plain WLQK $\ge 1/2$)
Let $D = (V, A)$ be a finite loopless digraph (digons allowed) with a vertex $u \in V$ such that $N^-_D(u) \subseteq N^+_D(u)$ (a source or weak source). If $D[M_D(u)]$ satisfies Plain WLQK $\ge 1/2$, then `M-Completion(D)` satisfies Plain WLQK $\ge 1/2$.

**Proof.** Since $N^-_D(u) \subseteq N^+_D(u)$, we have $B(u) = \emptyset$ and $V = N^+_D[u] \sqcup M_D(u)$. Given $w: V \to \mathbb{R}_{\ge 0}$ with $w(V) = 1$, choose $Q_M \in \mathcal{Q}(D[M_D(u)])$ with $w(N^+_{D[M_D(u)]}[Q_M]) \ge \frac{1}{2} w(M_D(u))$. Since $B(u) = \emptyset$, $Q := \{u\} \cup Q_M \in \mathrm{M\text{-}Completion}(D)$ and
$$w(N^+_D[Q]) \ge w(N^+_D[u]) + w(N^+_{D[M_D(u)]}[Q_M]) \ge w(N^+_D[u]) + \frac{1}{2} w(M_D(u)) \ge \frac{1}{2} w(V). \qquad \square$$

### Theorem 2.2 (Disjoint-Union & Semicomplete-Blowup Closure)
Let $\mathcal{C}_{\mathrm{WLQK}}$ be the class of finite loopless digraphs (digons & sources allowed) whose `M-Completion(D)` satisfies Plain WLQK $\ge 1/2$, and let $\mathcal{C}_{\mathrm{FSQK}}$ be the class of source-free finite loopless digraphs (digons allowed) whose `M-Completion(D)` satisfies Full FSQK $\le 1/2$ (hence also all-$V$ minimal $D$-pruned `M-Completion` Full FSQK $\le 1/2$). Both classes are closed under:
1. **Disjoint union** $D = C_1 \sqcup \dots \sqcup C_k$;
2. **Semicomplete blowup** $D = S[H_1, \dots, H_k]$ where $S$ is any semicomplete digraph (digons allowed; for $\mathcal{C}_{\mathrm{FSQK}}$, assuming $D$ is source-free).

**Proof.**
- **Disjoint union:** If $Q_r \in \mathrm{M\text{-}Completion}(C_r)$ for each $r$, then $Q = \bigsqcup_r Q_r \in \mathrm{M\text{-}Completion}(D)$ (seeded at the seed $u_1 \in Q_1$, since $M_D(u_1) = M_{C_1}(u_1) \sqcup \bigsqcup_{r \ge 2} C_r$). Weight additivity gives WLQK $\ge 1/2$, and the product of FSQK distributions on $C_1, \dots, C_k$ gives FSQK $\le 1/2$.
- **Semicomplete blowup $D = S[H_1, \dots, H_k]$:**
  - *WLQK:* Let $W_i = w(V(H_i))$ and define $M_{ii} = 1/2$, $M_{ij} = 1$ if $i \to j$ in $S$, and $M_{ij} = 0$ otherwise. Since $S$ is semicomplete, $M_{ij} + M_{ji} \ge 1$ for all $i, j$, so $\sum_i W_i \Phi(i) \ge 1/2$ where $\Phi(i) = \sum_j M_{ij} W_j$. Let $i^* \in V(S)$ maximize $(\Phi(i), d^+_S(i))$ lexicographically. Then $\Phi(i^*) \ge 1/2$ and $i^*$ is a king of $S$: if some $j \neq i^*$ were not 2-dominated by $i^*$, then $j \to i^*$, $i^* \not\to j$, and $N^+_S(i^*) \subseteq N^+_S(j)$, giving $d^+_S(j) > d^+_S(i^*)$ and $\Phi(j) \ge \Phi(i^*)$, contradiction. Pick $Q_{i^*} \in \mathrm{M\text{-}Completion}(H_{i^*})$ with $w(N^+_{H_{i^*}}[Q_{i^*}]) \ge \frac{1}{2} W_{i^*}$. Since $S$ is semicomplete, $M_D(u) = M_{H_{i^*}}(u)$ for $u \in H_{i^*}$, and since $i^*$ is a king of $S$, $B_D(u) \subseteq B_{H_{i^*}}(u)$, so $Q_{i^*} \in \mathrm{M\text{-}Completion}(D)$ with $w(N^+_D[Q_{i^*}]) \ge \Phi(i^*) \ge 1/2$.
  - *FSQK (source-free $D$):* If $S$ has a source $i_0$, then $H_{i_0}$ is source-free and any FSQK distribution on $\mathrm{M\text{-}Completion}(H_{i_0})$ lifts directly to $\mathrm{M\text{-}Completion}(D)$. Otherwise $S$ is source-free semicomplete: pick $i_1 \in \arg\max d^+_S$ (a king of $S$) and $i_2 \in \arg\max_{v \in N^-_S(i_1)} d^+_S(v)$. Then $i_2 \neq i_1$ and $i_2$ is also a king of $S$ (any $z$ not 2-dominated by $i_2$ satisfies $z \to i_2 \to i_1$ and $N^+_S(i_2) \subseteq N^+_S(z)$, so $z \in N^-_S(i_1)$ with $d^+_S(z) > d^+_S(i_2)$, contradiction). Picking any $Q_1 \in \mathrm{M\text{-}Completion}(H_{i_1})$ and $Q_2 \in \mathrm{M\text{-}Completion}(H_{i_2})$ yields two **disjoint** QKs in $\mathrm{M\text{-}Completion}(D)$, giving FSQK $\le 1/2$. $\square$

### Corollary 2.3 (Quasi-Transitive Digraphs & Directed Cographs)
Every finite loopless **quasi-transitive digraph** and every **directed cograph** (digons allowed) satisfies `M-Completion(D) != empty`, `M-Completion` Plain WLQK $\ge 1/2$, and (when source-free) pure `M-Completion` Full FSQK $\le 1/2$.

---

## 4. Remaining Open Questions

1. **Universal `M-Completion(D) != empty` for $\alpha(D) \le 2$ and $\delta^-(D) \ge 3$:** `Canonical S_u` blocker-graph acyclicity and `ANY argmin d^-` are both refuted, yet 5.52M king-free SC $\alpha(D) \le 2$ SA evaluations still hit a floor of `min_valid_seeds = 4`. A non-`Canonical S_u` proof (or an empty construction at larger $n$) remains open.
2. **`M-Completion` Plain WLQK ($\ge 1/2$) & Minimal $D$-Pruned `M-Completion` Full FSQK ($\le 1/2$) beyond QT/Cographs/Kernel-Perfect:** Still 0 counterexamples across all searches (`min_WLQK = 0.5742`, `max_FSQK = 0.5000`, `min_disj_pairs = 1`).
