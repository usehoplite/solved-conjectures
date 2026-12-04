# SQK Lane 86: Adversarial LP Attack on `M-Completion` WLQK/FSQK & New Class Closures

All counterexamples and theorems below are verified with exact integer/`Fraction` arithmetic in `verify_all.py` (zero tracked repository or Lean files edited).

## 1. Target 1 — Sharp Refutation of All-$V$ Minimal $D$-Pruned `M-Completion` Full FSQK ($\le 1/2$) & `M-Completion` WLQK Attack

### Theorem 1.1 (Sharp Refutation of All-$V$ Minimal $D$-Pruned `M-Completion` Full FSQK $\le 1/2$ and Disjoint Pairs)
All-$V$ Minimal $D$-Pruned `M-Completion` Full FSQK ($\le 1/2$) — and the existence of two disjoint QKs in `D-Pruned(M-Completion(D))` — **FAILS** even on sparse, 3-colorable (2-KP), oriented, strongly connected, source-free, sink-free digraphs with $\delta^-(D) = \delta^+(D) = 1$:

1. **`G9_FSQK_CE` ($n = 9$, $|A| = 15$, oriented, strongly connected, source-free, sink-free, 3-colorable, $\delta^- = \delta^+ = 1$, $\mathbb{Z}_3$-symmetric):**
   - Vertices: $a_0, a_1, a_2$ (`0,1,2`), $x_0, x_1, x_2$ (`3,4,5`), $v_0, v_1, v_2$ (`6,7,8`).
   - Arcs (15 total): $x_i \to \{a_i, v_i\}$, $a_i \to \{v_i, v_{i-1}\}$, $v_i \to x_{i-1}$ ($i \in \mathbb{Z}_3$).
   - `adj = [320, 192, 384, 65, 130, 260, 32, 8, 16]`.
   - Exact QK spectrum: $|\mathcal{Q}(G_9)| = 9$, while `M-Completion(G_9) = D-Pruned(M-Completion(G_9))` consists of **only 4 QKs**:
     $$\{x_0, x_1, x_2\},\quad \{a_0, x_1, x_2\},\quad \{a_1, x_0, x_2\},\quad \{a_2, x_0, x_1\}.$$
   - **0 disjoint pairs** exist in `D-Pruned(M-Completion(G_9))` (refuting Lane 82's `min_disj_pairs = 1` across 1.15M SA evals).
   - For $Q_0 = \{x_0, x_1, x_2\}$ and uniform weight $w = (1/3, 1/3, 1/3)$, every $Q \in \mathrm{D\text{-}Pruned}(\mathrm{M\text{-}Completion}(G_9))$ satisfies $w(Q) \ge 2/3$, giving exact LP value
     $$\mathrm{val}_{\mathrm{D\text{-}Pruned\text{-}M\text{-}Comp\text{-}FSQK}}(G_9) = \frac{2}{3} > \frac{1}{2}.$$
2. **`G12_FSQK_34` ($n = 12$, digon, strongly connected, source-free, sink-free, $\mathbb{Z}_4$-symmetric):**
   - `adj = [2944, 1808, 3616, 3392, 1792, 3584, 3328, 2816, 1028, 2056, 257, 514]`.
   - **0 disjoint pairs** in `D-Pruned(M-Completion(G_{12}))`, and on $Q_0 = \{0, 1, 2, 3\}$ with $w = (1/4, 1/4, 1/4, 1/4)$, exact LP value
     $$\mathrm{val}_{\mathrm{D\text{-}Pruned\text{-}M\text{-}Comp\text{-}FSQK}}(G_{12}) = \frac{3}{4} > \frac{1}{2}.$$

### Theorem 1.2 (`T32[12 <- H]` Impossibility for `M-Completion` Plain WLQK & Diagnostics)
- Because `T32` is a tournament (semicomplete), $T_{32}[12 \leftarrow H]$ is a semicomplete blowup $T_{32}[1, \dots, H, \dots, 1]$. By Lane 82 Theorem 2.2, `M-Completion` Plain WLQK ($\ge 1/2$) is closed under arbitrary semicomplete blowups; therefore NO weight vector $w$ on $T_{32}[12 \leftarrow H]$ can refute `M-Completion` Plain WLQK whenever $H$ satisfies it.
- Exact LP diagnostics on Lane 77/82 structural weaknesses:
  - `H6_Invisible_QK` ($n = 6$): `val_MComp_WLQK = 1`, `val_DPruned_MComp_FSQK = 1/2` (sharp $k=2$ boundary of `G9_FSQK_CE`).
  - `G6_U_empty` ($n = 6$): `val_MComp_WLQK = 1`, `val_DPruned_MComp_FSQK = 1/3`.
  - `G14_AnyArgmin_alpha2_SC_delta3` ($n = 14$, $\alpha = 2$, $\delta^- = 3$): `|M-Comp| = 3`, `val_MComp_WLQK = 2/3`.
- **Adversarial SA on `M-Completion` Plain WLQK ($\ge 1/2$) — STILL 0 COUNTEREXAMPLES:**
  - General exact-LP SA ($n = 6..10$, oriented & digon, ~470k evals): `min_WLQK = 4/7 = 0.571429`.
  - $\mathbb{Z}_k \times B$ symmetric exact-LP SA ($n = 9..21$, oriented & digon, ~600k evals): `min_WLQK = 11/21 = 0.523810` at $n = 21$ (`Z_7 x 3`), `8/15 = 0.533333` at $n = 15$ (`Z_5 x 3`), `5/9 = 0.555556` at $n = 9$ (`Z_3 x 3`) — matching the regular tournament $(n+1)/(2n)$ asymptote from above.
  - Uncovered-vertex SA ($1 + \mathbb{Z}_3 \times B$ for $n = 10, 13$ and general $n = 7..10$, ~550k evals): `min_cov_frac = 0.006536 > 0` (0 uncovered vertices).

---

## 2. Target 2 — Unconditional New Class Theorems (All Digons Allowed)

### Theorem 2.1 (Unblocked Weighted-Surplus `M-Completion` Plain WLQK Lemma)
Let $D$ be any digraph (digons allowed) with weights $w \in \Delta(V)$. Suppose there exists a vertex $u \in V(D)$ such that:
1. $B(u) := N^-_D(u) \setminus N^{++}_D[u] = \emptyset$ (every in-neighbor of $u$ is 2-dominated by $u$),
2. $w(N^+_D[u]) \ge w(N^-_D(u) \setminus N^+_D(u))$, and
3. $D[M_D(u)]$ satisfies Plain WLQK $\ge 1/2$ (or $M_D(u) = \emptyset$).

Then $D$ has $Q \in \mathrm{M\text{-}Completion}(D)$ with $w(N^+_D[Q]) \ge 1/2$.

**Proof.** If $M_D(u) = \emptyset$, then $B(u) = \emptyset$ implies $\{u\} \in \mathrm{M\text{-}Completion}(D)$ and $w(N^+_D[u]) \ge w(N^-_D(u) \setminus N^+_D(u)) = 1 - w(N^+_D[u])$, so $w(N^+_D[u]) \ge 1/2$. Otherwise, let $Q_M \in \mathcal{Q}(D[M_D(u)])$ have $w(N^+_{M_D(u)}[Q_M]) \ge \frac{1}{2} w(M_D(u))$. Because $B(u) = \emptyset$, $Q := \{u\} \cup Q_M \in \mathrm{M\text{-}Completion}(D)$. Since $N^+_D[u]$ and $M_D(u)$ are disjoint,
$$w(N^+_D[Q]) \ge w(N^+_D[u]) + \frac{1}{2} w(M_D(u)) = w(N^+_D[u]) + \frac{1}{2}\Big(1 - w(N^+_D[u]) - w\big(N^-_D(u) \setminus N^+_D(u)\big)\Big) = \frac{1}{2} + \frac{1}{2}\Big(w(N^+_D[u]) - w\big(N^-_D(u) \setminus N^+_D(u)\big)\Big) \ge \frac{1}{2}. \quad\square$$

### Corollary 2.2 (Complete Closure of Locally-2-Dominated / $B \equiv \emptyset$ Digraphs in $\alpha(D) \le 2$ and in 2-KP)
For every digraph $D$ and $w \in \Delta(V)$, the skew-symmetric identity
$$\sum_{u \in V} w(u)\Big(w(N^+_D[u]) - w\big(N^-_D(u) \setminus N^+_D(u)\big)\Big) = \sum_{u \in V} w(u)^2 + \sum_{\text{digon } u \leftrightarrow v} 2 w(u) w(v) > 0$$
guarantees a vertex $u^*$ with $w(N^+_D[u^*]) > w(N^-_D(u^*) \setminus N^+_D(u^*))$. Therefore, **every digraph $D$ with $B(u) = \emptyset$ for all $u \in V(D)$** (e.g., every arc lies in a digon or a directed triangle $C_3$) whose non-neighborhoods $D[M_D(u)]$ satisfy Plain WLQK $\ge 1/2$ — in particular **all $B \equiv \emptyset$ digraphs with $\alpha(D) \le 2$** (since $D[M_D(u)]$ is semicomplete) and **all $B \equiv \emptyset$ 2-KP digraphs** (4-colorable, planar, 2-acyclic) — unconditionally satisfies **`M-Completion` Plain WLQK $> 1/2$**. (Verified constructively on 300/300 random $B \equiv \emptyset$ $\alpha \le 2$ digraphs.)

### Theorem 2.3 (Complete `M-Completion` Plain WLQK Closure for $\Delta^-(D) \le 1$ and $\Delta^+(D) \le 1$)
1. **$\Delta^-(D) \le 1$ ($\ge 2/3 > 1/2$):** Every connected component of a $\Delta^-(D) \le 1$ digraph (digons allowed) is either acyclic or a directed cycle $C_L$ ($L \ge 2$) with rooted out-trees. Acyclic and even-$L$ components are kernel-perfect (`M-Completion` WLQK = 1 by Lane 77 Thm 2.1). For an odd cycle $C_L$ ($L \ge 3$, $c_0 \to \dots \to c_{L-1} \to c_0$), for each $i \in \mathbb{Z}_L$, $D[M_D(c_i)]$ is acyclic and has a unique out-kernel $K_i$; since $c_{i-1}$ is 2-dominated by $c_i$ (if $L = 3$) or by $K_i$ via $c_{i-2} \in M_D(c_i)$ (if $L \ge 5$), $Q_i := \{c_i\} \cup K_i \in \mathrm{M\text{-}Completion}(D)$ covers all of $V(D) \setminus \{c_{i-1}\}$. Choosing $i^*$ minimizing $w(c_{i^*-1}) \le 1/L$ yields $w(N^+_D[Q_{i^*}]) \ge 1 - 1/L \ge 2/3$. Disjoint union closure (Lane 82 Thm 2.2) closes all $\Delta^-(D) \le 1$ digraphs.
2. **$\Delta^+(D) \le 1$ ($\ge 1/2$):** Every $\Delta^+(D) \le 1$ digraph is 3-colorable (hence 2-KP, so Plain WLQK $\ge 1/2$ holds for all induced subdigraphs). If $D$ has a source $u$, Lane 82 Theorem 2.1 immediately yields `M-Completion` Plain WLQK $\ge 1/2$. If $D$ is source-free, $\sum d^+ = \sum d^-$ forces $d^+(v) = d^-(v) = 1$ everywhere, so $D$ is a disjoint union of directed cycles ($\ge 2/3$).
(Verified on 150/150 $\Delta^- \le 1$ and 150/150 $\Delta^+ \le 1$ exact-`Fraction` LPs.)

### Theorem 2.4 (2-Vertex Heavy-Out-Star Reduction for $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$)
Let $D$ be an $\alpha(D) \le 2$ digraph (digons allowed) with weights $w \in \Delta(V)$. If there exists a non-edge $\{u, v\}$ with $w(u) + w(v) \ge w(N^+_D(\{u, v\}))$, then induction on $D' := D - N^+_D[\{u, v\}]$ unconditionally yields $Q \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge 1/2$.

**Proof.** If $D' = \emptyset$, $\{u, v\}$ is an out-kernel of $D$ ($w = 1$). Otherwise, let $Q' \in \mathcal{Q}(D')$ have $w(N^+_{D'}[Q']) \ge \frac{1}{2} w(D')$. Because $\alpha(D) \le 2$, every vertex of $D'$ is adjacent to $u$ or $v$, hence $V(D') \subseteq N^-_D(u) \cup N^-_D(v)$.
- If $Q'$ meets both $N^-_D(u)$ and $N^-_D(v)$, then $Q'$ 1-dominates $\{u, v\}$ and 2-dominates $N^+_D[\{u, v\}]$, so $Q' \in \mathcal{Q}(D)$ with $w(N^+_D[Q']) \ge \frac{1}{2}(1 - w(N^+_D[\{u, v\}])) + w(u) + w(v) = \frac{1}{2} + \frac{1}{2}(w(u) + w(v) - w(N^+_D(\{u, v\}))) \ge 1/2$.
- If $Q'$ meets $N^-_D(u)$ and misses $N^-_D(v)$ (symmetrically $v, u$), then $Q' \cup \{v\}$ is independent and 2-dominates $D$ (since $Q'$ 1-dominates $u$ and $v$ 1-dominates $N^+_D[v]$), with $w(N^+_D[Q' \cup \{v\}]) \ge \frac{1}{2} w(D') + w(u) + w(N^+_D[v]) \ge \frac{1}{2}$. $\square$
(Verified constructively on 300+ random $\alpha \le 2$ instances.)
