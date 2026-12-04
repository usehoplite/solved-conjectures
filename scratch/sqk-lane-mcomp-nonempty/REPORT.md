# Lane Report: `M-Completion(D) != empty`, Beyond-$n = 12$ `M-Completion` WLQK/FSQK, and $\alpha(D) \le 2$ Plain WLQK ($\ge 1/2$)

All theorems and counterexamples below are verified with exact integer / `Fraction` arithmetic in `scratch/sqk-lane-mcomp-nonempty/verify_all.py`. Zero tracked repository or Lean files were edited.

---

## Target 1 — `M-Completion(D) != empty` (Theorems, Sharp Obstructions, and Adversarial Sweeps)

Recall that for any finite loopless digraph $D = (V, A)$ (digons allowed), $M_D(u) := V \setminus N_D[u]$ ($N_D[u] = \{u\} \cup N^+_D(u) \cup N^-_D(u)$), $B(u) := N^-_D(u) \setminus N^{++}_D[u]$, and
$$\mathrm{M\text{-}Completion}(D) := \bigl\{ \{u\} \cup Q_M \in \mathcal{Q}(D) : u \in V,\; Q_M \in \mathcal{Q}(D[M_D(u)]) \bigr\}.$$

### Theorem 1.1 (Acyclic-Set & Unconditional Two-Vertex 1-Cover QK Lemma, incl. Digons)
Let $H$ be any finite loopless digraph (digons allowed), and let $T \subseteq V(H)$ be a subset such that $H[T]$ becomes acyclic after deleting at most one arc from each digon inside $H[T]$. In particular, this holds for **every 2-vertex set $T = \{x_1, x_2\}$** (whether non-adjacent, oriented, or a digon $x_1 \leftrightarrow x_2$) and **every acyclic subset $T$**. Then there exists a quasi-kernel $Q \in \mathcal{Q}(H)$ such that $T \subseteq N^+_H[Q]$.

**Proof.**
Let $F$ be a set of arcs inside $H[T]$ such that every $(u, v) \in F$ has its reverse $(v, u) \in A(H[T]) \setminus F$ and $H^- := H \setminus F$ has $H^-[T]$ acyclic. Deleting one direction of a digon never creates a new non-edge, so every independent set of $H^-$ is independent in $H$, and every 1- or 2-domination in $H^-$ persists in $H$; hence $\mathcal{Q}(H^-) \subseteq \mathcal{Q}(H)$ and $N^+_{H^-}[Q] \subseteq N^+_H[Q]$. Thus it suffices to prove the claim for $H^-$ by induction on $|T|$.
For $|T| = 0$, apply Chvátal–Lovász. For $|T| \ge 1$, let $x_k \in T$ be a sink of the acyclic subdigraph $H^-[T]$ (so $x_k$ has no out-arc to $T \setminus \{x_k\}$ in $H^-$). Then $T \setminus \{x_k\} \subseteq V(H' := H^- - N^+_{H^-}[x_k])$. By induction, $H'$ has a QK $Q'$ with $T \setminus \{x_k\} \subseteq N^+_{H'}[Q']$. Set $Q := Q'$ if $N^-_{H^-}(x_k) \cap Q' \neq \emptyset$, and $Q := Q' \cup \{x_k\}$ otherwise. Then $Q \in \mathcal{Q}(H^-)$ (standard Chvátal–Lovász lift), $T \setminus \{x_k\} \subseteq N^+_{H'}[Q'] \subseteq N^+_{H^-}[Q]$, and $x_k \in N^+_{H^-}[Q]$ in both cases. For any 2-vertex set $\{x_1, x_2\}$, if $x_1 \leftrightarrow x_2$ is a digon we take $F = \{(x_2, x_1)\}$, leaving $x_2 \not\to x_1$. $\blacksquare$

### Theorem 1.2 (Two-Blocker & Acyclic-Blocker `M-Completion` Lemma, incl. Digons)
Let $D$ be any finite loopless digraph (digons allowed) and $u \in V(D)$ be a vertex such that every $b \in B(u)$ admits an in-neighbor $x_b \in N^-_D(b) \cap M_D(u)$ for which $T := \{x_b : b \in B(u)\}$ is acyclic up to digon-pruning. In particular, this holds whenever **$|B(u)| \le 2$ and $\forall b \in B(u),\; N^-_D(b) \cap M_D(u) \neq \emptyset$**. Then $u$ yields a valid `M-Completion` QK $\{u\} \cup Q_M \in \mathrm{M\text{-}Completion}(D)$.

**Proof.** Apply Theorem 1.1 to $(D[M_D(u)], T)$ to obtain $Q_M \in \mathcal{Q}(D[M_D(u)])$ with $T \subseteq N^+_{D[M_D(u)]}[Q_M]$. Every $b \in B(u)$ has $x_b \in N^+_{D[M_D(u)]}[Q_M]$ and $x_b \to b$, so $b \in N^{++}_D[Q_M]$. Since $u$ 2-dominates $N^{++}_D[u]$ and $Q_M$ 2-dominates $M_D(u)$ and $B(u)$, $\{u\} \cup Q_M \in \mathrm{M\text{-}Completion}(D)$. $\blacksquare$

### Theorem 1.3 (Min-In-Degree Blocker Lemma, Unconditional $\delta^-(D) \le 2$, and Girth $\ge g$, $\delta^- \le g - 1$ Closure)
1. **Min-In-Degree Blocker Lemma:** In any finite loopless digraph $D$ (digons allowed), if $d^-(u) = \delta^-(D)$, then every $b \in B(u)$ satisfies $N^-_D(b) \cap M_D(u) \neq \emptyset$.
   *Proof:* Since $b \notin N^{++}_D[u]$ and $D$ is loopless, $N^-_D(b)$ is disjoint from $\{u\} \cup N^+_D(u) \cup \{b\}$. If $N^-_D(b) \cap M_D(u) = \emptyset$, then $N^-_D(b) \subseteq N^-_D(u) \setminus \{b\}$, giving $d^-(b) \le d^-(u) - 1 < \delta^-(D)$, a contradiction. $\blacksquare$
2. **Unconditional $\delta^-(D) \le 2$ Closure (incl. digons, all oriented planar digraphs, and all $|A| < 3n$ digraphs):** Every finite loopless digraph $D$ with $\delta^-(D) \le 2$ satisfies `M-Completion(D) != empty` via **every** minimum in-degree vertex $u$ (since $|B(u)| \le d^-(u) \le 2$ and Theorem 1.2 applies).
3. **Oriented Girth $\ge g$, $\delta^-(D) \le g - 1$ Closure:** Every oriented digraph $D$ with $\delta^-(D) < \mathrm{girth}(D)$ (in particular every triangle-free / girth $\ge 4$ oriented digraph with $\delta^-(D) \le 3$) satisfies `M-Completion(D) != empty` via **every** minimum in-degree vertex $u$ (since $|T| \le |B(u)| \le g - 1$ forces $D[T]$ to be acyclic).

### Sharp Obstructions to Deterministic Seed Rules
- **`G10_alpha2_delta3` ($n = 10$, ori, $\alpha = 2$, $\delta^- = 3$) & `G11_alpha2_SC_delta3` ($n = 11$, ori, SC, $\alpha = 2$, $\delta^- = 3$):** Sharp against $\delta^- \le 2$. Here $B(0) = C_3$ and $M(0) = C_3[T_2, T_2, T_2]$; $u = 0$ has $d^-(0) = \delta^-(D) = 3$ and **0/3** valid `M-Completions`.
- **`G11_gen_delta3` ($n = 11$, ori, $\delta^- = 3$):** `adj = [512, 461, 1081, 1200, 867, 834, 140, 1072, 204, 1352, 322]`. $u = 0$ has $d^-(0) = \delta^-(D) = 3$, $B(0) = \{1, 2, 4\}$ ($C_3$), and **0/3** valid `M-Completions`.
- **`G9_minB_fail` ($n = 9$, ori, SC):** `adj = [352, 37, 65, 128, 6, 328, 152, 22, 216]`. Refutes `ANY argmin |B(u)|`: the unique minimizer $u = 2$ ($|B(2)| = 1$, $d^-(2) = 3 > 2 = \delta^-(D)$) has a total blocker $1 \in B(2)$ with $N^-(1) \cap M(2) = \emptyset$ and **0** valid `M-Completions`.
- **`G8_kf_maxdp_ori` & `G8_kf_maxdp_dig` ($n = 8$, king-free, $\alpha = 2$):** `adj = [198, 4, 144, 17, 2, 23, 140, 24]` (ori) and `[170, 41, 11, 161, 195, 209, 130, 65]` (dig). Refutes `argmax d^+(u)` even on king-free $\alpha(D) \le 2$ digraphs.

### Theorem 1.4 (2-KP Non-Empty-$K_1'$ `M-Completion` Inclusion, incl. Digons)
Let $D$ be a 2-KP digraph ($V = A_1 \sqcup A_2$ with $D[A_1], D[A_2]$ OKP), let $K_1$ be an out-kernel of $D[A_1]$, $K_2$ be an out-kernel of $D[A_2 \setminus N^+_D[K_1]]$, and $K_1' := \{x \in K_1 : N^-_D(x) \cap K_2 = \emptyset\}$. If $K_1' \neq \emptyset$, then $Q := K_2 \cup K_1' \in \mathrm{M\text{-}Completion}(D)$ via **every** seed $u \in K_1'$.

**Proof.** Fix $u \in K_1'$. Since $Q$ is independent, $Q \setminus \{u\} \subseteq M_D(u)$. Let $v \in M_D(u)$. If $v \in (A_2 \setminus N^+_D[K_1]) \cap M_D(u)$, then $K_2 \subseteq Q \setminus \{u\}$ 1-dominates $v$ inside $M_D(u)$. Otherwise $v \in N^+_D[K_1] \cap M_D(u)$: if $v \in K_1'$, $v \in Q \setminus \{u\}$; if $v \in K_1 \setminus K_1'$, some $y \in K_2 \subseteq Q \setminus \{u\}$ has $y \to v$; if $v \notin K_1$, some $x \in K_1$ has $x \to v$, and $x \neq u$ (since $v \in M_D(u)$) and $x \in M_D(u)$ (since $K_1$ is independent), so either $x \in K_1' \setminus \{u\} \subseteq Q \setminus \{u\}$ (dist 1 in $M_D(u)$) or $\exists y \in K_2 \subseteq Q \setminus \{u\}$ with $y \to x \to v$ inside $M_D(u)$ (dist 2). $\blacksquare$
*(Covers 97.4% of random 2-KP digraphs directly; on 50,000 2-acyclic trials, 22/50,000 had $K_1' = \tilde{K}_2' = \emptyset$ and neither $K_2$ nor $\tilde{K}_1$ in `M-Completion`, though `M-Completion(D)` remained non-empty.)*

### Large-Scale Adversarial Search for `M-Completion(D) = empty` (0 Empty Instances Found)
Across **~4.8M new adversarial evaluations** (on top of Lane 77's 2.1M + 59k circulants):
- **Cayley digraphs ($n = 13..27$, 20 groups: $\mathbb{Z}_n$, $\mathbb{Z}_a \times \mathbb{Z}_b$, $\mathbb{Z}_3^3$, $D_7..D_{10}$, $\mathbb{Z}_7 \rtimes \mathbb{Z}_3$, $S_4$; ori & dig):** ~1.1M evals $\to$ **0 empty** (`search_cayley_mcomp.cpp`).
- **$\mathbb{Z}_3$- and $\mathbb{Z}_5$-equivariant multi-orbit digraphs ($n = 9..25$; ori & dig):** 1.2M evals $\to$ **0 empty** (`search_equivariant_mcomp.cpp`).
- **Smooth-energy general & king-free ($\forall u, B(u) \neq \emptyset$, $\delta^- \ge 2$) SA ($n = 8..20$; $\alpha \le 2$ & general; ori & dig):** ~2.5M evals $\to$ **0 empty** (king-free `min_valid_seeds >= 5`, `sa_mcomp_empty.cpp`, `sa_mcomp_noking.cpp`).
- **`ANY argmin d-(u)` adversarial SA ($n = 7..12$; ori & dig):** **0 failures** (`attack_seed_rules.cpp`).

---

## Target 2 — Beyond-$n = 12$ `M-Completion` WLQK/FSQK & $\alpha(D) \le 2$ Plain WLQK ($\ge 1/2$)

### Beyond-$n = 12$ MWU-LP SA Sweeps (`attack_mcomp_wlqk_fsqk_n13_16.cpp`)
- **`M-Completion` Plain WLQK ($\ge 1/2$, $n = 13..16$, ori & dig, 96,096 SA evals):** **0 CEs**, **0 empty**, `min_WLQK = 0.5990` (ori $n=13$), `0.6033` ($n=14$), `0.6206` ($n=15$), `0.6228` ($n=16$); digons `min >= 0.6185`.
- **All-$V$ Minimal $D$-Pruned `M-Completion` FSQK ($\le 1/2$, source-free, $n = 13..16$, ori & dig, 95,058 SA evals):** **0 CEs**, `max_FSQK = 0.4876` (ori $n=13$), `0.4816` ($n=14$), `0.4695` ($n=15$), `0.4671` ($n=16$); digons `max <= 0.4719`.

### Theorem 1.5 (Blocker-Graph Short-Cycle Impossibility & Subcase 2B $B_0$-Empty Weighted-King Closure)
1. **Blocker-Graph Short-Cycle Impossibility (all finite loopless digraphs):** In the blocker graph ($u \to b$ iff $b \in B(u)$), there are **no 2-cycles** ($u_2 \to u_1$ and $u_1 \not\to u_2$ is asymmetric) and **no 3-cycles** ($u_3 \to u_2 \to u_1$ puts $u_1 \in N^{++}_D[u_3]$, contradicting $u_1 \in B(u_3)$), and any 4-cycle must be an induced $C_4$ in $D$.
2. **$\alpha(D) \le 2$ Subcase 2B $B_0$-Empty Weighted-King Closure:** In Subcase 2B ($|A_0| \ge 3$, no 1-dominator), whenever $B_0 := B \setminus N^{++}_D[z] = \emptyset$ and $w(A_0) \le 2w(A) - 1 + 2w(N^+_D[z] \cap Z)$, letting $a^*$ be the weighted king of the semicomplete digraph $D[A_0]$ gives $\{z, a^*\} \in \mathcal{Q}(D)$ with $w(N^+_D[\{z, a^*\}]) \ge w(A \setminus A_0) + \frac{1}{2} w(A_0) + w(N^+_D[z] \cap Z) \ge 1/2$ (verified on 150/150 exact-`Fraction` $|A_0|=3$ $C_3$ instances).
3. **Survival & Refutation Diagnostics on $\alpha(D) \le 2$:**
   - **`Canonical S_u` (`{u, wking(M(u))}`):** **0 / 48,000** failures (including **0 / 381** hard Subcase 2B $|A_0| \ge 3$ no-1-dominator instances), and **0** cycles in its weighted/unweighted blocker graph across 48k random + SA trials (even forcing 4-cycles/5-cycles reached only `2/4` and `3/5`).
   - **Universal CL-lift on $R(u) = V \setminus N^+_D[u]$:** `u_min_out = argmin (w(N^+(u)) - w(u))` is **refuted** at $n = 5$ (`min = 0.4958`, 81 fails at $n = 10$), while `ANY u` had **0 / 60,000** failures (`min = 0.5585`).
