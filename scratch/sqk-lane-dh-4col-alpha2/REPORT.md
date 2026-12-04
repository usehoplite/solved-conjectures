# Lane 34 Report: 4-Colorable Color-Class Reverse-Lifting Refutation & Blocked $\alpha(D) \le 2$ / Co-Bipartite Handshaking

## Executive Summary

We investigated the two sharpest Deterministic/Fractional Handshaking (DH/FH) proof targets from Lane 33 (`sc_c6d0766ea43780cb2c730a1e7f49da7a3eb422949d843d94466420c2cb482e8f`):

1. **Target 1 (4-Colorable Color-Class Reverse-Lifting & 6-Pair / $\mathcal{F}_{12}$ Lifts — REFUTED):**
   - We **refuted** Lane 33's `min_good_colors >= 2/4` invariant AND `min_good_colors >= 1/4` AND **universal flex-$A$ Color-Class Reverse-Lifting** (over *all* DH assignments on $D[R_c]$, not just Theorem 3's choice):
     - **8-vertex witness `D8_rl`** (4-colorable, source-free, oriented, $|Q(D)| = 11$): for colors $c = 0, 1, 2$, **0 out of ALL** DH assignments on $D[R_c]$ extend to $D$ (`0/8`, `0/8`, `0/1`); only color $c = 3$ extends (`1/1`).
     - **16-vertex witness `D16_rl`** (2 copies of `D8_rl` with colors $0 \leftrightarrow 3$ swapped in copy 2): **0/4 color classes** have *any* extendable DH assignment on $D[R_c]$.
     - **16-vertex weakly connected witness `D16_conn`** (`D16_rl` plus the single cross-arc $6 \to 13$, $|Q| = 124$): **0/4 color classes** extend under Theorem 3 Color-Class Reverse-Lifting.
   - We also **refuted** both **6-bipartite-pair 2-step lifts** (`65/465` DH failures at $n=10$, `70/463` at $n=12$, `16/99` at $n=14$) and **$\mathcal{F}_{12}$** (the union of all 4 color classes' Theorem 3 lifts: `20/400` DH & FH failures at $n=8$ with exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{F}_{12}) = 0$).
   - Across **44,930+** adversarial 4-colorable digraphs ($n = 8..16$, densities $30\%$–$90\%$), **full-$\mathcal{Q}(D)$ DH still had 0 failures**; proving universal 4-colorable DH requires a mechanism beyond single-color RL and static bipartite-pair lifts.

2. **Target 2 (Co-Bipartite & Blocked $\alpha(D) \le 2$ Digraphs — 3 Unconditional Theorems + 3 Sub-Conjecture Refutations + 1,173/1,173 Exact Theorem 5 Extension Passes):**
   - **Theorem 1 (Semicomplete Bipartisan King Support):** In *any* finite loopless semicomplete digraph $H$ (including digons), every optimal strategy $\pi_H \in \Delta(V(H))$ of the skew-symmetric game $M(a,b) = \mathbf{1}[a \to b] - \mathbf{1}[b \to a]$ is **automatically supported purely on kings of $H$** ($\mathrm{supp}(\pi_H) \subseteq \mathrm{Kings}(H)$) and covers every vertex with probability $\ge \frac{1}{2}$ (eliminating king-projection from Lane 30 Theorem 5).
   - **Theorem 2 (Co-Bipartite Same-Side Blocker Handshaking):** In *any* co-bipartite digraph $D = (S_1 \sqcup S_2, A)$, for any $x \in S_i$, any unblocked same-side blocker $w \in B(x) \cap S_i$, and any unblocked out-neighbor $z \in N^+_D(x)$, $\Pr_{\mu_w}[z \in N^+_D[Q]] + \Pr_{\mu_z}[x \in N^+_D[Q]] \ge 1$ unconditionally.
   - **Theorem 3 (Single-Blocker Partial Replacement Bound):** In *any* in-domination-free $\alpha(D) \le 2$ digraph, for a vertex $x$ with a single unblocked blocker $B(x) = \{w\}$, replacing the non-$M_1$ support of $\pi_{D[M(x)]}$ by $\mu_w$ yields $\mu_x \in \Delta(\mathcal{Q}_1(x))$ achieving $\ge \frac{1}{2}$ on $M_0 = M(x) \cap N^-_D(w)$ and on $(M(x) \setminus M_0) \cap N^+_D(w)$, and $1$ on $N^+_D[x] \cap N^+_D(w)$.
   - **Refuted 3 stronger sub-conjectures:** (a) Single-blocker $K_w$-only half-coverage on $M(x)$ (exact $\max t = \frac{2}{5} < \frac{1}{2}$ on an explicit 8-vertex co-bipartite witness, where Theorem 5 Extension still achieves exact $\mathrm{val} = \frac{13}{8}$); (b) Skew-symmetric game safe-support (`4/167` on co-bip $(4,4)$, `9/211` on $(5,5)$, `5/178` on $C_5$-blowup); (c) Co-bipartite king-intersecting QK subfamily (`7/86` FH failures).
   - **Exact `Fraction` Simplex checks:** **Theorem 5 Extension** passed **1,173/1,173** blocked $\alpha(D) \le 2$ digraphs (`242` random co-bip, `782` SA co-bip, `149` non-co-bip $C_5$-blowups, plus `H10_sym` $\mathrm{val} = 5/3$ and `H10_indom_free` $\mathrm{val} = 1$) with **0 failures**; the restricted blocker-or-self family $\mathcal{C}_x = \{Q \in \mathcal{Q}(D) : x \in Q \text{ or } Q \cap B(x) \neq \emptyset\}$ passed **360/360** with **0 failures**.

3. **Target 3 (Dissection of `min_sols = 1` 1-Kernel-Free Oriented DH Instances):**
   - Reconstructed explicit `min_sols = 1` 1-kernel-free oriented digraphs on $n = 8$ ($|Q| = 7$) and $n = 9$ ($|Q| = 8$). In both instances, the unique DH assignment satisfies **1-out-coveredness ($N^+_D[v] \subseteq N^+_D[Q_v]$) for every vertex $v$**.

---

## Proofs of Unconditional Theorems

### Theorem 1 (Semicomplete Bipartisan King Support)
Let $H = (V_H, A_H)$ be a finite loopless semicomplete digraph (digons allowed) and let $M(a,b) = \mathbf{1}[a \to b] - \mathbf{1}[b \to a]$. Since $M^T = -M$, the zero-sum game has value $0$ and admits an optimal strategy $\pi \in \Delta(V_H)$ with $\sum_{a \in V_H} \pi(a) M(a,b) \ge 0$ for all $b \in V_H$.

1. **Half-coverage:** For all $a \neq b$, semicompleteness gives $\mathbf{1}[a \to b] + \mathbf{1}[b \to a] \ge 1$, so $\mathbf{1}[b \in N^+_H[a]] = \frac{1}{2}(M(a,b) + \mathbf{1}[a \to b] + \mathbf{1}[b \to a]) \ge \frac{1}{2}(1 + M(a,b))$ (and for $a = b$, $1 > \frac{1}{2}(1 + 0)$). Summing against $\pi$ yields $\Pr_{a \sim \pi}[b \in N^+_H[a]] \ge \frac{1}{2}$ for all $b \in V_H$.
2. **King support:** Suppose $u \in \mathrm{supp}(\pi)$ is not a king of $H$, and choose $v \in V_H \setminus N^{++}_H[u]$. Then $v \to u$ and $u \not\to v$, so $M(u, v) = -1 < 0 = M(u, u)$. For any $a \in V_H$, if $a \to v$ then $u \not\to a$ (else $u \to a \to v$, contradicting $v \notin N^{++}_H[u]$), so by semicompleteness $a \to u$ (and $u \not\to a$), giving $M(a, u) = +1 \ge M(a, v)$. If $a \not\to v$ and $a \neq v$, then $M(a, v) = -1 \le M(a, u)$, and for $a = v$, $M(v, v) = 0 < +1 = M(v, u)$. Thus $M(a, v) \le M(a, u)$ for all $a \in V_H$ with strict inequality at $a = u$. Since $\pi(u) > 0$ and complementary slackness gives $\sum_a \pi(a) M(a, u) = 0$ (as $\sum_b \pi(b) \sum_a \pi(a) M(a, b) = 0$ and every inner sum is $\ge 0$), we obtain $\sum_a \pi(a) M(a, v) < 0$, contradicting optimality of $\pi$. $\square$

### Theorem 2 (Co-Bipartite Same-Side Blocker Handshaking)
Let $D = (S_1 \sqcup S_2, A)$ be a co-bipartite digraph, $x \in S_i$, $w \in B(x) \cap S_i$ unblocked, and $z \in N^+_D(x)$ unblocked, with $\mu_w, \mu_z$ given by Theorem 5 (via Theorem 1).
- **Case 1 ($z \in S_i$):** Since $w \in B(x) = N^-_D(x) \setminus N^{++}_D[x]$ and $x \to z$, we have $z \not\to w$. As $w, z \in S_i$ and $D[S_i]$ is semicomplete, $w \to z$, so $\Pr_{\mu_w}[z \in N^+_D[Q]] = 1$.
- **Case 2 ($z \in S_{3-i}$):** If $w \to z$, then $\Pr_{\mu_w}[z \in N^+_D[Q]] = 1$. Otherwise, since $z \not\to w$, $w$ and $z$ are non-adjacent ($w \in M(z)$ and $z \in M(w)$). Thus $\Pr_{\mu_w}[z \in N^+_D[Q]] \ge \frac{1}{2}$. In the semicomplete digraph $H = D[M(z)] \subseteq S_i$, let $T = M(z) \cap N^-_D(x)$ (which contains $w$). Every $v \in M(z) \setminus T \subseteq S_i$ satisfies $x \to v$ (by semicompleteness of $S_i$), hence $v \not\to w$ (as $w \in B(x)$), so $w \to v$ and $M_H(v, w) = -1$. By optimality of $\pi_H$,
  $0 \le \sum_{a \in M(z)} \pi_H(a) M_H(a, w) \le \pi_H(T) - (1 - \pi_H(T)) = 2\pi_H(T) - 1$,
  so $\pi_H(T) \ge \frac{1}{2}$. By Theorem 1, $\mu_z$ pushes $\pi_H$ forward via $k \mapsto \{z, k\} \in \mathcal{Q}(D)$, and every $k \in T$ satisfies $k \to x$, so $\Pr_{\mu_z}[x \in N^+_D[Q]] \ge \pi_H(T) \ge \frac{1}{2}$. Hence $\Pr_{\mu_w}[z] + \Pr_{\mu_z}[x] \ge \frac{1}{2} + \frac{1}{2} = 1$. $\square$

### Theorem 3 (Single-Blocker Partial Replacement Bound)
Let $D$ be an in-domination-free $\alpha(D) \le 2$ digraph, and let $x \in V$ have a single unblocked blocker $B(x) = \{w\}$. By Lane 33 Theorem 3, $M_0 := M(x) \cap N^-_D(w) \neq \emptyset$. Set $M_1 := N^-_{D[M(x)]}[M_0]$ and let $\pi_H$ be an optimal skew-symmetric strategy on $H = D[M(x)]$. By Theorem 1, every $k \in S_{\text{good}} := \mathrm{supp}(\pi_H) \cap M_1$ is a king of $H$ reaching $w$ in $\le 2$ steps, so $\{x, k\} \in \mathcal{Q}(D)$. Setting $\mu_x := \sum_{k \in S_{\text{good}}} \pi_H(k) \delta_{\{x, k\}} + \pi_H(S_{\text{bad}}) \mu_w \in \Delta(\mathcal{Q}_1(x))$ (where $S_{\text{bad}} = \mathrm{supp}(\pi_H) \setminus M_1$):
- For $y \in M_0$, no $k \in S_{\text{bad}}$ can satisfy $k \to y$ (else $k \in M_1$), so $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge \Pr_{\pi_H}[y \in N^+_H[k]] \ge \frac{1}{2}$.
- For $y \in (M(x) \setminus M_0) \cap N^+_D(w)$, $\Pr_{\mu_w}[y \in N^+_D[Q]] = 1$, so replacing $S_{\text{bad}}$ by $\mu_w$ only increases coverage: $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge \frac{1}{2}$.
- For $y \in N^+_D[x] \cap N^+_D(w)$, both $\{x, k\}$ and $\mu_w$ cover $y$ with probability $1$. $\square$

---

## Verification & Reproducibility
All theorems, exact refutations, and witnesses pass exact `Fraction` verification in `scratch/sqk-lane-dh-4col-alpha2/verify_all.py`.
