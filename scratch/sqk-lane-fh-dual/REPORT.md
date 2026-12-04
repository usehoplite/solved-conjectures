# Dual-LP Characterization of Fractional Handshaking (FH) & Quadratic LQK

All scripts, proofs, and exact `Fraction` verifiers live in `scratch/sqk-lane-fh-dual/`. No Lean files were modified.

## Executive Summary

1. **Theorem 1 (Exact Dual-LP Characterization of Fractional Handshaking):** Proved and verified via exact `Fraction` Primal = Dual Strong Duality (`exact_dual_lp.py`, `verify_all.py`).
2. **Theorem 2 (Unblocked WLQK-Hereditary $\implies$ FH & Quadratic LQK):** 3-line Dual-LP proof establishing unconditional FH ($\mathrm{val}_{\mathrm{FH}}(D) \ge 1$) and Quadratic LQK for:
   - **ALL unblocked 4-colorable & 2-kernel-perfect digraphs** (combining Source-IS peeling with KLS Theorem 10 Plain WLQK on $D[M(x)]$),
   - **ALL unblocked $\alpha(D) \le 2$ digraphs** (3-line proof eliminating king-projection),
   - **ALL unblocked Local-KP digraphs** ($D[M(x)]$ kernel-perfect for all $x$).
3. **Theorem 3 (Self-Sufficiency, King-Unblocked $\alpha(D) \le 2$, and Universal Star-Weight Bound):**
   - Strictly extends unblocked $\alpha(D) \le 2$ to **all King-Unblocked $\alpha(D) \le 2$ digraphs** (where every king of $D[M(x)]$ 2-dominates $B(x)$), unconditionally covering **all-blocked** digraphs such as $C_4$, $C_5$, and blocked $C_4$-blowups.
   - Proves the **Universal Star-Weight Dual-LP Bound** for every finite loopless digraph $D$: every star weight matrix $W$ centered at $x_0$ satisfies $\sum_x S(x) \ge \frac{1}{2}\sum_{x\neq y} W_{xy} + S(x_0)$ unconditionally via Universal Pair 1-Domination.
4. **Theorem 4 (Co-Bipartite Opposite-Side Blocker Exact Deficit Formula & Zero-Bad-Set Closure):** For co-bipartite $D = (S_1 \sqcup S_2, A)$, $x \in S_i$, unblocked opposite-side blocker $w \in B(x) \cap S_{3-i}$, and unblocked $z \in N^+_D(x) \cap M(w)$,
   $$\Pr_{\mu_w}[z \in N^+_D[Q]] + \Pr_{\mu_z}[x \in N^+_D[Q]] \;\ge\; 1 - \pi_{M(z)}\bigl(B_{\mathrm{bad}}(x,w,z)\bigr),$$
   where $B_{\mathrm{bad}}(x,w,z) = M(x) \cap M(z) \cap N^-_D(w) \subseteq S_{3-i}$. Whenever $B_{\mathrm{bad}} = \emptyset$ (72/80 exact checked triples), opposite-side blocker handshaking holds unconditionally ($\ge 1$); when $B_{\mathrm{bad}} \neq \emptyset$ and $|B(x)|=1$, every $u \in B_{\mathrm{bad}}$ 1-dominates $B(x)$ from $M(x)$.
5. **Exact `Fraction` Obstruction Analysis & Large-Scale SA Stress-Tests:**
   - Explicit 10-vertex co-bipartite witness `H10_built` ($4$ vertices outside $\bigcup \mathcal{Q}(D)$, $3$ opposite-side blockers $B(0)=\{4,5,6\}$, failing 1-out-coveredness with exact local self-sufficiency $t(0) = 2/3 < 1$) still achieves exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) = \mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x) = \mathrm{val}_{\mathrm{FH}}(\mathcal{F}_1^M) = 1$ via blocker-transfer surplus at $y_i \in N^+(0)$ ($2/3 + 1 = 5/3 \ge 1$).
   - **$\mathcal{C}_x = \{Q \in \mathcal{Q}(D) : x \in Q \text{ or } Q \cap B(x) \neq \emptyset\}$:** **0 empty families** and **0 FH failures** (`min_cx_ub = 1.0000`) across **24,314+ SA evaluations** (general $n=6..12$, co-bipartite $n=8,10$, 4-colorable $n=8,10$), **4,600 random trials** (incl. $C_5$-blowups $n=10$), and **107,207+ targeted empty-$\mathcal{C}_x$ checks** (`min_x |C_x| >= 1`).
   - **$\mathcal{F}_1^M(D)$:** **0 empty families** and **0 FH failures** across **13,802 SA evaluations** (general $n=6..10$) + **800 random trials** + **60 exact `Fraction` checks**.
   - **In-Domination-Free Self-Sufficiency:** **0 failures** (`min_t = 1.0000`) across **16,257** source-free in-domination-free SA evaluations (4-colorable $n=8..12$, co-bipartite $n=8,10$, general $n=8,9$) and **6,200** single-blocker ($|B(x)|=1$) in-domination-free co-bipartite checks.

---

## Unconditional Proofs

### Theorem 1 (Exact Dual-LP Characterization of Fractional Handshaking)
Let $D = (V, A)$ be a finite loopless digraph and $\mathcal{Q}_1(x) = \{Q \in \mathcal{Q}(D) : x \in N^+_D[Q]\}$ (always nonempty by Universal Pair 1-Domination). The Fractional Handshaking value $\mathrm{val}_{\mathrm{FH}}(D)$ is the maximum $t \in \mathbb{R}$ such that there exist $\mu_x \in \Delta(\mathcal{Q}_1(x))$ ($x \in V$) satisfying
$$\Pr_{Q \sim \mu_x}[y \in N^+_D[Q]] + \Pr_{Q \sim \mu_y}[x \in N^+_D[Q]] \;\ge\; t \qquad \forall \{x, y\} \in \binom{V}{2}.$$

**Proof.** Assign dual variables $\lambda_x \in \mathbb{R}$ to $\sum_{Q \in \mathcal{Q}_1(x)} \mu_x(Q) = 1$ and $w_{\{x,y\}} \ge 0$ to each pair constraint. The dual LP minimizes $\sum_{x \in V} \lambda_x$ subject to $\sum_{\{x,y\}} w_{\{x,y\}} = 1$ and $\lambda_x \ge \sum_{y \neq x} w_{\{x,y\}} \mathbf{1}[y \in N^+_D[Q]]$ for all $x \in V$ and $Q \in \mathcal{Q}_1(x)$. Setting $W_{xy} = W_{yx} = w_{\{x,y\}}$ ($W_{xx} = 0$) and eliminating $\lambda_x = \max_{Q \in \mathcal{Q}_1(x)} W(x, N^+_D[Q])$ (where $W(x, S) := \sum_{y \in S \setminus \{x\}} W_{xy}$), LP Strong Duality yields:
$$\mathrm{val}_{\mathrm{FH}}(D) = \min_{\substack{W_{xy}=W_{yx}\ge 0,\; W_{xx}=0 \\ \frac{1}{2}\sum_{x\neq y} W_{xy} = 1}} \sum_{x \in V} \max_{Q \in \mathcal{Q}_1(x)} W\bigl(x,\, N^+_D[Q]\bigr).$$
By positive homogeneity, $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$ iff $\sum_x \max_{Q \in \mathcal{Q}_1(x)} W(x, N^+_D[Q]) \ge \frac{1}{2}\sum_{x \neq y} W_{xy}$ for all symmetric $W \ge 0$ with zero diagonal. When $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$, taking $\mu = \sum_x f(x)\mu_x$ for any $f \in \Delta(V)$ gives $\mathbb{E}_\mu[f(N^+_D[Q])] \ge \sum_x f(x)^2 + \sum_{\{x,y\}} f(x)f(y) = \frac{1}{2} + \frac{1}{2}\sum_x f(x)^2$ (Quadratic LQK). $\square$

---

### Theorem 2 (Unblocked WLQK-Hereditary $\implies$ FH & Quadratic LQK)
Let $D = (V, A)$ be a finite loopless digraph such that for every $x \in V$:
1. $x$ is **unblocked**: $B(x) := N^-_D(x) \setminus N^{++}_D[x] = \emptyset$; and
2. $D[M(x)]$ satisfies Plain Weighted LQK ($\forall c: M(x) \to \mathbb{R}_{\ge 0}$, $\exists Q' \in \mathcal{Q}(D[M(x)])$ with $c(N^+_{M(x)}[Q']) \ge \frac{1}{2} c(M(x))$).

Then $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$ and $D$ satisfies Quadratic LQK.

**Proof.** Let $W_{xy} = W_{yx} \ge 0$ ($W_{xx} = 0$). For each $x \in V$, apply Plain WLQK to $D[M(x)]$ with $c_x(y) := W_{xy}$ to obtain $Q'_x \in \mathcal{Q}(D[M(x)])$ with $W(x, N^+_{M(x)}[Q'_x]) \ge \frac{1}{2} W(x, M(x))$. Set $Q_x := \{x\} \cup Q'_x$. Since $Q'_x \subseteq M(x)$, $Q_x$ is independent; since $B(x) = \emptyset$, $V = N^{++}_D[x] \cup M(x) \subseteq N^{++}_D[Q_x]$, so $Q_x \in \mathcal{Q}_1(x)$. Because $N^+_D(x)$ and $M(x)$ are disjoint:
$$\max_{Q \in \mathcal{Q}_1(x)} W(x, N^+_D[Q]) \;\ge\; W(x, N^+_D[Q_x]) \;\ge\; W(x, N^+_D(x)) + \frac{1}{2} W(x, M(x)) =: T(x).$$
Summing over $x \in V$:
$$\sum_{x \in V} T(x) = \sum_{\text{single arc } \{x,y\}} W_{xy} + 2 \sum_{\text{digon } \{x,y\}} W_{xy} + \sum_{\text{nonadj } \{x,y\}} W_{xy} \;\ge\; \frac{1}{2} \sum_{x \neq y} W_{xy}.$$
By Theorem 1, $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$. $\square$

**Lemma (Source-IS Peeling for Plain WLQK):** If a hereditary class $\mathcal{H}$ satisfies Plain WLQK on all source-free digraphs, then $\mathcal{H}$ satisfies Plain WLQK on *all* digraphs (including those with sources).
*Proof:* Induct on $|V|$. If $D$ has a nonempty set $S_0$ of sources, $S_0$ is independent. Let $R = V \setminus N^+_D[S_0]$; by induction $D[R] \in \mathcal{H}$ has $Q_R \in \mathcal{Q}(D[R])$ covering $\ge \frac{1}{2} c(R)$. Since $S_0$ has no in-neighbors, $Q = S_0 \cup Q_R$ is independent, 2-dominates $N^+_D[S_0] \cup R = V$, and covers $100\%$ of $N^+_D[S_0]$ plus $\ge 50\%$ of $R$, hence $\ge \frac{1}{2} c(V)$. $\square$

**Corollaries of Theorem 2:**
- **Corollary 2A (Unblocked 4-Colorable & 2-Kernel-Perfect Digraphs):** Since every 2-KP digraph is hereditary and satisfies Plain WLQK on source-free instances (KLS 2022 Thm 10 + private-sink blow-up, Lane 24/35), the Source-IS Peeling Lemma gives Plain WLQK on every induced $D[M(x)]$, so **every unblocked 2-KP (hence every unblocked 4-colorable) digraph satisfies FH and Quadratic LQK**.
- **Corollary 2B (Unblocked $\alpha(D) \le 2$ Digraphs):** $D[M(x)]$ is semicomplete, hence satisfies Plain WLQK via the skew-symmetric game (3-line proof without king-projection).
- **Corollary 2C (Unblocked Local-KP Digraphs):** Every $D[M(x)]$ has a 1-kernel covering $100\%$ of $M(x)$.

---

### Theorem 3 (Self-Sufficiency, King-Unblocked $\alpha(D) \le 2$, and Star-Weight Bound)
1. **Self-Sufficiency Criterion:** Call $x \in V$ *self-sufficient* ($t(x) \ge 1$) if $\exists \mu_x \in \Delta(\mathcal{Q}_1(x))$ with $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge 1$ for $y \in N^+_D(x)$ and $\ge \frac{1}{2}$ for $y \in M(x)$ (equivalently $S(x) \ge T(x)$ for all $W$). If every $x \in V$ is self-sufficient, then $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$.
2. **Corollary 3A (King-Unblocked $\alpha(D) \le 2$):** In any $\alpha(D) \le 2$ digraph $D$, if for every $x \in V$, every king $k \in K(D[M(x)])$ 2-dominates $B(x)$ (so $\{x, k\} \in \mathcal{Q}(D)$), then by Semicomplete Bipartisan King Support (Lane 36 Thm 1) every $x$ is self-sufficient, so $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$ and Quadratic LQK holds. This strictly generalizes unblocked $\alpha(D) \le 2$ and covers all-blocked digraphs ($C_4$, $C_5$, and blocked $C_4$-blowups).
3. **Corollary 3B (Universal Star-Weight Dual-LP Bound):** For *every* finite loopless digraph $D$ and every star weight matrix $W$ centered at $x_0$ ($W_{uv} = 0$ unless $x_0 \in \{u, v\}$), Universal Pair 1-Domination gives for each $y \neq x_0$ some $Q_y \in \mathcal{Q}(D)$ with $\{x_0, y\} \subseteq N^+_D[Q_y]$, so $S(y) = W_{x_0 y}$ and $\sum_{x \in V} S(x) = S(x_0) + \sum_{y \neq x_0} W_{x_0 y} \ge \frac{1}{2}\sum_{u \neq v} W_{uv}$.

---

### Theorem 4 (Co-Bipartite Opposite-Side Blocker Exact Deficit Formula)
Let $D = (S_1 \sqcup S_2, A)$ be co-bipartite, $x \in S_i$, $w \in B(x) \cap S_{3-i}$ be an unblocked opposite-side blocker, and $z \in N^+_D(x)$ be unblocked.
- If $w \to z$, then $\Pr_{\mu_w}[z \in N^+_D[Q]] = 1$.
- Otherwise $z \in M(w)$ (since $w \notin N^{++}_D[x] \implies z \not\to w$), and since $S_{3-i}$ is semicomplete we must have $z \in S_i$ and $w \in M(z) \subseteq S_{3-i}$. Let $B_{\mathrm{bad}}(x,w,z) := M(x) \cap M(z) \cap N^-_D(w) \subseteq S_{3-i}$.
  For every $u \in N^-_{M(z)}[w]$: if $u = w$ then $u \to x$; if $u \to w$ then $x \not\to u$ (as $w \notin N^{++}_D[x]$), so either $u \to x$ or $u \in M(x)$ (i.e. $u \in B_{\mathrm{bad}}$). Hence
  $$\Pr_{\mu_z}[x \in N^+_D[Q]] \;\ge\; \Pr_{u \sim \pi_{M(z)}}[u \in N^-_{M(z)}[w]] - \pi_{M(z)}(B_{\mathrm{bad}}) \;\ge\; \frac{1}{2} - \pi_{M(z)}(B_{\mathrm{bad}}).$$
  Since $\Pr_{\mu_w}[z \in N^+_D[Q]] \ge \frac{1}{2}$ (as $z \in M(w)$), summing gives:
  $$\Pr_{\mu_w}[z \in N^+_D[Q]] + \Pr_{\mu_z}[x \in N^+_D[Q]] \;\ge\; 1 - \pi_{M(z)}\bigl(B_{\mathrm{bad}}(x,w,z)\bigr).$$
  In particular, whenever $B_{\mathrm{bad}}(x,w,z) = \emptyset$, opposite-side blocker handshaking holds unconditionally ($\ge 1$). $\square$

---

## Verification & Empirical Summary

| Check / Experiment | Scope | Result | Script |
| :--- | :--- | :--- | :--- |
| Exact `Fraction` Verification Suite | Thms 1–4, `H10_built`, 60 exact $\mathcal{C}_x / \mathcal{F}_1^M$ | **ALL PASS** (exact Primal = Dual) | `verify_all.py` |
| $\mathcal{C}_x$ SA Attack | 24,314 evals: Gen $n=6..12$, CoBip $n=8,10$, 4-Col $n=8,10$ | **0 empty, 0 fail** (`min_ub=1.0000`) | `sa_cx_attack.cpp`, `sa_deep_suite.cpp` |
| $\mathcal{C}_x$ Random + $C_5$-Blowup | 4,600 trials (Gen $6..10$, CoBip $8..12$, 4-Col $8..12$, $C_5$) | **0 empty, 0 fail** (`min_ub=1.0000`) | `probe_cx_and_dual.cpp`, `probe_alpha2_and_4col.cpp` |
| Targeted Empty-$\mathcal{C}_x$ Search | 47,207 SA ($n=6..11$) + 60,000 $S\neq\emptyset$ ($n=5..8$) + 5,000 struct | **0 empty** (`min_x \|C_x\| >= 1`) | `sa_cx_empty_and_f1m.cpp`, `test_cx_empty_s.py` |
| $\mathcal{F}_1^M(D)$ SA + Random | 13,802 SA ($n=6..10$) + 800 random ($C_5$, Gen $8$) | **0 empty, 0 fail** (`min_ub=1.0000`) | `sa_cx_empty_and_f1m.cpp`, `probe_alpha2_and_4col.cpp` |
| In-Dom-Free Self-Sufficiency | 16,257 SA (4-Col, CoBip, Gen) + 6,200 $\|B(x)\|=1$ CoBip | **0 fail** (`min_t=1.0000`) | `sa_indomfree_selfsuff.cpp`, `sa_deep_suite.cpp` |

## Open Boundaries
Unconditional proofs of FH / Quadratic LQK for **general blocked** co-bipartite and $\alpha(D) \le 2$ digraphs (with $|B(x)| \ge 2$ and $t(x) < 1$), **general blocked** 4-colorable digraphs, and **general** digraphs—as well as a universal proof of $\mathcal{C}_x \neq \emptyset$—remain open.
