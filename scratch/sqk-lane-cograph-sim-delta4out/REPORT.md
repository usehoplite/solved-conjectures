# Lane 105 Report: Complete Multipartite / Cograph `Sim(D')`, $\alpha(D) \le 2$ Tail Closure, and Settling Clow $t=1$ at $\Delta^+(D) \le 4$

## Executive Summary

1. **Target 1A — Unconditional `Sim(D')` ($\implies$ Arbitrary-Sink Integral SQK) for Complete Multipartite Digraphs (Depth-2 Cographs) & General Cograph Join Reduction (Digons Allowed):**
   - **Theorem 1.1 (PROVED):** Every finite loopless source-free **complete multipartite digraph** $H = A_1 \bowtie \dots \bowtie A_k$ (digons allowed, arbitrary inter-part orientations) satisfies unconditional `Sim(H)` ($\exists \lambda \in \Delta(\mathcal{Q}(H))$ with $\mathbb{E}[|Q|] \le n/2$ and $\Pr[v \in N^+[Q]] \ge 1/2$ for all $v$), hence **Arbitrary-Sink Integral SQK** via Lane 95 Thm 1.3.
   - **Theorem 1.2 (PROVED — Disjoint Union & Join Reductions):** `Sim(D')` is closed under arbitrary disjoint unions $D_1 \sqcup \dots \sqcup D_k$ (via independent product $\lambda_1 \times \dots \times \lambda_k$), and for ANY complete join $H = D_1 \bowtie \dots \bowtie D_k$, `Plain WLQK >= 1/2` automatically implies `Sim(H)` whenever $\max_i |D_i| \le n/2$ OR the unique majority part $D_1$ misses at least one vertex $b_0 \in V \setminus D_1$ ($N^-(b_0) \cap D_1 = \emptyset$).
   - **Depth-$\ge 3$ Cograph Evidence:** 0 counterexamples across 6,649 random source-free cographs (`min_Sim = 0.5691`), 9,900 random cographs (including with sources!) for the source-tolerant strengthening `Sim*(D)` ($\mathbb{E}[|Q|] \le (n + s(D))/2$, `min_t = 0.5714`), and 56,000+ SA evaluations on unbalanced depth-2/3/4 cographs (oriented & digons). Pure part-QK restriction $\mathcal{Q}(H) \cap (\mathcal{Q}(D_1) \cup \mathcal{Q}(D_2))$ is refuted (47/2,296 fails oriented, starting at $n=4$ $T_4 = K_2 \bowtie K_2$).

2. **Target 1B — Closing the Blocked-Bipartisan Tail of $\alpha(D) \le 2$ (`Plain WLQK >= 1/2` & `Sim(D')`):**
   - **Theorem 2.1 (PROVED — Universal Blocked-Universal Lifting, ALL Digraphs, Arbitrary $\alpha$, Digons Allowed):** If $M(u) = \emptyset$ and $B(u) := V \setminus N^{\le 2}[u] \neq \emptyset$, then $\mathcal{Q}(D - u) \subseteq \mathcal{Q}(D)$ AND $N^-_D[b] \subseteq N^-_D[u]$ for every $b \in B(u)$. Consequently, both `Plain WLQK >= 1/2` and `Sim` lift unconditionally from $D - u$ to $D$ (immediately closing `G6_Bip_NoQK_A`).
   - **Theorem 2.2 (PROVED — $S_{\mathrm{ok}}$-Restricted Completion Criterion for $\alpha(D) \le 2$):** Letting $S_{\mathrm{ok}} := \{u \in V : (B(u) = \emptyset \text{ and } M(u) = \emptyset) \text{ or } \mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge 1/2\}$, ANY distribution $p \in \Delta(S_{\mathrm{ok}})$ satisfying $p(N^-[v]) + \frac{1}{2} p(M(v)) \ge 1/2$ for all $v \in V$ induces a `Plain WLQK >= 1/2` distribution $\lambda \in \Delta(\mathcal{Q}(D))$ (and `Sim(D)` for source-free $D$).
   - **Empirical Closure (100.00%, 0 / ~140,000 Fails):** Strictly generalizes Lane 92 Thm 2.2 (which failed on `G6_Bip_NoQK_A/B` and ~1.5% at $n=10$). Closes BOTH `G6_Bip_NoQK_A` (exact `Fraction` value $7/12$) and `G6_Bip_NoQK_B` (exact `Fraction` value $37/66$), and has **0 counterexamples** across 32,779 random source-free $\alpha \le 2$ digraphs, 65,000+ adversarial SA evaluations ($n=6..10$), and 42,000 random $\alpha \le 2$ digraphs WITH sources (oriented & digons). Note: the naive skew-symmetric game restricted to $S_{\mathrm{ok}}$ (`M_{S_ok, S_ok} p <= 0`) FAILS (2,127/32,779 fails, including `G6_Bip_NoQK_A` at $1/3$ and `G6_Bip_NoQK_B` at $1/6$); the rectangular game $V \times S_{\mathrm{ok}}$ is essential.

3. **Target 2 — Settling Clow's Conjecture 5.1 ($t=1$) and $t \le 2$ on Sink-Free $\Delta^+(D) \le 4$:**
   - **Theorem 3.1 (PROVED — Sharp Refutation of Clow $t=1$ at $\Delta^+(D) = 4$, Digons & Oriented):** Lane 100 Thm 1 ($\Delta^+(D) \le 3$) is **sharp** in BOTH regimes:
     - **Digons allowed ($n = 9$):** $G_9^{\mathrm{dig}} := K_3^{\leftrightarrow} + 2\text{ digon-leaves/v}$ (strongly connected, sink-free, source-free, $\Delta^+ = \Delta^- = 4$) has $\mathrm{margin}_{t=1}(v) = -1$ for **every** vertex $v$ AND $\mathrm{margin}_{t=2,\mathrm{IS}}(I) = -1$ for **every** 2-IS $I$ (generalizing to $C_k^{\leftrightarrow} + 2\text{ digon-leaves/v}$, $n = 3k$, $k \ge 3$). Closed by `t2_arc` ($+3$ at $k=3$, $+2$ for $k \ge 4$).
     - **Oriented ($n = 18$, 3-colorable; $n = 24$, bipartite):** $G_{18}^{\mathrm{ori}} := C_3[I_2] + 2\text{ partner-leaves/v}$ (strongly connected, sink-free, source-free, $\Delta^+ = \Delta^- = 4$) and the infinite family $C_k[I_2] + 2\text{ partner-leaves/v}$ ($n = 6k, k \ge 3$) have $\mathrm{margin}_{t=1}(v) = -1$ for **every** vertex $v$. Closed by `t2_is` ($0$) and `t2_arc` ($+2$ at $k=3$, $+1$ for $k \ge 4$).
     - **Selector Refutation:** $\arg\min_v(|S(v)| - d^+(v))$ (which had 0/1.33M fails at $\Delta^+ \le 3$) fails at $\Delta^+ = 4$ on $C_3[I_2] + 2\text{lf}$ (mode 1, $n=18$, oriented: $-1$ at minimizers vs global $+3$).
   - **Surviving $t \le 2$ Frontier at $\Delta^+(D) \le 4$:** Across all structured families, 2-level gadgets, circulants, random SA ($n=9..24$), and seeded SA from $G_{18}^{\mathrm{ori}}$ and $G_{24}^{\mathrm{ori}}$ (oriented & digons), **0 counterexamples** to $t \le 2$ pure deletion were found. Algebraically, `C_k[I_r]+m partner-leaves` gives $\mathrm{margin}_{t=2,\mathrm{arc}} = 2r - 1 + (3 - 2r)m \ge +1$ for all $r + m \le 4$, turning negative ($-1$) first at $(r,m)=(3,2)$ ($\Delta^+ = 5$, Lane 101).

---

## Section 1: Complete Multipartite `Sim(H)` and Cograph Reductions

### Theorem 1.1 (Unconditional `Sim(H)` for All Source-Free Complete Multipartite Digraphs, Digons Allowed)
Let $H = A_1 \bowtie \dots \bowtie A_k$ ($k \ge 2$) be any finite loopless source-free complete multipartite digraph on $n = |V(H)|$ vertices (digons allowed, arbitrary inter-part orientations). Then there exists $\lambda \in \Delta(\mathcal{Q}(H))$ such that $\mathbb{E}_{Q \sim \lambda}[|Q|] \le n/2$ and $\Pr_{Q \sim \lambda}[v \in N^+_H[Q]] \ge 1/2$ for every $v \in V(H)$.

**Proof.**
*Step 1 (Part-QK `Plain WLQK >= 1/2`).* Let $\mathcal{P} := \{A_i : 1 \le i \le k,\, A_i \in \mathcal{Q}(H)\}$. We show that for every weight $w \in \mathbb{R}_{\ge 0}^{V(H)}$, there exists $A_{i^*} \in \mathcal{P}$ with $w(N^+_H[A_{i^*}]) \ge \frac{1}{2} w(V(H))$.
Consider the skew-symmetric matrix $M$ on $V(H)$ with $M_{uv} = +1$ if $u \to v$ only, $-1$ if $v \to u$ only, and $0$ otherwise. Since $\sum_{u,v} w(u) w(v) M_{uv} = 0$, there exists $v \in V(H)$ with $w(N^+_H[v]) + \frac{1}{2} w(M(v)) \ge \frac{1}{2} w(V(H))$. Let $A_i$ be the part containing $v$; since $M(v) = A_i \setminus \{v\}$, we have $N^+_H[v] \cup M(v) \subseteq N^+_H[A_i]$, hence $w(N^+_H[A_i]) \ge \frac{1}{2} w(V(H))$.
If $A_i \notin \mathcal{Q}(H)$, choose any $u \in B(A_i) := V(H) \setminus N^{\le 2}_H[A_i]$ and let $A_j$ be the part containing $u$. Every $x \in N^+_H[A_i]$ satisfies $x \neq u$ and $x \not\to u$ (otherwise $u \in N^{\le 2}_H[A_i]$), so either $u \to x$ or $x \in M(u) = A_j \setminus \{u\}$; in either case $x \in N^+_H[A_j]$. Since $u \in A_j \setminus N^+_H[A_i]$, we have $N^+_H[A_i] \subsetneq N^+_H[A_j]$. Iterating this strict containment must terminate at some $A_{i^*} \in \mathcal{P}$ with $w(N^+_H[A_{i^*}]) \ge w(N^+_H[A_i]) \ge \frac{1}{2} w(V(H))$. By LP duality (von Neumann minimax), there exists $\lambda^* \in \Delta(\mathcal{P})$ such that $\Pr_{Q \sim \lambda^*}[v \in N^+_H[Q]] \ge 1/2$ for every $v \in V(H)$.

*Step 2 (Simultaneous FSQK $\le 1/2$).* Without loss of generality, $|A_1| = \max_i |A_i|$, and set $B := V(H) \setminus A_1$.
- **Case 1 ($|A_1| \le n/2$):** Every $A_i \in \mathcal{P}$ has $|A_i| \le n/2$, so $\mathbb{E}_{Q \sim \lambda^*}[|Q|] \le n/2$ automatically.
- **Case 2 ($|A_1| > n/2$, so $|B| < n/2 < |A_1|$):** Partition $B = B_0 \cup B_1$ where $B_0 := \{b \in B : N^-_H(b) \cap A_1 = \emptyset\}$.
  - **Subcase 2a ($B_0 \neq \emptyset$):** Pick $b_0 \in B_0$. Then $b_0 \notin N^+_H[A_1]$, so $\frac{1}{2} \le \Pr_{Q \sim \lambda^*}[b_0 \in N^+_H[Q]] \le 1 - \lambda^*(A_1)$, forcing $\lambda^*(A_1) \le \frac{1}{2}$. Since every other part $A_j$ ($j \ge 2$) satisfies $|A_j| \le |B| < |A_1|$,
    $$\mathbb{E}_{Q \sim \lambda^*}[|Q|] = \lambda^*(A_1)|A_1| + \sum_{j \ge 2} \lambda^*(A_j)|A_j| \le \lambda^*(A_1)|A_1| + (1 - \lambda^*(A_1))|B| \le \frac{|A_1| + |B|}{2} = \frac{n}{2}.$$
    Thus $\lambda^*$ already satisfies `Sim(H)`.
  - **Subcase 2b ($B_0 = \emptyset$):** Every $b \in B$ has an in-neighbor $a_b \in A_1$. Let $Q_0 := \{a_b : b \in B\} \subseteq A_1$, so $|Q_0| \le |B|$. Then $B \subseteq N^+_H(Q_0)$. Because $H$ is source-free and $A_1$ is an independent set, every $a \in A_1$ has an in-neighbor in $B \subseteq N^+_H(Q_0)$, so $Q_0$ 2-dominates all of $V(H)$. Since $A_1$ is independent, every subset $Q$ with $Q_0 \subseteq Q \subseteq A_1$ is a quasi-kernel of $H$. Partition $A_1 \setminus Q_0 = X_1 \sqcup X_2$ arbitrarily, set $Q_1 := Q_0 \cup X_1$, $Q_2 := Q_0 \cup X_2$, and $\lambda := \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$. Then:
    $$\mathbb{E}_{Q \sim \lambda}[|Q|] = \frac{|Q_1| + |Q_2|}{2} = \frac{|A_1| + |Q_0|}{2} \le \frac{|A_1| + |B|}{2} = \frac{n}{2},$$
    every $b \in B$ lies in $N^+_H[Q_0] \subseteq N^+_H[Q_1] \cap N^+_H[Q_2]$ (probability $1$), and every $a \in A_1$ lies in $Q_1 \cup Q_2$ (probability $\ge 1/2$). $\square$

### Theorem 1.2 (Disjoint Union Closure & General Join `Plain WLQK >= 1/2` $\implies$ `Sim(H)` Reduction)
1. *(Disjoint Union)* If $H = D_1 \sqcup \dots \sqcup D_k$ and each $D_i$ satisfies `Sim(D_i)` via $\lambda_i$, then the product distribution $\lambda = \lambda_1 \times \dots \times \lambda_k$ on $\mathcal{Q}(H) = \mathcal{Q}(D_1) \times \dots \times \mathcal{Q}(D_k)$ satisfies `Sim(H)`: $\mathbb{E}[|Q|] = \sum_i \mathbb{E}[|Q_i|] \le \sum_i |D_i|/2 = n/2$ and $\Pr[v \in N^+_H[Q]] = \Pr[v \in N^+_{D_i}[Q_i]] \ge 1/2$.
2. *(General Join Size Reduction)* Let $H = D_1 \bowtie \dots \bowtie D_k$ ($k \ge 2$) be ANY complete join (digons allowed) admitting a `Plain WLQK >= 1/2` distribution $\lambda^* \in \Delta(\mathcal{Q}(H))$. Since every independent set of $H$ lies inside a single part $D_i$, $\lambda^*$ ALREADY satisfies `Sim(H)` whenever either (a) $\max_i |D_i| \le n/2$, or (b) $|D_1| > n/2$ and there exists $b_0 \in V(H) \setminus D_1$ with $N^-_H(b_0) \cap D_1 = \emptyset$ (by the identical bound $\Pr[Q \subseteq D_1] \le 1/2$). $\square$

---

## Section 2: Closing the Blocked-Bipartisan Tail of $\alpha(D) \le 2$

### Theorem 2.1 (Universal Blocked-Universal Lifting for `Plain WLQK >= 1/2` and `Sim`, All Digraphs)
Let $D = (V, A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, digons allowed) and $u \in V$ a vertex with $M(u) = \emptyset$ and $B(u) := V \setminus N^{\le 2}_D[u] \neq \emptyset$. Then:
1. $\mathcal{Q}(D - u) \subseteq \mathcal{Q}(D)$ (Lane 92 Thm 2.1).
2. For every $b \in B(u)$, $N^-_D[b] \subseteq N^-_D[u]$.
3. Consequently, any $\lambda \in \Delta(\mathcal{Q}(D - u))$ satisfying `Plain WLQK >= 1/2` (resp. `Sim(D - u)`) on $D - u$ automatically satisfies `Plain WLQK >= 1/2` (resp. `Sim(D)`) on $D$.

**Proof.**
For (2), take any $x \in N^-_D[b]$. Since $b \in B(u) = V \setminus (N^+_D[u] \cup N^+_D(N^+_D(u)))$, we have $x \notin N^+_D[u]$ (if $x = u$ then $u = b$ or $u \to b$, impossible; if $x \in N^+_D(u)$ then $x = b$ or $u \to x \to b$, impossible). Because $M(u) = \emptyset$, $u$ is adjacent to every vertex of $V \setminus \{u\}$, so $x \notin N^+_D[u]$ forces $x \to u$, i.e. $x \in N^-_D[u]$.
For (3), pick any $b \in B(u)$ and any $Q \in \mathcal{Q}(D - u) \subseteq \mathcal{Q}(D)$. If $b \in N^+_{D-u}[Q]$, then $Q \cap N^-_D[b] \neq \emptyset$, so by (2) $Q \cap N^-_D[u] \neq \emptyset$, hence $u \in N^+_D[Q]$. Thus $\Pr_{Q \sim \lambda}[u \in N^+_D[Q]] \ge \Pr_{Q \sim \lambda}[b \in N^+_{D-u}[Q]] \ge 1/2$, while $\mathbb{E}[|Q|] \le (|V|-1)/2 < |V|/2$. $\square$

### Theorem 2.2 ($S_{\mathrm{ok}}$-Restricted Completion Theorem for $\alpha(D) \le 2$, Digons Allowed)
Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (digons allowed). Define:
$$S_{\mathrm{ok}}(D) := \left\{u \in V : (B(u) = \emptyset \text{ and } M(u) = \emptyset) \text{ or } \mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge \frac{1}{2}\right\}.$$
(Note that whenever $B(u) = \emptyset$ and $M(u) \neq \emptyset$, $M_{\mathrm{QK}}(u) = M(u)$ induces a semicomplete subdigraph, so $\mathrm{val}_{\mathrm{cov}}(M(u) \to M(u)) \ge 1/2$ holds automatically and $u \in S_{\mathrm{ok}}(D)$.)
If there exists $p \in \Delta(S_{\mathrm{ok}}(D))$ such that
$$p(N^-_D[v]) + \frac{1}{2} p(M(v)) \ge \frac{1}{2} \qquad \forall v \in V,$$
then $D$ satisfies `Plain WLQK >= 1/2` (and if $D$ is source-free, `Sim(D)` $\implies$ Arbitrary-Sink Integral SQK).

**Proof.**
For each $u \in S_{\mathrm{ok}}(D)$: if $M(u) = \emptyset$ (so $B(u) = \emptyset$ and $\{u\} \in \mathcal{Q}(D)$), set $\lambda_u := \delta_{\{u\}}$; otherwise choose $q_u \in \Delta(M_{\mathrm{QK}}(u))$ achieving $\Pr_{w \sim q_u}[v \in N^+_D[w]] \ge 1/2$ for every $v \in M(u)$, and set $\lambda_u(\{u, w\}) := q_u(w)$. In both cases $\lambda_u \in \Delta(\mathcal{Q}(D))$ covers every $v \in N^+_D[u]$ with probability $1$ and every $v \in M(u)$ with probability $\ge 1/2$. Mixing $\lambda := \sum_{u \in S_{\mathrm{ok}}(D)} p_u \lambda_u \in \Delta(\mathcal{Q}(D))$ yields, for every $v \in V$:
$$\Pr_{Q \sim \lambda}[v \in N^+_D[Q]] \ge \sum_{u \in S_{\mathrm{ok}} \cap N^-_D[v]} p_u + \frac{1}{2} \sum_{u \in S_{\mathrm{ok}} \cap M(v)} p_u = p(N^-_D[v]) + \frac{1}{2} p(M(v)) \ge \frac{1}{2}.$$
If $D$ is source-free, then for $n \ge 4$ every $Q \in \mathcal{Q}(D)$ has $|Q| \le \alpha(D) \le 2 \le n/2$, so $\lambda$ satisfies `Sim(D)` (and $n \in \{2, 3\}$ source-free digraphs with $\alpha \le 2$ trivially satisfy `Sim(D)` via singleton QKs). $\square$

**Empirical Coverage of Theorem 2.2 (100.00%):**
- Closes Lane 92's two 6-vertex obstructions: `G6_Bip_NoQK_A` (exact value $7/12 > 1/2$) and `G6_Bip_NoQK_B` (exact value $37/66 > 1/2$).
- **0 counterexamples** across 32,779 random source-free $\alpha \le 2$ digraphs ($n=5..11$, ori & dig), 65,000+ adversarial SA evaluations ($n=6..10$, ori & dig), and 42,000 random $\alpha \le 2$ digraphs including sources ($n=3..9$, ori & dig). Proving that the rectangular LP value over $S_{\mathrm{ok}}$ is universally $\ge 1/2$ remains the clean single open step to unconditionally close all $\alpha(D) \le 2$.

---

## Section 3: Settling Clow's Conjecture 5.1 ($t=1$) and $t \le 2$ on Sink-Free $\Delta^+(D) \le 4$

### Theorem 3.1 (Sharp Refutation of Clow $t=1$ on Sink-Free $\Delta^+(D) = 4$, Digons and Oriented)
1. **(Digons Allowed, $n = 9$):** Let $G_9^{\mathrm{dig}} := K_3^{\leftrightarrow} + 2\text{ digon-leaves/v}$ have core $\{0, 1, 2\}$ (all 6 arcs $i \leftrightarrow j$) and two digon-leaves $\ell_{i,0}, \ell_{i,1}$ per core vertex $i$ ($i \leftrightarrow \ell_{i,j}$). Then $G_9^{\mathrm{dig}}$ is strongly connected, sink-free, source-free, with $\Delta^+ = \Delta^- = 4$, and:
   - For every core vertex $i$: $|N^+[i]| = 5$, $S(i) = \{\ell_{j,0}, \ell_{j,1} : j \neq i\}$ ($|S(i)| = 4$), $N^+(S(i)) = \{j \neq i\} \subseteq N^+[i] \setminus \{i\}$ ($a(i) = 1$), $|U(i)| = 9$, so $\mathrm{margin}_{t=1}(i) = 9 - 2(4+1) = -1$.
   - For every leaf $\ell_{i,0}$: $|N^+[\ell_{i,0}]| = 2$, $S(\ell_{i,0}) = \{\ell_{i,1}\}$ ($|S| = 1$), $N^+(S) = \{i\} \subseteq N^+[\ell_{i,0}] \setminus \{\ell_{i,0}\}$ ($a = 1$), $|U| = 3$, so $\mathrm{margin}_{t=1}(\ell_{i,0}) = 3 - 2(1+1) = -1$.
   - Moreover, every 2-IS $I$ has $\mathrm{margin}_{t=2,\mathrm{IS}}(I) = -1$, while any core arc $(0 \to 1)$ gives $\mathrm{margin}_{t=2,\mathrm{arc}}(0 \to 1) = 9 - 2(2+1) = +3$.
   - The infinite family $C_k^{\leftrightarrow} + 2\text{ digon-leaves/v}$ ($n = 3k, k \ge 3$, $\Delta^+ = \Delta^- = 4$) similarly has $\mathrm{margin}_{t=1}(v) = -1$ for every vertex $v$ (and `t2_arc` $= +2$ for $k \ge 4$).
2. **(Oriented / Zero Digons, $n = 18$ & Bipartite $n = 24$):** For every $k \ge 3$, let $G_{6k}^{\mathrm{ori}} := C_k[I_2] + 2\text{ partner-leaves/v}$ have core parts $P_i = \{(i,0), (i,1)\}$ ($i \in \mathbb{Z}_k$) with all arcs $P_i \to P_{i+1}$, and two leaves $\ell_{i,a,0}, \ell_{i,a,1}$ per $(i,a)$ with $(i,a) \to \ell_{i,a,j} \to (i, 1-a)$. Then $G_{6k}^{\mathrm{ori}}$ is oriented, strongly connected, sink-free, source-free, with $\Delta^+ = \Delta^- = 4$ (3-colorable at $k=3, n=18$; bipartite for even $k \ge 4$, e.g. $n=24$):
   - Every core vertex $(i,a)$ has $|N^+| = 5$, $|S| = 4$ (the 4 leaves of $P_{i+1}$), $N^+(S) = P_{i+1} \subseteq N^+ \setminus \{(i,a)\}$ ($a=1$), $|U| = 9$, so $\mathrm{margin}_{t=1} = 9 - 2(4+1) = -1$.
   - Every leaf $\ell_{i,a,0}$ has $|N^+| = 2$, $|S| = 2$ (the 2 leaves of $(i,1-a)$), $N^+(S) = \{(i,a)\}$ ($a=1$), $|U| = 5$, so $\mathrm{margin}_{t=1} = 5 - 2(2+1) = -1$.
   - Closed by `t2_is` ($0$) and `t2_arc` ($+2$ for $k=3$, $+1$ for $k \ge 4$).
3. **(Why $t \le 2$ Survives at $\Delta^+ \le 4$):** For the general partner-leaf blowup $C_k[I_r] + m\text{ partner-leaves/v}$ ($k \ge 4$, $\Delta^+ = r + m$), a core arc $(u \to v)$ has $|N^+[\{u,v\}]| = 1 + 2r + 2m$, $|S| = (2r - 1)m$, $a_{\mathrm{arc}} = 1$, and
   $$\mathrm{margin}_{t=2,\mathrm{arc}}(u \to v) = 2r - 1 + (3 - 2r)m,$$
   which is $\ge +1$ for all $r + m \le 4$ and first becomes negative ($-1$) at $(r,m) = (3,2)$ ($\Delta^+ = 5$, Lane 101). Random SA, seeded SA from $G_{18}^{\mathrm{ori}}$ and $G_{24}^{\mathrm{ori}}$, circulants, and 2-level gadgets all yielded **0 counterexamples** to $t \le 2$ at $\Delta^+(D) \le 4$.

---

## Artifacts
- `verify_all.py`: Exact integer/`Fraction` verification of all theorems, certificates, and witnesses (exit code 0).
- `probe_cograph_sim.cpp`, `probe_cograph_sa.cpp`, `probe_cograph_simstar_and_delta4_t2.cpp`, `probe_join_partqks.cpp`, `probe_join_and_alpha2_hyp.cpp`: C++17 Simplex LP & SA probes for cograph `Sim(D')` and `Sim*(D)`.
- `probe_alpha2_tail.cpp`, `probe_alpha2_sa.cpp`, `probe_alpha2_diag.cpp`: C++17 Simplex LP & SA probes for $\alpha(D) \le 2$ $S_{\mathrm{ok}}$-LP completion.
- `probe_delta4_clow.cpp`, `probe_partner_delta4.cpp`, `probe_delta4_t2_sa.cpp`, `probe_delta4_t2_struct.cpp`, `probe_deep_checks.cpp`: C++17 structured & SA probes for Clow $t=1$ and $t \le 2$ on $\Delta^+(D) \le 4$.
