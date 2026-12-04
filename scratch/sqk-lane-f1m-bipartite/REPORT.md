# Lane 20 Report: 1-Step $M(v)$-Lifting $\mathcal{F}_1^M(D)$, Local-KP & Kernel-Covered / Bipartite KP-Break Quadratic LQK, and Off-Coloring $\mathcal{Q}_{\mathrm{maxBip}}(D)$ on $\chi(G) \le 4$

All scripts and verifiers live in `scratch/sqk-lane-f1m-bipartite/`. No Lean files were modified. Every theorem, lemma, and structural obstruction is verified with exact `Fraction` arithmetic (zero external dependencies) in `verify_all.py`.

---

## Executive Summary

1. **Theorem 1 (Kernel-Covered KP-Break Quadratic LQK — Proved Unconditionally):** For every finite loopless in-domination-free digraph $D = (S \sqcup T, E)$ with $D[S]$ kernel-perfect, $D[T]$ semicomplete (2-cycles allowed everywhere), and $S = \bigcup_{K \in \mathcal{K}(D[S])} K$ (in particular, **every source-free Bipartite KP-Break digraph**, i.e., $D[S]$ bipartite with $\delta^-(D[S]) \ge 1$, such as $C_4, C_6, \dots$ and all strongly connected bipartite $D[S]$), the Special QK family $\mathcal{F}_{\mathrm{spec}}(D)$ satisfies Quadratic LQK:
   $$\max_{Q \in \mathcal{F}_{\mathrm{spec}}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2 \qquad \forall f \in \Delta(V).$$
   The proof is 6 lines via a new **Domination Lemma** (whenever $K \in \mathcal{K}(D[S])$ fails to be a QK of $D$, every missed vertex $v \in T \setminus N^{++}_D[K]$ has $N^+_D[Q_v] \supseteq N^+_D[K]$) combined with Lane 19 Lemma 3. Verified on 150 instances (750 exact `Fraction` checks).
   - **Full Bipartite KP-Break (with sources in $D[S]$):** Still open to prove due to a single remaining lifting gap when $D[S]$ has sources $A_{\mathrm{src}}$ and $B \notin \mathcal{Q}(D)$, though **0 violations** occurred across 17,000+ general source-bearing SA instances and dedicated $x \to C_4$, $\{x,y\} \to C_4$, and $x \to C_6$ (no-sink, non-kernel-covered) SA campaigns.
2. **Theorem 2 (Conditional 1-Step $M(v)$-Lifting Bridge to $\mathrm{Exp}(f)$-Clock Handshaking) & Theorem 3 (Local-KP Digraphs Quadratic LQK — Proved Unconditionally):**
   - If every $v \in \mathrm{supp}(f)$ admits $Q_v \in \mathcal{Q}(D[M(v)])$ satisfying Quadratic LQK on $D[M(v)]$ with $\{v\} \cup Q_v \in \mathcal{F}_1^M(D)$, then $\sum_v f(v) f(N^+_D[\{v\} \cup Q_v])$ matches **term-for-term** Lane 19's $\mathrm{Exp}(f)$-Clock Quadratic Handshaking lower bound (21 exact `Fraction` checks).
   - **Theorem 3 (Local-KP Digraphs):** Every finite loopless digraph $D$ such that $D[M(v)]$ is kernel-perfect for every $v \in V(D)$ (hereditary under vertex deletion! Includes all digraphs with $\Delta(\overline{G}) \le 2$, i.e., $|M(v)| \le 2$, and all digraphs with no vertex non-adjacent to an odd directed cycle $\vec{C}_{2k+1}$, including all tournaments and semicomplete digraphs) satisfies Quadratic LQK **unconditionally** via in-domination vertex deletion + $\mathcal{F}_1^M(D)$, with explicit digon + non-adjacency surplus (verified on 150 digraphs, 450 exact `Fraction` checks).
3. **Deep Stress-Test & Structural Analysis of $\mathcal{F}_1^M(D)$:**
   - **Zero empty $\mathcal{F}_1^M(D)$ and zero Quadratic LQK violations** across 29,504 exhaustive oriented circulants ($n \le 19$), 11,763 exhaustive abelian Cayley digraphs ($\mathbb{Z}_3\times\mathbb{Z}_4$, $\mathbb{Z}_3\times\mathbb{Z}_5$, $\mathbb{Z}_4\times\mathbb{Z}_4$, $\mathbb{Z}_3\times\mathbb{Z}_6$), SA minimizing `count_good_verts(D)` with $\delta^- \ge 2$ ($n = 7..13$, always $\ge 1$), and gap-guided min-$\Phi$ SA ($n = 6..11$, 29,554 strict $\mathcal{F}_1^M \subsetneq \mathcal{Q}$ instances).
   - **Lemma 4 (Chvátal–Lovász 1-Domination Lemma):** For every finite digraph $H$ and every $a \in V(H)$, there exists $Q \in \mathcal{Q}(H)$ with $a \in N^+_H[Q]$ (591 exact checks). Thus a single vertex $v$ cannot be blocked from anchoring $\mathcal{F}_1^M(D)$ by a single uncovered in-neighbor; blocking $v$ requires $\ge 2$ uncovered in-neighbors whose $M(v)$-in-neighbors cannot be simultaneously 1-dominated by any $Q_v \in \mathcal{Q}(D[M(v)])$ (e.g., $M(v) = C_3$).
   - **Exact Single-Vertex Exclusion ($n = 11$):** On an explicit 11-vertex oriented digraph ($T_5 + C_3$-blocking gadget), vertex $0$ has $M(0) = C_3$, **0 valid $M(0)$-lifts**, and is completely absent from $\mathcal{F}_1^M(D)$ ($|\mathcal{F}_1^M| = 8 < 10 = |\mathcal{Q}|$), yet $\mathcal{F}_1^M(D)$ still beats Quadratic LQK ($1 > 21/32$) because gadget vertices $W$ pair with $N^+_{T_5}(0)$.
4. **Off-Coloring $\mathcal{Q}_{\mathrm{maxBip}}(D)$ on $\chi(G) \le 4$:**
   - Exact characterization: $Q \in \mathcal{Q}_{\mathrm{maxBip}}(D)$ iff there exists an inclusion-maximal induced bipartite $B$ with $Q \subseteq B \subseteq N^+_D[Q]$. On all tournaments ($n \ge 2$), $\mathcal{Q}_{\mathrm{maxBip}}(T) = \mathcal{Q}(T)$ (50 tournaments verified).
   - **Zero empty and zero violations** across min-$\Phi$ SA ($n = 8..11$), $\delta^- \ge 2$ min-$|\mathcal{Q}_{\mathrm{maxBip}}|$ SA ($n = 8..11$, always $\ge 2$), complete 4-partite $K_{2,2,2,2}$ and $K_{3,3,3,3}$ SA, and 300 exact `Fraction` checks on 60 random 4-colorable digraphs (strict subset of $\mathcal{Q}(D)$ on 57/60).

---

## Theorem 1: Kernel-Covered KP-Break Quadratic LQK

**Statement.** Let $D = (S \sqcup T, E)$ be a finite loopless in-domination-free digraph such that $D[S]$ is kernel-perfect, $D[T]$ is semicomplete (2-cycles allowed), and every vertex $x \in S$ belongs to at least one 1-kernel of $D[S]$. Then for every $f \in \Delta(V)$,
$$\max_{Q \in \mathcal{F}_{\mathrm{spec}}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2,$$
where $\mathcal{F}_{\mathrm{spec}}(D) = \{Q \in \mathcal{Q}(D) : Q \subseteq S\} \cup \{\{v\} \cup K_v : v \in T,\; K_v \in \mathcal{K}(D[M(v)])\}$.

**Proof.**
1. For every $v \in T$, since $M(v) \subseteq S$ and $D[S]$ is kernel-perfect, pick a 1-kernel $K_v$ of $D[M(v)]$. By Lane 19 Lemma 3 (in-domination-free KP-break lifting), $Q_v := \{v\} \cup K_v \in \mathcal{Q}(D)$, and
   $$N^+_D[Q_v] \supseteq N^+_D[v] \cup M(v) = V \setminus \bigl(N^-_D(v) \setminus N^+_D(v)\bigr).$$
2. **Domination Lemma:** For any 1-kernel $K \in \mathcal{K}(D[S])$, either $K \in \mathcal{Q}(D)$, or there exists $v \in T \setminus N^{++}_D[K]$ such that $N^+_D[Q_v] \supseteq S \cup N^+_T(K) = N^+_D[K]$.
   *Proof:* Since $K$ is a 1-kernel of $D[S]$, $S \subseteq N^+_D[K] \subseteq N^{++}_D[K]$. Hence any $v \in V \setminus N^{++}_D[K]$ lies in $T$. Moreover $N^-(v) \cap S = \emptyset$ (otherwise $x \in N^-(v) \cap S \subseteq N^+_D[K] \implies v \in N^{++}_D[K]$), so $S \subseteq N^+_D[v] \cup M(v) \subseteq N^+_D[Q_v]$. For every $w \in N^+_T(K)$, we cannot have $w \to v$ (otherwise $K \to w \to v \implies v \in N^{++}_D[K]$); since $D[T]$ is semicomplete and $w \neq v$, we have $v \to w$, so $N^+_T(K) \subseteq N^+_D(v) \subseteq N^+_D[Q_v]$. $\square$
3. For each $x \in S$, choose $K(x) \in \mathcal{K}(D[S])$ with $x \in K(x)$, and set $\tilde{Q}(x) := K(x)$ if $K(x) \in \mathcal{Q}(D)$, else $\tilde{Q}(x) := Q_v$ for any $v \in T \setminus N^{++}_D[K(x)]$. Then $\tilde{Q}(x) \in \mathcal{F}_{\mathrm{spec}}(D)$ and $f(N^+_D[\tilde{Q}(x)]) \ge s + f(N^+_T(x))$, where $s = f(S)$ and $t = f(T) = 1 - s$.
4. Summing with weights $f(x)$ ($x \in S$) and $f(v)$ ($v \in T$):
   $$\sum_{x \in S} f(x) f(N^+_D[\tilde{Q}(x)]) + \sum_{v \in T} f(v) f(N^+_D[Q_v])$$
   $$\ge \sum_{x \in S} f(x)\bigl(s + f(N^+_T(x))\bigr) + \sum_{v \in T} f(v)\bigl(s + f(v) + f(N^+_T(v)) - f(N^-_S(v) \setminus N^+_S(v))\bigr)$$
   $$= s^2 + \sum_{\substack{x \in S,\, v \in T \\ x \leftrightarrow v}} f(x)f(v) + st + \frac{1}{2}t^2 + \frac{1}{2}\|f|_T\|_2^2 + \frac{1}{2}\sum_{\substack{u,v \in T \\ u \leftrightarrow v}} f(u)f(v)$$
   $$\ge \frac{1}{2}(s + t)^2 + \frac{1}{2}s^2 + \frac{1}{2}\|f|_T\|_2^2 \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2. \qquad \square$$

**Corollary (Source-Free Bipartite KP-Break).** If $D[S]$ is bipartite ($S = A \sqcup B$) with $\delta^-(D[S]) \ge 1$, then both $A$ and $B$ are 1-kernels of $D[S]$ with $A \cup B = S$, so Theorem 1 applies immediately.

**Remaining Gap for General Bipartite KP-Break:** When $D[S]$ has sources $S_{\mathrm{src}} = A_{\mathrm{src}} \sqcup B_{\mathrm{src}}$, vertices in $N^+_S(S_{\mathrm{src}})$ lie in no 1-kernel of $D[S]$. Even for one-sided sources ($B_{\mathrm{src}} = \emptyset$, e.g. $x \to C_4$), the quadratic sum $a(s) + b(s - a_{\mathrm{src}}) \ge \frac{1}{2}s^2 + \frac{1}{2}\|f|_S\|_2^2$ still holds, but $B$ need not lie in $\mathcal{Q}(D)$ and a missed vertex $u \in T$ may have $A_{\mathrm{src}} \to u$ so $Q_u$ does not dominate $N^+_D[B]$.

---

## Theorem 3: Local-KP Digraphs Quadratic LQK

**Statement.** Let $D = (V, E)$ be any finite loopless digraph such that for every $v \in V$, the induced non-neighborhood $D[M(v)]$ is kernel-perfect. Then for every $f \in \Delta(V)$,
$$\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2.$$
Moreover, if $D$ is in-domination-free, the witness lies in $\mathcal{F}_1^M(D)$ with explicit surplus:
$$\sum_{v \in V} f(v) f(N^+_D[Q_v]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2 + \sum_{\{u,w\} \text{ digon}} f(u)f(w) + \sum_{\{u,w\} \text{ non-adj}} f(u)f(w).$$

**Proof.** By induction on $|V|$. If $w \to v$ with $N^-(w) \subseteq N^-(v)$, delete $v$ and transfer $f(v)$ to $w$ ($f'(w) = f(w) + f(v)$): every QK of $D - v$ is a QK of $D$ with $f'(N^+_{D-v}[Q]) \le f(N^+_D[Q])$ and $\|f'\|_2^2 = \|f\|_2^2 + 2f(w)f(v) \ge \|f\|_2^2$, and $D - v$ remains Local-KP since $M_{D-v}(u) = M_D(u) \setminus \{v\}$ is an induced subdigraph of $M_D(u)$. Thus we may assume $D$ is in-domination-free. For every $v \in V$, pick a 1-kernel $K_v$ of $D[M(v)]$; then $Q_v = \{v\} \cup K_v \in \mathcal{F}_1^M(D) \subseteq \mathcal{Q}(D)$ covers $V \setminus (N^-_D(v) \setminus N^+_D(v))$. Summing $f(v) f(N^+_D[Q_v])$ over $v \in V$ counts each diagonal $f(v)^2$ once, each single-arc pair $\{u,w\}$ at least once, and each digon or non-adjacent pair $\{u,w\}$ twice, yielding the exact lower bound above. $\square$

**Corollaries:** Every digraph with $\Delta(\overline{G}) \le 2$ (equivalently $\delta(G) \ge n - 3$, so $|M(v)| \le 2$) and every digraph with no vertex non-adjacent to an odd directed cycle $\vec{C}_{2k+1}$ satisfies Quadratic LQK unconditionally.

---

## Stress-Test Summary

| Target | Script | Scope | Result |
|---|---|---|---|
| $\mathcal{F}_1^M(D)$ nonemptiness (circulants) | `deep_attack.cpp` | 29,504 oriented circulants ($n \le 19$) | **0 empty** |
| $\mathcal{F}_1^M(D)$ nonemptiness (Cayley) | `test_cayley_f1m.cpp` | 11,763 abelian Cayley ($\mathbb{Z}_3\times\mathbb{Z}_{4,5,6}, \mathbb{Z}_4\times\mathbb{Z}_4$) | **0 empty** |
| $\mathcal{F}_1^M(D)$ min good verts ($\delta^- \ge 2$) | `attack_all_three.cpp` | SA on $n = 7..13$ | **min = 1 (0 empty)** |
| $\mathcal{F}_1^M(D)$ Quadratic LQK | `deep_attack.cpp` | Gap-guided min-$\Phi$ SA ($n = 6..11$, 29,554 strict $\mathcal{F}_1^M \subsetneq \mathcal{Q}$) | **0 violations** ($\min \Phi = 0$) |
| Bipartite KP-Break (general + sources) | `stress_targeted.cpp`, `probe_x_to_c4_and_4col.cpp` | 17k+ source-bearing SA + $x \to C_4$, $\{x,y\} \to C_4$, $x \to C_6$ | **0 violations** ($\min \Phi = 0$, $\mathrm{val} \ge 3/5$) |
| $\mathcal{Q}_{\mathrm{maxBip}}(D)$ on $\chi(G) \le 4$ | `attack_all_three.cpp`, `stress_targeted.cpp`, `probe_x_to_c4_and_4col.cpp` | $n = 8..11$ SA, $\delta^- \ge 2$ min-size SA, $K_{2^4}, K_{3^4}$ | **0 empty, 0 violations** ($\min \Phi = 0$, $\mathrm{val} \ge 2/3$) |
| Exact `Fraction` Verification | `verify_all.py` | Theorems 1, 2, 3, Lemma 4, $T_5 + C_3$, $\mathcal{Q}_{\mathrm{maxBip}}$ | **ALL PASSED** (2,112 exact checks) |
