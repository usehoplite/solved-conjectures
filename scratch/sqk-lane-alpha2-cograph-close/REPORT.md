# Lane 90: Closing Attempts, Sharp Refutations, and Structural Theorems for $\alpha(H) \le 2$ `Weighted-Hall-IS` and Cograph `Plain-WLQK` / `Weighted-Hall-WLQK`

## Executive Summary

This report documents rigorous unconditional theorems, sharp explicit refutations, and finite-search findings on both frontiers opened by Lane 85 (`sc_2ccbbb44c4c30f33622c176a11cdeda596c331c1c8285884c9c842be3264cb2b`), all verified in exact integer arithmetic and exhaustive $2^{|U|}$ Hall subset enumeration in `verify_all.py` (exit code `0`). All artifacts reside under `scratch/sqk-lane-alpha2-cograph-close/` with zero tracked repository modifications.

### Strictly Proved Unconditional Theorems (All Digraphs / Subclasses, Including Digons & Sources)
1. **Theorem 1 (Strict $> 1/2$ Max-Coverage IS for ALL $\alpha(H) \le 2$):** Every finite loopless digraph $H$ with $\alpha(H) \le 2$ and vertex weights $m: V \to \mathbb{R}_{\ge 0}$ ($m(V) > 0$) admits an independent set $S \in \mathcal{I}(H)$ with $m(N^+_H[S]) > m(V)/2$ (strictly), via the 5-line averaging identity over $S_u = \{u, v^*(u)\}$.
2. **Theorem 2 ($\Phi$-Potential Biclique Satisfaction on $H = R \bowtie (A \sqcup K)$):** For every $\alpha(H) \le 2$ digraph whose complement is a single complete biclique $(A, K)$ ($H = R \bowtie (A \sqcup K)$ with $H[R], H[A], H[K]$ semicomplete—the exact family of Lane 85's $H_{24,\mathrm{BP}}$):
   - If $m(A) + m(K) \le m(V)/2$, then `Weighted-Hall-IS(H, m)` holds unconditionally (via Theorem 1).
   - If $m(A) + m(K) > m(V)/2$, then the maximizer $(a^*, k^*) \in A \times K$ of $\Phi(a, k) := 2 m(N^+_{H[A]}[a]) + 2 m(N^+_{H[K]}[k]) + m(N^+_H(\{a, k\}) \cap R)$ **unconditionally** satisfies both biclique Hall inequalities ($2 m(A \cap C) + m(R \cap C) \ge m(A)$ and $2 m(K \cap C) + m(R \cap C) \ge m(K)$), so $\{a^*, k^*\}$ passes `Weighted-Hall-IS(H, m)` whenever $m(N^+_H[\{a^*, k^*\}]) \ge m(V)/2$ (which held on 5,000/5,000 random instances, 0 failures).
3. **Theorem 3 (Exact Complete-Join Hall Characterization for ALL Digraphs / Cographs):** On any complete join $H = D_1 \bowtie \dots \bowtie D_k$ ($k \ge 2$, arbitrary inter-part arcs incl. digons) with $m(D_1) \ge \dots \ge m(D_k)$, any Hall violator of an IS $S$ with $m(C) \ge m(V)/2$ must lie inside a single part $D_j$ with $m(D_j) > m(C)$. Hence:
   - In **Case A** ($m(D_1) \le m(V)/2$), `WH-IS(H, m)` $\iff$ $m(C) \ge m(V)/2$.
   - In **Case B** ($m(D_1) > m(V)/2$), `WH-IS(H, m)` holds iff $m(C) \ge m(V)/2$ and $\max_{A \subseteq U \cap D_1} (m(A) - m(N_{U(D_1)}(A) \cap (C \cap D_1))) \le m(C \setminus D_1)$. In particular, any $S \in \mathrm{WH\text{-}IS}(D_1, m|_{D_1})$ with $m(C) \ge m(V)/2$ and any $S \in \mathcal{I}(H)$ with $m(C) \ge m(D_1)$ automatically pass `WH-IS(H, m)`.

### Sharply Refuted Candidate Engines (Explicit Witnesses Verified Exactly)
4. **Theorem 4 (Sharp 11-Vertex Oriented $\alpha(H) = 2$ Refutation $H_{11,\mathrm{cyc}}$ of `Hall-Violator Swap` Termination):** Refutes the Lane 85 hypothesis that `Hall-Violator Swap` always terminates on $\alpha(H) \le 2$. On the purely oriented (digon-free) 11-vertex $\alpha(H) = 2$ digraph $H_{11,\mathrm{cyc}}$ ($|A| = 38$, $w = (23, 30, 9, 15, 56, 5, 61, 30, 29, 23, 1)$, $w(V) = 282$), deterministic `det_lane56_min_diff` produces the exact 3-cycle $\{4\} \to \{10\} \to \{2, 3\} \to \{4\}$ with **strictly unique** max-deficit violator (`minA == maxA`) and **strictly unique** `min_diff >= 0` peel choice (zero tie-breaking) at every step. Moreover, $\{2, 3\}$ has `cov = 143/282 > 141 = w(V)/2` and unique singleton violator $A = \{4\}$, so even a `cov >= w(V)/2` state deterministically drops below $w(V)/2$ to $\{4\}$ (`cov = 132/282`) under *any* swap peel rule. $H_{11,\mathrm{cyc}}$ still satisfies `WH-IS` (15 valid `WH-IS` sets, e.g. $\{1\}$, $\{0, 1\}$).
5. **Theorem 5 (Sharp 7-Vertex Oriented Depth-3 Cograph Refutation $H_{7,\mathrm{bestQK}}$ of Max-Coverage Part-`WH-IS` $H$-QK):** On the oriented depth-3 Case-B cograph $H_{7,\mathrm{bestQK}} = (P_2 \sqcup C_3) \bowtie P_2$ ($|A| = 15$, $w = (21, 26, 84, 94, 49, 31, 1)$, $w(V) = 306$, $w(D_1) = 274$), the unique coverage-maximizing $H$-QK inside $\bigcup_i (\mathrm{WH\text{-}IS}(D_i, m|_{D_i}) \cap \mathcal{Q}(H))$ is $Q^* = \{6\} \subseteq D_2$ (`cov = 259/306`), which **fails** `WH-WLQK(H, m)` with deficit $15$ (`minA = {0, 1}`), while $\{5\}$ (`cov = 256`) and $\{0, 2\}, \{0, 3\}, \{0, 4\}$ all pass `WH-WLQK(H, m)`.
6. **Additional Refuted Cograph Heuristics:** Maximal external-out-neighborhood twin-class QKs failed `Plain-WLQK >= 1/2` in 1,367/15,000 and `WH-WLQK` in 2,720/15,000 depth-3+ cographs; `argmax` over $\bigcup_i \mathrm{WH\text{-}IS}(D_i, m|_{D_i})$ failed `is_qk` in 4/15,000 depth-3+ cographs (though `f_cov = 0` and 0 Hall failures whenever it was an $H$-QK).

### Finite Search Evidence vs. Remaining Open Problems
- **Still Open (Unconditional Proof Not Yet Closed):**
  1. Full unconditional `Weighted-Hall-IS(H, m)` for all $\alpha(H) \le 2$ digraphs (the $s \in N_U(A_s)$ regime).
  2. Full unconditional `Plain-WLQK >= 1/2` and `Weighted-Hall-WLQK` for all depth $\ge 3$, $\omega \ge 5$ cographs.
- **Empirical Survivors (0 Counterexamples Observed; Finite Evidence Only, Not Proofs):**
  - **$\alpha(H) \le 2$ `WH-IS`:** 0 counterexamples across all probes (`probe_alpha2`, `probe_alpha2_sa`, `probe_gbp_seeded`, `probe_targeted_close`, `probe_hypotheses_both`, `probe_sa_break_both`).
  - **$\alpha(H) \le 2$ All-Singletons-$s \in N_U(A_s)$ $\implies$ `maxcov_IS` passes `WH-IS`:** 0 failures across 1,798 all-bad 12-vertex instances (`probe_alpha2_allbad_maxcov`), 1,526 seeded `maxcov_fails` (`probe_targeted_close`), 55 general `maxcov_fails` (`probe_hypotheses_both`), and 300 SA restarts (`probe_sa_break_both`).
  - **$\alpha(H) \le 2$ Global-Best Pair $\{a, k\} \in A \times K$ from `maxcov_IS`:** 0 failures across 1,581+ `maxcov_IS` failure instances.
  - **$\alpha(H) \le 2$ `det_lane56_max_diff` Swap:** 0 cycles observed in `probe_deep_alpha2_and_cograph` (max chain length 5), unlike `min_diff` which cycled on $H_{11,\mathrm{cyc}}$.
  - **Cograph `WH-WLQK` inside $\bigcup_i (\mathrm{WH\text{-}IS}(D_i, m|_{D_i}) \cap \mathcal{Q}(H))$:** 0 failures across 25,000+ depth-3+ cographs and 300 Case-B SA restarts (`probe_hypotheses_both`, `probe_sa_sharp_candidates`, `probe_sa_break_both`).

---

## 1. Definitions

Let $H = (V, E)$ be a finite loopless digraph (digons $u \leftrightarrow v$ and sources $N^-_H(v) = \emptyset$ permitted), with underlying undirected graph $U(H)$ ($uv \in E(U(H)) \iff (u,v) \in E$ or $(v,u) \in E$) and nonnegative vertex weights $m: V \to \mathbb{R}_{\ge 0}$. For $S \subseteq V$:
- $N^+_H[S] = S \cup \bigcup_{s \in S} N^+_H(s)$ is the closed out-neighborhood; set $C = N^+_H[S]$ and $U = V \setminus C$.
- $S \in \mathcal{I}(H)$ passes **`Weighted-Hall-IS(H, m)`** (abbreviated `WH-IS`) iff for every $A \subseteq U$, $m(A) \le m(N_{U(H)}(A) \cap C)$. The Hall deficit is $\mathrm{def}_H(S) = \max_{A \subseteq U} (m(A) - m(N_{U(H)}(A) \cap C))$; the unique inclusion-minimal and inclusion-maximal maximizers are denoted `minA` and `maxA`.
- $Q \in \mathcal{I}(H)$ is a **quasi-kernel** ($Q \in \mathcal{Q}(H)$) iff $N^+_H[N^+_H[Q]] = V$.
- **`Plain-WLQK >= 1/2`** asks for $Q \in \mathcal{Q}(H)$ with $m(N^+_H[Q]) \ge m(V)/2$; **`Weighted-Hall-WLQK`** (`WH-WLQK`) asks for $Q \in \mathcal{Q}(H)$ passing `WH-IS(H, m)`.

---

## 2. Target 1: $\alpha(H) \le 2$ Digraphs

### Theorem 1 (Strict $> 1/2$ Max-Coverage IS for ALL $\alpha(H) \le 2$)
**Statement.** *For every finite loopless digraph $H$ with $\alpha(H) \le 2$ (digons and sources allowed) and every $m: V(H) \to \mathbb{R}_{\ge 0}$ with $m(V) > 0$, there exists $S \in \mathcal{I}(H)$ with $m(N^+_H[S]) > m(V)/2$.*

**Proof.** For each $u \in V$, let $I(u) = \{v \in V \setminus \{u\} : uv \notin E(U(H))\}$ be the set of non-neighbors of $u$. Since $\alpha(H) \le 2$, $H[I(u)]$ is semicomplete (a clique in $U(H)$). If $I(u) = \emptyset$, set $S_u = \{u\}$; otherwise, choose $v^*(u) \in I(u)$ maximizing $m(N^+_{H[I(u)]}[v])$ and set $S_u = \{u, v^*(u)\} \in \mathcal{I}(H)$. Because $H[I(u)]$ is semicomplete,
$$\sum_{v \in I(u)} m(v) m(N^+_{H[I(u)]}[v]) \ge \frac{1}{2} m(I(u))^2 + \frac{1}{2} \sum_{v \in I(u)} m(v)^2 \ge \frac{1}{2} m(I(u))^2,$$
so $m(N^+_{H[I(u)]}[v^*(u)]) \ge \frac{1}{2} m(I(u))$. Since $N^+_H[u]$ and $I(u)$ are disjoint,
$$m(N^+_H[S_u]) \ge m(N^+_H[u]) + \frac{1}{2} m(I(u)).$$
Multiplying by $m(u)$ and summing over all $u \in V$:
- Each diagonal term $x = y$ contributes $m(x)^2$.
- Each edge $xy \in E(U(H))$ has $y \in N^+_H[x]$ or $x \in N^+_H[y]$ (or both), contributing $\ge m(x) m(y)$.
- Each non-edge $xy \notin E(U(H))$ contributes $\frac{1}{2} m(x) m(y)$ from $x$ (since $y \in I(x)$) and $\frac{1}{2} m(y) m(x)$ from $y$ (since $x \in I(y)$), totaling $m(x) m(y)$.

Hence
$$\sum_{u \in V} m(u) m(N^+_H[S_u]) \ge \sum_{x \in V} m(x)^2 + \sum_{\{x,y\} \subseteq V} m(x) m(y) = \frac{1}{2} m(V)^2 + \frac{1}{2} \sum_{x \in V} m(x)^2 > \frac{1}{2} m(V)^2.$$
By averaging, $\max_{u \in V} m(N^+_H[S_u]) > m(V)/2$. $\square$

### Theorem 2 ($\Phi$-Potential Biclique Satisfaction on $H = R \bowtie (A \sqcup K)$)
**Statement.** *Let $H = R \bowtie (A \sqcup K)$ where $H[R], H[A], H[K]$ are semicomplete, all arcs between $R$ and $A \cup K$ are present in at least one direction (digons allowed), and there are no edges between $A$ and $K$.*
1. *If $m(A) + m(K) \le m(V)/2$, then `WH-IS(H, m)` holds unconditionally.*
2. *If $m(A) + m(K) > m(V)/2$, let $(a^*, k^*) \in A \times K$ maximize*
   $$\Phi(a, k) := 2 m(N^+_{H[A]}[a]) + 2 m(N^+_{H[K]}[k]) + m(N^+_H(\{a, k\}) \cap R).$$
   *Then for $C = N^+_H[\{a^*, k^*\}]$, both biclique Hall conditions hold unconditionally: $2 m(A \cap C) + m(R \cap C) \ge m(A)$ and $2 m(K \cap C) + m(R \cap C) \ge m(K)$. Consequently, $\{a^*, k^*\}$ passes `WH-IS(H, m)` if and only if $m(C) \ge m(V)/2$.*

**Proof.** Every nonempty biclique $(A', K')$ in $\overline{U(H)}$ has $A' \subseteq A, K' \subseteq K$ (or vice versa), so $m(A') + m(K') \le m(A) + m(K)$.
1. If $m(A) + m(K) \le m(V)/2$, pick $S \in \mathcal{I}(H)$ with $m(N^+_H[S]) > m(V)/2$ by Theorem 1; no biclique $(A', K')$ can have $m(A') + m(K') > m(N^+_H[S])$, so $S$ passes `WH-IS(H, m)`.
2. For any $\{a, k\} \in A \times K$ with $C = N^+_H[\{a, k\}]$ and $U = V \setminus C$, the maximal biclique $(A \cap U, K \cap C)$ satisfies $m(A \cap U) + m(K \cap C) \le m(C)$ iff $m(A) - m(A \cap C) \le m(A \cap C) + m(R \cap C) \iff 2 m(A \cap C) + m(R \cap C) \ge m(A)$, and symmetrically for $(K \cap U, A \cap C)$. Choose $a' \in A$ with $m(N^+_{H[A]}[a']) \ge m(A)/2$. By maximality of $\Phi(a^*, k^*)$,
   $$2 m(A \cap C) + 2 m(K \cap C) + m(R \cap C) = \Phi(a^*, k^*) \ge \Phi(a', k^*) \ge 2 \cdot \frac{m(A)}{2} + 2 m(K \cap C) + m(N^+_H(k^*) \cap R) \ge m(A) + 2 m(K \cap C).$$
   Cancelling $2 m(K \cap C)$ gives $2 m(A \cap C) + m(R \cap C) \ge m(A)$. Symmetrically, comparing with $(a^*, k')$ for $k' \in K$ with $m(N^+_{H[K]}[k']) \ge m(K)/2$ gives $2 m(K \cap C) + m(R \cap C) \ge m(K)$. Thus the only remaining Hall condition is $m(C) \ge m(V)/2$. $\square$

### Theorem 4 (Sharp 11-Vertex Oriented $\alpha(H) = 2$ Refutation $H_{11,\mathrm{cyc}}$ of `Hall-Violator Swap`)
**Witness $H_{11,\mathrm{cyc}}$:** $n = 11$, purely oriented (0 digons), $|A| = 38$, $\alpha(H) = 2$, weights $w = (23, 30, 9, 15, 56, 5, 61, 30, 29, 23, 1)$, $w(V) = 282$:
- Arcs: `(0,6), (0,7), (0,9), (1,2), (1,4), (1,5), (1,7), (1,9), (2,5), (2,10), (3,0), (3,5), (3,6), (3,8), (4,2), (4,3), (4,8), (4,9), (5,0), (5,6), (5,10), (6,1), (6,7), (6,9), (6,10), (7,2), (7,4), (7,5), (7,8), (8,0), (8,6), (8,9), (9,3), (9,10), (10,0), (10,1), (10,4), (10,7)`.

**Exact Deterministic 3-Cycle (`minA == maxA`, `det_lane56_min_diff`, zero tie-breaking):**
1. $S_1 = \{4\}$: `cov = 132/282`, `def = 18`, strictly unique violator `minA == maxA = {0, 1, 5, 6, 7, 10}`. Peel diffs $(v, m(N^+_A[v]) - m(N^-_A[v]))$: `10: 17 < 5: 25 < 6: 33 < 0: 85` (negatives: `7: -110, 1: -27`). Unique minimum nonnegative diff is `10`, whose closed undirected neighborhood covers all of $A$, giving $I_A = \{10\}$ and $S_2 = \{10\}$.
2. $S_2 = \{10\}$: `cov = 140/282`, `def = 2`, strictly unique violator `minA == maxA = {2, 3, 5, 6, 8, 9}`. Step 1 nonnegative diffs: `2: 5 < 5: 37 < 8: 69 < 3: 72`; picks `2`. Remaining `{3, 6, 8, 9}` nonnegative diffs: `3: 67 < 8: 69`; picks `3`. Gives $I_A = \{2, 3\}$ and $S_3 = \{2, 3\}$.
3. $S_3 = \{2, 3\}$: `cov = 143/282 > 141 = w(V)/2`, `def = 2`, strictly unique singleton violator `minA == maxA = {4}`. Every peel rule must output $I_A = \{4\}$, and since `4` is adjacent to both `2` and `3`, $S_4 = \{4\} = S_1$!

Thus `Hall-Violator Swap` (`det_lane56_min_diff`) cycles even on purely oriented $\alpha(H) = 2$ digraphs, and a `cov >= w(V)/2` state (`{2, 3}`) deterministically drops below `w(V)/2` under *any* swap rule. Meanwhile $H_{11,\mathrm{cyc}}$ has 15 valid `WH-IS` solutions (e.g. $\{1\}$, $\{0, 1\}$).

---

## 3. Target 2: Cographs (`Plain-WLQK >= 1/2` and `Weighted-Hall-WLQK`)

### Theorem 3 (Exact Complete-Join Hall Characterization)
**Statement.** *Let $H = D_1 \bowtie \dots \bowtie D_k$ ($k \ge 2$) be a complete join of digraphs (arbitrary inter-part arcs, digons allowed) with nonnegative weights $m$ ordered so $m(D_1) \ge \dots \ge m(D_k)$. Let $S \in \mathcal{I}(H)$ with $C = N^+_H[S]$ and $U = V \setminus C$.*
1. *If $A \subseteq U$ intersects at least two parts $D_a, D_b$ ($a \neq b$), then $N_{U(H)}(A) \cap C = C$.*
2. *If $A \subseteq U \cap D_j$ for a single part $D_j$, then $N_{U(H)}(A) \cap C = (C \setminus D_j) \sqcup (N_{U(D_j)}(A) \cap (C \cap D_j))$. In particular, if $m(C) \ge m(D_j)$, then $m(A) \le m(U \cap D_j) = m(D_j) - m(C \cap D_j) \le m(C) - m(C \cap D_j) = m(C \setminus D_j) \le m(N_{U(H)}(A) \cap C)$.*
3. *Consequently:*
   - *In **Case A** ($m(D_1) \le m(V)/2$): $S$ passes `WH-IS(H, m)` iff $m(C) \ge m(V)/2$.*
   - *In **Case B** ($m(D_1) > m(V)/2$): $S$ passes `WH-IS(H, m)` iff $m(C) \ge m(V)/2$ and for every $A \subseteq U \cap D_1$, $m(A) - m(N_{U(D_1)}(A) \cap (C \cap D_1)) \le m(C \setminus D_1)$. In particular, both (a) any $S \in \mathrm{WH\text{-}IS}(D_1, m|_{D_1})$ with $m(C) \ge m(V)/2$, and (b) any $S \in \mathcal{I}(H)$ with $m(C) \ge m(D_1)$, automatically pass `WH-IS(H, m)`.*

**Proof.**
(1) Every $c \in C$ lies in at most one of $D_a, D_b$, hence is adjacent in $U(H)$ to whichever of $A \cap D_a$ or $A \cap D_b$ lies outside $c$'s part.
(2) Every $u \in D_j$ is adjacent to all of $V \setminus D_j$, hence $N_{U(H)}(A) \cap C$ is the disjoint union of $C \setminus D_j$ and $N_{U(D_j)}(A) \cap (C \cap D_j)$. The displayed inequality follows from $m(D_j) = m(U \cap D_j) + m(C \cap D_j)$ and $m(C) = m(C \setminus D_j) + m(C \cap D_j)$.
(3) Since $m(D_1) \ge m(D_j)$ for all $j \ge 2$, $m(D_j) \le m(V)/2$ for all $j \ge 2$. Thus whenever $m(C) \ge m(V)/2$, neither multi-part subsets $A \subseteq U$ nor subsets $A \subseteq U \cap D_j$ ($j \ge 2$) can violate Hall. In Case A, $m(D_1) \le m(V)/2 \le m(C)$ eliminates $D_1$ too. In Case B, only $A \subseteq U \cap D_1$ remains, and if $S \in \mathrm{WH\text{-}IS}(D_1, m|_{D_1})$ then $m(A) - m(N_{U(D_1)}(A) \cap (C \cap D_1)) \le 0 \le m(C \setminus D_1)$. $\square$

### Theorem 5 (Sharp 7-Vertex Oriented Depth-3 Cograph Refutation $H_{7,\mathrm{bestQK}}$)
**Witness $H_{7,\mathrm{bestQK}}$:** Depth-3 oriented (digon-free) Case-B cograph $H_{7,\mathrm{bestQK}} = D_1 \bowtie D_2$ where $D_1 = (0 \to 1) \sqcup (2 \to 4 \to 3 \to 2)$, $D_2 = (6 \to 5)$, weights $w = (21, 26, 84, 94, 49, 31, 1)$, $w(V) = 306$, $w(D_1) = 274 > 153 = w(V)/2$, $w(D_2) = 32$:
- Arcs ($|A| = 15$): `(0,1), (0,6), (1,6), (2,4), (3,2), (4,3), (4,5), (5,0), (5,1), (5,2), (5,3), (6,2), (6,3), (6,4), (6,5)`.
- Every $Q \in \bigcup_i (\mathrm{WH\text{-}IS}(D_i, m|_{D_i}) \cap \mathcal{Q}(H))$:
  - $Q^* = \{6\} \subseteq D_2$: $H$-QK, `WH-IS(D_2)` (`cov_{D_2} = 32/32`), **unique maximum $H$-coverage `259/306`**, yet **fails `WH-WLQK(H, m)`** with exact deficit $15$ (`minA = {0, 1}`, $m(\{0,1\}) = 47 > 32 = m(\{5, 6\})$)!
  - Meanwhile $\{5\} \subseteq D_2$ (`cov = 256/306`) and $\{0, 2\}, \{0, 3\}, \{0, 4\} \subseteq D_1$ (`cov = 181, 226, 222`) are all in $\bigcup_i (\mathrm{WH\text{-}IS}(D_i) \cap \mathcal{Q}(H))$ and **pass `WH-WLQK(H, m)`**!

---

## 4. Reproducible Verification & Artifacts

- `verify_all.py`: Exact integer/`Fraction` + exhaustive $2^{|U|}$ Hall verification covering all 5 suites (Theorem 1 on 300 $\alpha \le 2$ digraphs; Theorem 2 on 300 $R \bowtie (A \sqcup K)$ digraphs; Theorem 3 on 200 cograph joins; Theorem 4 exact witness $H_{11,\mathrm{cyc}}$; Theorem 5 exact witness $H_{7,\mathrm{bestQK}}$).
- C++17 search sources in `scratch/sqk-lane-alpha2-cograph-close/`: `probe_deep_alpha2_and_cograph.cpp`, `probe_targeted_close.cpp`, `probe_hypotheses_both.cpp`, `probe_sa_sharp_candidates.cpp`, `probe_sa_break_both.cpp`, plus earlier exploratory probes.
