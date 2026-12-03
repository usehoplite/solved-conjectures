# Lane Report: Quadratic LQK

**Target:** Investigate **Quadratic LQK**,

```math
\max_{Q \in \mathcal{Q}(D)} f\bigl(N^+_D[Q]\bigr) \;\ge\; \frac{1}{2} + \frac{1}{2}\|f\|_2^2
\qquad \forall\, \text{finite loopless } D,\;\forall\, f \in \Delta(V(D)),
```

via adversarial stress-testing, inductive weight-transfer reductions, new proved digraph classes, and structural analysis of $\chi(G) \le 4$ and $\mathcal{F}_1(T_{36})$.

---

## 1. Executive Summary

1. **Zero Counterexamples to Quadratic LQK (64,000+ exhaustive + SA + hard targets):**
   Using the normalized deficit
   $\Psi_D(f) := \frac{\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) - \frac{1}{2} - \frac{1}{2}\|f\|_2^2}{1 - \|f\|_2^2} = \frac{1}{2} - \frac{\min_{Q \in \mathcal{Q}(D)} f(V \setminus N^+_D[Q])}{1 - \|f\|_2^2}$
   (which shares the sign of $\Phi_D(f)$ while eliminating the trivial boundary trap $\Phi_D(e_v) \equiv 0$), we found **0 violations** across all $n \le 4$ digraphs (4,160), all $n = 5$ oriented graphs (59,049), named hard targets ($C_9(1,4)$, $C_{11}(1,3,4,5)$, $C_{18}(1,3,4,7)$, $T_{36}$), complete multipartite orientations ($K_{2,2,2,2}$, $K_{2,2,2,2,1}$, $K_{3,3,3,3}$), $T_4$ blow-ups, triangle-free $\chi = 4$ graphs (Grötzsch, Chvátal) and Petersen, and $\Psi$-minimizing SA on 4-colorable ($n \le 12$, oriented, digons, and $f > 0$), break ($n \le 12$), and general digraphs ($n \le 10$).
2. **Proved Theorem 1 (Generalized Break Digraph Quadratic LQK):**
   Every finite loopless digraph $D$ admitting a partition $V(D) = S \sqcup T$ with $D[S]$ having no directed cycle of length $\ge 3$ and $D[T]$ semicomplete (2-cycles allowed everywhere) satisfies Quadratic LQK via **special 2-kernels** ($Q \subseteq S$ or $Q = \{v\} \cup A$ with $v \in T$ and $A$ a 1-kernel of $D[M(v)]$). Verified on 300 random instances (7,500 exact `Fraction` weight checks).
3. **Proved Four Universal Inductive Reductions for Quadratic LQK:**
   - **Lemma A (In-Domination Weight Transfer):** $w \to v$ with $N^-_D(w) \subseteq N^-_D(v)$ shifts $f(v)$ onto $f(w)$ and strictly strengthens Quadratic LQK by $+f(w)f(v) \ge 0$.
   - **Lemma B (Nonadjacent-Domination Weight Transfer):** Nonadjacent $w, v$ with $N^-_D(w) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_D(w)$ similarly shifts $f(v)$ onto $f(w)$ and strengthens Quadratic LQK by $+f(w)f(v) \ge 0$.
   - **Lemma C (Source Independent-Set Deletion):** Deleting $N^+_D[I]$ for any independent $I$ with $N^-_D(I) = \emptyset$ preserves Quadratic LQK with exact nonnegative surplus $\frac{1}{2}(a - \|f|_A\|_2^2) + \frac{a}{2b}\|f|_B\|_2^2 \ge 0$.
   - **Lemma D (Kernel-Perfect Sink-Block Deletion):** Deleting any kernel-perfect $S$ with $N^+_D(S) \subseteq S$ preserves Quadratic LQK with the same nonnegative surplus.
4. **4-Colorable Digraphs ($\chi(G) \le 4$):**
   Quadratic LQK holds unconditionally on all complete 4-partite digraphs (Lane 13) and whenever $w_1 + w_2 \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$, and has 0 violations in all stress tests. However, we **exact-refuted** the natural constructive 4-colorable QK family (24 color-permutation lifts $\cup$ 6 bipartite pair-lifts $\cup$ 12 single-class-3-colorable pair-lifts) on an explicit 8-vertex oriented 4-colorable digraph with exact $\Phi = -1/25$, $\Psi = -1/18$ (while the off-family QK $\{0, 4, 7\}$ achieves $4/5 > 16/25$). Full $\chi(G) \le 4$ Quadratic LQK remains open.
5. **$\mathcal{F}_1(T_{36})$ Escapes the Banks / $\mathcal{F}_{\mathrm{CL}}$ Obstruction:**
   Unlike $\mathcal{F}_{\mathrm{CL}}(T_{36}) \subseteq \mathrm{Banks}(T_{36}) = \mathrm{Outer}_{27}$ ($\mathrm{val} = 4/9 < 1/2$), the 1-step lifting family $\mathcal{F}_1(T_{36})$ equals **all 36 vertices** of $T_{36}$ (including all 9 non-Banks central vertices; e.g., $(0, 1, 1)$ is a king of $N^-_{T_{36}}((2, 1, 1))$), and therefore satisfies full Semicomplete Quadratic LQK on $T_{36}$.

---

## 2. Proved Theorems & Inductive Reductions

### Lemma A (In-Domination Weight Transfer for Quadratic LQK)
Let $D$ be a finite loopless digraph and $f \in \Delta(V(D))$. Suppose $w \to v$ and $N^-_D(w) \subseteq N^-_D(v)$. Define $D' = D - v$ and $f' \in \Delta(V(D'))$ by $f'(w) = f(w) + f(v)$ and $f'(x) = f(x)$ for $x \in V(D') \setminus \{w\}$. Then every $Q \in \mathcal{Q}(D')$ satisfies $Q \in \mathcal{Q}(D)$ and $f(N^+_D[Q]) \ge f'(N^+_{D'}[Q])$, while

```math
\frac{1}{2} + \frac{1}{2}\|f'\|_2^2 \;=\; \frac{1}{2} + \frac{1}{2}\|f\|_2^2 + f(w)f(v) \;\ge\; \frac{1}{2} + \frac{1}{2}\|f\|_2^2.
```

**Proof.** Any $Q \in \mathcal{Q}(D')$ is independent in $D$. Since $w \in N^{++}_{D'}[Q]$, either $w \in Q$ (so $w \to v$ gives $v \in N^+_D[Q]$), or $q \to w$ for $q \in Q$ (so $q \in N^-_D(w) \subseteq N^-_D(v)$ gives $v \in N^+_D[Q]$), or $q \to u \to w$ (so $u \in N^-_D(w) \subseteq N^-_D(v)$ gives $q \to u \to v \in N^{++}_D[Q]$). Hence $Q \in \mathcal{Q}(D)$ and $w \in N^+_{D'}[Q] \implies v \in N^+_D[Q]$, giving $f(N^+_D[Q]) \ge f'(N^+_{D'}[Q])$. The $L^2$ identity is immediate from $(f(w)+f(v))^2 = f(w)^2 + f(v)^2 + 2f(w)f(v)$. $\square$

### Lemma B (Nonadjacent-Domination Weight Transfer for Quadratic LQK)
If $w, v$ are nonadjacent in $D$ with $N^-_D(w) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_D(w)$, then every $Q \in \mathcal{Q}(D - v)$ yields a $Q' \in \{Q, Q \cup \{v\}\} \cap \mathcal{Q}(D)$ with $f(N^+_D[Q']) \ge f'(N^+_{D-v}[Q])$, and again $\|f'\|_2^2 = \|f\|_2^2 + 2f(w)f(v) \ge \|f\|_2^2$.

**Proof.** If $w \in N^+_{D-v}(Q)$ or $w \in N^{++}_{D-v}(Q)$, then $N^-_D(w) \subseteq N^-_D(v)$ puts $v \in N^+_D[Q]$ or $N^{++}_D[Q]$ respectively, so $Q' = Q$ works. If $w \in Q$, then either $Q \setminus \{w\}$ has an arc to $v$ (so $v \in N^+_D[Q]$ and $Q' = Q$ works), or $Q \cup \{v\}$ is independent (since $N^+_D(v) \subseteq N^+_D(w)$ has no arcs into $Q$) and $v \in Q \cup \{v\} \subseteq N^+_D[Q \cup \{v\}]$. $\square$

### Lemmas C & D (Source Independent-Set & Kernel-Perfect Sink-Block Deletion)
If $S \subseteq V(D)$ is kernel-perfect with $N^+_D(S) \subseteq S$ (or $S = N^+_D[I]$ for an independent set $I$ with $N^-_D(I) = \emptyset$), let $U = V(D) \setminus S$, $a = f(S)$, $b = f(U) = 1 - a$. If $b = 0$, a 1-kernel of $D[S]$ (or $I$) covers weight $1$. If $b > 0$ and $D[U]$ satisfies Quadratic LQK, take $Q_U \in \mathcal{Q}(D[U])$ with $f(N^+_{D[U]}[Q_U]) \ge \frac{1}{2}b + \frac{1}{2}\frac{\|f|_U\|_2^2}{b}$. Lifting $Q_U$ to $Q = Q_U \cup K(S \setminus N^+_D[Q_U]) \in \mathcal{Q}(D)$ (or $Q_U \cup I$) covers $S \cup N^+_{D[U]}[Q_U]$, giving:

```math
f(N^+_D[Q]) - \left(\frac{1}{2} + \frac{1}{2}\|f\|_2^2\right)
\;\ge\; \frac{1}{2}\bigl(a - \|f|_S\|_2^2\bigr) + \frac{a}{2b}\|f|_U\|_2^2 \;\ge\; 0. \qquad \square
```

### Theorem 1 (Generalized Break Digraph Quadratic LQK)
*Let $D$ be a finite loopless digraph admitting a partition $V(D) = S \sqcup T$ such that $D[S]$ has no directed cycle of length $\ge 3$ and $D[T]$ is semicomplete (2-cycles allowed in $S$, $T$, and between $S$ and $T$). For every $f \in \Delta(V(D))$, there exists a special quasi-kernel $Q \in \mathcal{Q}(D)$ — meaning either $Q \subseteq S$, or $Q = \{v\} \cup A$ for some $v \in T$ and some 1-kernel $A$ of $D[M(v)]$ (where $M(v) = V \setminus (N^+_D[v] \cup N^-_D(v)) \subseteq S$) — such that*

```math
f\bigl(N^+_D[Q]\bigr) \;\ge\; \frac{1}{2} + \frac{1}{2}\|f\|_2^2.
```

**Proof.** By induction on $2|S| + |T|$, lifting Nguyen–Scott–Seymour Theorem 3.4 (and Lane 1's reversible-sink extension) via Lemma A.
- **Base case $S = \emptyset$:** $D = D[T]$ is semicomplete; Semicomplete Quadratic LQK (Lane 3) yields a king $v^*$ with $f(N^+_D[v^*]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$, and $\{v^*\} = \{v^*\} \cup \emptyset$ is special.
- **Step (1):** Assume $\{v\} \cup A$ is a 2-kernel of $D$ for every $v \in T$ and every 1-kernel $A$ of $D[M(v)]$. Otherwise, some $w \neq v$ is not 2-covered by $\{v\} \cup A$. Since $w \notin N^+_D[v] \cup M(v)$ (as $A$ 1-covers $M(v)$), we have $w \to v$. Every $u \in N^-_D(w)$ cannot lie in $N^+_D[v] \cup M(v)$ (else $w \in N^{++}_D[\{v\} \cup A]$), so $u \in N^-_D(v)$. Thus $w \to v$ with $N^-_D(w) \subseteq N^-_D(v)$ is an in-domination. Applying Lemma A deletes $v$ (decreasing $2|S| + |T|$ by 1), strictly strengthens $\frac{1}{2} + \frac{1}{2}\|f\|_2^2$, and preserves specialty (for $u \in T \setminus \{v\}$, $v$ is adjacent to $u$ so $M_{D-v}(u) = M_D(u)$).
- **Step (2):** Since $D[S]$ has no directed cycle of length $\ge 3$, $D[S]$ has a reversible sink $s \in S$ (every $x \in N^+_{D[S]}(s)$ satisfies $x \to s$, and every induced subgraph of $D[S]$ is kernel-perfect by Richardson's theorem). Form $D'$ by adding $t \to s$ for every $t \in T$ nonadjacent to $s$ in $D$. Then $(S \setminus \{s\}, T \cup \{s\})$ is a generalized break of $D'$ with $2|S \setminus \{s\}| + |T \cup \{s\}| = 2|S| + |T| - 1$. By induction on $(D', f)$ (same $f$, hence same $\frac{1}{2} + \frac{1}{2}\|f\|_2^2$), there is a special 2-kernel $K'$ of $(D', S \setminus \{s\}, T \cup \{s\})$ with $f(N^+_{D'}[K']) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$:
  - If $K' \subseteq S \setminus \{s\}$, no new arc leaves $K'$, so $N^+_D[K'] = N^+_{D'}[K']$ and $K'$ 2-covers $V \setminus \{s\}$ in $D$. If $K'$ does not 2-cover $s$ in $D$, then no arc goes from $K'$ to $s$, and by reversible-sinkness no arc goes from $s$ to $K'$; thus $K = K' \cup \{s\} \subseteq S$ is a special 2-kernel of $D$ with $N^+_D[K] \supseteq N^+_{D'}[K']$.
  - If $K' = \{s\} \cup A$ with $A \subseteq S \setminus \{s\}$, then $K' \subseteq S$, no new arc leaves $K'$, and $K'$ already 2-covers $V$ in $D$ with $N^+_D[K'] = N^+_{D'}[K']$.
  - If $K' = \{v\} \cup A'$ for $v \in T$ adjacent to $s$ in $D$, then $M_{D'}(v) = M_D(v)$, $K'$ is a 2-kernel of $D$ by Step (1), and $N^+_D[K'] = N^+_{D'}[K']$.
  - If $K' = \{v\} \cup A'$ for $v \in T$ nonadjacent to $s$ in $D$, then $M_{D'}(v) = M_D(v) \setminus \{s\}$ and $s \in N^+_{D'}[K']$. If $A'$ 1-covers $s$ in $D$, then $A'$ is a 1-kernel of $D[M_D(v)]$ and $K = K'$ works with $s \in N^+_D[A'] \subseteq N^+_D[K]$. Otherwise, by reversible-sinkness $s$ has no arc to $A'$, so $A' \cup \{s\}$ is a 1-kernel of $D[M_D(v)]$, and $K = K' \cup \{s\}$ is a 2-kernel of $D$ by Step (1) with $s \in K \subseteq N^+_D[K]$, hence $N^+_D[K] \supseteq N^+_{D'}[K']$. $\square$

---

## 3. Stress-Test Results Summary

All stress tests minimized $\Psi_D(f) = \Phi_D(f) / (1 - \|f\|_2^2)$ via multi-start projected subgradient + pairwise coordinate polish (and SA over $D$):

| Suite | Scope | Violations | Min $\Psi_D(f)$ | Min $\Phi_D(f)$ |
|---|---|---:|---:|---:|
| Exhaustive $n=3$ | All 64 digraphs | 0 | $0$ ($C_3$, uniform) | $0$ |
| Exhaustive $n=4$ | All 4,096 digraphs | 0 | $0$ ($C_3 + v$) | $0$ |
| Exhaustive $n=5$ | All 59,049 oriented graphs | 0 | $0$ (regular $T_5$) | $0$ |
| Named circulants | $C_9(1,4)$, $C_{11}(1,3,4,5)$, $C_{18}(1,3,4,7)$ | 0 | $1/8$, $1/6$, $0.4412$ | $1/9$, $1/8$, $5/12$ |
| $T_{36}$ (Brandt–Grundbacher) | 36-vertex tournament (36 kings) | 0 | $0.000934$ | $0.000830$ |
| Complete multipartite | $K_{2,2,2,2}$ (500), $K_{2,2,2,2,1}$ (300), $K_{3,3,3,3}$ (100) | 0 | $0$ ($f>0$: $0.064$–$0.153$) | $0$ |
| $T_4$ blow-ups | $T_4[E_2]$ ($n=8$), $T_4[E_3]$ ($n=12$) | 0 | $0.00245$, $0.00418$ | — |
| Triangle-free ($\chi=3,4$) | Petersen, Grötzsch, Chvátal (100 orient. each) | 0 | $1/4$ ($C_5$ tight) | — |
| 4-colorable SA | $n=6,8,10,12$ (oriented, digons, and $f>0$) | 0 | $0$ ($f>0$: $\ge 0.085$) | $0$ |
| Break digraphs SA + exact | $n=6,8,10,12$ SA + 300 exact-Fraction instances | 0 | $0$ | $0$ |
| General digraphs SA | $n=6,7,8,9,10$ (1,500 SA steps each) | 0 | $0$ | $0$ |

---

## 4. 4-Colorable Constructive Family Refutation & $\mathcal{F}_1(T_{36})$

- **Refutation of Constructive 4-Colorable Family:** On the 8-vertex 4-colorable oriented graph (`arcs = [(0,2),(0,5),(1,4),(1,7),(2,1),(2,4),(2,7),(3,2),(3,5),(4,3),(4,6),(6,1),(7,6)]`, colored by $v \bmod 4$) with $f = (0, 1/5, 0, 0, 1/5, 0, 2/5, 1/5)$ ($\|f\|_2^2 = 7/25$, RHS $= 16/25$), the entire union of 24 color-permutation lifts, 6 bipartite pair-lifts (all 4 kernel orders), and 12 single-class-3-colorable pair-lifts achieves at most $3/5 < 16/25$ ($\Phi = -1/25$, $\Psi = -1/18$). The off-family QK $Q^* = \{0, 4, 7\}$ achieves $4/5 > 16/25$. The mechanism is that $U = V \setminus N^+_D[I_0 \cup I_3]$ forces vertex $1$ into $Q$ (displacing $4, 7$ and losing $6$), even though $\{4, 7\}$ already 2-dominates $1$ via $4 \to 6 \to 1$.
- **$\mathcal{F}_1(T_{36})$ Analysis:** Exact check in `verify_all.py` confirms $\mathcal{F}_1(T_{36}) = V(T_{36})$ (all 36 vertices, including all 9 non-Banks central vertices; e.g., $(0, 1, 1)$ is a king of $N^-_{T_{36}}((2, 1, 1))$). Thus 1-step $H_v$-lifting escapes the Brandt–Grundbacher Banks barrier that kills recursive $\mathcal{F}_{\mathrm{CL}}(T_{36})$.

---

## 5. Files & Reproduction

- `scratch/sqk-lane-quadratic-lqk/verify_all.py`: Zero-dependency exact-`Fraction` verifier for $\mathcal{F}_1(T_{36})$, Theorem 1, 4-colorable constructive family refutation, and Lemmas A–B.
- `scratch/sqk-lane-quadratic-lqk/qlqk_psi.cpp`: C++17 $\Psi$-minimizing stress-tester (exhaustive $n \le 5$, named targets, 4-colorable/break/general SA).
- `scratch/sqk-lane-quadratic-lqk/stress_extra.cpp`: C++17 stress-tester for $K_{2,2,2,2}$, $K_{2,2,2,2,1}$, $K_{3,3,3,3}$, $T_4$ blow-ups, Petersen/Grötzsch/Chvátal, and $f > 0$ 4-colorable SA.
- `scratch/sqk-lane-quadratic-lqk/test_families.cpp`: C++17 search that discovered the 4-colorable constructive family refutation.
- `scratch/sqk-lane-quadratic-lqk/check_t36_f1_and_break.py`: Helper module for $T_{36}$ and generalized break verification.
