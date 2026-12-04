# Lane 107 Report: $\alpha(D) \le 2$ Rectangular $S_{\mathrm{ok}}$ Refutation, Universal $B$-Covered Deletion, Blocker-Pair QK Lemma, and Cograph `Sim(H)` Extensions

All artifacts are stored under `scratch/sqk-lane-alpha2-cograph-sim/` with zero tracked repository file modifications. Exact integer/`Fraction` verification is provided in `verify_all.py` (all 3 suites pass with exit code 0).

---

## Part 1: Target 1 — $\alpha(D) \le 2$ Digraphs (Digons Allowed)

### Theorem 1.1 (Sharp Refutation of Lane 105's Unreduced Rectangular $V \times S_{\mathrm{ok}}$ LP at $n = 8$)

There exists a strongly connected, oriented, source-free, sink-free, co-bipartite digraph $G_8$ on $n = 8$ vertices (hence $\alpha(G_8) = 2$) whose Lane 105 rectangular $V \times S_{\mathrm{ok}}(G_8)$ LP has exact value
```math
\max_{p \in \Delta(S_{\mathrm{ok}}(G_8))} \min_{v \in V} \left(p(N^-[v]) + \frac{1}{2} p(M(v))\right) = \frac{20}{41} \lt \frac{1}{2},
```
while full `Plain WLQK` on $G_8$ has exact value $5/8 \gt 1/2$ (and `Sim(G_8)` holds explicitly via the 2-QK mixture $\frac{1}{2}\delta_{\{2\}} + \frac{1}{2}\delta_{\{0,6\}}$ with $\mathbb{E}[|Q|] = 3/2 \le 4 = n/2$).

**Explicit Witness $G_8$ ($n = 8$, 18 arcs):**
- Co-bipartite partition: $C_1 = \{0, 1, 2, 4, 5\}$ (5-vertex tournament) and $C_2 = \{3, 6, 7\}$ (transitive tournament $6 \to 3 \to 7$, $6 \to 7$).
- Out-neighborhoods:
  - $N^+(0) = \{1, 4, 5\}$, $N^+(1) = \{2, 5\}$, $N^+(2) = \{0, 6\}$, $N^+(3) = \{7\}$,
  - $N^+(4) = \{1, 2\}$, $N^+(5) = \{2, 4\}$, $N^+(6) = \{3, 7\}$, $N^+(7) = \{0, 2, 4, 5\}$.
- Exact $S_{\mathrm{ok}}(G_8) = \{0, 1, 2, 4, 5, 6\}$:
  - $u = 2$ is a king ($B(2) = \emptyset$), and each $u \in \{0, 1, 4, 5, 6\}$ satisfies $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge 1/2$.
  - $u = 7 \notin S_{\mathrm{ok}}(G_8)$: $M(7) = \{1\}$, $B(7) = \{3\}$, and $3 \notin N^{++}(1) = \{0, 1, 2, 4, 5, 6\}$, so $M_{\mathrm{QK}}(7) = \emptyset$.
  - $u = 3 \notin S_{\mathrm{ok}}(G_8)$: $M(3) = \{0, 1, 2, 4, 5\}$, $B(3) = \{1, 6\}$, $M_{\mathrm{QK}}(3) = \{1, 2, 4, 5\}$ ($0 \notin M_{\mathrm{QK}}(3)$ since $6 \notin N^{++}(0)$), and $\mathrm{val}_{\mathrm{cov}}(\{1, 2, 4, 5\} \to \{0, 1, 2, 4, 5\}) = 2/5 \lt 1/2$ (dual certificate: $\nu = (2, 1, 0, 1, 1)/5$ on $(0, 1, 2, 4, 5)$ gives $\nu(N^+[x] \cap M(3)) = 2/5$ for all $x \in \{1, 2, 4, 5\}$).
- **Exact Dual Certificate:** Set
  ```math
  w^* = \frac{1}{41}(9, 2, 11, 0, 7, 2, 0, 10) \in \Delta(V).
  ```
  Direct evaluation gives $\Phi_{w^*}(u) = w^*(N^+[u]) + \frac{1}{2} w^*(M(u)) = 20/41 \lt 1/2$ for every $u \in S_{\mathrm{ok}}(G_8) = \{0, 1, 2, 4, 5, 6\}$.
- **Full `Plain WLQK` & `Sim(G_8)`:** $Q_1 = \{2\}$ covers $\{0, 2, 6\}$ and $Q_2 = \{0, 6\}$ covers $\{0, 1, 3, 4, 5, 6, 7\}$, so $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ covers every vertex with probability $\ge 1/2$ and has $\mathbb{E}[|Q|] = 3/2 \le 4$. Exact full `Plain WLQK` value is $5/8$.
- **Minimality evidence:** Targeted SA on $V \times S_{\mathrm{ok}}$ at $n = 6$ achieved minimum $8/15$ and at $n = 7$ achieved minimum $1/2$.

---

### Theorem 1.2 (Universal $B$-Covered Deletion Lemma — Arbitrary $\alpha$, Digons Allowed)

Let $D = (V, A)$ be any finite loopless digraph (digons allowed, arbitrary $\alpha(D)$). Suppose a vertex $u \in V$ has a blocker $b \in B(u) = V \setminus N^{++}_D(u)$ such that
```math
N^-_D[b] \cap M(u) = \emptyset.
```
Then:
1. $N^-_D[b] \subseteq N^-_D(u) \subsetneq N^-_D[u]$.
2. $\mathcal{Q}(D - u) \subseteq \mathcal{Q}(D)$.
3. Every `Plain WLQK >= 1/2` distribution $\lambda \in \Delta(\mathcal{Q}(D - u))$ is directly a `Plain WLQK >= 1/2` distribution on $D$. Moreover, `Sim` lifts from $D - u$ to $D$ whenever $D - u$ is source-free (and `Sim*` lifts whenever $s(D - u) \le s(D) + 1$).

**Proof.**
1. Let $y \in N^-_D[b]$. Since $b \in B(u)$, $b \notin N^+_D[u]$ and no vertex of $N^+_D[u]$ has an arc to $b$, so $y \notin N^+_D[u]$. By hypothesis $y \notin M(u)$. Since $V = N^+_D[u] \cup M(u) \cup N^-_D(u)$, it follows that $y \in N^-_D(u) \subsetneq N^-_D[u]$.
2. Let $Q \in \mathcal{Q}(D - u)$. Then $Q$ is an independent set of $D$ and 2-dominates $V \setminus \{u\}$ in $D - u$. In particular, $Q$ reaches $b \in V \setminus \{u\}$ by a directed path of length $\le 2$ in $D - u$:
   - If $b \in Q$, then $b \in N^-_D[b] \subseteq N^-_D(u)$ gives $b \to u$, so $u \in N^+_D(Q)$.
   - If $q \to b$ for some $q \in Q$, then $q \in N^-_D(b) \subseteq N^-_D(u)$ gives $q \to u$, so $u \in N^+_D(Q)$.
   - If $q \to y \to b$ for some $q \in Q$ and $y \in V \setminus \{u\}$, then $y \in N^-_D(b) \subseteq N^-_D(u)$ gives $q \to y \to u$, so $u \in N^{++}_D(Q)$.
   Hence $u \in N^{++}_D(Q)$, so $Q \in \mathcal{Q}(D)$.
3. For any $\lambda \in \Delta(\mathcal{Q}(D - u))$ covering every $v \in V \setminus \{u\}$ with probability $\ge 1/2$: for $v \neq u$, $\Pr_\lambda[v \in N^+_D[Q]] = \Pr_\lambda[v \in N^+_{D-u}[Q]] \ge 1/2$. For $u$, any $Q \in \mathcal{Q}(D - u)$ with $b \in N^+_{D-u}[Q]$ intersects $N^-_D[b] \subseteq N^-_D(u)$, hence 1-dominates $u$; thus $\Pr_\lambda[u \in N^+_D[Q]] \ge \Pr_\lambda[b \in N^+_{D-u}[Q]] \ge 1/2$. Size bounds lift immediately since $\mathbb{E}_\lambda[|Q|]$ is unchanged while $|V|$ increases by $1$. $\square$

**Remark.** Theorem 1.2 strictly generalizes Lane 105 Theorem 2.1 ($M(u) = \emptyset, B(u) \neq \emptyset$). In $G_8$, vertex $u = 7$ has $M(7) = \{1\} \neq \emptyset$ and $B(7) = \{3\}$ with $N^-_{G_8}[3] = \{3, 6\}$ disjoint from $M(7)$, so Theorem 1.2 immediately deletes $u = 7$ from $G_8$.

---

### Theorem 1.3 (Blocker-Pair Universal QK Lemma for $\alpha(D) \le 2$, Digons Allowed)

Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (digons allowed), and let $I \subseteq V$ be any independent set. If $Q^* = \{b_1, b_2\} \subseteq B(I)$ is a 2-element quasi-kernel of the induced subdigraph $D[B(I)]$, then:
1. $N^+_D[I] \subseteq N^+_D(Q^*)$, and
2. $Q^* \in \mathcal{Q}(D)$.

**Proof.**
Let $v \in N^+_D[I]$. Because $b_1, b_2 \in B(I) = V \setminus N^{++}_D(I)$, we have $v \notin \{b_1, b_2\}$, $v \not\to b_1$, and $v \not\to b_2$. Since $\{b_1, b_2\}$ is an independent set and $\alpha(D) \le 2$, the vertex $v$ cannot be non-adjacent to both $b_1$ and $b_2$. Therefore at least one of $b_1 \to v$ or $b_2 \to v$ holds, proving $N^+_D[I] \subseteq N^+_D(Q^*)$. Consequently $N^{++}_D(I) = N^+_D[I] \cup N^+_D(N^+_D[I]) \subseteq N^{++}_D(Q^*)$. Since $Q^*$ already 2-dominates $B(I) = V \setminus N^{++}_D(I)$ inside $D[B(I)]$, it follows that $N^{++}_D(Q^*) = V$, so $Q^* \in \mathcal{Q}(D)$. $\square$

---

## Part 2: Target 2 — Cographs `Plain WLQK >= 1/2` and `Sim(H)` / `Sim*(H)`

### Theorem 2.1 (Sharp Refutations of Three Natural Cograph-Join QK Lifts)

On a cograph join $H = D_1 \bowtie \dots \bowtie D_k$:
1. **Coarse Binary-Join $W^*$-Lift (`F_lift`):** Refuted at $n = 7$ (digons, exact value $2/5 \lt 1/2$), where a join part $D_1$ contains single-vertex $H$-QKs that are not QKs of $D_1$.
2. **Canonical-Join Pure-Part QKs (`F_pure_canon` = $\bigcup_i (\mathcal{Q}(D_i) \cap \mathcal{Q}(H))$):** Refuted at $n = 7$ (exact value $0$; no pure canonical-part QK is an $H$-QK).
3. **Canonical-Join $W^*$-Lift (`F_canon_lift`):** Refuted at $n = 8$ (oriented, exact value $2/5 \lt 1/2$; minimum observed $1/3$ in SA).
   - **Explicit $n = 8$ Witness:** Canonical join $H_8 = \{0, 1\} \bowtie \{2\} \bowtie \{3, 4, 5\} \bowtie \{6\} \bowtie \{7\}$, where $\{0, 1\} \cong I_2$ and $\{3, 4, 5\} \cong (3 \to 4) \sqcup \{5\}$, with arcs:
     - $0 \to \{2, 3, 5, 6\}$, $1 \to \{2, 3, 6\}$, $2 \to \{3, 5, 7\}$, $3 \to \{4\}$, $4 \to \{0, 1, 2, 6, 7\}$, $5 \to \{1, 6\}$, $6 \to \{2, 3, 7\}$, $7 \to \{0, 1, 3, 5\}$.
   - Because $\{4\}$ is an $H_8$-QK (via $4 \to 0 \to 3, 5$) that is not a QK of $D_3 = (3 \to 4) \sqcup \{5\}$, `F_canon_lift` omits $\{4\}$ and drops to exact value $2/5$, whereas full `Plain WLQK` on $H_8$ is $\ge 1/2$.

---

### Theorem 2.2 (Extended Complete-Join `Sim(H)` Closure for Majority Parts $D_1 = I_a \sqcup R$, Digons Allowed)

Let $H = D_1 \bowtie B$ be a finite loopless source-free complete join (arbitrary inter-part orientations, digons allowed, arbitrary $B$ — not necessarily a cograph) where $D_1 = I_a \sqcup R$ decomposes into its $a = |I_a|$ isolated vertices $I_a$ and the union $R$ of its components of size $\ge 2$. Let $n = |V(H)| = a + |R| + |B|$.
1. **(Small-Isolated Clique-Component Closure):** If $R = C_1 \sqcup \dots \sqcup C_m$ is a disjoint union of semicomplete cliques with $|C_j| \ge 2$ (arbitrary internal orientations, internal sources allowed), $|D_1| \ge n/2$, and $a \le |B|$, then every $Q \in \mathcal{Q}(H)$ satisfies $|Q| \le n/2$. Consequently, `Plain WLQK >= 1/2` on $H$ automatically implies `Sim(H)`.
2. **(Unconditional $I_a$-to-$B$ Domination Closure):** Suppose every $b \in B$ has at least one in-neighbor $a_b \in I_a$, and suppose $R$ satisfies either:
   - (i) $R = C_1 \sqcup \dots \sqcup C_m$ is a disjoint union of semicomplete cliques with $|C_j| \ge 2$ (internal sources allowed), or
   - (ii) $R$ admits a `Sim(R)` distribution $\lambda_R \in \Delta(\mathcal{Q}(R))$ with $\mathbb{E}_{\lambda_R}[|Q_R|] \le |R|/2$ (e.g., any source-free complete multipartite digraph or disjoint union thereof).
   Then $H$ unconditionally satisfies `Sim(H)` (and hence Arbitrary-Sink Integral SQK when $H$ is the sink-free core).

**Proof.**
1. Every $Q \in \mathcal{Q}(H)$ lies entirely in $B$ or entirely in $D_1$. If $Q \subseteq B$, then $|Q| \le |B| \le n/2$ (since $|D_1| \ge n/2$). If $Q \subseteq D_1$, then $|Q \cap C_j| \le 1 \le |C_j|/2$ for each $j$ (as $C_j$ is semicomplete of size $\ge 2$), so
   ```math
   |Q| = |Q \cap I_a| + \sum_{j=1}^m |Q \cap C_j| \le a + \frac{|R|}{2} \le \frac{a + |B| + |R|}{2} = \frac{n}{2}.
   ```
2. For each $b \in B$, choose one in-neighbor $a_b \in I_a$ and set $Q_0 = \{a_b : b \in B\} \subseteq I_a$, so $|Q_0| \le |B|$ and $B \subseteq N^+_H(Q_0)$. Partition $I_a \setminus Q_0 = X_1 \sqcup X_2$ arbitrarily.
   - In case (i), for each semicomplete clique $C_j$, let $\mu_j$ be a `Plain WLQK >= 1/2` distribution over kings of $C_j$ (every king has size $1 \le |C_j|/2$, even if $C_j$ has a source), and let $\lambda_R = \mu_1 \times \dots \times \mu_m$ on $\mathcal{Q}(R)$, so $\mathbb{E}_{\lambda_R}[|Q_R|] = m \le |R|/2$.
   - In case (ii), take the given `Sim(R)` distribution $\lambda_R$.
   Define $\lambda \in \Delta(\mathcal{Q}(H))$ by sampling $i \in \{1, 2\}$ uniformly and $Q_R \sim \lambda_R$ independently, and outputting $Q = Q_0 \cup X_i \cup Q_R$.
   - **Independence & QK:** Since $I_a$ is independent and has no edges to $R$, $Q$ is an independent set. $Q_0$ 1-dominates all of $B$; since $H$ is source-free, every $x \in I_a$ has an in-neighbor in $B$, so $Q_0$ 2-dominates all of $I_a$; and $Q_R$ 2-dominates all of $R$. Thus $Q \in \mathcal{Q}(H)$.
   - **Coverage:** Every $v \in B$ is 1-dominated by $Q_0$ with probability $1$; every $v \in I_a$ is in $Q_0 \cup X_i$ with probability $\ge 1/2$; every $v \in R$ is 1-dominated by $Q_R$ with probability $\ge 1/2$.
   - **Expected size:**
     ```math
     \mathbb{E}_\lambda[|Q|] = \frac{|I_a| + |Q_0|}{2} + \mathbb{E}_{\lambda_R}[|Q_R|] \le \frac{a + |B|}{2} + \frac{|R|}{2} = \frac{n}{2}. \quad \square
     ```

---

## Part 3: Finite Search Evidence & Surviving Open Frontiers

All searches below are finite empirical evidence (not proofs):

| Frontier | Probe / Source | Evaluations | Counterexamples | Minimum Observed |
| --- | --- | ---: | ---: | ---: |
| $B$-covered-irreducible $\alpha(D) \le 2$ $V \times S_{\mathrm{ok}}$ LP | `sa_sok_reduced.cpp`, `sa_sok_irred_hard.cpp`, `test_irred_3cycle.cpp` | 358,981 (incl. 67,383 seeded from 3-cycle gadget) | 0 | $0.536764$ |
| Full `Plain WLQK >= 1/2` on $\alpha(D) \le 2$ | `probe_alpha2_direct.cpp` | 54,653 SA | 0 | $4/7 \approx 0.571429$ |
| Depth-$\ge 3$ Cograph `Sim*(H)` ($\mathbb{E}[\lvert Q \rvert] \le (n+s)/2$) | `probe_cograph_dual.cpp` | 36,120 SA | 0 | $0.520000$ |
| Max-cov IS $I^*$ strict blocker-descent in $\alpha(D) \le 2$ | `inspect_both.cpp` | 62,000 random (878 non-QK $I^*$) | 0 | — |

**Exact Remaining Open Cores:**
1. **Target 1 ($\alpha(D) \le 2$):** Proving that the $V \times S_{\mathrm{ok}}$ LP has value $\ge 1/2$ on all **$B$-covered-irreducible** $\alpha(D) \le 2$ digraphs (0/358,981 SA CEs, `min = 0.536764`), OR proving `Plain WLQK >= 1/2` directly for $\alpha(D) \le 2$ (where Theorem 1.3 already reduces any non-QK $I \in \mathcal{F}_w$ to the singleton-king case for $D[B(I)]$).
2. **Target 2 (Cographs):** Proving `Plain WLQK >= 1/2` for general depth-$\ge 3$ cograph joins (where `F_pure_canon` and `F_canon_lift` are now both sharply refuted), and closing the remaining majority-part subcase $a \gt |B|$ when some $b_0 \in B$ has $b_0 \to I_a$ and $R \neq \emptyset$.
