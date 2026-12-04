# `Weighted-Hall-IS`, Cograph `Weighted-Hall-WLQK`, and `Hd3` on 2-KP & Unblocked Digraphs

All exact integer and subset-enumeration verifications pass in `verify_all.py` (all 4 suites, exit 0), backed by 6 C++17 Max-Flow / SA probes in `scratch/sqk-lane-whis-cograph-hd3/`.

---

## Target 1A — `Weighted-Hall-IS(H, m)`

Recall `Weighted-Hall-IS(H, m)`: for a finite loopless digraph $H = (V, A)$ (digons and sources allowed) and $m: V \to \mathbb{R}_{\ge 0}$, there exists an independent set $S \subseteq V$ such that for every $A \subseteq V \setminus N^+_H[S]$,
$$m(A) \le m\bigl(N_{U(H)}(A) \cap N^+_H[S]\bigr).$$
By Lane 74 Proposition 1.3, universal `Weighted-Hall-IS` immediately implies `Weighted-Hall-WLQK` for all unblocked / local-in-king-covered digraphs in 3 lines.

### Theorem 1.1 (Unconditional `Weighted-Hall-IS` for ALL 2-KP & Quasi-Transitive Digraphs, 6 Lines)
**Statement.** Every finite loopless 2-KP digraph $H$ (including all 4-colorable, 3-colorable, 2-acyclic, planar, OKP-FVS, and bipartite/1-KP digraphs, with digons and sources) and every quasi-transitive digraph (including all semicomplete $\alpha = 1$ digraphs) satisfies `Weighted-Hall-IS(H, m)` for all $m: V(H) \to \mathbb{R}_{\ge 0}$.

**Proof (2-KP).** Let $V(H) = A_1 \sqcup A_2$ with $H[A_1]$ and $H[A_2]$ both out-kernel-perfect (OKP).
1. Form the bipartite flow network on $(A_1, A_2; E_{U(H)}(A_1, A_2))$ with source capacities $m(u)$ ($u \in A_1$), sink capacities $m(v)$ ($v \in A_2$), and $\infty$-capacity edges $u \to v$ for $uv \in E(U(H))$.
2. Compute a maximum $s$-$t$ flow $f$, and let $S \subseteq A_1$, $T \subseteq A_2$ be the vertices reachable from $s$ in the residual graph.
3. Because every $A_1$-$A_2$ edge has capacity $\infty$, there are **zero undirected edges** in $U(H)$ between $S$ and $A_2 \setminus T$.
4. Let $C := S \sqcup (A_2 \setminus T)$. Since $H[S]$ and $H[A_2 \setminus T]$ are induced subgraphs of OKP digraphs with zero edges between them, they admit out-kernels $K_1 \subseteq S$ and $K_2 \subseteq A_2 \setminus T$, and $K := K_1 \sqcup K_2$ is an **independent set** of $H$ with $C \subseteq N^+_H[K]$.
5. By max-flow / min-cut, $f$ saturates $A_1 \setminus S$ into $A_2 \setminus T \subseteq C$ and (reversing edges) saturates $T$ into $S \subseteq C$ with zero flow between $A_1 \setminus S$ and $T$. Since $S \cap (A_2 \setminus T) = \emptyset$, this gives a weighted Hall matching of $V \setminus C = (A_1 \setminus S) \sqcup T$ into $C \subseteq N^+_H[K]$.
6. Thus for every $A \subseteq V \setminus N^+_H[K] \subseteq V \setminus C$, $m(A) \le m(N_{U(H)}(A) \cap C) \le m(N_{U(H)}(A) \cap N^+_H[K])$. $\blacksquare$

For quasi-transitive digraphs, every QK is an independent set, so Lane 74 Theorem 1.2 directly implies `Weighted-Hall-IS(H, m)`. **Consequence:** any counterexample to universal `Weighted-Hall-IS` must be **non-2-KP** ($\chi(U(H)) \ge 5$ and $\vec{\chi}(H) \ge 3$) and non-QT.

### Proposition 1.2 (Sharp Refutation of 1-Vertex MaxFlow Peeling)
The 1-vertex inductive condition $\exists v \in V,\, \mathrm{MaxFlow}(R(v) \to N^+_H[v]) = m(R(v))$ (where $R(v) = N^-_H(v) \setminus N^+_H[v]$) **FAILS** even on triangle-free bipartite digraphs:
- **Uniform weights ($m \equiv 1$):** 2-in-regular, 2-out-regular orientation of $K_{4,4}$ ($n = 8$). Because $K_{4,4}$ is triangle-free, $N_{U(H)}(R(v)) \cap N^+_H[v] = \{v\}$ for every $v$, giving $m(R(v)) = 2 > 1 = m(v)$ for all $8$ vertices.
- **General weights ($n = 6$):** Oriented $K_{3,3}$ with $A = \{0,1,2\}$ ($m = 10$, $d^- = 2$ from $B$, $d^+ = 1$ to $B$) and $B = \{3,4,5\}$ ($m = 6$, $d^- = 1$ from $A$, $d^+ = 2$ to $A$). Every $u \in A$ has $m(R(u)) = 12 > 10 = m(u)$, and every $v \in B$ has $m(R(v)) = 10 > 6 = m(v)$, with zero edges between $R$ and $N^+$ by triangle-freeness.

### Adversarial Smooth-Gradient $\rho^*$-SA & `Hall-Violator Swap` Discovery
- **Smooth-gradient $\rho^*$-SA (`probe_whis_nonokp_sa.cpp`, `probe_chi5_whis_and_cograph.cpp`):** Minimizing $\rho^*(H, m) = \max_{S \in \mathcal{I}(H)} \min_{\emptyset \neq A \subseteq V \setminus N^+[S]} m(N_U(A) \cap N^+[S]) / m(A)$ over strictly out-kernel-less digraphs found **0 counterexamples** across 60,000+ evaluations, including $\chi \ge 5$ non-2-KP families (`comp_C9` $\chi=5$: `best_rho*=2.0020`; `Mycielski(K4)` $\chi=5$: `2.0019`; `P7_bridge2_T5` $\chi=7$: `1.9990`; `T5_C3_T5` $\chi=5$: `1.6922`; `P7_plus_C3` $\chi=7$: `2.0010`; `Paley7`: `1.4428`, theoretical uniform floor $4/3$).
- **`Hall-Violator Swap` (`test_hall_swap_sa.cpp`, `test_swap_allstarts_and_petals.cpp`):** Given any IS $S$ failing `Weighted-Hall-IS` with min-cut violator $(A, B)$ ($m(A) > m(B)$, $B = N_U(A) \cap N^+[S]$), set $S' = (S \setminus B) \cup I_A$ where $I_A \subseteq A$ is chosen by Lane 56's Lemma 1 on $H[A]$.
  - **No-Uncovered-$S$ Lemma:** Every $x \in S \cap N_{U(H)}(I_A)$ is adjacent to some $a \in I_A \subseteq V \setminus N^+_H[S]$, so the arc must be directed $a \to x$; hence $S \cap N_{U(H)}(I_A) \subseteq N^+_H(I_A)$ and $S \cup I_A \subseteq N^+_H[(S \setminus N_U(I_A)) \cup I_A]$.
  - Across **40,000** random weighted digraphs ($n=5..14$, incl. digons), **80,000** adversarial cycle-hunting SA iterations ($n=6, 8, 10, 12$), and **17,326** all-MIS starting states ($n=5..9$, both with and without maximal-IS extension): **137,326 / 137,326 converged with 0 cycles and `max_steps = 3`**.
  - Diagnostic monotonicity (`inspect_swap_trajectories.cpp`, 467 swap steps): $m(S)$ strictly increased in 451/467 steps (non-increasing only in 16 steps when $A$ is non-independent with $m(I_A) \le m(S \cap B)$).

---

## Target 1B — `Weighted-Hall-WLQK` for Cographs

### Proposition 1.3 (Exact 6-Vertex Cograph Obstruction to Max-Coverage QK + Structural Reductions)
- **6-Vertex Cograph Obstruction $H'_6$:** Let $H'_6$ have vertices $\{0=q, 1=x, 2=y_0, 3=y_1, 4=y_2, 5=a\}$ and arcs $q \to x$, $q \to y_0, y_1, y_2$, $y_0 \to y_1 \to y_2 \to y_0$, $y_0, y_1, y_2 \to x$, $a \to q$, $x \to a$. Then $U(H'_6) = K_2 \bowtie (K_3 \sqcup K_1)$ is $P_4$-free (a cograph), oriented, source-free, 2-acyclic (2-KP), and 1-step local-in-king-covered. With positive weights $m = (1, 1, 1000, 1000, 1000, 10)$, the **unique maximum-weight-coverage QK** $Q^* = \{q\}$ (coverage $3002$) **FAILS `Weighted-Hall-WLQK`** on $A = \{a\}$ ($m(a) = 10 > 2 = m(\{q, x\})$), while $Q' = \{y_0, a\}$ (coverage $2012$) PASSES.
- **Source Reduction Lemma:** If $H$ has a source $s$, any `Weighted-Hall-WLQK` QK $Q'$ of $H - N^+_H[s]$ lifts to $\{s\} \cup Q' \in \mathcal{Q}(H)$ satisfying `Weighted-Hall-WLQK(H, m)`.
- **At-Most-One-Side Violation Lemma:** On a complete join $H = H_1 \bowtie H_2$, any QK $Q$ satisfying Plain WLQK $\ge 1/2$ automatically satisfies `Weighted-Hall-WLQK` for every $A = A_1 \sqcup A_2$ with both $A_1, A_2 \neq \emptyset$, and can violate `Weighted-Hall-WLQK` on at most one of $U_1$ or $U_2$.
- **Adversarial Non-2-KP Cograph Hunt (`probe_cograph_wh.cpp`, `probe_chi5_whis_and_cograph.cpp`, `probe_non2kp_cograph_and_whis.cpp`, `sa_cograph_wh_wlqk.cpp`):** **0 counterexamples** across 4,000 random top-join cographs ($n=5..11$), 10,000 $H_1 \bowtie (G_1 \sqcup G_2)$ cographs, 10,000 explicitly non-2-KP ($\omega \ge 6$) cographs, and 17,000 smooth-gradient $\rho^*$-SA evaluations on non-2-KP cographs (16,869 strictly non-OKP, `best_rho* >= 1.9978`, `best_plain* >= 0.6664`, `min_pass >= 5`).

---

## Target 2 — `Hd3_allmin`, `Hd3_anymin`, and `Hd3_any` on 2-KP & Unblocked Digraphs

### Theorem 2.1 (Sharp Refutation of `Hd3_allmin` AND `Hd3_anymin` on BOTH 2-KP and 1-Step Unblocked Digraphs)
Form the sink-bag extension $D = (H'_6)^+(m)$ by attaching $m(u)$ sink leaves to each $u \in V(H'_6)$:
- **`D_27` ($n = 27$, $m = (0, 0, 5, 5, 5, 6)$):** Oriented, source-free, **2-acyclic (hence 2-KP)** via $A_1 = \{0,1,2,3\} \cup L_4 \cup L_5$, $A_2 = \{4,5\} \cup L_2 \cup L_3$, and **1-step local-in-king-covered (hence unblocked)**. Has $\gamma_{QK} = 7$ (4 minimum QKs); the minimum QK $Q^* = \{0\} \cup L_5$ (`|Q*| = 7`) fails `Hd3` with max matching $6 < 7$ because $X = L_5 \subsetneq Q^*$ satisfies $|X| = 6 > 5 = |\{1,2,3,4,5\}| = |B_3(X) \setminus Q^*|$. **Refutes `Hd3_allmin` on both 2-KP and unblocked digraphs.**
- **`D_30` ($n = 30$, $m = (0, 0, 6, 6, 6, 6)$):** Oriented, source-free, **2-acyclic (hence 2-KP)**, and **1-step local-in-king-covered (hence unblocked)**. Has $\gamma_{QK} = 7$ with **UNIQUE** minimum QK $Q^* = \{0\} \cup L_5$, which fails `Hd3` (`Hd3_match = 6 < 7`). **Refutes BOTH `Hd3_allmin` and `Hd3_anymin` on both 2-KP and unblocked digraphs!**
- **Exact Separation from `C_H3_allmin`:** In $D_{30}$, $Q^*$ is a single dist-$\le 4$ cluster satisfying $|Q^*| = 7 \le 23 = |B_3(Q^*)|$ (consistent with Lane 74 Theorem 2.1), while the proper subset $L_5 \subsetneq Q^*$ violates `Hd3`. Meanwhile, **`Hd3_any` STILL holds** on both $D_{27}$ and $D_{30}$ via $Q' = \{2, 5\} \cup L_4$ (size $7$ and $8$, `Hd3_match = |Q'|`).

### Proposition 2.2 (DM + OKP 1-Cover QK Obstruction for 2-KP `Hd3_any`) & `Hd3_any` Survival
- Applying unweighted Dulmage-Mendelsohn + Universal OKP 1-Cover QK directly (`test_dm_2kp_hd3.cpp`) fails `Hd3(D, Q)` in **126 / 10,000** random source-free 2-acyclic (2-KP) digraphs ($n=10..22$, smallest fails at $n=11$ with $|Q|=6$ and $n=13$ with $|Q|=7$) because an unpruned out-kernel $K'$ of $D[C]$ can exceed $n/2$ vertices.
- Full **`Hd3_any`** had **0 counterexamples** across 10,000 high-diameter 4-colorable (2-KP) SA digraphs ($n=12..18$), 5,201 unblocked/LIK SA digraphs ($n=12..16$), 2,000 bipartite digraphs ($n=12..18$), and both $D_{27}, D_{30}$.
