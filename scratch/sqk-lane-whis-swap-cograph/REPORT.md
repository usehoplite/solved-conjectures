# SQK Lane: `Hall-Violator Swap` Termination Refutation & Cograph `Weighted-Hall-WLQK`

All exact integer and exhaustive subset-enumeration verifications are in `verify_all.py` (all suites pass, exit 0), supported by C++17 Dinic Max-Flow / SA probes in this directory. No tracked repository or Lean files were modified.

---

## Target 1 — Sharp Refutation of `Hall-Violator Swap` & `Recursive-WHIS-Swap` Termination

### Theorem 1.1 (6-Vertex Purely Oriented 3-Cycle for `Hall-Violator Swap` AND `Recursive-WHIS-Swap`)
Termination of `Hall-Violator Swap` ($S \leftarrow (S \setminus B) \cup I_A$) is **FALSE** — even on **purely oriented (digon-free), source-free, strongly connected** digraphs, even when $A$ is the **unique** max-deficit violator ($\mathrm{minA} = \mathrm{maxA} = U$), and even when $I_A$ is simultaneously required to be:
1. a **`Weighted-Hall-IS`** of $H[A]$ (`Recursive-WHIS-Swap`),
2. a **Maximal Lemma-1 IS** of $H[A]$ ($m(N^+_{H[A]}[I_A]) > \frac{1}{2} m(A)$), and
3. a valid **Lane-56 Greedy Peel IS** of $H[A]$ ($m(N^+_{H[A]}[v]) > m(R_{H[A]}(v))$).

**Exact Minimal Witness $G_{6,\text{ori}}$ ($n = 6$, 13 arcs, digon-free, source-free, strongly connected, $C_3$-symmetric):**
- Weights: $m = (1, 10, 1, 1, 10, 10)$ (light 3-cycle $0 \to 2 \to 3 \to 0$ of weight $1$; heavy 3-cycle $1 \to 4 \to 5 \to 1$ of weight $10$).
- Arcs:
  `0->1, 0->2, 1->2, 1->3, 1->4, 2->3, 2->5, 3->0, 3->4, 4->0, 4->5, 5->1, 5->3`.
- Exact 3-cycle: $\{0\} \to \{3\} \to \{2\} \to \{0\}$:
  - At $S = \{0\}$: $C = \{0,1,2\}$ (weight $12$), $U = \{3,4,5\}$ (weight $21$), $\mathrm{minA} = \mathrm{maxA} = \{3,4,5\}$ (deficit $9$). In $H[\{3,4,5\}]$ ($3 \to 4 \to 5 \to 3$), $I_A = \{3\}$ covers $\{3,4\}$ (weight $11 > 21/2$), matches $\{5\}$ (weight $10$) into $\{3,4\}$ (weight $11$), is maximal in $H[A]$, has $m(N^+_{H[A]}[3]) = 11 > 10 = m(R_{H[A]}(3))$, and evicts $B = \{0\} \subseteq N^+_H(3)$, yielding $S' = \{3\}$.
  - By $C_3$-symmetry ($(0,3,2)$ and $(1,4,5)$), $\{3\} \to \{2\}$ via $A = \{1,2,5\}$ and $\{2\} \to \{0\}$ via $A = \{0,1,4\}$.
- Note: $G_{6,\text{ori}}$ *does* satisfy `Weighted-Hall-IS` (e.g., $\{1\}, \{4\}, \{5\}$ all pass), so $G_{6,\text{ori}}$ refutes the swap-termination proof strategy, not universal `Weighted-Hall-IS`.
- An 8-vertex oriented **cograph** 3-cycle (`{2} -> {5} -> {1} -> {2}`) for `Recursive-WHIS-Swap` (`minA`) was also found in SA (`minimize_cycles_and_cograph_whis.cpp`).

### Proposition 1.2 (Deterministic `det_lane56` Cycle & Monotone-Potential Refutations)
1. **Deterministic Lane-56 Peel Cycle (`G9_det`, $n = 9$):** Even the fully deterministic `det_lane56` (min positive diff peel, `minA`, deterministic tie-break) cycles on the 9-vertex digraph `G9_det` with $m = (1,1,10,100,10,1000,1000,1000,10)$: $\{0\} \to \{3\} \to \{2\} \to \{0\}$.
2. **Deterministic Max-Diff `det_lane56` Survival:** In contrast, `det_lane56` choosing $\arg\max_{v} (m(N^+[v] \cap \text{rem}) - m(R(v) \cap \text{rem}))$ had **0 cycles** across 40,200 SA evaluations ($n = 7..10$, oriented & digons, `minA` & `maxA`, `max_path_len = 6`).
3. **Potential-Function Non-Monotonicity ($n = 4$ minimal witness):** On $0 \to 1$ ($w = 1, 100$) with $2 \to 0, 3 \to 0, 2 \to 3$ ($w = 2, 2$), starting from $S = \{0\}$ ($\mathrm{minA} = \mathrm{maxA} = \{2,3\}$, $I_A = \{2\}$, $S' = \{2\}$), **$m(N^+_H[S])$ drops $101 \to 5$**, **$|N^+_H[S]|$ stays $2 \to 3$** (and drops in 823/20,000 random runs), **max-flow value $F(S) = m(C) + \mathrm{MaxFlow}(U \to C)$ drops $102 \to 6$**, and **deficit increases $3 \to 99$**.

---

## Target 2 — Cograph `Weighted-Hall-WLQK`: Unconditional Structural Theorems & Exact Boundaries

### Theorem 2.1 (Balanced-Join Reduction — Unconditional, incl. Digons & Sources)
Let $H = D_1 \bowtie D_2 \bowtie \dots \bowtie D_k$ ($k \ge 2$) be the maximal join decomposition of a cograph (each $D_i$ is either $K_1$ or a disjoint union of $\ge 2$ cographs). If no disjoint-union part $D_i$ ($|V(D_i)| \ge 2$) satisfies $m(V(D_i)) > \frac{1}{2} m(V)$, then **every** QK $Q \in \mathcal{Q}(H)$ satisfying Plain WLQK ($m(N^+_H[Q]) \ge \frac{1}{2} m(V)$) **automatically satisfies `Weighted-Hall-WLQK(H, m)`** (and Lane 56 Lemma 1 immediately yields `Weighted-Hall-IS(H, m)` in 3 lines).

**Proof (5 lines):** Let $C = N^+_H[Q]$, $U = V \setminus C$, and $\emptyset \neq A \subseteq U$.
- If $A$ meets at least two parts $D_j, D_\ell$ ($j \neq \ell$), then $N_{U(H)}(A) \cap C = C$, and $m(A) \le m(U) = m(V) - m(C) \le m(C)$.
- If $A \subseteq U_j = U \cap V(D_j)$ for a single part $D_j$: if $D_j = K_1$, then $C_j = \emptyset$ and $N_{U(H)}(A) \cap C = C$, giving $m(A) \le m(U) \le m(C)$. If $|V(D_j)| \ge 2$, then $m(V(D_j)) \le \frac{1}{2} m(V) \le m(C)$ by hypothesis, so
  $$m(A) \le m(U_j) = m(V(D_j)) - m(C_j) \le m(C) - m(C_j) = m(C \setminus C_j) \le m(N_{U(H)}(A) \cap C). \quad \square$$

### Theorem 2.2 (Universal Join-QK Lifting Lemma — Unconditional, incl. Digons & Sources)
Let $H = D_1 \bowtie D_2$ be any complete join of two digraphs, let $Q_1 \in \mathcal{Q}(D_1)$ with $C_1 = N^+_{D_1}[Q_1]$, and set $Z_2 := V_2 \setminus N^+_H(C_1)$.
- If $Z_2 = \emptyset$, then $Q_1 \in \mathcal{Q}(H)$.
- If $Z_2 \neq \emptyset$, then **every** $Q'_2 \in \mathcal{Q}(H[Z_2])$ is a quasi-kernel of $H$ with $N^+_H[Q'_2] \supseteq C_1 \sqcup N^+_{H[Z_2]}[Q'_2]$.

**Proof (4 lines):** If $Z_2 = \emptyset$, every vertex of $V_2$ has an in-neighbor in $C_1$, so $Q_1 \in \mathcal{Q}(H)$. If $Z_2 \neq \emptyset$, every $z \in Z_2$ has no in-neighbor in $C_1$, hence $z \to c$ for all $c \in C_1$ (by the complete join). Thus $N^+_H[Q'_2] \supseteq C_1 \sqcup N^+_{H[Z_2]}[Q'_2]$; every vertex of $V_1 \setminus C_1$ and $V_2 \setminus Z_2$ has an in-neighbor in $C_1 \subseteq N^+_H[Q'_2]$, and $Q'_2$ 2-dominates $Z_2$, so $Q'_2 \in \mathcal{Q}(H)$. $\square$

### Theorem 2.3 (Universal Sink-Deletion & Weak-Source-Peeling Reductions for `Weighted-Hall-WLQK`)
For **any** finite loopless weighted digraph $(H, m)$ (incl. digons):
1. **Sink Deletion:** If $v$ is a sink ($N^+_H(v) = \emptyset$) and $Q'$ is a `Weighted-Hall-WLQK` of $H - v$, then $Q = Q'$ (if $v \in N^+_H(Q')$) or $Q = Q' \cup \{v\}$ (otherwise) is a `Weighted-Hall-WLQK` of $H$.
2. **Weak-Source Peeling:** If $R(v) = N^-_H(v) \setminus N^+_H[v] = \emptyset$ and $Q'$ is a `Weighted-Hall-WLQK` of $H - N^+_H[v]$, then $Q = \{v\} \cup Q'$ is a `Weighted-Hall-WLQK` of $H$.

### Proposition 2.4 (Sharp Obstructions to Naive Cograph Join Inductions & Remaining Gap)
- **`H6_H1` ($n = 6$, oriented cograph):** $V_1 = \{0,1,2\}, V_2 = \{3,4,5\}$, $m = (1, 1000, 100, 1, 10, 1)$, arcs `0->3 1->3 1->4 2->1 2->3 4->0 4->2 4->5 5->0 5->1 5->2`. All 4 `WH-WLQK`s of $H$ (`{1}, {0,1}, {5}, {3,5}`) fail to be QKs of $D_1$ or $D_2$ (they 2-dominate across the join).
- **`H8_AllLift` ($n = 8$, digon cograph, $k = 2$ maximal join parts):** $D_1 = (0 \to 1 \to 2) \sqcup \{3\}$, $D_2 = (4 \to 5 \to 6) \sqcup \{7\}$, $m = (1,50,50,1,1,50,50,1)$. The unique QKs of $D_1, D_2$ ($\{0,3\}$ and $\{4,7\}$) both have $Z = \emptyset$ (so no lifting triggers) and both fail `Weighted-Hall-WLQK(H)` (coverage $54 < 150$), whereas $\{1,3\}$ and $\{5,7\}$ pass with coverage $203/204$.
- **Cograph `QK-Hall-Swap` Cycles:** Iterated QK-Hall-Swap cycled in 6/12,378 starting QKs on cographs ($n = 4..9$).
- **Remaining Open Gap for Full Cograph `Weighted-Hall-WLQK`:** By Theorem 2.1, a full unconditional proof reduces to (i) proving Plain WLQK ($\ge 1/2$) for all non-2-KP ($\omega \ge 5$) cographs (0 CEs across 6,040 SA evals, `worst_plain = 0.6732`, plus 20,000 random joins), and (ii) handling Case B (a single disjoint-union part $D_1$ with $m(V(D_1)) > \frac{1}{2} m(V)$).
