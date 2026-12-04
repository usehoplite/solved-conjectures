# Cograph `Plain-WLQK` / `Weighted-Hall-WLQK`, Complete Multipartite Closure, and Sharp Refutation of Deterministic Max-Diff `Hall-Violator Swap`

All theorems, reductions, and counterexamples below are verified with exact integer and exhaustive $2^{|U|}$ subset-enumeration arithmetic in `verify_all.py` (all 5 suites pass, exit 0), backed by C++17 Dinic Max-Flow / SA probes in this directory.

---

## 1. Target 2A: Sharp Refutation of Deterministic Max-Diff `det_lane56` `Hall-Violator Swap`

Lane 79 (`sc_f020f7654e40da85386ca2a5acca456fe5d59cb8607cd7ea9c412fba758df4cd`) refuted `Hall-Violator Swap`, `Recursive-WHIS-Swap`, and deterministic **min-diff** `det_lane56`, while observing 0 cycles for deterministic **max-diff** `det_lane56` across 40,200 SA evaluations. We now **sharply refute deterministic max-diff `det_lane56` `Hall-Violator Swap`** (for both `minA` and `maxA`, with zero tie-breaking ambiguity).

### Theorem 1 (9-Vertex Oriented $C_3$-Symmetric Cycle `G9_maxdiff`)
Let $G_{9,\text{maxdiff}}$ be the 9-vertex, 24-arc **purely oriented (digon-free), source-free, sink-free, strongly connected, $C_3$-symmetric** digraph (invariant under $v \mapsto v + 3 \pmod 9$) with integer weights
```math
m = (2, 3, 3,\; 2, 3, 3,\; 2, 3, 3)
```
and arc set
```math
\{(0,2),(0,4),(0,6),(0,7),(1,0),(1,4),(1,5),(2,1)\} \text{ and its } +3, +6 \pmod 9 \text{ shifts.}
```
Starting from $S_0 = \{1\}$, deterministic **max-diff** `det_lane56` `Hall-Violator Swap` produces the exact 3-cycle
```math
\{1\} \longrightarrow \{7\} \longrightarrow \{4\} \longrightarrow \{1\}.
```
At every step (e.g., $S_0 = \{1\}$, $C = \{0,1,4,5\}$, $U = \{2,3,6,7,8\}$):
1. **Unique max-deficit violator:** $\mathrm{minA} = \mathrm{maxA} = \{2,6,7,8\}$ is the **unique** subset of $U$ achieving the maximum Hall deficit ($m(A) = 11$, $m(N_U(A) \cap C) = m(\{0,1,4\}) = 9$, deficit $2$).
2. **Strictly unique max-diff peel (zero tie-breaking):** In $H[A]$, the net-weight differences $m(N^+_{H[A]}[v]) - m(N^-_{H[A]}(v))$ are $(7: 5,\; 8: 4,\; 6: 2,\; 2: -1)$, so $v = 7$ is the strictly unique argmax, and removing $N_{U(H[A])}[7] = A$ terminates the peel in one step with $I_A = \{7\}$.
3. **Simultaneous strongest-oracle property:** $I_A = \{7\}$ is simultaneously the unique `det_lane56_maxdiff` IS, a **maximal** Lemma-1 IS of $H[A]$ ($m(N^+_{H[A]}[7]) = 8 > 11/2$), and a **`Weighted-Hall-IS` of $H[A]$** ($U_{H[A]} = \{8\}$ has $8 \to 7$, $m(8) = 3 \le 3 = m(7)$).
4. **Not a counterexample to universal `Weighted-Hall-IS`:** $G_{9,\text{maxdiff}}$ itself still satisfies `Weighted-Hall-IS` (e.g. $S = \{0, 5\}$).

---

## 2. Target 1: Unconditional Complete Multipartite Closure, Universal Reductions, and Exact Case-B Cograph Analysis

### Theorem 2 (Unconditional `Plain-WLQK >= 1/2` and `Weighted-Hall-WLQK` for ALL Complete Multipartite Digraphs, incl. $\omega \ge 5$, Digons, & Sources)
Let $H = E_{r_1} \bowtie E_{r_2} \bowtie \dots \bowtie E_{r_k}$ ($k \ge 1$, arbitrary $r_i \ge 1$) be any finite loopless complete multipartite digraph (equivalently, any depth-2 cograph; possibly with digons, sources, and arbitrary non-uniform inter-part orientations) with any nonnegative weight function $m : V(H) \to \mathbb{R}_{\ge 0}$. Choose
```math
i^* \in \mathop{\mathrm{argmax}}_{1 \le i \le k} \big(m(N^+_H[V(E_{r_i})]),\, \lvert N^+_H[V(E_{r_i})]\rvert\big)
```
and set $Q := V(E_{r_{i^*}})$, $C := N^+_H[Q]$, $U := V(H) \setminus C$. Then $Q \in \mathcal{Q}(H)$ satisfies **`Weighted-Hall-WLQK(H, m)`** (and hence **`Plain-WLQK >= 1/2`**).

**Proof (8 lines).**
1. $Q$ is independent since $E_{r_{i^*}}$ is edgeless.
2. *Quasi-kernel:* If $z \in V(H) \setminus N^{++}_H[Q]$, then $z$ has no in-arc from $C \supseteq Q$, so $z \in V(E_{r_j})$ for some $j \neq i^*$. Since $H$ is complete $k$-partite, $z$ is adjacent to every vertex of $C \setminus V(E_{r_j})$, hence $z \to (C \setminus V(E_{r_j}))$. Thus
   ```math
   N^+_H[V(E_{r_j})] \supseteq V(E_{r_j}) \cup N^+_H(z) \supseteq \{z\} \sqcup (C \cap V(E_{r_j})) \sqcup (C \setminus V(E_{r_j})) = \{z\} \sqcup C,
   ```
   giving $m(N^+_H[V(E_{r_j})]) \ge m(C)$ and $\lvert N^+_H[V(E_{r_j})]\rvert \ge \lvert C\rvert + 1$, contradicting the lexicographic maximality of $i^*$.
3. *Coverage lower bounds:* By Lane 56 Lemma 1, some independent set $S$ has $m(N^+_H[S]) \ge \frac{1}{2} m(V)$. Since $H$ is complete $k$-partite, $S \subseteq V(E_{r_j})$ for some $j$, so $m(C) \ge m(N^+_H[V(E_{r_j})]) \ge m(N^+_H[S]) \ge \frac{1}{2} m(V)$. Also $m(C) \ge m(N^+_H[V(E_{r_i})]) \ge m(V(E_{r_i}))$ for every $i$.
4. *Weighted Hall:* For any non-empty $A \subseteq U$: if $A$ meets $\ge 2$ parts, then $N_{U(H)}(A) \cap C = C$ and $m(A) \le m(U) \le \frac{1}{2} m(V) \le m(C)$. If $A \subseteq V(E_{r_j})$ for a single $j$, then $N_{U(H)}(A) \cap C = C \setminus V(E_{r_j})$ and $A \subseteq V(E_{r_j}) \setminus (C \cap V(E_{r_j}))$, so
   ```math
   m(N_{U(H)}(A) \cap C) - m(A) \ge \big(m(C) - m(C \cap V(E_{r_j}))\big) - \big(m(V(E_{r_j})) - m(C \cap V(E_{r_j}))\big) = m(C) - m(V(E_{r_j})) \ge 0. \qquad \square
   ```

*Significance:* For $k \ge 5$, complete multipartite digraphs with arbitrary inter-part orientations are **neither 2-KP nor quasi-transitive**, giving the first unconditional $\omega$-unbounded non-2-KP, non-QT cograph class proved to satisfy `Weighted-Hall-WLQK`.

---

### Theorem 3 (Universal Heavy-Out-Star & Hall-IS Chvátal-Lovász Reductions, ALL Digraphs)
Let $H$ be any finite loopless digraph (incl. digons & sources) with nonnegative weights $m$.
1. **Heavy-Out-Star Reduction (generalizes Sink-Deletion):** If there exists $v \in V(H)$ with $m(v) \ge m(N^+_H(v))$, let $H' := H - N^+_H[v]$ and let $Q' \in \mathcal{Q}(H')$. Setting $Q := Q'$ if $v \in N^+_H(Q')$ and $Q := Q' \cup \{v\}$ otherwise yields $Q \in \mathcal{Q}(H)$. If $Q'$ satisfies `Plain-WLQK >= 1/2` (resp. `Weighted-Hall-WLQK`) on $(H', m)$, then $Q$ satisfies `Plain-WLQK >= 1/2` (resp. `Weighted-Hall-WLQK`) on $(H, m)$.
2. **Generalized Hall-IS Reduction:** More generally, for any independent set $S \subseteq V(H)$ such that $m(S_1) \ge m(N^+_H(S_1) \setminus S)$ for every $S_1 \subseteq S$, setting $H' := H - N^+_H[S]$ and $Q := Q' \cup (S \setminus N^+_H(Q'))$ preserves both `Plain-WLQK >= 1/2` and `Weighted-Hall-WLQK`.

**Proof.** In (1), if $v \notin N^+_H(Q')$, then $v$ is non-adjacent to $Q'$ (since $Q' \subseteq V \setminus N^+_H[v]$), so $Q = Q' \cup \{v\} \in \mathcal{Q}(H)$, $C = C' \sqcup N^+_H[v]$, and $U = U'$, preserving both coverage $\ge 1/2$ and Weighted Hall. If $v \in N^+_H(Q')$, then $Q = Q' \in \mathcal{Q}(H)$ (since $Q' \to v \to N^+_H(v)$), $C \supseteq C' \sqcup \{v\}$, and $U = U' \sqcup R$ where $R := N^+_H(v) \setminus C$. Every $u \in R$ has $v \in N_{U(H)}(u) \cap C$ with $v \notin C'$. Thus for any $A \subseteq U$ meeting $R$,
```math
m(A) = m(A \cap U') + m(A \cap R) \le m(N_{U(H')}(A \cap U') \cap C') + m(N^+_H(v)) \le m(N_{U(H')}(A \cap U') \cap C') + m(v) \le m(N_{U(H)}(A) \cap C),
```
and similarly $m(C) \ge \frac{1}{2} m(V(H')) + m(v) = \frac{1}{2} m(V) + \frac{1}{2}(m(v) - m(N^+_H(v))) \ge \frac{1}{2} m(V)$. The proof of (2) is identical, replacing $\{v\}$ by $S_1 = S \cap N^+_H(Q')$. $\square$

---

### Theorem 4 (Case-B Coverage Sufficiency for Cographs & Sharp 7-Vertex Obstruction $H_{7,B}$)
Let $H = D_1 \bowtie H[V_2]$ be a maximal join decomposition of a cograph with $m(V_1) > \frac{1}{2} m(V)$ (Case B).
1. **Case-B Coverage Sufficiency (4 lines):** Let $S_1 \subseteq V_1$ be any `Weighted-Hall-IS` of $D_1$ with $C_1 := N^+_{D_1}[S_1]$. Then **any** independent set $S$ (resp. QK $Q \in \mathcal{Q}(H)$) such that $N^+_H[S] \cap V_1 \supseteq C_1$ and $m(N^+_H[S]) \ge \frac{1}{2} m(V)$ **automatically** satisfies `Weighted-Hall-IS(H, m)` (resp. `Weighted-Hall-WLQK(H, m)`).
   - *Proof:* Let $C = C'_1 \sqcup C'_2$ ($C'_1 \supseteq C_1$), $U = U'_1 \sqcup U'_2$ ($U'_1 \subseteq V_1 \setminus C_1$), with $m(U) \le \frac{1}{2} m(V) \le m(C)$. For $A = A_1 \sqcup A_2 \subseteq U$: if $A_2 = \emptyset$, $m(A_1) \le m(N_{U(D_1)}(A_1) \cap C_1) \le m(N_{U(H)}(A_1) \cap C)$; if $A_1, A_2 \neq \emptyset$, $N_{U(H)}(A) \cap C = C$ and $m(A) \le m(U) \le m(C)$; if $A_1 = \emptyset$, $N_{U(H)}(A_2) \cap C \supseteq C'_1$ and $m(U'_1) + m(U'_2) = m(U) \le \frac{1}{2} m(V) < m(V_1) = m(U'_1) + m(C'_1) \implies m(A_2) \le m(U'_2) < m(C'_1)$. $\square$
2. **Heavy-Part-Threshold Corollary:** Any $S$ (resp. $Q \in \mathcal{Q}(H)$) with $m(N^+_H[S]) \ge m(V_1)$ automatically satisfies `Weighted-Hall-IS(H, m)` (resp. `Weighted-Hall-WLQK(H, m)`).
3. **Sharp Case-B Obstruction $H_{7,B}$:** On the 7-vertex oriented Case-B cograph $H_{7,B} = (C_3(0,1,2) \sqcup (3 \to 4)) \bowtie (5 \to 6)$ with $m = (50, 50, 50, 1, 1, 75, 75)$ ($m(V_1) = 152 > 151 = m(V)/2$) and inter-part arcs $4 \to \{5,6\}$, $\{5,6\} \to \{0,1,2,3\}$, **all 3** QKs of $D_1$ ($\{0,3\},\{1,3\},\{2,3\}$) have $Z_2 = \emptyset$ and coverage $102 < 151$, so Case B cannot be closed solely by Theorem 2.2 lifts from $\mathrm{WH\text{-}WLQK}(D_1)$ (whereas $\{0,4\}$, a non-QK `WH-IS` of $D_1$, and $\{5\} \subseteq V_2$ both satisfy `Weighted-Hall-WLQK`).

---

## 3. Target 2B: $\alpha(H) \le 2$ Biclique-Violator Structure & Empirical Summary

### Theorem 5 (Biclique-Violator Structure for $\alpha(H) \le 2$)
In any digraph $H$ with $\alpha(H) \le 2$, if $S$ is an independent set with $m(C) \ge \frac{1}{2} m(V)$ ($C = N^+_H[S]$, $U = V \setminus C$) and $A \subseteq U$ is any Hall violator ($m(A) > m(N_{U(H)}(A) \cap C)$), then $K := C \setminus N_{U(H)}(A)$ is non-empty, and **both $H[A]$ and $H[K]$ are semicomplete (cliques)** with no edges between them.

*Proof:* $m(N_{U(H)}(A) \cap C) < m(A) \le m(U) \le m(C)$ implies $K \neq \emptyset$. Every $a \in A$ is non-adjacent to every $k \in K$. Since $\alpha(H) \le 2$, no two vertices of $A$ (resp. $K$) can be non-adjacent, else together with any $k \in K$ (resp. $a \in A$) they form an independent set of size 3. $\square$

### Empirical Probes Summary (0 Counterexamples to All Open Targets)
| Probe | Scope | Evals / Instances | Result |
|---|---|---|---|
| `probe_cograph_wlqk.cpp` | Random cograph joins ($n=6..11$, oriented & digons, Case A & B) | 3,000 | **0 fails** Plain WLQK (`worst=0.667`), **0 fails** `WH-WLQK`, **0 fails** `WH-IS` |
| `sa_cograph_structure.cpp` | SA on $\omega \ge 5$ cograph joins (`(K3 u K2) bowtie (K3 u K2)`, `K_{2,2,2,2,2}`, `(K3 u K3) bowtie K2`) | 36,000 | **0 fails** Plain WLQK (`worst=0.6849`), **0 fails** `WH-WLQK`, **0/90** Thm 2.2 fails |
| `probe_cograph_caseB_and_alpha2.cpp` | $\alpha(H) \le 2$ `WH-IS` ($n=5..11$) & $\chi \ge 5$ `WH-IS` ($n=7..11$) | 10,000 ($\alpha \le 2$) + 2,000 ($\chi \ge 5$) | **0 fails** `WH-IS` (`maxcov_IS` fails 4/10,000 on $\alpha \le 2$) |
| `probe_det_maxdiff_swap.cpp` + `probe_cograph_deep_and_c3sym.cpp` | Deterministic max-diff `det_lane56` swap (random + SA + $C_3$-sym) | 20k$\times n$ random + 60k SA + $C_3$-sym | **REFUTED** by 9v oriented $C_3$-sym `G9_maxdiff` (`{1}->{7}->{4}->{1}`) |

### Remaining Open Gap
- **Depth $\ge 3$ cographs** (joins where parts $D_i$ are disjoint unions of joins, with $\omega \ge 5$): `Plain-WLQK >= 1/2` and Case-B `Weighted-Hall-WLQK` remain open (0 CEs across 39,000+ probes).
- **Direct non-swap proof of universal `Weighted-Hall-IS`** (even for $\alpha(H) \le 2$ or depth $\ge 3$ cographs) remains open; all Hall-Violator Swap variants (including `Recursive-WHIS-Swap` and deterministic min-diff/max-diff `det_lane56`) are now sharply refuted.
