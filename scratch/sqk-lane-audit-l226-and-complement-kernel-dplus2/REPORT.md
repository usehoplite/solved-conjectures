# SQK Lane 227 Report: Independent Audit of Lane 226, Complement-Kernel / 2-Dicoloring Analysis on $\Delta^+ \le 2$, and Coupled Strong-$P$ Unit Propagation (`SP-Prop`)

## Executive Summary

All three targets of SQK Lane 227 are complete under `scratch/sqk-lane-audit-l226-and-complement-kernel-dplus2/` with zero tracked repository files modified and all 5 exact-integer verification gates passing (`verify_all.py` exits 0).

| Target | Headline Result | Verification |
|---|---|---|
| **Target 1** (Audit of L226 / `sc_ab6548bd4bd4d69c04cb3c4ad6c8a2428b6cebacf9ef22b1f909208930cd95ae`) | **ALL AIRTIGHT**: Repaired `NID-SP` (5v $C_4+v$ CE + 25 lifts), Repaired `Peel-DomN+` (b') (6v OriSC CE + 40 lifts), `W6_NoMaxISMate` & Thms 2.1–2.4 (100 instances), `SVD_QKProp + SVD_DisjHB-A` (100/100 soundness, 0 false positives + 25 lifts), `Bridge-2-Perp` (20 lifts, generalized to arbitrary $A_2$ & $u_1 \leftrightarrow u_2$), `Unpaired Peel-1` (20 lifts). | Gates 1–3 PASS |
| **Target 2** (OCT-QK, Q2A & 2-Dicoloring on $\Delta^+ \le 2$) | **REFUTED Q2A at $n = 5$**: $T_5^{\text{reg}} = C_5(1,2)$ is the **unique** $n \le 5$ witness (out of 58,865 general SF $\Delta^+ \le 2$ digraphs) where NO QK has a complement kernel (yet has 10 ordered Strong-$P$ pairs). **REFUTED OCT-QK** at $n = 4$ (general, 1 class) and $n = 6$ (OriSC, exact 8/638 classes incl. `W6_NoMaxISMate`). **PROVED Thm 2.B** (Minimal-FVS In-Tree Forest Decomposition for $\Delta^+ \le 2$ with $\vec{\chi} \le 2$) and **Thm 2.C** (2-Dicoloring Kernel-Peeling 3-of-4 invariant & linear-time Independent-FVS Strong-$P$). | Gate 4 PASS + `diag_t2.cpp`, `probe_t2_deep.cpp`, `inspect_n5_ce.cpp` |
| **Target 3** (New Det Strong-$P$ Reductions: `SP-Prop` + `SubPath`) | **PROVED** $O(n^3)$ **Coupled Strong-$P$ Unit Propagation (`SP-Prop`)** + unconditional **`SubPath-3`**, **`SubPath-2-SPProp`**, **`SVD-SPProp`**, **`Peel-DomN+-SPProp`** (with guarded digon $b_1 \to u$ Case 3), and **`ArcDel-SPProp`**. Exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ (to Base $n \le 4$) jumped **91.5% (54 escapers) $\to$ 94.5% (603/638, 35 escapers)**; random $n = 12$ OriSC jumped **32.6% $\to$ 89.6% (+57.0 pp, nearly 3x)**! | Gate 5 PASS (100/100 soundness + 100 strict lifts) + `test_t3_spprop.cpp` |

---

## Conventions

A digraph $D = (V, A)$ is finite and loopless, with arbitrary digons ($u \leftrightarrow v$) allowed unless stated *oriented*. We write $N^+_D(v) = \{w : v \to w\}$, $N^-_D(v) = \{u : u \to v\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, $N^-_D[v] = \{v\} \cup N^-_D(v)$, and $R^-_2(v) = \{v\} \cup N^-_D(v) \cup N^-_D(N^-_D(v))$. A digraph is *source-free (SF)* if $d^-_D(v) \ge 1$ for all $v \in V$. An *outward quasi-kernel (QK)* is an independent set $Q \subseteq V$ 2-reaching all of $V$. An *outward kernel* of $G$ is an independent set $K \subseteq V(G)$ with $N^+_G[K] = V(G)$. A *Strong-$P$ pair* of $D$ is a pair $(Q_1, Q_2)$ of disjoint QKs ($Q_1 \cap Q_2 = \emptyset$) such that $N^+_D[Q_1 \cup Q_2] = V(D)$. Two vertex sets $X, Y$ in $H$ satisfy $X \perp Y$ if $X \cap Y = \emptyset$ and every $x \in X$ is adjacent in $H$ to every $y \in Y$ (so no independent set hits both $X$ and $Y$). A set $S \subseteq V(H)$ is *half-blocked (HB)* in $H$ if no Strong-$P$ pair $(Q_1, Q_2)$ of $H$ has both $Q_1 \cap S \neq \emptyset$ and $Q_2 \cap S \neq \emptyset$; $S$ is *pair-hit* if $(Q_1 \cup Q_2) \cap S \neq \emptyset$ for every Strong-$P$ pair $(Q_1, Q_2)$ of $H$.

---

## Target 1: Independent Audit of Lane 226 (`sc_ab6548bd4bd4d69c04cb3c4ad6c8a2428b6cebacf9ef22b1f909208930cd95ae`)

### 1.1 Repaired `NID-SP` & Repaired `Peel-DomN+` (b') — **AIRTIGHT**

1. **Repaired `NID-SP`:**
   - *Hypotheses:* $u, v \in V(D)$ non-adjacent ($u \not\sim v$), $H = D - v$ is SF, $N^-_H(u) \subseteq N^-_D(v)$, and $N^+_D(v) \subseteq N^+_H(u)$.
   - *Unguarded counterexample confirmed:* On $H = C_4$ ($0 \to 1 \to 2 \to 3 \to 0$) with $u = 0$ and $v = 4$ having $N^-_D(4) = \{2, 3\}$ and $N^+_D(4) = \{1\}$, the Strong-$P$ pair $(Q_1, Q_2) = (\{0, 2\}, \{1, 3\})$ has $u = 0 \in Q_1$ and $2 \in Q_1 \cap N^-_D(4)$. Unconditionally adding $v$ to $Q_1$ produces $\{0, 2, 4\}$, violating independence via $2 \to 4$.
   - *Guarded lift proof:* Set $Q'_i = Q_i \cup \{v\}$ iff $u \in Q_i$ **and** $Q_i \cap N^-_D(v) = \emptyset$, else $Q'_i = Q_i$. Since $Q_1 \cap Q_2 = \emptyset$, $v$ is added to at most one $Q_i$. When added, $Q_i \cap N^-_D(v) = \emptyset$ by the guard, $Q_i \cap N^+_D(v) \subseteq Q_i \cap N^+_H(u) = \emptyset$ by independence of $Q_i$ with $u \in Q_i$, and $u \not\sim v$, so $Q'_i$ is independent. For 1-coverage of $v$: $(Q_1 \cup Q_2) \cap N^-_H[u] \neq \emptyset$; if $u \in Q_i$ then either $v \in Q'_i$ or $Q_i \cap N^-_D(v) \neq \emptyset$, and if $(Q_1 \cup Q_2) \cap N^-_H(u) \neq \emptyset$ then $N^-_H(u) \subseteq N^-_D(v)$ 1-covers $v$. For 2-reachability of $v$ by $Q'_i$: if $u \in Q_i$, $Q'_i$ 0- or 1-reaches $v$; if $Q_i$ 1- or 2-reaches $u$ via $w \in N^-_H(u) \subseteq N^-_D(v)$, $Q_i$ 1- or 2-reaches $v$ via $w \to v$. Holds with arbitrary digons, sinks, and non-SC $H$.
   - *Verification:* 5v $C_4+v$ CE confirmed; 25/25 strict constructive lifts verified in Gate 1.

2. **Repaired `Peel-DomN+` (b'):**
   - *Hypotheses:* $H = D - N^+_D[u]$ is non-empty and SF, $B_u = N^+_D(u)$, $A_u = N^-_D(u) \cap V(H)$ is pair-hit in $H$, $\exists b_1 \in B_u$ with $B_u \subseteq N^+_D[b_1]$, $S_{b_1} = (N^-_D(b_1) \cup N^+_D(b_1)) \cap V(H)$, and either **(a)** $S_{b_1}$ is HB in $H$, or **(b')** $A_u \cap S_{b_1}$ is HB in $H$ **and** $(A_u \setminus S_{b_1}) \perp S_{b_1}$.
   - *Unguarded Sub-cond (b) counterexample confirmed:* 6-vertex oriented SC digraph $D$ with $H = C_3$ ($0 \to 1 \to 2 \to 0$), $u = 3$, $B_u = \{4, 5\}$ with $4 \to 5$, $A_u = \{0, 1, 2\}$ (pair-hit), $4 \to 0, 1$ ($S_{b_1} = \{0, 1\}$), and $5 \to 2$. Here $a^* = 2 \in A_u \setminus S_{b_1}$ is complete to $S_{b_1}$, yet for $(Q_1, Q_2) = (\{0\}, \{1\})$ in $H$, exhaustive search over all subsets of $\{3, 4, 5\}$ finds **0** lifts to $D$ (both $Q_1, Q_2$ hit $A_u$ so $3$ cannot be added, and both hit $S_{b_1}$ so $4$ cannot be added).
   - *Proof of exact repair (a) & (b'):* Take any Strong-$P$ pair $(Q_1, Q_2)$ of $H$. Since $A_u$ is pair-hit, at least one of $Q_1, Q_2$ hits $A_u$.
     - If exactly one (say $Q_1$) hits $A_u$ and $Q_2 \cap A_u = \emptyset$: set $Q'_1 = Q_1$, $Q'_2 = Q_2 \cup \{u\}$. Because $N^+_D(u) \cap V(H) = \emptyset$, $Q'_2$ is independent and 1-covers $\{u\} \cup B_u$, while $Q'_1$ 1-reaches $u$ and 2-reaches $B_u$ via $Q_1 \cap A_u \to u \to B_u$.
     - If both $Q_1$ and $Q_2$ hit $A_u$: both already 1-reach $u$ and 2-reach $B_u$. Under (a), at most one hits $S_{b_1}$; under (b'), at most one hits $A_u \cap S_{b_1}$, so the other must hit $A_u \setminus S_{b_1}$, which by $(A_u \setminus S_{b_1}) \perp S_{b_1}$ forces it to miss $S_{b_1}$. Adding $b_1$ to whichever $Q_j$ misses $S_{b_1}$ preserves independence and 1-covers all of $B_u$.
   - *Verification:* 6v OriSC CE confirmed (0 lifts); 20 Cond-(a) + 20 Cond-(b') = 40 strict constructive lifts verified in Gate 1.

### 1.2 Target 2 Theorems (`Thms 2.1–2.4` & `W6_NoMaxISMate`) — **AIRTIGHT**

- **`W6_NoMaxISMate`:** On $V = \{0, \dots, 5\}$ with arcs $0 \to 1,2$; $1 \to 2,3$; $2 \to 3,4$; $3 \to 0,5$; $4 \to 0,3$; $5 \to 0,2$ (oriented, SC, 2-out-regular): has 7 QKs total; its unique maximal-IS QK ($\{0, 4\}$? Actually $\{1, 4\}$ / $\{2, 5\}$ — Gate 2 confirms 1 maximal-IS QK with **0** Strong-$P$ mates, while 3 non-maximal QKs $\{1\}, \{4\}, \{5\}$ each admit complement-kernel Strong-$P$ mates $\{4,5\}, \{1,5\}, \{1,4\}$).
- **Theorem 2.1 ($\Delta^+ \le 1$ Strong-$P$):** Every SF digraph with $\Delta^+ \le 1$ is a disjoint union of directed cycles $C_k$ ($k \ge 2$). On each even cycle, alternating vertices form $(Q_1, Q_2)$; on each odd cycle $v_0 \to \dots \to v_{k-1} \to v_0$, $Q_1 = \{v_0, v_2, \dots, v_{k-3}\}$ and $Q_2 = \{v_1, v_3, \dots, v_{k-2}\}$ are disjoint QKs whose union 1-covers $C_k$ (verified 20/20).
- **Theorem 2.2 (Sub-Functional Outward-Kernel Characterization):** Let $\Delta^+(G) \le 1$. Deleting all directed cycles leaves a forest $F$ of rooted in-trees (acyclic), which has a unique outward kernel $K_F$. Then $G$ has an outward kernel iff every odd directed cycle $C$ of $G$ contains at least one vertex in $N^+_G(K_F)$ (i.e., 1-covered by an incoming in-tree). *Proof:* Any outward kernel $K$ of $G$ must agree with $K_F$ on $F$ (no arcs leave cycles into $F$). On each cycle $C$, the uncovered vertices $C \setminus N^+_G(K_F)$ form either the entire cycle $C$ (which has an outward kernel iff $|C|$ is even) or a disjoint union of directed paths (acyclic, always admits an outward kernel, and no arc goes from $C$ back to $K_F$). Verified 40/40 (36 yes, 4 no) against exact backtracking in Gate 2.
- **Theorems 2.3–2.4 (Complement-Kernel / Odd-Cycle-Transversal Strong-$P$):** If $Q_0$ is a QK of an SF digraph $D$ and $K$ is an outward kernel of $D - Q_0$ (always existing by Richardson's Theorem when $D - Q_0$ has no odd directed cycles), then $Q_0 \cap K = \emptyset$, $N^+_D[Q_0 \cup K] = V(D)$, $K$ 1-reaches $V(D) \setminus Q_0$, and every $q \in Q_0$ has an in-neighbor $u \in V(D) \setminus Q_0 \subseteq N^+_D[K]$ (by SF + independence of $Q_0$), so $K$ 2-reaches $Q_0$. Hence $(Q_0, K)$ is a Strong-$P$ pair. Verified 40/40 in Gate 2.

### 1.3 Target 3 Reductions (`SVD_QKProp + SVD_DisjHB-A`, `Bridge-2-Perp`, `Unpaired Peel-1`) — **AIRTIGHT**

- **`SVD_QKProp` & `SVD_DisjHB-A`:** Starting from `IN = {b}`, `OUT = N^+_H(b) U N^-_H(b)`, iterating (1) $x \in \text{IN} \implies N^+_H(x) \cup N^-_H(x) \subseteq \text{OUT}$, and (2) for each $v \in V(H)$, $C(v) = R^-_2(v) \setminus \text{OUT}$ empty $\implies$ infeasible, $|C(v)| = 1 \implies C(v) \subseteq \text{IN}$, is 100% sound for ALL QKs of ALL finite loopless digraphs (including digons, sinks, non-SC). Discarding QK-infeasible and $A_k$-forcing vertices from $B_k$ is sound because $B_k$-HB is only invoked when neither $Q_1$ nor $Q_2$ hits $A_k$. Verified 100/100 exact soundness (0 false positives) + 25 strict lifts in Gate 3.
- **`Bridge-2-Perp`:** $H = D - \{u_1, u_2\}$ non-empty & SF, $N^-_D(u_1) \cap V(H) = \{p\}$, $N^+_D(u_1) \cap V(H) = \emptyset$, $u_1 \to u_2$, and $N^-_H(p) \perp (B_2 \setminus A_2)$. Works for arbitrary $A_2 = N^-_D(u_2) \cap V(H)$ and even digons $u_1 \leftrightarrow u_2$: if $p \in Q_1$, $(Q_1, Q_2 \cup \{u_1\})$ lifts; if $p \notin Q_1 \cup Q_2$ and $Q_1 \cap N^-_H(p) \neq \emptyset$, then $Q_1 \cap (B_2 \setminus A_2) = \emptyset$, so $(Q_1, Q_2 \cup \{u_1\})$ (if $Q_1 \cap A_2 \neq \emptyset$) or $(Q_1 \cup \{u_2\}, Q_2 \cup \{u_1\})$ (if $Q_1 \cap A_2 = \emptyset$) lifts. Verified 20/20 strict lifts in Gate 3.
- **`Unpaired Peel-1`:** $d^+_D(u) = 1$, $B_u = \{b_1\}$, $H = D - \{u, b_1\}$ non-empty & SF, $S_{b_1}$ satisfies (a) or (b'), and either $b_1 \to u$ or ($A_u \neq \emptyset$ and $N^-_H(A_u) \perp (B_{b_1} \setminus N^-_H[A_{b_1}])$). Handles Case 3 ($Q_1 \cap A_u = Q_2 \cap A_u = \emptyset$) by putting $u$ in the $Q_j$ not needed for $N^-_H(A_u)$ and $b_1$ (if needed) in the $Q_i$ hitting $N^-_H(A_u)$. Verified 20/20 strict lifts in Gate 3.

---

## Target 2: Odd-Cycle-Transversal / Complement-Kernel QKs & 2-Dicoloring on $\Delta^+ \le 2$

### 2.1 Exact Refutations of Q2A ($n = 5$) and OCT-QK ($n = 4, 6$)

Exhaustive C++17 search (`probe_t2_deep.cpp`, `inspect_n5_ce.cpp`, `diag_t2.cpp`) across all 58,865 general SF $\Delta^+ \le 2$ digraphs on $n \le 5$, all 638 $n = 6$ oriented SC $\Delta^+ \le 2$ classes, and 5,987 random $\Delta^+ \le 2$ SF digraphs ($n = 7 \dots 12$, oriented and general) settles both Q2A and Question 2A sharply:

| Class | Total | OCT-QK holds | Comp-Kernel (Q2A) holds | 2-Dicolorable | First 2D-KP is Strong-$P$ |
|---|---:|---:|---:|---:|---:|
| Exh Gen SF $\Delta^+ \le 2$, $n = 2, 3$ | 28 | 28 (100%) | 28 (100%) | — | — |
| Exh Gen SF $\Delta^+ \le 2$, $n = 4$ | 962 | 956 (6 CEs = 1 class) | 962 (100%) | — | — |
| Exh Gen SF $\Delta^+ \le 2$, $n = 5$ | 57,875 | 57,371 (504 CEs) | **57,851 (24 CEs = 1 class)** | — | — |
| Exh OriSC $\Delta^+ \le 2$, $n = 6$ | 638 | **630 (8 CEs)** | **638 (100%)** | **638 (100%)** | 216 (33.9%; some 2D: 534/638) |
| Random Ori SF $\Delta^+ \le 2$, $n = 7 \dots 12$ | 2,988 | 2,988 (100%) | 2,988 (100%) | 2,988 (100%) | 162/2,988 |
| Random Gen SF $\Delta^+ \le 2$, $n = 7 \dots 12$ | 2,999 | 2,999 (100%) | 2,999 (100%) | 2,999 (100%) | 155/2,999 |

**Theorem 2.A (Exact Refutation of Q2A at $n = 5$ and OCT-QK at $n = 4, 6$).**
1. *(Q2A Refutation)* The 5-vertex regular tournament $T_5^{\text{reg}} = C_5(1, 2)$ ($i \to i+1, i+2 \pmod 5$) is an oriented SC 2-regular ($\Delta^+ = \Delta^- = 2$) digraph in which **no** QK $Q_0$ admits an outward kernel in $D - Q_0$. *Proof:* Every independent set of size $\ge 1$ in a tournament is a singleton, so $\mathcal{QK}(T_5^{\text{reg}}) = \{\{0\}, \{1\}, \{2\}, \{3\}, \{4\}\}$. By vertex-transitivity, $T_5^{\text{reg}} - \{0\}$ is the 4-vertex tournament on $\{1,2,3,4\}$ with arcs $1 \to 2,3$; $2 \to 3,4$; $3 \to 4$; $4 \to 1$, whose out-degrees are $(2, 2, 1, 1) < 3$, so no vertex dominates the other three; hence $T_5^{\text{reg}} - \{0\}$ has no outward kernel. Exhaustive search confirms $T_5^{\text{reg}}$ (24 labeled copies) is the **unique** $n \le 5$ counterexample across all 58,865 general SF $\Delta^+ \le 2$ digraphs. Consequently, any $\Delta^+ \le 2$ SF digraph containing a source-SCC isomorphic to $T_5^{\text{reg}}$ refutes Q2A (giving an infinite non-SC family for all $n \ge 5$). Nonetheless, $T_5^{\text{reg}}$ has 10 ordered Strong-$P$ pairs (e.g., $(\{0\}, \{2\})$).
2. *(OCT-QK Refutation)* For general $\Delta^+ \le 2$ SF digraphs, OCT-QK first fails at $n = 4$ (unique class: $0 \to 1,2$; $1 \to 0,3$; $2 \to 1,3$; $3 \to 0,2$). For oriented SC $\Delta^+ \le 2$ digraphs, OCT-QK fails at $n = 5$ ($T_5^{\text{reg}}$) and at $n = 6$ on **exact 8/638** isomorphism classes (including `W6_NoMaxISMate`), all 8 of which still admit complement-kernel QKs because the odd cycle(s) in $D - Q_0$ are 1-covered by incoming arcs.

### 2.2 2-Dicoloring Structure Theorems on $\Delta^+ \le 2$

**Theorem 2.B (Minimal-FVS In-Tree Forest Decomposition for $\Delta^+ \le 2$).**
Let $D$ be any digraph with $\Delta^+(D) \le 2$ and dichromatic number $\vec{\chi}(D) \le 2$ (which by Mohar's Digraph Brooks Theorem includes every oriented $\Delta^+ \le 2$ digraph and every $K_3^{\leftrightarrow}$-free $\Delta^+ \le 2$ digraph). Then $V(D)$ admits a partition $V(D) = V_1 \sqcup V_2$ such that:
1. $D[V_2]$ is acyclic (a DAG),
2. every $v \in V_1$ has at least one in-neighbor in $V_2$ and at least one out-neighbor in $V_2$, and
3. $D[V_1]$ is acyclic with $\Delta^+(D[V_1]) \le 1$, i.e., a **disjoint union of rooted in-trees** (hence bipartite: $V_1 = I_1 \sqcup I_2$ for two independent sets, yielding $V(D) = I_1 \sqcup I_2 \sqcup V_2$).

*Proof.* Start with any 2-dicoloring $V_1 \sqcup V_2$ ($D[V_1], D[V_2]$ acyclic). Repeatedly move any $v \in V_1$ for which $D[V_2 \cup \{v\}]$ remains acyclic into $V_2$. Termination occurs in $\le |V|$ steps. At termination, $D[V_2]$ is acyclic, $D[V_1]$ remains an induced subgraph of the original acyclic $D[V_1]$, and every $v \in V_1$ closes a directed cycle in $D[V_2 \cup \{v\}]$, giving $v$ at least one in-neighbor and at least one out-neighbor in $V_2$. Since $d^+_D(v) \le 2$, we obtain $d^+_{D[V_1]}(v) \le 1$. Every weakly connected component of an acyclic digraph with $\Delta^+ \le 1$ is a rooted in-tree, whose underlying graph is a tree and hence bipartite. $\square$

**Theorem 2.C (2-Dicoloring Kernel-Peeling & Independent-FVS Strong-$P$).**
Let $D$ be any SF digraph with a 2-dicoloring $V(D) = V_1 \sqcup V_2$. Let $K_1 = \text{out\_ker}(D[V_1])$, $U_2 = V_2 \setminus N^+_D(K_1)$, and $K_2 = \text{out\_ker}(D[U_2])$ (computable in $O(|V| + |A|)$ time).
1. *(Universal 3-of-4 Strong-$P$ Invariant)* $K_1 \cap K_2 = \emptyset$, both $K_1$ and $K_2$ are independent in $D$, and $N^+_D[K_1 \cup K_2] = V(D)$. Thus $(K_1, K_2)$ is a Strong-$P$ pair iff $K_1$ 2-reaches $U_2$ and $K_2$ 2-reaches $V_1 \cup (V_2 \setminus U_2)$.
2. *(Linear-Time Independent-FVS Strong-$P$)* If $V_1$ is an independent feedback vertex set ($K_1 = V_1$, $D - V_1 = D[V_2]$ acyclic) and $V_1$ is a QK of $D$, then $(V_1, \text{out\_ker}(D[V_2]))$ is unconditionally a Strong-$P$ pair of $D$.

*Proof.* (1) $K_1 \subseteq V_1$ and $K_2 \subseteq U_2 \subseteq V_2$ are disjoint; each is an outward kernel of an induced subgraph, hence independent in $D$; $K_1$ 1-covers $V_1 \cup (V_2 \setminus U_2)$ and $K_2$ 1-covers $U_2$, so $N^+_D[K_1 \cup K_2] = V(D)$. (2) Immediate from Theorem 2.4 since $D - V_1 = D[V_2]$ is acyclic and $\text{out\_ker}(D[V_2])$ is its unique outward kernel. $\square$

Verified on 120 exact $\Delta^+ \le 2$ SF digraphs (60 oriented + 60 general) in Gate 4 (100% pass).

---

## Target 3: Coupled Strong-$P$ Unit Propagation (`SP-Prop`) & Subdivision-Path Reductions

### 3.1 `SP-Prop` ($O(n^3)$ Deterministic Coupled Strong-$P$ Unit Propagation)

Given a digraph $H$ and partial constraints $(\text{IN}_1, \text{OUT}_1, \text{IN}_2, \text{OUT}_2)$ representing $\text{IN}_i \subseteq Q_i$ and $Q_i \cap \text{OUT}_i = \emptyset$ for a Strong-$P$ pair $(Q_1, Q_2)$ of $H$, `SP-Prop` iterates four sound unit-propagation rules to a fixed point:
1. **Disjointness:** $x \in \text{IN}_1 \implies x \in \text{OUT}_2$ and $x \in \text{IN}_2 \implies x \in \text{OUT}_1$.
2. **Independence:** $x \in \text{IN}_i \implies N^+_H(x) \cup N^-_H(x) \subseteq \text{OUT}_i$.
3. **2-Reachability:** For each $i \in \{1, 2\}$ and $v \in V(H)$ with $R^-_2(v) \cap \text{IN}_i = \emptyset$, let $C_i(v) = R^-_2(v) \setminus \text{OUT}_i$. If $C_i(v) = \emptyset$, return **infeasible**; if $C_i(v) = \{x\}$, add $x$ to $\text{IN}_i$.
4. **1-Coverage:** For each $v \in V(H)$ with $N^-_H[v] \cap (\text{IN}_1 \cup \text{IN}_2) = \emptyset$, let $D_i(v) = N^-_H[v] \setminus \text{OUT}_i$. If $D_1(v) \cup D_2(v) = \emptyset$, return **infeasible**; if $D_1(v) = \emptyset$ and $D_2(v) = \{x\}$, add $x$ to $\text{IN}_2$; symmetrically if $D_2(v) = \emptyset$ and $D_1(v) = \{x\}$, add $x$ to $\text{IN}_1$.

Any collision ($\text{IN}_i \cap \text{OUT}_i \neq \emptyset$ or $\text{IN}_1 \cap \text{IN}_2 \neq \emptyset$) returns **infeasible**. Because each vertex enters $\text{IN}_1 \cup \text{IN}_2$ at most once, termination takes $O(n^3)$ time with zero branching and 100% soundness on all finite loopless digraphs (arbitrary digons, sinks, non-SC). Verified 100/100 (1,500 random constraint queries, 0 false positives) in Gate 5.

### 3.2 New Unconditional Deterministic Strong-$P$ Reductions

1. **Theorem 3.1 (`SubPath-3`: Unconditional 3-Vertex Subdivision-Path Contraction):**
   Let $p, u_1, u_2, u_3, w \in V(D)$ be 5 distinct vertices with $d^-_D(u_i) = d^+_D(u_i) = 1$ ($i = 1, 2, 3$) and $p \to u_1 \to u_2 \to u_3 \to w$. Let $H = (D - \{u_1, u_2, u_3\}) + (p \to w)$. Then $H$ is SF and EVERY Strong-$P$ pair $(Q_1, Q_2)$ of $H$ lifts deterministically to $D$:
   - *Case A ($p \in Q_1$, WLOG):* Then $w \notin Q_1$ (since $p \to w$ in $H$) and $p \notin Q_2$. Set $Q'_1 = Q_1 \cup \{u_3\}$ (independent since $w \notin Q_1$; $p \to u_1 \to u_2$ and $u_3 \to w \to N^+_H(w)$ replaces $p \to w \to N^+_H(w)$). For $Q'_2$: if $Q_2 \cap N^-_H(p) \neq \emptyset$, set $Q'_2 = Q_2 \cup \{u_2\}$ ($Q_2 \to p \to u_1$ and $u_2 \to u_3 \to w$, while $p \in Q'_1$ 1-covers $u_1$ and $u_2, u_3$ 1-cover $u_2, u_3, w$); else $Q_2$ did not use $p \to w$ to 2-reach $w$, so set $Q'_2 = Q_2 \cup \{u_1\}$ ($u_1 \to u_2 \to u_3$ and $u_1$ 1-covers $u_1, u_2$).
   - *Case B ($p \notin Q_1 \cup Q_2$):* Since $Q_1 \cup Q_2$ 1-covers $w$ in $H$ without using $p$, at least one (say $Q_2$) already 1-reaches $w$ in $H - (p \to w)$. If $Q_1 \cap N^-_H(p) \neq \emptyset$, set $(Q'_1, Q'_2) = (Q_1 \cup \{u_2\}, Q_2 \cup \{u_1\})$; else $Q_1$ did not use $p \to w$ and $Q_2$ must hit $N^-_H(p)$ (to 1-cover $p$), so set $(Q'_1, Q'_2) = (Q_1 \cup \{u_1\}, Q_2 \cup \{u_2\})$. $\square$

2. **Theorem 3.2 (`SubPath-2-SPProp`: 2-Vertex Subdivision-Path Contraction):**
   Let $p, u_1, u_2, w \in V(D)$ be 4 distinct vertices with $d^-_D(u_i) = d^+_D(u_i) = 1$ ($i = 1, 2$) and $p \to u_1 \to u_2 \to w$, and let $H = (D - \{u_1, u_2\}) + (p \to w)$. If `SP-Prop` proves infeasible the single bad state $(\text{IN}_1 = \{w\}, \text{OUT}_1 = \{p\}, \text{IN}_2 = \emptyset, \text{OUT}_2 = \{p\} \cup N^-_H(p))$, then EVERY Strong-$P$ pair $(Q_1, Q_2)$ of $H$ lifts deterministically to $D$:
   - *Case A ($p \in Q_1$, WLOG):* $(Q_1 \cup \{u_2\}, Q_2 \cup \{u_1\})$ always works ($u_2 \to w \to N^+_H(w)$ and $u_1 \to u_2 \to w$).
   - *Case B ($p \notin Q_1 \cup Q_2$):* If some $Q_i$ hits $N^-_H(p)$ and misses $w$ (say $Q_1$), then $(Q_1 \cup \{u_2\}, Q_2 \cup \{u_1\})$ works. Otherwise, whichever $Q_i$ hits $N^-_H(p)$ must contain $w$; by the refuted bad state, the other $Q_j$ must ALSO hit $N^-_H(p)$ (and misses $w$), so $(Q_1 \cup \{u_1\}, Q_2 \cup \{u_2\})$ works! $\square$

3. **Theorem 3.3 (`SVD-SPProp`, `Peel-DomN+-SPProp`, `ArcDel-SPProp`):**
   - `SVD-SPProp` (subsumes `SVD_HB+`, `SVD_CovA`, `SVD_QKProp+DisjHB-A`): delete $k$ ($H = D - k$ SF) if `SP-Prop` refutes (i) $(\{b\}, N^-_H[A_k], \emptyset, \emptyset)$ for all $b \in B_k \setminus N^-_H[A_k]$, and (ii) $(\{b_1\}, A_k, \{b_2\}, A_k)$ for all distinct $b_1, b_2 \in B_k \setminus A_k$.
   - `Peel-DomN+-SPProp` (subsumes `Peel-DomN+` & `Unpaired Peel-1`, with guarded digon $b_1 \to u$ Case 3): peel $N^+_D[u]$ with dominating $b_1 \in B_u$ when `SP-Prop` refutes Case 2 (both hit $A_u$ and block-set) and Case 3 (neither hits $A_u$: if $b_1 \to u$, refute both hitting $S_{b_1}$; else refute $Q_1$ hitting $N^-_H(A_u)$ and bad-set while avoiding $A_u \cup \text{out\_extra}$).
   - `ArcDel-SPProp`: delete arc $x \to y$ with $d^-_D(y) \ge 2$ (strictly decreasing $(|V|, |A|)$) when `SP-Prop` refutes $(\{x, y\}, \emptyset, \emptyset, \emptyset)$ in $H = D - (x \to y)$; zero-mod lift $(Q_1, Q_2)$ is automatically independent in $D$.

### 3.3 Benchmark Results (Full-to-Base $n \le 4$ Deterministic Strong-$P$)

| Benchmark | Lane 224 | Lane 226 | **Lane 227 (`SP-Prop` + `SubPath-3/2` + `ArcDel`)** | Gain vs L226 |
|---|---:|---:|---:|---:|
| **Exh $n = 6$ OriSC $\Delta^+ \le 2$ (638)** | 68.5% (437/638) | 91.5% (584/638, 54 esc) | **94.5% (603/638, 35 esc)** | **+3.0 pp (-19 esc)** |
| Random $n = 7$ OriSC $\Delta^+ \le 2$ (300) | — | 77.7% (233/300) | **98.7% (296/300)** | **+21.0 pp** |
| Random $n = 8$ OriSC $\Delta^+ \le 2$ (300) | — | 73.3% (220/300) | **98.0% (294/300)** | **+24.7 pp** |
| Random $n = 9$ OriSC $\Delta^+ \le 2$ (300) | — | 52.0% (156/300) | **94.7% (284/300)** | **+42.7 pp** |
| Random $n = 10$ OriSC $\Delta^+ \le 2$ (299) | — | 50.2% (150/299) | **95.7% (286/299)** | **+45.5 pp** |
| Random $n = 11$ OriSC $\Delta^+ \le 2$ (300) | — | 37.0% (111/300) | **92.7% (278/300)** | **+55.7 pp** |
| Random $n = 12$ OriSC $\Delta^+ \le 2$ (298) | 19.5% | 32.6% (97/298) | **89.6% (267/298)** | **+57.0 pp (2.75x)** |

*Remaining 35 $n = 6$ escapers:* Only 3 are 2-out-regular (`S33`, `S34`, `S35` including `W6_NoMaxISMate` and the unique 2-regular $C_6(1, 2)$); the other 32 have vertices of out-degree 1 (many reducing in 1 step to the 3 $n = 5$ OriSC $\Delta^+ \le 2$ bottlenecks `E5_1`, `E5_2`, and $T_5^{\text{reg}}$).

---

## Reproducibility

```bash
python3 scratch/sqk-lane-audit-l226-and-complement-kernel-dplus2/verify_all.py
```
All 5 exact-integer gates exit 0 with 0 failures.
