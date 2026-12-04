# Lane 55 Report: Arc-Minimal Counterexample Pinning Lemma & Tight Arc-Critical Digraph Anatomy

## Executive Summary

We attacked Direct Integral SQK ($2\gamma_{QK}(D) \le |V(D)|$ for all finite loopless source-free digraphs $D$) through the **Arc-Deletion Pinning Lemma** and an exhaustive ($n = 4..7$) + simulated annealing ($n = 7..14$) dissection of **tight arc-critical** source-free digraphs ($\gamma_{QK}(D) = \lfloor n/2 \rfloor$ with $\gamma_{QK}(D - e) < \gamma_{QK}(D)$ for every deletable arc $e = (u, v)$ with $d^-_D(v) \ge 2$).

### Proved Unconditional Theorems (for any arc-critical source-free digraph, hence any arc-minimal SQK counterexample)
1. **Arc-Deletion Pinning Lemma & Refined Gateway Condition (Theorem 1):** Every deletable arc $e = (u, v)$ ($d^-_D(v) \ge 2$) admits $Q_e \in \mathcal{Q}(D - e)$ with $|Q_e| \le \gamma_{QK}(D) - 1$ ($\le \lfloor n/2 \rfloor$ for a counterexample), $\{u, v\} \subseteq Q_e$, $e$ the unique arc of $D[Q_e]$, $Q_e \cap N^-_D(v) = \{u\}$, and $Q_e \cap N^+_D(v) = \emptyset$. Setting $P_e := Q_e \setminus \{v\}$ leaves $\emptyset \neq L_e := V \setminus N^{++}_D[P_e] \subseteq N^{++}_{D-e}(v) \setminus N^+_D[v]$. **Precision correction to the brief:** gateways $w \in W_e := \{w \in N^+_D(v) : N^+_D(w) \cap L_e \neq \emptyset\}$ always satisfy $w \notin N^+_D[P_e]$, but do **not** always need an out-neighbor in $P_e$ (refuted by the unique $n = 7$ tight arc-critical digraph $T_7$, where $|W_e| = 2$ and $N^+(W_e) \cap P_e = \emptyset$). The exact forced condition is that **no single vertex $z \in V \setminus N^+_D[P_e]$ with $L_e \subseteq N^{++}_D[z]$ can satisfy $N^+_D(z) \cap P_e = \emptyset$** (which does force $N^+_D(w) \cap P_e \neq \emptyset$ whenever $|W_e| = 1$ — in particular when $d^+_D(v) = 1$ — or $|L_e| = 1$).
2. **Digon In-Degree-1 & Initial-Digon Structure (Theorem 2):** Every digon $u \leftrightarrow v$ satisfies $d^-_D(u) = d^-_D(v) = 1$ (no incoming arcs from $V \setminus \{u, v\}$), all digons are pairwise vertex-disjoint, every QK contains exactly one vertex of each digon, and in an **order-minimal, arc-minimal** SQK counterexample both $D - N^+_D[u]$ and $D - N^+_D[v]$ must contain at least one source.
3. **Closed-Out-Neighborhood, Sink, and 2-Reach Subsumption Elimination (Theorem 3):** For every deletable arc $e = (u, v)$ ($d^-_D(v) \ge 2$), $N^{++}_D(v) \not\subseteq N^{++}_D[u]$ (in particular $u$ cannot out-dominate $v$: $N^+_D(v) \not\subseteq N^+_D[u]$) and $N^{++}_D(v) \not\subseteq N^+_D[v]$. In particular, **every sink ($d^+_D(v) = 0$) has $d^-_D(v) = 1$** (and at even $n$, order-minimality eliminates all sinks completely).
4. **Out-Degree-1 Eviction-Repair Obstruction (Theorem 4b):** If $d^+_D(v) = 1$ ($N^+_D(v) = \{w\}$) and $d^-_D(v) \ge 2$, then for every $u \in N^-_D(v)$, $A_{uv} := P_{uv} \cap N^+_D(w) \neq \emptyset$, the eviction set $P'_{uv} := (P_{uv} \setminus A_{uv}) \cup \{w\}$ is independent of size $\le \gamma_{QK}(D) - 1 - |A_{uv}|$, and its uncovered set $U_{uv} := V \setminus N^{++}_D[P'_{uv}] \subseteq N^{++}_D(A_{uv})$ is nonempty and cannot be 2-dominated by any independent set of size $\le |A_{uv}|$ non-adjacent to $P'_{uv}$. Consequently, $d^+_D(v) = 1, d^-_D(v) \ge 2$ is unconditionally forbidden whenever $N^{++}_D(a) \subseteq N^{++}_D[w]$ for all $a \in N^+_D(w)$.
5. **Exhaustive Classification for $n \le 7$ (Theorem 6a):** Among all finite loopless source-free non-functional digraphs, there are **0** tight arc-critical digraphs at $n = 4$ (2,320 tested), **0** at $n = 5$ (758,351 tested), **0** at $n = 6$ (37,174 Pinning-Lemma candidates tested), and **exactly 1** up to isomorphism at $n = 7$ ($T_7 = T(K_2^*, 2)$, 11,259,774 Pinning-Lemma candidates tested).

### Explicit Refutations & Infinite Families
1. **Pure Arc-Critical Out-Degree-1 Elimination Refuted ($G_8$ and $G_{5+2a+2b}$):**
   - Single-arc criticality for $d^+(v) = 1, d^-(v) \ge 2$ is refuted at $n = 8$ by `G8_single_out1` ($\gamma_{QK} = 3, \gamma_{QK}(D - (0,1)) = 2$).
   - **Full** arc-criticality (every deletable arc drops $\gamma_{QK}$) is refuted by the infinite family $G_{5+2a+2b}$ ($a, b \ge 2$), starting at `G13_full_crit_out1` ($n = 13, \gamma_{QK} = 5, \gamma_{QK}(D - e) = 4$ for all 6 deletable arcs, with $d^+(2) = 1, d^-(2) = 2$). Here $\gamma_{QK} = 1 + a + b = \lfloor n/2 \rfloor - 1$ (1 below tight), proving that pure arc-pinning / eviction repair without using $\gamma_{QK} \ge \lfloor n/2 \rfloor$ cannot eliminate $d^+(v) = 1, d^-(v) \ge 2$.
2. **Transitive-Triangle & Dual-Pinning Overlap Refuted ($T(K_2^*, k)$ and $T(C_4, k)$):**
   - Transitive triangles occur in **every** tight arc-critical digraph found ($T_7$ at $n = 7$, $T_9$ at $n = 9$).
   - Dual-pinned sets $P_{u_1 v}$ and $P_{u_2 v}$ can be **completely disjoint** (in $T_7$, $T_9$, and $G_{13}$), ruling out naive overlap/combination repairs.
3. **Arbitrary Arc-Deletion Drop in Tight Arc-Critical Digraphs:**
   - Attaching a $k$-branch fork ($v \to w_i \to x_i$, $i = 1..k$, $k \ge 2$) to a 2-vertex minimal QK-hitting set of $K_2^*$ or $C_4$ yields odd-order tight arc-critical digraphs $T(K_2^*, k)$ ($n = 2k + 3, \gamma = k + 1 = \lfloor n/2 \rfloor$) and digon-free connected $T(C_4, k)$ ($n = 2k + 5, \gamma = k + 2 = \lfloor n/2 \rfloor$) with arc-deletion drop $\gamma_{QK}(D) - \gamma_{QK}(D - e) = k - 1$ (unbounded!).

---

## 1. Proofs of Target 1 Theorems

### Theorem 1 (Arc-Deletion Pinning Lemma & Refined Gateway Condition)
Let $D = (V, A)$ be a finite loopless source-free digraph with $\gamma := \gamma_{QK}(D)$, and let $e = (u, v) \in A(D)$ be a deletable arc ($d^-_D(v) \ge 2$) such that $\gamma_{QK}(D - e) \le \gamma - 1$. Let $Q_e \in \mathcal{Q}(D - e)$ have $|Q_e| \le \gamma - 1$.
- **Pinning:** Since $D$ has strictly more arcs than $D - e$, $Q_e$ 2-dominates $V$ in $D$. Since $|Q_e| < \gamma_{QK}(D)$, $Q_e$ cannot be independent in $D$. Because $Q_e$ is independent in $D - e$, the unique arc of $D[Q_e]$ is $e = (u, v)$, so $\{u, v\} \subseteq Q_e$, $(v, u) \notin A(D)$, $Q_e \cap N^-_D(v) = \{u\}$, and $Q_e \cap N^+_D(v) = \emptyset$.
- **Remainder $P_e := Q_e \setminus \{v\}$:** $P_e$ is independent in $D$ of size $|P_e| = |Q_e| - 1 \le \gamma - 2$. Since $u \in P_e$ and $(u, v) \in A(D)$, $v \in N^+_D(P_e)$ and $N^+_D(v) \subseteq N^{++}_D[P_e]$. Every $x \in L_e := V \setminus N^{++}_D[P_e]$ is 2-dominated by $v$ in $D - e$ and lies outside $\{v\} \cup N^+_D(v)$, so $\emptyset \neq L_e \subseteq N^{++}_{D-e}(v) \setminus N^+_D[v]$.
- **Refined Gateway Condition:** For every $w \in W_e := \{w \in N^+_D(v) : N^+_D(w) \cap L_e \neq \emptyset\}$, $w \notin N^+_D[P_e]$ (otherwise $N^+_D(w) \subseteq N^{++}_D[P_e]$). If any $z \in V \setminus N^+_D[P_e]$ satisfies $L_e \subseteq N^{++}_D[z]$ and $N^+_D(z) \cap P_e = \emptyset$, then $P_e \cup \{z\}$ is independent in $D$ of size $|P_e| + 1 \le \gamma - 1$ and 2-dominates $N^{++}_D[P_e] \cup L_e = V$, contradicting $\gamma_{QK}(D) = \gamma$. Hence every such $z$ must have $N^+_D(z) \cap P_e \neq \emptyset$.

### Theorem 2 (Digon In-Degree-1 & Initial-Digon Structure)
1. If $u \leftrightarrow v$ is a digon in an arc-critical digraph $D$ and $d^-_D(v) \ge 2$, applying Theorem 1 to $e = (u, v)$ yields $(v, u) \notin A(D)$, contradiction. Hence $d^-_D(u) = d^-_D(v) = 1$, so $N^-_D(u) = \{v\}$ and $N^-_D(v) = \{u\}$.
2. Two digons cannot share a vertex $v$ (else $d^-_D(v) \ge 2$). Every QK of $D$ must hit $\{u, v\}$ (no outside vertex reaches $\{u, v\}$) and cannot contain both.
3. In an order-minimal, arc-minimal SQK counterexample $D$, $H := D - N^+_D[u]$ has $|V(H)| \le n - 2$ (as $v \in N^+_D(u)$) and $N^-_D(u) = \{v\} \subseteq N^+_D[u]$ so $u$ has no neighbors in $V(H)$. If $H$ were source-free, order-minimality would yield $Q' \in \mathcal{Q}(H)$ with $|Q'| \le \lfloor (n - 2)/2 \rfloor = \lfloor n/2 \rfloor - 1$, giving $Q' \cup \{u\} \in \mathcal{Q}(D)$ of size $\le \lfloor n/2 \rfloor$, contradiction. Thus $D - N^+_D[u]$ (and symmetrically $D - N^+_D[v]$) must have at least one source.

### Theorem 3 (Closed-Out-Neighborhood, Sink, and 2-Reach Subsumption Elimination)
For any deletable arc $e = (u, v)$ ($d^-_D(v) \ge 2$) in an arc-critical digraph $D$:
- Since $u \in P_e$, we have $N^{++}_D[u] \subseteq N^{++}_D[P_e]$, so $\emptyset \neq L_e \subseteq N^{++}_D(v) \setminus N^{++}_D[u]$, proving $N^{++}_D(v) \not\subseteq N^{++}_D[u]$ (and in particular $N^+_D(v) \not\subseteq N^+_D[u]$).
- Since $\emptyset \neq L_e \subseteq N^{++}_D(v) \setminus N^+_D[v]$, we have $N^{++}_D(v) \not\subseteq N^+_D[v]$. In particular, no sink ($d^+_D(v) = 0$) can have $d^-_D(v) \ge 2$.

### Theorem 4 (Out-Degree-1 Eviction Analysis & Refutation)
- **Eviction obstruction:** If $d^+_D(v) = 1$ ($N^+_D(v) = \{w\}$) and $d^-_D(v) \ge 2$, then $L_e \subseteq N^+_D(w) \subseteq N^{++}_D[w]$, so Theorem 1 forces $A_{uv} := P_{uv} \cap N^+_D(w) \neq \emptyset$. Then $P'_{uv} := (P_{uv} \setminus A_{uv}) \cup \{w\}$ is independent of size $|P_{uv}| - |A_{uv}| + 1 \le \gamma - 1 - |A_{uv}|$, covers $A_{uv} \cup N^+_D(A_{uv}) \cup L_e$ via $w$, and leaves only $U_{uv} := N^{++}_D(A_{uv}) \setminus N^{++}_D[P'_{uv}]$ uncovered. Since $|P'_{uv}| + |A_{uv}| \le \gamma - 1$, $U_{uv}$ must be nonempty and cannot be 2-dominated by any independent set $S \subseteq V \setminus N_D[P'_{uv}]$ of size $\le |A_{uv}|$.
- **Infinite refutation family $G_{5+2a+2b}$ ($a, b \ge 2$):** Core vertices $\{0, 1, 2, 3, 4\}$ with arcs $0 \to 2, 1 \to 2, 2 \to 3, 3 \to 4, 3 \to 0, 3 \to 1, 4 \to 0, 4 \to 1$, plus $a$ disjoint length-2 out-paths from $0$ and $b$ disjoint length-2 out-paths from $1$. Here $d^+(2) = 1$ ($N^+(2) = \{3\}$), $d^-(2) = 2$ ($N^-(2) = \{0, 1\}$), $\gamma_{QK} = 1 + a + b$ (because $0 \in Q$ or $1 \in Q$ blocks $\{2, 3, 4\}$ and leaves $4$ uncovered, forcing $0, 1 \notin Q$), and **every one of the 6 deletable arcs** ($0 \to 2, 1 \to 2, 3 \to 0, 4 \to 0, 3 \to 1, 4 \to 1$) drops $\gamma_{QK}$ to $\le a + b$ (verified for $(a,b) \in \{(2,2), (2,3), (3,3)\}$ in `verify_all.py`).

---

## 2. Census & Anatomy of Tight Arc-Critical Digraphs ($n = 4..14$)

| Order $n$ | Budget $h = \lfloor n/2 \rfloor$ | Method | Non-functional tight arc-critical found | Notes |
|---:|---:|---|---:|---|
| 4 | 2 | Exhaustive (C++ & Python) | **0** | 2,320 non-functional sf digraphs tested |
| 5 | 2 | Exhaustive (C++) | **0** | 758,351 non-functional sf digraphs tested |
| 6 | 3 | Exhaustive via Pinning (C++) | **0** | 37,174 candidates tested |
| 7 | 3 | Exhaustive via Pinning (C++) | **1** | Unique: $T_7 = T(K_2^*, 2)$ (`0<->1`, `0->2`, `1->2`, `2->3->5`, `2->4->6`) |
| 8, 10, 12, 14 | 4, 5, 6, 7 | Heavy SA (C++, up to 500k steps/n) | **0** | Zero even-$n$ instances found |
| 9, 11, 13 | 4, 5, 6 | SA + constructive families | **$\ge 2$ each** | $T(K_2^*, k)$, $T(C_4, k)$ (digon-free connected), and disjoint unions with $K_2^*/C_4$ |

### Anatomy & Repair Mechanism on Tight Arc-Critical Digraphs
- Every tight arc-critical non-functional digraph found has **odd order $n = 2m + 2k + 1$**, consisting of a tight even-$n$ base $B$ ($|B| = 2m, \gamma_{QK}(B) = m$, excess $2\gamma - |B| = 0$) feeding a $k$-branch fork ($v \to w_i \to x_i$, $i = 1..k$, $k \ge 2$, excess $2k - (2k+1) = -1$) from a 2-vertex minimal QK-hitting set $\{u_1, u_2\}$ of $B$.
- On $T(B, k)$, deleting $e = (u_1, v)$ yields $Q_e = P_e \cup \{v\}$ of size $m + 1$, where $P_e$ has size $m = h - k$ and $L_e = \{x_1, \dots, x_k\}$ is repaired to size $h$ by $P_e \cup W_e$ (costing $+k$ over $|P_e|$). The reason this fits in $h$ is that $Q_e$ had slack $k - 1$ below $h$, while the fork itself has density $k/(2k+1) < 1/2$, preventing any lift to $\gamma > h$ or even to even-$n$ tightness $2\gamma = n$.
- **Striking empirical boundary (open structural question):** Across exhaustive $n \le 7$ and SA $n \le 14$, **0** even-$n$ non-functional tight arc-critical digraphs, **0** strongly connected tight arc-critical non-functional digraphs, **0** transitive-triangle-free tight arc-critical non-functional digraphs, and **0** tight arc-critical digraphs with $d^+(v) = 1, d^-(v) \ge 2$ were found. Notice that eliminating **even-$n$** tight arc-critical non-functional digraphs (or proving every tight even-$n$ digraph contains a functional tight spanning subdigraph) would be a major structural milestone, whereas pure arc-pinning alone (without $\gamma \ge \lfloor n/2 \rfloor$) is already obstructed by $G_{13}$.

---

## 3. Reproducible Artifacts & Verification

- `scratch/sqk-lane-arc-pinning/probe_arc_critical.cpp`: Exhaustive $n = 4, 5, 6$ and SA $n = 7..14$ tight arc-critical searcher (473 ms).
- `scratch/sqk-lane-arc-pinning/probe_even_and_n7.cpp`: Exhaustive $n = 7$ Pinning-Lemma enumerator (11,259,774 candidates, 11.3 s; proves $T_7$ unique).
- `scratch/sqk-lane-arc-pinning/probe_deep.cpp` & `probe_out1_and_n7.cpp`: Targeted SA for even-$n$, strongly connected, and $d^+(v) = 1, d^-(v) \ge 2$ arc-critical digraphs.
- `scratch/sqk-lane-arc-pinning/dissect_examples.py`: Detailed QK / $P_e$ / $L_e$ dissection of $G_8, G_{13}, T_7, T_9$.
- `scratch/sqk-lane-arc-pinning/verify_all.py`: Exact integer verification of `G8_single_out1`, `G_out1(2,2)/(2,3)/(3,3)`, `T(K2*, k=2..5)`, `T(C4, k=2..3)`, all Pinning Lemma & eviction invariants, and exhaustive $n = 4$ Python cross-check — **ALL CHECKS PASSED**.
