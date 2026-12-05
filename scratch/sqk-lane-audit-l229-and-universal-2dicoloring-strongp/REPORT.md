# SQK Lane 231: Independent Audit of Lane 229, Exact `Thm 3.3` Obstruction & Universal 2-Dicoloring Strong-$P$, and 638/638 Exhaustive $n=6$ Closure

## Executive Summary

1. **Target 1 — Independent Audit of Lane 229 (`thr_83c48ad020ce459090db444ba7da49ce`): 100% AIRTIGHT.**
   - **`SP-MaxProp` (Rule 5) & `ArcDel-Repair-SPMaxProp`:** Re-derived from first principles for arbitrary finite loopless digraphs (including digons, sinks, non-SC, and disconnected graphs). Verified **0 false positives** across 120 adversarial digraphs (480 queries) and **80 strict lifts** (40 Drop-$b$ + 40 Move-$b$-to-$Q_2$).
   - **2-Dicoloring Theorems 3.1, 3.2, and 3.3:** Re-derived and **strengthened** (Theorems 3.1+–3.3+): the minimal-FVS hypothesis in Theorem 3.1 can be relaxed to $V_1 \subseteq N^+_D(V_2)$ (holding unconditionally for every finite loopless digraph, even with digons, sinks, non-SC components, or sources). Verified on 120 + 60 + 120 exact instances.
2. **Target 2 (Primary Breakthrough) — Exact Obstruction to `Thm 3.3` & `Thm 3.3-Grow11Swap`:**
   - Identified the **sole** $n = 6$ OriSC $\Delta^+ \le 2$ escaper of `Thm 3.3` across all minimal FVSes: graph `#98` (a directed 3-cycle $3 \to 5 \to 4 \to 3$ with three parallel 2-paths $5 \to 0 \to 4$, $4 \to 1 \to 3$, $3 \to 2 \to 5$; 0/3 minimal FVSes pass `Thm 3.3`). At $n = 5$, **16,168/16,168 (100.0%)** of all oriented source-free 2-dicolorable digraphs (including $T_5^{\text{reg}}$ on 5/5 minimal FVSes) pass `Thm 3.3`.
   - Proved **Theorem 3.4 (Exact Distance-3 Chain Obstruction & Independent-Boundary Closure)**: $U = V \setminus N^{+2}_D[K_1^*] \neq \emptyset$ implies $D[U]$ is a non-empty DAG whose every source $s$ lies in $B = (K_2 \cup N^-_D(K_1)) \cap (V_2 \setminus N^+_D[K_1])$ with every $y \in N^-_D(s)$ in $B \setminus (U \cup N^+_D[\ker(D[W])])$ at distance exact 2 from $K_1^*$ and $\{y, s\} \cap (N^-_D(K_1) \setminus K_2) \neq \emptyset$. Consequently, whenever $D[B]$ is edgeless (e.g. $N^-_D(K_1) \cap V_2 \subseteq K_2 \cup N^+_D[K_1]$), $(K_1^*, K_2)$ is **unconditionally Strong-$P$**.
   - Proved **Theorem 3.5 (Maximal-Grow Obstruction)**: At any maximal cross-in-covered 2-dicoloring $(V_1, V_2)$, every $s \in U$ has $N^-_D(s) \cap V_1 = \emptyset$ and MUST be the unique $V_2$-in-neighbor of some $v \in V_1$.
   - Introduced **`Thm 3.3-Grow11Swap`** (zero-induction polynomial-time $V_1$-grow + 1-1 swap + side-swap): achieves **638/638 (100.0%)** on exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ (from **every** starting 2-dicoloring!), **18,000/18,000 (100.0%)** on adversarial long-path/sparse/digon 2-dicolorable SF digraphs ($n = 6 \dots 12$), and **0** SA counterexamples to generalized `Thm 3.3` on $n = 6 \dots 9$ (minimum passing 2-dicolorings found by SA was 2).
3. **Target 3 — 100.0% (638/638) Exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ Closure & $n = 7 \dots 12$ Benchmarks:**
   - Adding deterministic zero-induction `Thm 3.3-Grow11Swap` closes **638/638 (100.0%)** of exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ (sealing `#223`, `#363`, and `#98` with zero induction!) and lifts the combined deterministic Strong-$P$ engine to **7,500/7,500 (100.0%)** across random $n = 7 \dots 12$ OriSC $\Delta^+ \le 2$, OriSC $\Delta^- \le 2$, and GenSC $\Delta^- \le 2$ (with digons).

---

## Target 1: Independent Audit of Lane 229

### 1.1 `SP-MaxProp` (Strong-$P$ Mutual Maximality, Rule 5) — **AIRTIGHT**

**Proposition 1.1 (Constructive Mutual Maximality).** Let $D = (V, A)$ be any finite loopless digraph (digons, sinks, non-SC components, disconnected components, and sources all permitted) and let $(Q_1, Q_2)$ be any Strong-$P$ pair of $D$. Repeat: while there exists $v \notin Q_1 \cup Q_2$ with $N_D(v) \cap Q_i = \emptyset$ for some $i \in \{1, 2\}$ (where $N_D(v) = N^+_D(v) \cup N^-_D(v)$), set $Q_i \gets Q_i \cup \{v\}$. This terminates in at most $|V|$ additions ($O(n^2)$ time) with a **mutually maximal Strong-$P$ pair** $(Q_1^*, Q_2^*)$ in which every $v \notin Q_1^* \cup Q_2^*$ has underlying neighbors in both $Q_1^*$ and $Q_2^*$.

*Proof.* Adding $v \notin Q_1 \cup Q_2$ with $N_D(v) \cap Q_1 = \emptyset$ to $Q_1$ preserves disjointness ($v \notin Q_2$), independence of $Q_1$ (no arc between $v$ and $Q_1$ in either direction, and $D$ is loopless, so digons elsewhere do not interfere), and monotonically enlarges $N^+_D[Q_1]$ and $N^{+2}_D[Q_1]$, preserving 1-coverage and 2-reachability. Symmetry handles $Q_2$. Each step increases $|Q_1| + |Q_2| \le n$, so termination is guaranteed in $O(n^2)$ time. $\square$

**Rule 5 Soundness:** For any mutually maximal Strong-$P$ pair $(Q_1, Q_2)$ consistent with allowed-state sets $S(v) \subseteq \{0, 1, 2\}$:
- If no $u \in N_D(v)$ has $1 \in S(u)$ (resp. $2 \in S(u)$), then $v$ cannot be in state $0$, so $0$ is soundly pruned from $S(v)$.
- If $S(v) = \{0\}$ and exactly one $u \in N_D(v)$ has $1 \in S(u)$ (resp. $2 \in S(u)$), then $u \in Q_1$ (resp. $Q_2$) is soundly forced.

**Audit Verification (Gate 1):** 120 adversarial digraphs (30 general SF with digons, 30 SF with sinks, 30 non-SC/disconnected SF, 30 oriented SF), 480 constrained queries against all exhaustively enumerated mutually maximal Strong-$P$ pairs: **0 false positives**.

### 1.2 `ArcDel-Repair-SPMaxProp` — **AIRTIGHT**

**Theorem 1.2 (`ArcDel-Repair-SPMaxProp`).** Let $e = (a \to b) \in A(D)$ with $d^-_D(b) \ge 2$, and let $H = D - (a \to b)$. Suppose $(Q_1, Q_2)$ is a mutually maximal Strong-$P$ pair of $H$. If $\{a, b\} \not\subseteq Q_1$ and $\{a, b\} \not\subseteq Q_2$, then $(Q_1, Q_2)$ is already a Strong-$P$ pair of $D$. Otherwise assume by symmetry $\{a, b\} \subseteq Q_1$ (note $b \to a \notin A(D)$, else $b \to a \in A(H)$ contradicts independence of $Q_1$ in $H$). Assume `SP-MaxProp` on $H$ with $a, b \in Q_1$ certifies that every $z \in N^{++}_D(b) \setminus N^{+2}_D[a]$ lies in $N^{+2}_D[Q_1 \setminus \{b\}]$. Then:
1. **(Drop-$b$):** If `SP-MaxProp` certifies $N^+_D(b) \subseteq N^+_D[(Q_1 \setminus \{b\}) \cup Q_2]$, then $(Q_1 \setminus \{b\}, Q_2)$ is a Strong-$P$ pair of $D$.
2. **(Move-$b$-to-$Q_2$):** If `SP-MaxProp` certifies $(N_D(b) \setminus \{a\}) \cap Q_2 = \emptyset$, then $(Q_1 \setminus \{b\}, Q_2 \cup \{b\})$ is a Strong-$P$ pair of $D$.

*Proof.* In both repairs, $Q_1' = Q_1 \setminus \{b\}$ is independent in $D$ (does not contain $b$), disjoint from $Q_2'$, and 2-reaches $b$ (via $a \to b$), $N^+_D(b)$ (via $a \to b \to w$), $N^{++}_D(b) \cap N^{+2}_D[a]$ (via $a$), $N^{++}_D(b) \setminus N^{+2}_D[a]$ (by hypothesis), and all other vertices (via unchanged paths in $H$ not starting at $b$).
- For **Drop-$b$**: $Q_2' = Q_2$ is unchanged (independent and 2-reaches $V$ in $H \subseteq D$); $b$ is 1-covered by $a \in Q_1'$, $N^+_D(b)$ is 1-covered by hypothesis, and all other vertices retain their 1-cover from $H$.
- For **Move-$b$-to-$Q_2$**: $Q_2' = Q_2 \cup \{b\}$ is independent in $D$ because $a \in Q_1 \implies a \notin Q_2$ and $(N_D(b) \setminus \{a\}) \cap Q_2 = \emptyset$ (checking both $N^+_D(b)$ and $N^-_D(b)$, handling digons); 1-coverage is automatic since $Q_1' \cup Q_2' = Q_1 \cup Q_2$; and $N^{+2}_D[Q_2'] \supseteq N^{+2}_D[Q_2] = V$. $\square$

**Audit Verification (Gate 1):** 80 strict lifts (40 Drop-$b$ + 40 Move-$b$-to-$Q_2$, including digons, sinks, and non-SC digraphs): **80/80 PASS**.

### 1.3 2-Dicoloring Theorems 3.1, 3.2, and 3.3 (Strengthened to 3.1+–3.3+) — **AIRTIGHT**

**Theorem 3.1+ (Unconditional $K_2$-QK Theorem).** Let $D = (V, A)$ be *any* finite loopless digraph (arbitrary digons, sinks, non-SC/disconnected components, even sources). Let $V = V_1 \sqcup V_2$ be any partition such that $D[V_2]$ is acyclic and $V_1 \subseteq N^+_D(V_2)$ (note: every minimal FVS $V_1$ satisfies $V_1 \subseteq N^+_D(V_2)$ because each $v \in V_1$ lies on a directed cycle in $D[V_2 \cup \{v\}]$ and hence has an in-neighbor $u \in V_2$, even if that cycle is a digon $u \leftrightarrow v$; sinks and sources cannot lie on cycles so they automatically fall in $V_2$). Then $K_2 = \ker(D[V_2])$ is **unconditionally an independent quasi-kernel of $D$**.

*Proof.* $K_2$ is independent in $D[V_2]$ hence in $D$, and $N^+_{V_2}[K_2] = V_2$. Every $v \in V_1$ has an in-neighbor $u \in V_2 = N^+_{V_2}[K_2]$, so $v \in N^{+2}_D[K_2]$. $\square$

**Theorem 3.2+ (Mutually Cross-In-Covered 2-Dicoloring).** If $V = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ both acyclic (or merely kernel-admitting with kernels $K_1, K_2$), $V_1 \subseteq N^+_D(V_2)$, and $V_2 \subseteq N^+_D(V_1)$, then $(K_1, K_2)$ is **unconditionally a Strong-$P$ pair of $D$**.

**Theorem 3.3+ (Generalized Fixed-$K_2$ Residual-Kernel Augmentation).** Let $V = V_1 \sqcup V_2$ with $D[V_2]$ acyclic, $V_1 \subseteq N^+_D(V_2)$, and $K_1 = \ker(D[V_1])$ an outward kernel of $D[V_1]$. Set $K_2 = \ker(D[V_2])$, $W = V_2 \setminus (K_2 \cup N^+_D[K_1] \cup N^-_D(K_1))$, and $K_1^* = K_1 \cup \ker(D[W])$. Then:
1. $K_1^* \cap K_2 = \emptyset$, both $K_1^*$ and $K_2$ are independent in $D$ (even with digons, since $W$ is disjoint from $N^+_D[K_1] \cup N^-_D(K_1)$), $N^+_D[K_1^*] \cup N^+_D[K_2] = V$, and $N^{+2}_D[K_2] = V$ hold **unconditionally**.
2. $(K_1^*, K_2)$ is a Strong-$P$ pair of $D$ **if and only if** $U := V \setminus N^{+2}_D[K_1^*] = \emptyset$.

**Audit Verification (Gate 2):** 120 instances of Thm 3.1+ (including digons, sinks, and sources), 60 instances of Thm 3.2+, and 120 exact-iff instances of Thm 3.3+: **100% PASS**.

---

## Target 2: Exact Obstruction to `Thm 3.3` & Universal 2-Dicoloring Strong-$P$

### 2.1 The Sole $n = 6$ Escaper (`#98`) and Exhaustive $n = 5$ Confirmation

- **$n = 5$ Exhaustive:** Across all **16,168** oriented source-free 2-dicolorable digraphs on $n = 5$ (no degree bound!), **16,168/16,168 (100.0%)** satisfy `Thm 3.3` for at least one minimal FVS. In particular, $T_5^{\text{reg}} = C_5(1, 2)$ passes `Thm 3.3` on **5/5** of its minimal-FVS 2-dicolorings.
- **$n = 6$ Exhaustive OriSC $\Delta^+ \le 2$ (638 classes):** **637/638 (99.84%)** satisfy `Thm 3.3` for at least one minimal FVS. The **sole** escaper (`#98`, 0/3 minimal FVSes) is the 3-cycle $3 \to 5 \to 4 \to 3$ with three parallel 2-paths $5 \to 0 \to 4$, $4 \to 1 \to 3$, $3 \to 2 \to 5$:
  - `0 -> {4}, 1 -> {3}, 2 -> {5}, 3 -> {2, 5}, 4 -> {1, 3}, 5 -> {0, 4}`.
  - Its only minimal FVSes are $\{3\}, \{4\}, \{5\}$. For $V_1 = \{3\}$: $K_1 = \{3\}$, $K_2 = \{0, 1, 2\}$, $W = \emptyset$, $K_1^* = \{3\}$, and $U = \{1\}$ (via distance-3 chain $3 \to 5 \to 4 \to 1$, with $4, 1 \in N^-_D(3)$).
  - Relaxing minimal-FVS to cross-in-covered $V_1 \subseteq N^+_D(V_2)$ immediately closes `#98`: $V_1' = \{0, 1, 3\}, V_2' = \{2, 4, 5\}$ is mutually cross-in-covered, giving Strong-$P$ pair $(\{0, 1\}, \{2, 4\})$ (and $K_2$-steal gives $(\{0, 3\}, \{1, 2\})$).

### 2.2 Exact Obstruction & Structural Theorems (Theorems 3.4 & 3.5)

**Theorem 3.4 (Exact Distance-3 Chain Obstruction & Independent-Boundary Closure).** Let $D$ be source-free and let $(V_1, V_2)$ satisfy the hypotheses of Theorem 3.3+. Define $B := (K_2 \cup N^-_D(K_1)) \cap (V_2 \setminus N^+_D[K_1])$ and $U := V \setminus N^{+2}_D[K_1^*]$. If $U \neq \emptyset$, then $U \subseteq B$, $D[U]$ is a non-empty DAG, and every source $s$ of $D[U]$ satisfies:
1. $N^-_D(s) \subseteq B \setminus (U \cup N^+_D[\ker(D[W])])$,
2. Every $y \in N^-_D(s)$ is at distance **exact 2** from $K_1^*$, yielding a 3-step chain $k \to z \to y \to s$ ($k \in K_1^*$), and
3. At least one of $y, s$ lies in $N^-_D(K_1) \setminus K_2$.

**Corollary 3.4 (Independent-Boundary Closure).** Whenever $D[B]$ is edgeless (in particular, whenever $N^-_D(K_1) \cap V_2 \subseteq K_2 \cup N^+_D[K_1]$), $(K_1^*, K_2)$ is **unconditionally a Strong-$P$ pair of $D$**.

*Proof.* Every vertex in $V_1 \cup W \cup (V_2 \cap N^+_D[K_1])$ lies in $N^+_D[K_1^*]$, so $U \subseteq B \subseteq V_2$. Since $D[V_2]$ is acyclic, $D[U]$ has a source $s \in U$. Since $D$ is source-free, $s$ has an in-neighbor $y \in N^-_D(s)$. If $y \notin B$ or $y \in N^+_D[\ker(D[W])]$, then $y \in N^+_D[K_1^*]$ and hence $s \in N^{+2}_D[K_1^*]$, contradiction. Since $s$ is a source of $D[U]$, $y \notin U$, so $y \in N^{+2}_D[K_1^*] \setminus N^+_D[K_1^*]$. Finally, since $K_2$ is independent, $y$ and $s$ cannot both belong to $K_2$, so at least one lies in $B \setminus K_2 \subseteq N^-_D(K_1) \setminus K_2$. If $D[B]$ is edgeless, no arc $y \to s$ exists inside $B$, forcing $U = \emptyset$. $\square$

**Theorem 3.5 (Maximal-Grow Obstruction).** Let $D$ be source-free and let $(V_1, V_2)$ be a 2-dicoloring with $V_1 \subseteq N^+_D(V_2)$ that is *maximal* under single-vertex moves $V_1 \gets V_1 \cup \{x\}$ ($x \in V_2$) preserving acyclicity of $D[V_1]$ and $V_1 \subseteq N^+_D(V_2)$. Then every $s \in U = V \setminus N^{+2}_D[K_1^*]$ has $N^-_D(s) \cap V_1 = \emptyset$ and is the **unique $V_2$-in-neighbor** of some vertex $v \in V_1$ ($N^-_D(v) \cap V_2 = \{s\}$).

*Proof.* For $s \in U$, $N^-_D(s) \cap V_1 = \emptyset$ (else $V_1 = N^+_{V_1}[K_1]$ gives $K_1 \to^{\le 2} s$). Thus $s$ is a source of $D[V_1 \cup \{s\}]$, so $D[V_1 \cup \{s\}]$ is automatically acyclic, and since $D$ is source-free, $N^-_D(s) \cap (V_2 \setminus \{s\}) \neq \emptyset$. Hence $s$ can only fail to move into $V_1$ if removing $s$ from $V_2$ leaves some $v \in V_1$ with $N^-_D(v) \cap (V_2 \setminus \{s\}) = \emptyset$, i.e. $N^-_D(v) \cap V_2 = \{s\}$. $\square$

### 2.3 `Thm 3.3-Grow11Swap` Empirical Results

Guided by Theorem 3.5, **`Thm 3.3-Grow11Swap`** starts from a 2-dicoloring $(A, B)$, shrinks $A \to V_1$ to a minimal FVS, runs `Thm 3.3+`, greedily grows $V_1$ (prioritizing $U$ and $N^-_D(U)$), and when blocked by a unique-$V_2$-in-neighbor witness $s \to v$ executes a 1-1 swap $s \leftrightarrow v$ preserving both DAGs and $V_1 \subseteq N^+_D(V_2)$; if still unresolved, it repeats on the swapped side $B \to V_1$.

| Benchmark Family | Sample / Scope | `Thm 3.3` (1 min-FVS) | `Thm 3.3-Grow11Swap` |
| :--- | :--- | :---: | :---: |
| Exhaustive $n=5$ Ori SF 2-dicolorable | 16,168 graphs | 16,168/16,168 (exists) | **16,168/16,168 (100.0%)** |
| Exhaustive $n=6$ OriSC $\Delta^+ \le 2$ | 638 classes (ALL 2-dicolorings) | 637/638 (exists) | **638/638 (100.0%, ALL 2-dicol)** |
| Random sparse Ori SF $\Delta^+ \le 2$ ($n=7..14$) | 3,000 graphs (500/size) | 2,095/3,000 (69.8%) | **3,000/3,000 (100.0%)** |
| Adversarial long-path/sparse/digon 2-dicol SF ($n=6..12$) | 18,000 graphs (3,000/size) | — | **18,000/18,000 (100.0%)** |
| SA minimization of passing gen-`Thm 3.3` 2-dicolorings ($n=6..9$) | 40 restarts × 300 iters/size | min passing = **2** | **0 counterexamples** |

---

## Target 3: 638/638 (100.0%) Exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ Closure & $n = 7 \dots 12$ Benchmarks

Adding zero-induction deterministic `Thm 3.3-Grow11Swap` (run on 3 canonical vertex orderings: index, $d^+$-sorted, $d^-$-sorted) to the Lane 229 deterministic Strong-$P$ reduction engine (`In-Twin`, `SubPath-3`, `SVD-SPMaxProp`, `ArcDel-Repair-SPMaxProp`) seals **100.0%** of exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ (including `#223`, `#363`, and `#98`) and **100.0%** of all 7,500 random $n = 7 \dots 12$ benchmarks:

| Class | $n = 6$ (exh.) | $n = 7$ | $n = 8$ | $n = 9$ | $n = 10$ | $n = 12$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **OriSC $\Delta^+ \le 2$** (`ZeroInd-2Dicol` only) | **638/638 (100.0%)** | 498/500 (99.6%) | 500/500 (100.0%) | 500/500 (100.0%) | 500/500 (100.0%) | 499/500 (99.8%) |
| **OriSC $\Delta^+ \le 2$** (`Combined`) | **638/638 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** |
| **OriSC $\Delta^- \le 2$** (`ZeroInd-2Dicol` only) | — | 500/500 (100.0%) | 500/500 (100.0%) | 500/500 (100.0%) | 499/500 (99.8%) | 500/500 (100.0%) |
| **OriSC $\Delta^- \le 2$** (`Combined`) | — | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** |
| **GenSC $\Delta^- \le 2$** (`ZeroInd-2Dicol` only) | — | 494/500 (98.8%) | 491/500 (98.2%) | 495/500 (99.0%) | 495/500 (99.0%) | 494/500 (98.8%) |
| **GenSC $\Delta^- \le 2$** (`Combined`) | — | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** | **500/500 (100.0%)** |

## Verification Receipt

All 4 exact-integer gates in `verify_all.py` pass with exit code `0`, and `git status --short` confirms zero tracked repository or Lean files were modified.
