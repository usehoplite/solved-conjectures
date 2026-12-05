# SQK Lane 232 — Independent Audit of Lane 231, Arbitrary-Degree 2-Dicolorable Strong-$P$ Stress Test, and Unconditional Block-Swap Theory

## Executive Summary

1. **Independent Audit of Lane 231 (`thr_96b87456b82b4524bc8a1f4ba31fae57`): 100% AIRTIGHT.**
   All strengthened 2-dicoloring results (Theorems 3.1+–3.5 and the `#98` closure) hold unconditionally in full generality—including arbitrary degrees, digons, sinks, disconnected/non-SC digraphs (and even sources for Theorems 3.1+–3.3+). All proofs are re-derived from first principles below and verified in exact integer arithmetic in `verify_all.py`.
2. **Target 2 — Arbitrary-Degree 2-Dicolorable ($\vec{\chi}(D) \le 2$) Source-Free Conjecture Stress Test:**
   - **Question 2A (Strong-$P$ for every 2-dicolorable SF digraph):** **SURVIVES 100%** (0 counterexamples across all 638 exhaustive $n=6$ OriSC $\Delta^+ \le 2$ classes, 8,700 random arbitrary-degree 2-dicolorable SF digraphs on $n=6 \dots 14$, 1,212 structured adversarial instances, and 92,000 SA candidates on $n=6 \dots 10$).
   - **Question 2B (Existence of a cross-in-covered 2-dicoloring with $U = \emptyset$):** **SURVIVES 100%** (0 counterexamples across all random, structured, and 72,000 SA candidates minimizing the number of passing `Thm 3.3+` 2-dicolorings; minimum found was 2 for general/digon digraphs and 3 for oriented digraphs).
   - **Question 2C (Termination of `Block-Swap` / `Grow + Block-Swap`):** **REFUTED on arbitrary-degree 2-dicolorable SF digraphs** for all four variants, with exact minimal cycle witnesses:
     - Pure `Block-Swap` (Mode 0, lowest $s \in U$): cycles at **$n = 8$** (oriented, period 5).
     - Pure `Block-Swap` (Mode 2, source of $D[U]$): cycles at **$n = 10$** (oriented, period 4).
     - `Grow + Block-Swap` (Modes 1 and 3, both lowest $s \in U$ and unique source of $D[U]$): cycles at **$n = 12$** (oriented, digon-free, 34 arcs, period 4, where $U$ is a singleton at every step rotating backwards along the 4-cycle $1 \to 5 \to 11 \to 10 \to 1$).
     - On exhaustive $n = 6$ OriSC $\Delta^+ \le 2$ (all 638 classes, all 9,682 cross-in-covered starting 2-dicolorings), **all 4 modes pass 9,682 / 9,682 (100.0%)** with `max_steps = 2` (Modes 1, 3) and `3` (Modes 0, 2).
3. **Target 3 — Unconditional Block-Swap Theorems & Disjoint-$K_2$ / Side-Swap Closure:**
   - Proved **Cross-In-Cover Projection Lemma**, **Theorem 3.6 (Unconditional Block-Swap Validity & Source-Promotion Lemma)**, **Theorem 3.7 (Block-Swap Disjoint-$K_2$ Strong-$P$ Criterion)**, and **Theorem 3.8 (Size-Monotonicity & Necessary Cycle Condition)**.
   - On the exact $n=12$ Mode 3 cycle witness, **Disjoint-$K_2$** immediately certifies Strong-$P$ at **step 1** via $(K_2^{(0)}, K_2^{(1)}) = (\{5, 10\}, \{1, 7, 11\})$, and **Side-Swap** (without re-grow) certifies `Thm 3.3+` at **step 0** via $V_1^{\text{sw}} = \{5\}$ ($U = \emptyset$). Combining `Grow + Block-Swap + Disjoint-K2 + Side-Swap` closes **1,212 / 1,212 (100.0%)** of all structured adversarial 2-dicolorable families.

---

## 1. Independent Audit of Lane 231 (Theorems 3.1+–3.5 & `#98`)

### Conventions
For any finite loopless digraph $D = (V, A)$ and $S \subseteq V$:
- $N^+_D(S) = \{v \in V : \exists u \in S,\; u \to v\}$, $N^+_D[S] = S \cup N^+_D(S)$, $N^{+2}_D[S] = N^+_D[N^+_D[S]]$, and $N^-_D(S) = \{u \in V : \exists v \in S,\; u \to v\}$.
- For any DAG $H$, $\ker(H)$ denotes its unique out-dominating independent set (kernel), constructed greedily by placing all sources of $H$ into $\ker(H)$, deleting $N^+_H[\text{src}(H)]$, and repeating; it satisfies $N^+_H[\ker(H)] = V(H)$.
- A **quasi-kernel (QK)** of $D$ is an independent set $Q \subseteq V$ with $N^{+2}_D[Q] = V$. A **Strong-$P$ pair** is a pair $(Q_1, Q_2)$ of disjoint QKs of $D$ ($Q_1 \cap Q_2 = \emptyset$).
- A **cross-in-covered 2-dicoloring** of $D$ is a partition $V = V_1 \sqcup V_2$ such that $D[V_1]$ and $D[V_2]$ are acyclic and $V_1 \subseteq N^+_D(V_2)$.

### Theorem 3.1+ (Cross-In-Covered $K_2$-QK) — **VERIFIED AIRTIGHT**
**Statement.** Let $D = (V, A)$ be any finite loopless digraph (digons, sinks, sources, disconnected/non-SC allowed) and let $V = V_1 \sqcup V_2$ be any cross-in-covered 2-dicoloring. Then $K_2 = \ker(D[V_2])$ is unconditionally a QK of $D$.

**Proof.**
1. *Independence:* $K_2$ is independent in the induced subdigraph $D[V_2]$, hence independent in $D$. (No digons can exist inside $V_2$ since $D[V_2]$ is acyclic; cross-digons between $V_1$ and $V_2$ do not affect $D[K_2]$.)
2. *2-reachability:* Every $u \in V_2$ satisfies $u \in N^+_{D[V_2]}[K_2] \subseteq N^+_D[K_2] \subseteq N^{+2}_D[K_2]$. Every $v \in V_1$ has an in-neighbor $u \in V_2$ by $V_1 \subseteq N^+_D(V_2)$, and $u \in N^+_D[K_2]$ implies $v \in N^{+2}_D[K_2]$.
Hence $N^{+2}_D[K_2] = V$. Edge cases (sinks, sources in $V_2$, cross-digons, disconnected components) require no modification. $\square$

### Theorems 3.2+ & 3.3+ (Residual-Kernel Augmentation $K_1^*$) — **VERIFIED AIRTIGHT**
**Statement.** Under the hypotheses of Theorem 3.1+, let $K_1 = \ker(D[V_1])$, $W = V_2 \setminus (K_2 \cup N^+_D[K_1] \cup N^-_D(K_1))$, $K_W = \ker(D[W])$, and $K_1^* = K_1 \cup K_W$. Then:
1. $K_1^*$ is unconditionally independent in $D$;
2. $K_1^* \cap K_2 = \emptyset$;
3. $N^+_D[K_1^*] \cup N^+_D[K_2] = V$;
4. $(K_1^*, K_2)$ is a Strong-$P$ pair of $D$ iff $U := V \setminus N^{+2}_D[K_1^*] = \emptyset$.

**Proof.**
$D[W]$ is acyclic because $W \subseteq V_2$, so $K_W$ is well-defined and independent in $D$. Since $W$ excludes both $N^+_D[K_1]$ and $N^-_D(K_1)$, no arc in either direction (including cross-digons) joins $K_1$ and $K_W$, making $K_1^* = K_1 \cup K_W$ independent. Disjointness $K_1^* \cap K_2 = \emptyset$ holds because $K_1 \subseteq V_1$, $K_2 \subseteq V_2$, and $K_W \subseteq W \subseteq V_2 \setminus K_2$. Finally $V_1 \subseteq N^+_D[K_1] \subseteq N^+_D[K_1^*]$ and $V_2 \subseteq N^+_D[K_2]$, giving $N^+_D[K_1^*] \cup N^+_D[K_2] = V$. Since $K_2$ is already a QK by Theorem 3.1+, $(K_1^*, K_2)$ is a Strong-$P$ pair iff $U = \emptyset$. $\square$

### Theorem 3.4 (Exact Distance-3 Chain Obstruction & Independent-Boundary Closure) — **VERIFIED AIRTIGHT**
**Statement.** Let $D$ be a finite loopless **source-free** digraph with a cross-in-covered 2-dicoloring $(V_1, V_2)$, and define the boundary
```math
B = (K_2 \cup N^-_D(K_1)) \cap (V_2 \setminus N^+_D[K_1]).
```
Then $V_2 = (V_2 \cap N^+_D[K_1]) \sqcup B \sqcup W$, $U \subseteq B$, and $D[U]$ is a DAG. Whenever $U \neq \emptyset$, every source $s$ of $D[U]$ has $N^-_D(s) \neq \emptyset$, and every $y \in N^-_D(s)$ satisfies:
1. $y \in B \setminus (U \cup N^+_D[K_W])$ (in particular $N^-_D(s) \cap V_1 = \emptyset$);
2. $y$ is at exact directed distance $2$ from $K_1^*$;
3. $\{y, s\} \cap (N^-_D(K_1) \setminus K_2) \neq \emptyset$.

**Corollary (Independent-Boundary Closure).** If $D[B]$ is edgeless (in particular if $N^-_D(K_1) \cap V_2 \subseteq K_2 \cup N^+_D[K_1]$, so $B \subseteq K_2$), then $U = \emptyset$ and $(K_1^*, K_2)$ is unconditionally a Strong-$P$ pair of $D$.

**Proof.**
By definition of $W$ and $B$, $V_2 = (V_2 \cap N^+_D[K_1]) \sqcup B \sqcup W$. Both $V_1 \subseteq N^+_D[K_1]$ and $(V_2 \cap N^+_D[K_1]) \cup W \subseteq N^+_D[K_1^*]$ lie in $N^{+2}_D[K_1^*]$, so $U \subseteq B \subseteq V_2$ and $D[U]$ is acyclic.
If $U \neq \emptyset$, let $s$ be any source of $D[U]$. Since $D$ is source-free, $N^-_D(s) \neq \emptyset$. For any $y \in N^-_D(s)$:
- $y \notin N^+_D[K_1^*]$ (otherwise $s \in N^{+2}_D[K_1^*]$, contradicting $s \in U$). Since $V_1 \cup (V_2 \cap N^+_D[K_1]) \cup W \cup N^+_D[K_W] \subseteq N^+_D[K_1^*]$, we obtain $y \in B \setminus N^+_D[K_W]$ and $y \notin V_1$.
- Since $s$ is a source of $D[U]$, $y \notin U$, hence $y \in N^{+2}_D[K_1^*] \setminus N^+_D[K_1^*]$ (exact distance $2$ from $K_1^*$).
- Because $y \to s$ is an arc in $D[B]$ and $K_2$ is independent, $\{y, s\} \not\subseteq K_2$, so $\{y, s\} \cap (B \setminus K_2) \neq \emptyset$ with $B \setminus K_2 \subseteq N^-_D(K_1) \setminus K_2$.
If $D[B]$ is edgeless, no arc $y \to s$ exists in $D[B]$, forcing $U = \emptyset$. $\square$

### Theorem 3.5 (Maximal-Grow Obstruction) — **VERIFIED AIRTIGHT**
**Statement.** Let $(V_1, V_2)$ be a **maximal** cross-in-covered 2-dicoloring of a finite loopless source-free digraph $D$ (no $x \in V_2$ can be moved into $V_1$ while preserving that $D[V_1 \cup \{x\}]$ is acyclic and $V_1 \cup \{x\} \subseteq N^+_D(V_2 \setminus \{x\})$). Then for **every** $s \in U$:
1. $N^-_D(s) \cap V_1 = \emptyset$ (so $D[V_1 \cup \{s\}]$ is automatically acyclic and $N^-_D(s) \subseteq V_2 \setminus \{s\}$ is non-empty);
2. $S(s) := \{v \in V_1 : N^-_D(v) \cap V_2 = \{s\}\} \neq \emptyset$, i.e., $s$ is the unique $V_2$-in-neighbor of at least one $v \in V_1$.

**Proof.**
For any $s \in U$, if $v \in N^-_D(s) \cap V_1$, then $v \in V_1 \subseteq N^+_D[K_1] \subseteq N^+_D[K_1^*]$ would yield $s \in N^{+2}_D[K_1^*]$, contradicting $s \in U$. Thus $N^-_D(s) \cap V_1 = \emptyset$. Consequently $s$ has in-degree $0$ in $D[V_1 \cup \{s\}]$, so $D[V_1 \cup \{s\}]$ is acyclic; and since $D$ is loopless and source-free, $\emptyset \neq N^-_D(s) \subseteq V_2 \setminus \{s\}$, so $s \in N^+_D(V_2 \setminus \{s\})$. By maximality of $(V_1, V_2)$, moving $s$ into $V_1$ must fail cross-in-cover at some $v \in V_1$, meaning $N^-_D(v) \cap V_2 = \{s\}$. $\square$

### Re-Verification of `#98` (Sole $n=6$ Minimal-FVS Escaper)
`#98` has 6 vertices and 9 arcs: 3-cycle $3 \to 5 \to 4 \to 3$ plus three parallel 2-paths $5 \to 0 \to 4$, $4 \to 1 \to 3$, $3 \to 2 \to 5$.
- All three minimal FVSes $V_1 \in \{\{3\}, \{4\}, \{5\}\}$ fail `Thm 3.3` (with $U = \{1\}, \{2\}, \{0\}$ respectively).
- Relaxing to cross-in-covered $V_1' = \{0, 1, 3\}, V_2' = \{2, 4, 5\}$ yields $U = \emptyset$ and Strong-$P$ pair $(K_1^*, K_2) = (\{0, 1\}, \{2, 4\})$.
- A single Block-Swap step from $V_1 = \{3\}$ with $s = 1 \in U$ has $S(1) = \emptyset$, yielding $V_1'' = \{1, 3\}$ with $U = \emptyset$.

---

## 2. Arbitrary-Degree 2-Dicolorable ($\vec{\chi}(D) \le 2$) Stress Test

| Benchmark Suite | Instances | Strong-$P$ Fails | All-2-Dicol `Thm 3.3+` Fails | Block-Swap Mode 0/2 Cycles | Block-Swap Mode 1/3 Cycles | Combined Engine (`Grow+BS+DisjK2+SideSwap`) |
| --- | --- | --- | --- | --- | --- | --- |
| Exhaustive $n=6$ OriSC $\Delta^+ \le 2$ (all starts) | 638 classes (9,682 starts) | 0 | 0 | 0 / 0 (max 3 steps) | 0 / 0 (max 2 steps) | 9,682 / 9,682 (100.0%) |
| Random arbitrary-degree 2-dicol SF ($n=6\dots 14$, digons + oriented, 7 densities) | 8,700 | 0 | 0 | 0 / 0 (max 4 steps) | 0 / 0 (max 2 steps) | 8,700 / 8,700 (100.0%) |
| Structured adversarial (circulants $C_n(1,2)$, $C_3[\text{DAG}_i]$, bipartite digons, sink-rich non-SC, 2-dicol tournaments) | 1,212 | 0 | 0 | — | — | 1,212 / 1,212 (100.0%: 1,210 Thm3.3+, 1 Disj-$K_2$, 1 Side-Swap) |
| Adversarial SA minimizing passing `Thm 3.3+` count ($n=6\dots 9$, general + oriented) | 72,000 | 0 | 0 (min 2 gen / 3 ori) | — | 0 (max 3 steps) | — |
| Adversarial SA minimizing Strong-$P$ pair count ($n=7\dots 10$, general + oriented) | 20,000 | 0 (min 1 at $n=7,8$; 2 at $n=9,10$) | — | — | — | — |
| Adversarial SA specifically targeting Block-Swap cycles ($n=6\dots 12$) | ~300,000 | 0 | 0 | Mode 0: $n=8$; Mode 2: $n=10$ | Mode 1/3: **$n=12$** (oriented) | Closed at step 1 (Disj-$K_2$) and step 0 (Side-Swap) |

**Verdicts:**
- **Question 2A (Strong-$P$ for all $\vec{\chi}(D) \le 2$ SF digraphs):** **Open / Strongly Supported** (0 counterexamples across all suites).
- **Question 2B (Existence of passing `Thm 3.3+` 2-dicoloring for all $\vec{\chi}(D) \le 2$ SF digraphs):** **Open / Strongly Supported** (0 counterexamples; SA never reached 0 or even 1).
- **Question 2C (Unconditional termination of `Block-Swap` / `Grow + Block-Swap`):** **REFUTED** for all four modes on arbitrary-degree 2-dicolorable SF digraphs (exact witnesses in Section 3).

---

## 3. Unconditional Block-Swap Theory & Exact Cycle Obstructions

### Lemma 3.0 (Cross-In-Cover Projection Lemma)
**Statement.** Let $D$ be any finite loopless digraph and $(V_1, V_2)$ any 2-dicoloring. Repeatedly replacing $(V_1, V_2)$ by $(V_1 \setminus R, V_2 \cup R)$ where $R = V_1 \setminus N^+_D(V_2)$ preserves acyclicity of both sides and terminates in at most $|V_1|$ steps at a valid cross-in-covered 2-dicoloring.

**Proof.** $D[V_1 \setminus R]$ and $D[R]$ are induced subdigraphs of the DAG $D[V_1]$, hence acyclic. By definition of $R$, no arc goes from $V_2$ into $R$, so no directed cycle in $D[V_2 \cup R]$ can enter $R$ from $V_2$; hence $D[V_2 \cup R]$ is acyclic. Since $|V_1|$ strictly decreases whenever $R \neq \emptyset$, the loop terminates in $\le |V_1|$ steps with $R = \emptyset$, i.e., $V_1 \subseteq N^+_D(V_2)$. $\square$

### Theorem 3.6 (Unconditional Block-Swap Validity & Source-Promotion Lemma)
**Statement.** Let $D$ be any finite loopless source-free digraph (arbitrary degree, digons, sinks, disconnected/non-SC allowed), let $(V_1, V_2)$ be any cross-in-covered 2-dicoloring, and let $s \in U = V \setminus N^{+2}_D[K_1^*]$. Define
```math
S(s) = \{v \in V_1 : N^-_D(v) \cap V_2 = \{s\}\}, \qquad
V_1' = (V_1 \setminus S(s)) \cup \{s\}, \qquad
V_2' = (V_2 \setminus \{s\}) \cup S(s).
```
Then unconditionally:
1. $(V_1', V_2')$ is a valid cross-in-covered 2-dicoloring of $D$;
2. $s$ is a source of $D[V_1']$, hence $s \in K_1' = \ker(D[V_1'])$;
3. Every source of $D[S(s)]$ is a source of $D[V_2']$, hence $\mathop{\mathrm{src}}(D[S(s)]) \subseteq K_2' = \ker(D[V_2'])$;
4. $K_2' = \ker(D[V_2'])$ is a QK of $D$ with $s \notin K_2'$.

**Proof.**
1. *Acyclicity of $D[V_1']$ & part (2):* Since $s \in U$ and $V_1 \subseteq N^+_D[K_1^*]$, we have $N^-_D(s) \cap V_1 = \emptyset$, so $N^-_D(s) \cap (V_1 \setminus S(s)) = \emptyset$. Thus $s$ is a source of $D[V_1']$. Since $D[V_1 \setminus S(s)]$ is acyclic, $D[V_1']$ is acyclic and $s \in \mathop{\mathrm{src}}(D[V_1']) \subseteq K_1'$.
2. *Acyclicity of $D[V_2']$ & part (3):* Both $D[V_2 \setminus \{s\}]$ and $D[S(s)]$ are acyclic. For every $v \in S(s)$, $N^-_D(v) \cap V_2 = \{s\}$ implies $N^-_D(v) \cap (V_2 \setminus \{s\}) = \emptyset$. Thus no arc enters $S(s)$ from $V_2 \setminus \{s\}$, so $D[V_2']$ is acyclic and every source of $D[S(s)]$ has in-degree $0$ in $D[V_2']$, hence belongs to $K_2'$.
3. *Cross-in-cover $V_1' \subseteq N^+_D(V_2')$:* Every $v \in V_1 \setminus S(s)$ had a $V_2$-in-neighbor other than $s$, which remains in $V_2 \setminus \{s\} \subseteq V_2'$. For $s$, source-freeness and looplessness with $N^-_D(s) \cap V_1 = \emptyset$ give $\emptyset \neq N^-_D(s) \subseteq V_2 \setminus \{s\} \subseteq V_2'$.
4. *Part (4):* Follows immediately from Theorem 3.1+ applied to $(V_1', V_2')$ and $s \in V_1' = V \setminus V_2'$. $\square$

### Theorem 3.7 (Block-Swap Disjoint-$K_2$ Strong-$P$ Criterion)
**Statement.** Under the hypotheses of Theorem 3.6, if $K_2 \setminus \{s\} \subseteq N^+_D(\mathop{\mathrm{src}}(D[S(s)]))$, then $K_2 \cap K_2' = \emptyset$, and $(K_2, K_2')$ is unconditionally a Strong-$P$ pair of $D$. More generally, along any sequence of cross-in-covered 2-dicolorings $(V_1^{(0)}, V_2^{(0)}), \dots, (V_1^{(t)}, V_2^{(t)})$, any pair $i < j$ with $K_2^{(i)} \cap K_2^{(j)} = \emptyset$ yields a Strong-$P$ pair $(K_2^{(i)}, K_2^{(j)})$.

**Proof.** By Theorem 3.6(3), $\mathop{\mathrm{src}}(D[S(s)]) \subseteq K_2'$. Since $K_2'$ is independent, no vertex of $N^+_D(\mathop{\mathrm{src}}(D[S(s)]))$ belongs to $K_2'$. Since also $s \notin K_2'$, $K_2 \setminus \{s\} \subseteq N^+_D(\mathop{\mathrm{src}}(D[S(s)]))$ forces $K_2 \cap K_2' = \emptyset$. Both $K_2$ and $K_2'$ are QKs of $D$ by Theorem 3.1+. $\square$

### Theorem 3.8 (Size-Monotonicity & Necessary Cycle Condition)
**Statement.** In any Block-Swap step, $\lvert V_1' \rvert = \lvert V_1 \rvert + 1 - \lvert S(s) \rvert$. At any maximal cross-in-covered 2-dicoloring, Theorem 3.5 forces $\lvert S(s) \rvert \ge 1$, so a Block-Swap never increases $\lvert V_1 \rvert$ ($\lvert V_1' \rvert \le \lvert V_1 \rvert$), strictly decreasing it iff $\lvert S(s) \rvert \ge 2$. Consequently, any `Grow + Block-Swap` cycle must either consist solely of 1-1 swaps ($\lvert S(s) \rvert = 1$) with zero compensating Grow steps, or alternate shrinking Block-Swaps ($\lvert S(s) \rvert \ge 2$) with compensating Grow steps. $\square$

### Exact Cycle Witnesses (Verified in `verify_all.py`)

1. **Mode 0 (pure Block-Swap, lowest $s \in U$) — $n = 8$, oriented, 15 arcs, period 5:**
   - Arcs: `0->3 0->6 1->6 1->7 2->0 2->3 4->0 4->1 4->3 5->2 5->3 5->4 7->0 7->5 7->6`
   - Cycle of $V_1$ bitmasks: `74 -> 78 -> 92 -> 104 -> 200 -> 74` (sizes `3 -> 4 -> 4 -> 3 -> 3 -> 3`).
   - Closed by Mode 3 (`Grow + Block-Swap`).
2. **Mode 2 (pure Block-Swap, source of $D[U]$) — $n = 10$, oriented, 22 arcs, period 4:**
   - Arcs: `0->1 0->7 0->8 1->2 1->5 1->7 2->7 2->8 4->2 4->7 4->9 5->2 5->3 5->4 5->6 5->9 6->0 6->2 6->3 8->4 9->2 9->3`
   - Cycle of $V_1$ bitmasks: `424 -> 394 -> 393 -> 456 -> 424`.
   - Closed by Mode 3 (`Grow + Block-Swap`).
3. **Modes 1 & 3 (`Grow + Block-Swap`, unique singleton $U = \{s\}$ at every step) — $n = 12$, oriented (digon-free), 34 arcs, period 4:**
   - Arcs: `1->0 1->2 1->5 1->6 1->8 2->0 2->8 3->0 4->0 4->3 4->8 5->0 5->3 5->8 5->9 5->11 6->3 6->8 7->0 7->4 8->3 9->2 9->3 9->6 9->8 10->1 10->3 10->4 10->6 10->7 11->2 11->6 11->9 11->10`
   - Maximal cross-in-covered 4-cycle (rotating backwards along the 4-cycle $1 \to 5 \to 11 \to 10 \to 1$):
     - Step 0: $V_1 = 991$, $V_2 = \{5, 10, 11\}$, $K_2^{(0)} = \{5, 10\}$, $U = \{10\}$, $S(10) = \{1, 4, 7\}$, grow $4$.
     - Step 1: $V_1 = 1885$, $V_2 = \{1, 5, 7, 11\}$, $K_2^{(1)} = \{1, 7, 11\}$, $U = \{11\}$, $S(11) = \{10\}$, grow $7$.
     - Step 2: $V_1 = 3037$, $V_2 = \{1, 5, 10\}$, $K_2^{(2)} = \{5, 10\}$, $U = \{5\}$, $S(5) = \{9, 11\}$, grow $9$.
     - Step 3: $V_1 = 1021$, $V_2 = \{1, 10, 11\}$, $K_2^{(3)} = \{1, 11\}$, $U = \{1\}$, $S(1) = \{0, 5, 8\}$, grow $0, 8 \implies V_1 = 991$.
   - **Immediate Closures:**
     - **Disjoint-$K_2$ (Theorem 3.7) at Step 1:** $1 \in \mathop{\mathrm{src}}(D[S(10)])$ has $1 \to 5$, killing $5$ from $K_2^{(1)}$ while $10$ moves to $V_1^{(1)}$, so $(K_2^{(0)}, K_2^{(1)}) = (\{5, 10\}, \{1, 7, 11\})$ is a Strong-$P$ pair!
     - **Side-Swap (Lemma 3.0) at Step 0:** Projecting $V_2^{(0)} = \{5, 10, 11\}$ to cross-in-covered gives $V_1^{\text{sw}} = \{5\}$, which immediately satisfies $U = \emptyset$ (Strong-$P$ pair directly at step 0, without re-growing).

---

## 4. Reproducibility & Verification

- `verify_all.py`: exact integer verification of all 4 gates (exit code 0):
  - Gate 1: Theorems 3.1+–3.3+ on 120 adversarial arbitrary-degree 2-dicolorable digraphs (49 digons, 79 sinks, 19 with sources, 85 non-SC).
  - Gate 2: `#98` exact closure + Theorem 3.4 on 100 $U \neq \emptyset$ and 100 independent-boundary instances + Theorem 3.5 on 100 maximal $U \neq \emptyset$ instances.
  - Gate 3: Theorems 3.6–3.8 on 150 adversarial $U \neq \emptyset$ instances (checking all $s \in U$; Theorem 3.7 Disjoint-$K_2$ triggered 15 times).
  - Gate 4: Exact verification of the $n=8$ (Mode 0), $n=10$ (Mode 2), and $n=12$ (Modes 1 & 3) cycle witnesses plus Disjoint-$K_2$ and Side-Swap closures.
- C++17 benchmark sources retained in this directory: `test_2dicol.cpp`, `test_blockswap_adv.cpp`, `test_grow_bs_deep.cpp`, `test_structured_2dicol.cpp`.
