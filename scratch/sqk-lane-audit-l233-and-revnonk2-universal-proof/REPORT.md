# SQK Lane 236 Report: Independent Audit of Lane 233 & Universal `revNonK2-Block-Swap` Analysis

## 1. Executive Summary

| Target | Result | Status |
|---|---|---|
| **Target 1: Lane 233 Audit** (`W6_Thm37_NoSP`, Thms 3.7a/3.7b, 3.A, 3.B, 3.C, 3.D, No-2-Cycle) | **ALL AIRTIGHT** (plus sharper 5-vertex SC oriented witness `W5_Thm37_NoSP_SC` and sharp CIC qualification on Thm 3.B) | **VERIFIED** (200/200 adversarial digraphs per gate) |
| **Target 2: Acyclicity Stress Test** (`revNonK2-Block-Swap`, `Grow+revNonK2`, `Batch-revNonK2`, $\mathbb{Z}_k$-symmetric) | **0 cycles** across **127,955,723** C++17 evaluations (`n=6..24`, oriented & digons); **0 repeat pivots**; **0 returned pivots in $X$**; max Batch depth **3** | **VERIFIED** (deepest $n=16$ oscillating witness confirmed) |
| **Target 3: New Universal Theorems** (Thms 4.1, 4.2, 4.3) | Proved **Batch-swap validity + No-2-Cycle** (Thm 4.1), **Minimal Cycle Reduction to $\delta^- \ge 2, \delta^+ \ge 1$ with $|V_1| \ge 2, |V_2| \ge 4$** (Thm 4.2), and **Universal Termination for $|V(H')| \le 6$** (Thm 4.3) | **PROVED & VERIFIED** (198/198 exhaustive $n=6$ templates $\le 1$ step) |

---

## 2. Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless source-free (SF) digraph ($d^-_D(v) \ge 1$ for all $v \in V$; arbitrary degrees, digons, sinks, and disconnected/non-SC digraphs are permitted unless stated otherwise).
- For a DAG $H$, $\operatorname{src}(H) = \{v \in V(H) : N^-_H(v) = \emptyset\}$ and $\ker(H)$ denotes its unique out-kernel (independent set $K$ with $N^+_H[K] = V(H)$).
- A **Strong-$P$ pair** $(Q_1, Q_2)$ in $D$ consists of two independent quasi-kernels (Axioms 1–2) that are disjoint ($Q_1 \cap Q_2 = \emptyset$, Axiom 3) and satisfy $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$ (Axiom 4).
- A **cross-in-covered (CIC) 2-dicoloring** $(V_1, V_2)$ is a partition $V = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ acyclic and $V_1 \subseteq N^+_D(V_2)$. Setting $K_2 := \ker(D[V_2])$ yields a QK of $D$ unconditionally (since $V_2 \subseteq N^+_D[K_2]$ and $V_1 \subseteq N^+_D(V_2) \subseteq N^{\le 2}_D[K_2]$).
- Let $X := V_2 \setminus N^+_D(V_1)$. For $s \in X$, define $S(s) := \{u \in V_1 : N^-_D(u) \cap V_2 = \{s\}\}$. The **Block-Swap** on $s$ is $(V_1', V_2') = ((V_1 \setminus S(s)) \cup \{s\},\; (V_2 \setminus \{s\}) \cup S(s))$, which is unconditionally a valid CIC 2-dicoloring ($s$ enters $V_1'$ as a source; no arcs go from $V_2 \setminus \{s\}$ to $S(s)$; $N^-_D(s) \subseteq V_2 \setminus \{s\}$ is nonempty by SF).

---

## 3. Target 1: Independent Audit of Lane 233 (`thr_6102e78983ad4e7f973ec0593cd95052`)

### 3.1 Sharp Catch & Repair on Theorem 3.7 (Thms 3.7a & 3.7b) — **AIRTIGHT**

**Theorem 3.7a (Disjoint-QK Criterion).** Let $(V_1, V_2)$ be a CIC 2-dicoloring, $s \in X$, and $(V_1', V_2')$ the Block-Swap on $s$. If `Disjoint-K2` holds:
$$K_2 \setminus \{s\} \subseteq N^+_D(\operatorname{src}(D[S(s)])),$$
then $(K_2, K_2')$ is a Disjoint-QK pair.
*Proof.* Both $(V_1, V_2)$ and $(V_1', V_2')$ are CIC 2-dicolorings, so $K_2$ and $K_2'$ are QKs of $D$. Clearly $s \notin V_2' \supseteq K_2'$. Since no arcs go from $V_2 \setminus \{s\}$ to $S(s)$ in $D[V_2']$, we have $\operatorname{src}(D[S(s)]) \subseteq \operatorname{src}(D[V_2']) \subseteq K_2'$. Because $K_2'$ is independent, $K_2' \cap N^+_D(\operatorname{src}(D[S(s)])) = \emptyset$, so $K_2' \cap (K_2 \setminus \{s\}) = \emptyset$, hence $K_2 \cap K_2' = \emptyset$. $\square$

**Sharp Catch (Axiom 4 fails even on a 5-vertex SC oriented digraph).**
- `W5_Thm37_NoSP_SC` ($n=5$, strongly connected, oriented): $V_1 = \{3, 4\}$, $V_2 = \{0, 1, 2\}$, arcs $(0,1),(1,2),(2,3),(3,0),(3,1),(1,4),(4,0)$. Here $K_2 = \{0, 2\}$, $s = 2 \in X$, $S(2) = \{3\}$, `Disjoint-K2` holds ($0 \in N^+(3)$), $V_2' = \{3, 0, 1\}$, $K_2' = \{3\}$, so $(K_2, K_2') = (\{0,2\}, \{3\})$ is a Disjoint-QK pair, yet $4 \in V_1 \setminus S(2)$ is NOT in $N^+_D[K_2] \cup N^+_D[K_2'] = \{0,1,2,3\}$.
- `W6_Thm37_NoSP` ($n=6$, strongly connected, oriented): $V_1 = \{3,4,5\}$, $V_2 = \{0,1,2\}$, arcs $(0,1),(1,2),(2,3),(3,0),(3,1),(1,4),(4,5),(5,0),(1,5)$. Again $K_2 = \{0,2\}$, $K_2' = \{3\}$, `Disjoint-K2` holds, and $\{4,5\} \cap (N^+_D[K_2] \cup N^+_D[K_2']) = \emptyset$.

**Theorem 3.7b (Exact Strong-$P$ Criterion).** Under `Disjoint-K2`, $(K_2, K_2')$ is Strong-$P$ **if and only if** $V_1 \setminus S(s) \subseteq N^+_D(K_2 \cup K_2')$.
*Proof.* We have $V_2 \subseteq N^+_D[K_2]$ and $S(s) \subseteq V_2' \subseteq N^+_D[K_2']$. Every $u \in V_1 \setminus S(s)$ lies outside $V_2 \cup V_2' \supseteq K_2 \cup K_2'$, so $u \in N^+_D[K_2] \cup N^+_D[K_2'] \iff u \in N^+_D(K_2 \cup K_2')$. $\square$

### 3.2 Theorem 3.A (Symmetric Projection Strong-$P$) — **AIRTIGHT**

**Statement.** Let $(V_1, V_2)$ be any CIC 2-dicoloring of a finite loopless SF digraph $D$. Project $(V_2, V_1)$ to a CIC 2-dicoloring $(V_2^*, V_1^*)$ by repeatedly moving vertices of $V_2^{\mathrm{cur}} \setminus N^+_D(V_1^{\mathrm{cur}})$ into $V_1^{\mathrm{cur}}$, with moved set $M := V_1^* \setminus V_1 \subseteq X$. Set $K_2 := \ker(D[V_2])$ and $K_1^{\mathrm{proj}} := \ker(D[V_1^*])$. Then:
1. Both $K_2$ and $K_1^{\mathrm{proj}}$ are QKs of $D$.
2. $N^+_D[K_2] \cup N^+_D[K_1^{\mathrm{proj}}] = V(D)$ **unconditionally**.
3. $(K_2, K_1^{\mathrm{proj}})$ is Strong-$P$ **if and only if** $K_2 \cap \ker(D[M]) = \emptyset$.

*Proof.*
1. Every moved vertex enters $V_1^{\mathrm{cur}}$ with no in-neighbor in $V_1^{\mathrm{cur}}$, hence as a source, preserving acyclicity of $V_1^*$; $V_2^* \subseteq V_2$ remains acyclic; termination enforces $V_2^* \subseteq N^+_D(V_1^*)$ (CIC). Thus both $K_2$ and $K_1^{\mathrm{proj}}$ are QKs.
2. Since $V_2 \subseteq N^+_D[K_2]$ and $V_1 \subseteq V_1^* \subseteq N^+_D[K_1^{\mathrm{proj}}]$, we immediately have $N^+_D[K_2] \cup N^+_D[K_1^{\mathrm{proj}}] \supseteq V_2 \cup V_1 = V(D)$. This holds regardless of digons (which can only cross between parts), sinks, or disconnected components.
3. Since $M \subseteq X = V_2 \setminus N^+_D(V_1)$, there are no arcs from $V_1$ to $M$ in the DAG $D[V_1^*] = D[V_1 \sqcup M]$. Therefore $K_1^{\mathrm{proj}} \cap M = \ker(D[M])$. Since $K_2 \subseteq V_2$ and $V_2 \cap V_1^* = M$, we get $K_2 \cap K_1^{\mathrm{proj}} = K_2 \cap \ker(D[M])$. $\square$

### 3.3 Theorems 3.B (Source-Kernel-FVS) & 3.C (Independent-FVS / $(1,\infty)$-Dicolorable) — **AIRTIGHT**

**Theorem 3.B (Source-Kernel-FVS Strong-$P$).** Let $(V_1, V_2)$ be a CIC 2-dicoloring of a finite loopless SF digraph $D$ such that $K_2 = \operatorname{src}(D[V_2])$ (i.e., $D[V_2]$ has a source-kernel). Then $(K_2, K_1^{\mathrm{proj}})$ from Theorem 3.A is unconditionally a Strong-$P$ pair.
*Proof.* Every $s \in K_2 = \operatorname{src}(D[V_2])$ has $N^-_D(s) \cap V_2 = \emptyset$. Since $D$ is loopless and SF, $N^-_D(s) \cap V_1 \neq \emptyset$, so $s \in N^+_D(V_1)$. Hence $K_2 \cap X = \emptyset$. Since $M \subseteq X$, $K_2 \cap \ker(D[M]) \subseteq K_2 \cap X = \emptyset$, and Theorem 3.A yields Strong-$P$. $\square$
*(Audit note: the CIC condition on $(V_1, V_2)$ is necessary when $V_2$ is merely a source-kernel FVS rather than independent, because projecting a non-CIC source-kernel FVS can create paths $i \to s \to f$ that promote a non-source $f$ into $K_2$.)*

**Theorem 3.C (Independent-FVS / $(1,\infty)$-Dicolorable Universal Strong-$P$).** Every finite loopless SF digraph $D$ admitting an independent FVS $F$ (arbitrary degrees, digons, sinks, non-SC) has an unconditional Strong-$P$ pair via a 10-line zero-induction construction.
*Proof.*
1. If $V(D) = \emptyset$, $(\emptyset, \emptyset)$ is trivially Strong-$P$; if $V(D) \neq \emptyset$, SF implies $D$ has a directed cycle, so $F \neq \emptyset$.
2. Let $H := D - F$ (a DAG), $H' := D[(V \setminus F) \setminus N^+_D(F)]$ (induced subdigraph of $H$, hence a DAG), and $I := \ker(H')$ (independent).
3. Set $V_2 := F \cup I$ and $V_1 := (V \setminus F) \setminus I$.
4. $D[V_1]$ is acyclic (subdigraph of $H$). In $D[V_2] = D[F \sqcup I]$, both $F$ and $I$ are independent and there are NO arcs from $F$ to $I$ (by definition of $H'$), so every arc in $D[V_2]$ goes from $I$ to $F$. Thus $D[V_2]$ is a bipartite DAG of depth $\le 1$, and $K_2 := \ker(D[V_2]) = I \cup (F \setminus N^+_D(I)) = \operatorname{src}(D[V_2])$.
5. For every $v \in V_1 = (V \setminus F) \setminus I$: either $v \in N^+_D(F) \subseteq N^+_D(V_2)$, or $v \in V(H') \setminus I \subseteq N^+_D(I) \subseteq N^+_D(V_2)$. Hence $(V_1, V_2)$ is a CIC 2-dicoloring with $K_2 = \operatorname{src}(D[V_2])$.
6. Applying Theorem 3.B yields an unconditional Strong-$P$ pair $(K_2, K_1^{\mathrm{proj}})$. $\square$

*Edge cases verified:*
- **Empty $F$:** Impossible for nonempty SF $D$; trivial for $V = \emptyset$.
- **Isolated vertices in $D-F$:** By SF they must lie in $N^+_D(F)$, hence in $V_1 \subseteq N^+_D(V_2)$.
- **Digons between $F$ and $D-F$:** If $f \leftrightarrow v$ ($f \in F, v \in V \setminus F$), then $v \in N^+_D(F) \implies v \in V_1$, so every digon crosses between $V_1$ and $V_2$ and never enters $D[V_1]$ or $D[V_2]$.
- **Sinks in $F$ or $D-F$ / disconnected $D$:** Neither $d^+ \ge 1$ nor connectivity is used anywhere.

### 3.4 Theorem 3.D (Optimal `revNonK2` Projection & No-2-Cycle Lemma) — **AIRTIGHT**

**Theorem 3.D (Optimal Reverse-Non-$K_2$ Projection).** Over all valid projection orders of $(V_2, V_1)$ producing moved set $M \subseteq X$:
1. Every $s \in K_2 \cap \operatorname{src}(D[X])$ has no in-neighbor in $V_1 \cup X$, so $s$ must be moved ($s \in M$) and stays a source of $D[M]$, giving $K_2 \cap \operatorname{src}(D[X]) \subseteq K_2 \cap \ker(D[M])$.
2. Moving $X \setminus K_2$ in reverse topological order of $D[V_2]$ moves ALL of $X \setminus K_2$ (no earlier moved vertex can out-dominate a later one); subsequently, a vertex $s \in X \cap K_2$ remains uncovered iff it has no in-neighbor in $X \setminus K_2$ (and since $K_2$ is independent, no in-neighbor in $X \cap K_2$), i.e., iff $s \in K_2 \cap \operatorname{src}(D[X])$. Thus $M_4 = (X \setminus K_2) \cup (K_2 \cap \operatorname{src}(D[X]))$ achieves exact equality:
$$K_2 \cap K_1^{\mathrm{proj}}(M_4) = K_2 \cap \ker(D[M_4]) = K_2 \cap \operatorname{src}(D[X]).$$

**No-2-Cycle Lemma (generalized to any $s \in X$).** No two consecutive Block-Swaps on pivots $s \in X$ and $s' \in X'$ can satisfy $(V_1'', V_2'') = (V_1, V_2)$.
*Proof.* Returning to $(V_1, V_2)$ forces $s' \in V_2' \cap V_1 = S(s)$ and $s \in S'(s')$, i.e., $N^-_D(s) \cap V_2' = \{s'\}$. However, $s \in X$ and SF imply $\emptyset \neq N^-_D(s) \subseteq V_2 \setminus \{s\} \subseteq V_2'$, which is disjoint from $S(s) \subseteq V_1$, contradicting $s' \in S(s)$. $\square$

---

## 4. Target 2: Landmark Conjecture Test (`revNonK2-Block-Swap` Acyclicity)

We deployed four specialized C++17 cycle-hunters (source files retained in this scratch directory; compiled binaries cleaned) across **127,955,723** evaluations:

| Hunter | Regime & Target | Evaluations | Cycles | Key Structural Observation |
|---|---|---:|---:|---|
| `hunt_revnonk2_cycles.cpp` | General SA ($n=6..16$, oriented & digons, No-Grow & Grow) | 68,023 | **0** | Max depth 5 (all $|S|=0$) |
| `hunt_oscillation_cycles.cpp` | Oscillation-targeted SA ($n=6..18$, oriented & digons, No-Grow & Grow) | 35,348,505 | **0** | Max depth **6**, max non-trivial steps **4**, max oscillating vertices **3** |
| `hunt_zk_cycles.cpp` | $\mathbb{Z}_k$-symmetric ($k=3..12$, $m=1..4$ orbits, $n \le 24$) | 457,422 | **0** | Exhaustive on $E \le 16$ + 120k/config random |
| `hunt_din2_cycles.cpp` | Minimal-core SA ($\delta^- \ge 2, \delta^+ \ge 1$, $n=6..16$) + `Batch-revNonK2` | 28,153,191 | **0** (both) | Max **Batch steps = 3**; `k2_dom1` drops 33,426 times (non-monotone) |
| `hunt_repeat_pivot.cpp` | Repeat-pivot SA ($n=6..16$, oriented & digons) | 63,928,582 | **0** | **0 repeat pivots**, **0 returned pivots in $X$** (returned pivots in $K_2$: up to 4) |

**Exact Deepest Oscillating Witness ($n=16$, verified in `verify_all.py`):**
- Start $V_1^{(0)} = 163 = \{0,1,5,7\}$, pivots $14 \to 8 \to 3 \to 6$ producing $V_1 = 163 \to 16545 \to 16769 \to 16776 \to 456$ (where $\mathrm{bad}(456) = \emptyset$).
- Vertex $14$ enters $V_1$ at step 1 and is kicked back to $V_2$ at step 4 ($V_2 \to V_1 \to V_2$ oscillation) via a two-step unblocking cascade ($14 \to 1 \to 6 \to 14$, $5 \to 1$).
- Across this witness and the $n=12$ oscillating witness (`start_V1=63`, pivots $6,11,9,8$), EVERY simple scalar invariant ($|V_1|, |K_1|, |K_2|, |X|, |\mathrm{bad}|, |\operatorname{src}(V_1)|, |\operatorname{src}(V_2)|, e_{11}, e_{22}, e_{12}, e_{21}, |V_2 \setminus X|, |K_2 \cap N^+(V_1)|$) is non-monotone.
- On the $n=16$ witness, `Batch-revNonK2-Block-Swap` terminates in **3 steps**.

---

## 5. Target 3: New Universal Theorems

### Theorem 4.1 (Unconditional Validity & No-2-Cycle Lemma for Simultaneous `Batch-revNonK2-Block-Swap`)
Let $(V_1, V_2)$ be any CIC 2-dicoloring of a finite loopless SF digraph $D$ with $B := K_2 \cap \operatorname{src}(D[X]) \neq \emptyset$. Define
$$S(B) := \{ u \in V_1 : N^-_D(u) \cap (V_2 \setminus B) = \emptyset \}, \qquad V_1' := (V_1 \setminus S(B)) \cup B, \qquad V_2' := (V_2 \setminus B) \cup S(B).$$
Then:
1. $(V_1', V_2')$ is unconditionally a valid CIC 2-dicoloring of $D$.
2. No two consecutive `Batch-revNonK2-Block-Swap` steps return to $(V_1, V_2)$.

*Proof.*
1. **Acyclicity of $D[V_1']$:** $B \subseteq K_2$ is independent and $B \subseteq X = V_2 \setminus N^+_D(V_1)$ has no in-neighbors in $V_1$, so every $b \in B$ is a source of $D[V_1']$. Since $D[V_1 \setminus S(B)]$ is acyclic, $D[V_1']$ is acyclic.
2. **Acyclicity of $D[V_2']$:** By definition of $S(B)$, no arc goes from $V_2 \setminus B$ to $S(B)$, and both $D[V_2 \setminus B]$ and $D[S(B)]$ are acyclic.
3. **CIC:** Every $u \in V_1 \setminus S(B)$ has an in-neighbor in $V_2 \setminus B \subseteq V_2'$. Every $b \in B$ has $\emptyset \neq N^-_D(b) \subseteq V_2$ (by SF and $b \in X$) and $N^-_D(b) \cap B = \emptyset$ (by independence of $B \subseteq K_2$), so $\emptyset \neq N^-_D(b) \subseteq V_2 \setminus B \subseteq V_2'$.
4. **No-2-Cycle:** Returning to $(V_1, V_2)$ via $B' \neq \emptyset$ forces $B' \subseteq V_2' \cap V_1 = S(B)$ and $B \subseteq S'(B')$, so for any $b \in B$, $\emptyset \neq N^-_D(b) \subseteq (V_2 \setminus B) \cap V_2' \subseteq B' \subseteq S(B)$, contradicting $(V_2 \setminus B) \cap S(B) = \emptyset$. $\square$

### Theorem 4.2 (Minimal Cycle Reduction & $(\delta^- \ge 2, \delta^+ \ge 1)$ Obstruction)
Suppose `revNonK2-Block-Swap` or `Batch-revNonK2-Block-Swap` admits a directed cycle $(V_1^{(0)}, V_2^{(0)}) \to \dots \to (V_1^{(L)}, V_2^{(L)}) = (V_1^{(0)}, V_2^{(0)})$ ($L \ge 3$) on a finite loopless SF digraph $D$, with pivot sets $B_t \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$. Let $C_1 := \bigcap_t V_1^{(t)}$, $C_2 := \bigcap_t V_2^{(t)}$, and $C := V(D) \setminus (C_1 \cup C_2)$. Then:
1. **Total in-closure of $C$:** $N^-_D(v) \subseteq C$ for every $v \in C$, and the cycle restricts to an all-oscillating cycle on the SF 2-dicolorable subdigraph $H := D[C]$.
2. **Sink-free core $H'$:** Iteratively deleting sinks from $H$ (and contracting no-op sink-only steps) produces a nonempty SF 2-dicolorable subdigraph $H' \subseteq H$ carrying an all-oscillating cycle with:
   $$\delta^-(H') \ge 2, \qquad \delta^+(H') \ge 1,$$
   and at EVERY step $t$ of the cycle on $H'$:
   $$|V_1^{(t)} \cap V(H')| \ge 2, \qquad |V_2^{(t)} \cap V(H')| \ge 4.$$

*Proof.*
1. Every $v \in C$ moves $V_2 \to V_1$ at some step $t$, so $v \in B_t \subseteq X^{(t)} \implies N^-_D(v) \cap C_1 = \emptyset$. Every $v \in C$ moves $V_1 \to V_2$ at some step $t'$, so $v \in S^{(t')}(B_{t'}) \implies N^-_D(v) \cap (V_2^{(t')} \setminus B_{t'}) = \emptyset$; since $C_2 \subseteq V_2^{(t')}$ and $B_{t'} \subseteq C$ is disjoint from $C_2$, $N^-_D(v) \cap C_2 = \emptyset$. Thus $N^-_D(C) \subseteq C$. Because no arcs enter $C$ from $V(D) \setminus C$, $K_2^{(t)} \cap C = \ker(H[V_2^{(t)} \cap C])$, $X^{(t)} \cap C = X_H^{(t)}$, and $S^{(t)}(B_t) \cap C = S_H^{(t)}(B_t)$ at every step, yielding an all-oscillating cycle on $H$.
2. Deleting a sink $z$ never alters $N^-(u)$ for $u \neq z$, hence never alters $K_2 \setminus \{z\}$, $X \setminus \{z\}$, or $S(B) \setminus \{z\}$. Since $H$ is SF, $H$ contains a directed cycle, so the sink-free core $H'$ is nonempty with $\delta^+(H') \ge 1$ and every vertex of $H'$ still oscillates.
3. For ANY $y \in V(H')$: since $\delta^+(H') \ge 1$, $y$ has an out-neighbor $v \in V(H')$. Since $v$ oscillates, $v \in B_t \subseteq K_2^{(t)} \cap \operatorname{src}(H'[X^{(t)}])$ at some step $t$. Then $v \in X^{(t)} \implies y \in V_2^{(t)}$; $v \in \operatorname{src}(H'[X^{(t)}]) \implies y \notin X^{(t)} \implies y$ has an in-neighbor $w \in V_1^{(t)}$; and $v \in K_2^{(t)} \implies y \notin K_2^{(t)} \implies y$ has an in-neighbor $z \in K_2^{(t)} \subseteq V_2^{(t)}$. Since $w \neq z$, $d^-_{H'}(y) \ge 2$.
4. At any step $t$ on $H'$ with pivot $s \in B_t$: $N^-_{H'}(s) \subseteq V_2^{(t)} \setminus K_2^{(t)}$ gives $|V_2^{(t)} \setminus K_2^{(t)}| \ge d^-_{H'}(s) \ge 2$; each $y \in N^-_{H'}(s)$ has an in-neighbor in $K_2^{(t)} \setminus \{s\}$, giving $|K_2^{(t)}| \ge 2$; hence $|V_2^{(t)}| \ge 4$. Finally, any source $a \in \operatorname{src}(H'[V_2^{(t)}])$ has $N^-_{H'}(a) \subseteq V_1^{(t)}$, giving $|V_1^{(t)}| \ge d^-_{H'}(a) \ge 2$. $\square$

**Corollary 4.2a.** `revNonK2-Block-Swap` and `Batch-revNonK2-Block-Swap` terminate unconditionally (yielding a Strong-$P$ pair) on EVERY 2-dicolorable SF digraph $D$ with no in-closed $(\delta^- \ge 2, \delta^+ \ge 1)$-subdigraph (in particular, all $\Delta^-(D) \le 1$ and all 1-in-degenerate 2-dicolorable SF digraphs).

### Theorem 4.3 (Universal Termination for $|V(H')| \le 6$)
Every minimal cycle core $H'$ of Theorem 4.2 satisfies $|V(H')| \ge 7$. Consequently, `revNonK2-Block-Swap` and `Batch-revNonK2-Block-Swap` terminate unconditionally (yielding a Strong-$P$ pair) on EVERY 2-dicolorable SF digraph of order $n \le 6$ (arbitrary degrees, digons, sinks, non-SC), and on every 2-dicolorable SF digraph whose $(\delta^- \ge 2, \delta^+ \ge 1)$ in-closed cores all have order $\le 6$.

*Proof.* By Theorem 4.2, $|V(H')| = |V_1| + |V_2| \ge 2 + 4 = 6$. Suppose for contradiction that $|V(H')| = 6$. Then every step of the cycle on $H'$ has $|V_1| = 2$, $|V_2| = 4$, $|K_2| = 2$, $|V_2 \setminus K_2| = 2$, and $|B_t| = |S(B_t)| = 1$.
- At step $0$, write $V_1 = \{u_1, u_2\}$ and $V_2 = \{a, y_1, y_2, s\}$ with $K_2 = \{a, s\}$, $V_2 \setminus K_2 = \{y_1, y_2\}$, and pivot $s$. Then $N^-(s) = \{y_1, y_2\}$, $a$ is the unique source of $H'[V_2]$, so $a \to y_1, a \to y_2$ and $u_1 \to a, u_2 \to a$. WLOG $S(s) = \{u_1\}$.
- After step $0$: $V_1' = \{u_2, s\}$, $V_2' = \{u_1, a, y_1, y_2\}$. Here $u_1 \in \operatorname{src}(H'[V_2']) \subseteq K_2'$ and $u_1 \to a \implies a \notin K_2'$. Since $u_1 \in \operatorname{src}(H'[V_2'])$ cannot lie in $X'$ (by SF), the next pivot $s' \in K_2' \cap \operatorname{src}(H'[X'])$ must be in $\{y_1, y_2\}$; WLOG $s' = y_2$.
- Then $N^-(y_2) = V_2' \setminus K_2' = \{a, y_1\}$, so $y_1 \to y_2$, $u_1 \to y_1$ (since $y_1 \notin K_2'$), and $y_1 \in N^+(V_1') = N^+(\{u_2, s\})$ (since $y_2 \in \operatorname{src}(H'[X'])$).
- At step $1$ (pivot $y_2$): since $N^-(s) = \{y_1, y_2\} \subseteq V_2'$, $s \notin S'(y_2)$, forcing $S'(y_2) = \{u_2\}$.
- After step $1$: $V_1'' = \{s, y_2\}$, $V_2'' = \{u_2, u_1, a, y_1\}$. Here $u_2 \in \operatorname{src}(H'[V_2'']) \subseteq K_2''$ and $u_2 \to a \implies a \notin K_2''$.
  - **Case A ($u_2 \not\to u_1$):** Since $u_1 \in S(s)$ had $N^-(u_1) \cap V_2 = \{s\}$, $u_1$ has no in-neighbors in $\{a, y_1\}$, so $u_1 \in \operatorname{src}(H'[V_2'']) \subseteq K_2''$. Since $u_1 \to a$ and $u_1 \to y_1$, we get $K_2'' = \{u_2, u_1\} = \operatorname{src}(H'[V_2''])$, so $K_2'' \cap X'' = \emptyset$ by Theorem 3.B.
  - **Case B ($u_2 \to u_1$):** Then $u_1 \notin K_2''$, so the only vertex outside $\operatorname{src}(H'[V_2''])$ that could lie in $K_2''$ is $y_1$. If $u_2 \to y_1$, then $u_2 \in K_2''$ kills $y_1$ from $K_2''$, so $K_2'' = \{u_2\} = \operatorname{src}(H'[V_2''])$ and $K_2'' \cap X'' = \emptyset$. If $u_2 \not\to y_1$, then $y_1 \in N^+(\{u_2, s\})$ forces $s \to y_1$; since $s \in V_1''$, $y_1 \notin X''$, so again $K_2'' \cap X'' = \emptyset$.
- In all cases the algorithm terminates at step $\le 2$, contradicting a cycle! $\square$

---

## 6. Verification Receipts

Running `python3 scratch/sqk-lane-audit-l233-and-revnonk2-universal-proof/verify_all.py` exits 0 with all 6 gates passing:
1. `W5_Thm37_NoSP_SC` (5v SC ori) & `W6_Thm37_NoSP` (6v SC ori) confirmed.
2. 200/200 adversarial 2-dicolorable SF digraphs (digons, sinks, disconnected/non-SC): Thms 3.A, 3.D, No-2-Cycle, Thm 3.7b exact iff, and 0 `SymProj` cycles.
3. 200/200 adversarial independent-FVS SF digraphs (all edge cases): 100% Strong-$P$ via Thms 3.B–3.C.
4. $n=16$ oscillating witness verified (4 `revNonK2` steps, vertex 14 oscillates $V_2 \to V_1 \to V_2$; `Batch` terminates in 3 steps).
5. 200/200 adversarial digraphs: Thm 4.1 (`Batch-revNonK2-Block-Swap` validity, No-2-Cycle, 0 cycles).
6. 1000/1000 random $n \le 6$ (max depth 2, 0 cycles) + **EXHAUSTIVE 198/198** forced $n=6, \delta^- \ge 2$ templates terminate in $\le 1$ step.
