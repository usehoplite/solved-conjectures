# SQK Lane 233: Independent Audit of Lane 232, Block-Swap / Extremal Stress Tests, and Universal Strong-$P$ Theorems for 2-Dicolorable Digraphs

## Executive Summary

1. **Independent Audit of Lane 232 (`sc_23dd9ccaab2b5ecab708d3018e254ac4afadf179f2b5e903670181bd02cfd1a7`):**
   - **Cross-In-Cover Projection Lemma:** **AIRTIGHT** (all edge cases: digons, sinks, disconnected/non-SC digraphs).
   - **Theorem 3.6 (Block-Swap Validity & Source-Promotion):** **AIRTIGHT** — and holds unconditionally for *every* $s \in X := V_2 \setminus N^+_D(V_1)$ (not only $s \in U = V_2 \setminus N^+_{\le 2}[K_1]$).
   - **Theorem 3.7 (Disjoint-$K_2$ Strong-$P$ Criterion):** **SHARP DEFECT CAUGHT & REPAIRED.** Under $K_2 \setminus \{s\} \subseteq N^+_D(\operatorname{src}(D[S(s)]))$, $(K_2, K_2')$ is ALWAYS a **Disjoint-QK pair** (still implying SQK), **but it does NOT unconditionally satisfy Strong-$P$** because vertices in $V_1 \setminus S(s)$ can be missed by $N^+_D[K_2] \cup N^+_D[K_2']$. We exhibit a minimal **6-vertex oriented** counterexample `W6_Thm37_NoSP` (7 arcs) and find **24/355 (6.8%)** random triggers failing Strong-$P$. We prove the exact repaired split **Theorems 3.7a & 3.7b**: Disjoint-QK holds unconditionally, and Strong-$P$ holds **if and only if** $V_1 \setminus S(s) \subseteq N^+_D(K_2 \cup K_2')$.
   - **Exact `Grow + Block-Swap` Cycle Witnesses:** We independently construct a **new $n=8$ witness** (14 arcs, 1 digon, period 4, unique singleton $U$ rotating $5 \to 4 \to 3 \to 0 \to 5$, smaller than Lane 232's $n=12$) where Disjoint-$K_2$ yields a Disjoint-QK pair but **fails Strong-$P$ at every step**, while both Side-Swap and Symmetric Projection close it at step 0 with Strong-$P$. We also verify an **oriented $n=12$ witness** (18 arcs).

2. **Stress Tests & Extremal 2-Dicolorings (Target 2):**
   - **Q2A (`Grow + Block-Swap + Disjoint-K2 + Side-Swap`):** **0 failures** across 36,000 random 2-dicolorable SF digraphs ($n=6\dots 16$) + 126,000 adversarial SA evaluations ($n=8\dots 14$).
   - **Q2B (Extremal 2-Dicolorings):** Refuted both naive extremal conjectures via exact oriented $n=6$ witnesses: globally maximizing $|V_1|$ does **not** force $U=\emptyset$ (`W6_MaxV1_AllU`; 41/1,440 random graphs have *all* max-$|V_1|$ CICs with $U \neq \emptyset$), and globally minimizing $|K_2|$ does **not** force $U=\emptyset$ (`W6_MinK2_AllU`; 106/1,440 have *all* min-$|K_2|$ CICs with $U \neq \emptyset$). Meanwhile, **0/1,440** had $\min |U| > 0$, **0/1,440** failed Symmetric Projection across all CICs, and **0/1,050 (+ 0 SA)** failed $K_2 \subseteq N^+_D(V_1)$ across all CICs.
   - **Q2C (Symmetric Projection & `SymProj-Block-Swap`):** Across 21,678 random digraphs ($n=6\dots 16$), 200,000+ SA evaluations, and 2,976 exhaustive all-CIC-start nondeterministic transition graphs ($n=6\dots 12$), `SymProj-Block-Swap` had **0 cycles** (max DAG depth 4 without Grow, max 2 steps with Grow). We prove **no 2-cycle can exist** in `SymProj-Block-Swap`.

3. **New Universal Strong-$P$ Theorems (Target 3):**
   - **Theorem 3.A (Symmetric Projection Strong-$P$ Theorem):** Unlike Block-Swap's $(K_2, K_2')$, Symmetric Projection's $(K_2, K_1^{\mathrm{proj}})$ **unconditionally satisfies joint 1-step domination** $N^+_D[K_2] \cup N^+_D[K_1^{\mathrm{proj}}] = V(D)$, and is a Strong-$P$ pair iff $K_2 \cap \ker(D[M]) = \emptyset$ (for topological-order projection, iff $K_2 \cap \ker(D[X]) = \emptyset$).
   - **Theorem 3.B (Source-Kernel-FVS Strong-$P$ Theorem):** Any SF digraph admitting a cross-in-covered 2-dicoloring $(V_1, V_2)$ with $K_2 \subseteq N^+_D(V_1)$ — in particular whenever $K_2 = \operatorname{src}(D[V_2])$ (e.g., $\mathrm{height}(D[V_2]) \le 1$ or $D[V_2]$ semicomplete) — has an unconditional Strong-$P$ pair $(K_2, K_1^{\mathrm{proj}})$.
   - **Theorem 3.C (Independent-FVS / $(1,\infty)$-Dicolorable Universal Strong-$P$ Theorem):** **Every** finite loopless source-free digraph $D$ (arbitrary degrees, arbitrary digons, sinks and non-SC allowed) admitting an **independent feedback vertex set** $F$ ($F$ independent, $D-F$ acyclic) has an **unconditional Strong-$P$ pair** $(K_2, K_1^{\mathrm{proj}})$ via a 10-line zero-induction constructive proof.
   - **Theorem 3.D (Optimal Reverse-Non-$K_2$ Projection Theorem):** Moving $X \setminus K_2$ in reverse topological order of $D[V_2]$ before $X \cap K_2$ gives $K_2 \cap K_1^{\mathrm{proj}}(M_4) = K_2 \cap \operatorname{src}(D[X])$, which is **provably optimal over all valid projection orders** of $(V_2, V_1)$: a projection-order Strong-$P$ pair $(K_2, K_1^{\mathrm{proj}})$ exists **if and only if** $K_2 \cap \operatorname{src}(D[X]) = \emptyset$. Empirically, `revNonK2` strictly dominates topological projection (1,575 saves, 0 losses on 36,000 digraphs).

---

## Notation & Definitions

Let $D = (V, A)$ be a finite loopless digraph with $n = |V|$.
- $D$ is **source-free (SF)** if $\delta^-(D) \ge 1$ ($N^-_D(v) \neq \emptyset$ for all $v \in V$).
- For $S \subseteq V$, $N^+_D[S] = S \cup N^+_D(S)$ and $N^+_{\le 2}[S] = N^+_D[N^+_D[S]]$.
- An independent set $K \subseteq V$ is a **kernel** of $D$ if $N^+_D[K] = V$, and a **quasi-kernel (QK)** of $D$ if $N^+_{\le 2}[K] = V$. Every finite DAG $H$ has a unique kernel $\ker(H)$ obtained greedily by repeatedly taking $\operatorname{src}(H)$ and deleting $N^+_H[\operatorname{src}(H)]$.
- A pair $(Q_1, Q_2)$ is a **Disjoint-QK pair** if $Q_1, Q_2$ are QKs with $Q_1 \cap Q_2 = \emptyset$ (implying SQK: $\min(|Q_1|, |Q_2|) \le \lfloor n/2 \rfloor$). It is a **Strong-$P$ pair** if additionally $N^+_D[Q_1] \cup N^+_D[Q_2] = V$.
- A **2-dicoloring** $(V_1, V_2)$ is a partition $V = V_1 \sqcup V_2$ with both $D[V_1]$ and $D[V_2]$ acyclic. It is **cross-in-covered (CIC)** if $V_1 \subseteq N^+_D(V_2)$.
- For a CIC 2-dicoloring $(V_1, V_2)$, write $K_1 = \ker(D[V_1])$, $K_2 = \ker(D[V_2])$, $X = V_2 \setminus N^+_D(V_1)$, and $U = V_2 \setminus N^+_{\le 2}[K_1]$. Note $K_2$ is always a QK of $D$ (since $V_2 \subseteq N^+_D[K_2]$ and $V_1 \subseteq N^+_D(V_2) \subseteq N^+_{\le 2}[K_2]$), and $U \subseteq X$ (since $V_1 \subseteq N^+_D[K_1] \implies N^+_D(V_1) \subseteq N^+_{\le 2}[K_1]$).

---

## Target 1: Independent Audit of Lane 232 (`sc_23dd9ccaab2b5ecab708d3018e254ac4afadf179f2b5e903670181bd02cfd1a7`)

### 1.1 Cross-In-Cover Projection Lemma — Verdict: AIRTIGHT

**Lemma (Cross-In-Cover Projection).** Let $D$ be a finite loopless source-free digraph and $(V_1, V_2)$ any 2-dicoloring of $D$. Repeatedly moving any vertex $v \in V_1$ with $N^-_D(v) \cap V_2 = \emptyset$ from $V_1$ to $V_2$ terminates in at most $|V_1|$ steps at a cross-in-covered 2-dicoloring $(V_1', V_2')$ with $V_2' \neq \emptyset$.

**Proof.**
1. *Acyclicity of $V_1$:* Removing $v$ leaves an induced sub-DAG of $D[V_1]$.
2. *Acyclicity of $V_2$:* Because $N^-_D(v) \cap V_2 = \emptyset$, $v$ is a source of $D[V_2 \cup \{v\}]$. A source cannot lie on any directed cycle, so $D[V_2 \cup \{v\}]$ remains acyclic.
3. *Termination & cross-in-cover:* $|V_1|$ strictly decreases by $1$ per move, so the process terminates when no $v \in V_1'$ has $N^-_D(v) \cap V_2' = \emptyset$, i.e., $V_1' \subseteq N^+_D(V_2')$.
4. *Non-emptiness of $V_2'$:* Because $D$ is finite and source-free, walking backwards from any vertex produces a directed cycle. Since $D[V_1]$ is acyclic, $V_1 \neq V$, so $V_2 \neq \emptyset$, and $V_2' \supseteq V_2 \neq \emptyset$.
5. *Edge cases:* Digons (endpoints lie in opposite parts, so neither loses its cross-in-neighbor), sinks ($\delta^- \ge 1$ still holds), and disconnected/non-SC digraphs (every component is source-free and hence intersects $V_2'$) are all handled unconditionally. $\square$

### 1.2 Theorem 3.6 (Block-Swap Validity & Source-Promotion) — Verdict: AIRTIGHT (and sharpened to all $s \in X$)

**Theorem 3.6 (Sharpened).** Let $(V_1, V_2)$ be a CIC 2-dicoloring of a source-free digraph $D$, and let $s \in X = V_2 \setminus N^+_D(V_1)$ (in particular, any $s \in U \subseteq X$). Set $S(s) = \{v \in V_1 : N^-_D(v) \cap V_2 = \{s\}\}$ and
$$V_1' = (V_1 \setminus S(s)) \cup \{s\}, \qquad V_2' = (V_2 \setminus \{s\}) \cup S(s).$$
Then $(V_1', V_2')$ is a CIC 2-dicoloring of $D$, $s \in \operatorname{src}(D[V_1']) \subseteq K_1'$, and $\operatorname{src}(D[S(s)]) \subseteq \operatorname{src}(D[V_2']) \subseteq K_2'$.

**Proof.**
1. *Acyclicity of $V_1'$ and $s \in \operatorname{src}(D[V_1'])$:* Since $s \in X$, $N^-_D(s) \cap V_1 = \emptyset$, so $N^-_D(s) \cap (V_1 \setminus S(s)) = \emptyset$. Thus $s$ is a source of $D[V_1']$, preserving acyclicity of $D[V_1 \setminus S(s)]$ and forcing $s \in \operatorname{src}(D[V_1']) \subseteq K_1'$.
2. *Acyclicity of $V_2'$ and $\operatorname{src}(D[S(s)]) \subseteq \operatorname{src}(D[V_2'])$:* By definition of $S(s)$, no vertex of $S(s)$ has an in-neighbor in $V_2 \setminus \{s\}$, so there are no arcs from $V_2 \setminus \{s\}$ to $S(s)$. Any directed cycle in $D[V_2']$ would lie entirely in $D[V_2 \setminus \{s\}]$ or $D[S(s)]$, both acyclic. Moreover, every source of $D[S(s)]$ has no in-neighbors in $S(s)$ or in $V_2 \setminus \{s\}$, hence lies in $\operatorname{src}(D[V_2']) \subseteq K_2'$.
3. *Cross-in-cover $V_1' \subseteq N^+_D(V_2')$:* Every $v \in V_1 \setminus S(s)$ had $N^-_D(v) \cap V_2 \neq \emptyset$ and $\neq \{s\}$, so $N^-_D(v) \cap (V_2 \setminus \{s\}) \neq \emptyset$. For $v = s$, source-freeness gives $N^-_D(s) \neq \emptyset$, and $s \in X$ gives $N^-_D(s) \subseteq V_2 \setminus \{s\} \subseteq V_2'$. $\square$

### 1.3 Theorem 3.7 (Disjoint-$K_2$ Criterion) — Verdict: SHARP DEFECT CAUGHT & REPAIRED

Lane 232 stated that whenever $K_2 \setminus \{s\} \subseteq N^+_D(\operatorname{src}(D[S(s)]))$, $(K_2, K_2')$ is an unconditional **Strong-$P$ pair**. This is **false** for Axiom 4 ($N^+_D[K_2] \cup N^+_D[K_2'] = V(D)$).

**Minimal Counterexample (`W6_Thm37_NoSP`, $n=6$, oriented, 7 arcs):**
- Vertices $V = \{0,1,2,3,4,5\}$, arcs:
  `[(0,1), (1,2), (0,3), (1,3), (2,4), (4,0), (3,5)]`.
- Source-free, oriented, 2-dicolorable with CIC 2-dicoloring $V_1 = \{4, 5\}$, $V_2 = \{0, 1, 2, 3\}$.
- $K_2 = \{0, 2\}$, $K_1 = \{4, 5\}$, $U = \{2\}$ (since $2$ is at distance 3 from $\{4, 5\}$).
- Take $s = 2 \in U \cap K_2$. Then $S(2) = \{4\}$, $\operatorname{src}(D[S(2)]) = \{4\}$, and $4 \to 0$ covers $K_2 \setminus \{2\} = \{0\}$.
- Block-Swap gives $V_1' = \{2, 5\}$, $V_2' = \{0, 1, 3, 4\}$, $K_2' = \{1, 4\}$.
- $K_2 = \{0, 2\}$ and $K_2' = \{1, 4\}$ are **disjoint independent QKs**, **but** $N^+_D[K_2] = \{0,1,2,3,4\}$ and $N^+_D[K_2'] = \{0,1,2,3,4\}$, so **vertex $5 \in V_1 \setminus S(2)$ is missed** by $N^+_D[K_2] \cup N^+_D[K_2']$!
- Across 13,700 random 2-dicolorable SF digraphs, **24/355 (6.8%)** triggers of Theorem 3.7 fail Strong-$P$.

**Repaired Theorem 3.7a (Unconditional Disjoint-QK Criterion).** Under $K_2 \setminus \{s\} \subseteq N^+_D(\operatorname{src}(D[S(s)]))$, $(K_2, K_2')$ is unconditionally a **Disjoint-QK pair** (hence proves SQK: $\min(|K_2|, |K_2'|) \le \lfloor n/2 \rfloor$).

*Proof.* Both $K_2, K_2'$ are independent QKs (from CIC 2-dicolorings $(V_1, V_2)$ and $(V_1', V_2')$). Since $s \notin V_2'$, $s \notin K_2'$. Every $u \in K_2 \setminus \{s\}$ lies in $N^+_D(\operatorname{src}(D[S(s)])) \subseteq N^+_D(K_2')$ (by Thm 3.6); since $K_2'$ is independent, $u \notin K_2'$. Hence $K_2 \cap K_2' = \emptyset$. $\square$

**Repaired Theorem 3.7b (Exact Strong-$P$ Criterion).** Under $K_2 \setminus \{s\} \subseteq N^+_D(\operatorname{src}(D[S(s)]))$, $(K_2, K_2')$ is a **Strong-$P$ pair** if and only if $V_1 \setminus S(s) \subseteq N^+_D(K_2 \cup K_2')$.

*Proof.* Since $V_2 \subseteq N^+_D[K_2]$ and $S(s) \subseteq V_2' \subseteq N^+_D[K_2']$, we have $V_2 \cup S(s) \subseteq N^+_D[K_2] \cup N^+_D[K_2']$ automatically. A vertex $v \in V_1 \setminus S(s)$ lies outside $V_2 \cup V_2' \supseteq K_2 \cup K_2'$, so $v \in N^+_D[K_2] \cup N^+_D[K_2'] \iff v \in N^+_D(K_2 \cup K_2')$. $\square$

### 1.4 Exact `Grow + Block-Swap` Cycle Witnesses

| Witness | $n$ | Arcs | Oriented? | Period | Cycle of $U$ | Disj-$K_2$ (DQK / SP) | Side-Swap / SymProj |
|---|---:|---:|---|---:|---|---|---|
| `W8_GrowBS_Cyc` (new) | 8 | 14 | No (1 digon `(1,7),(7,1)`) | 4 | `{5}->{4}->{3}->{0}->{5}` | DQK=True, **SP=False** at all 4 steps | Both close at step 0 (Strong-$P$) |
| `W12_GrowBS_Cyc` (ori) | 12 | 18 | Yes | 4 | Period-4 cycle | Closed along cycle | Closed at step 0 (Strong-$P$) |

- `W8_GrowBS_Cyc` arcs: `[(0,2),(0,3),(0,7),(1,6),(1,7),(3,4),(3,6),(3,7),(4,2),(4,5),(4,7),(5,0),(5,6),(7,1)]`, start $V_1 = \{0,1,2,6\}$.
- `W12_GrowBS_Cyc` arcs: `[(0,2),(0,3),(0,7),(0,9),(1,2),(1,6),(3,6),(7,1),(7,8),(8,4),(8,10),(9,3),(9,6),(9,11),(10,0),(10,5),(11,3),(11,6)]`, start $V_1 = \{0\}$.

---

## Target 2: Stress-Test & Extremal 2-Dicolorings

| Experiment | Scope | Tested | Result |
|---|---|---:|---|
| Q2A Random `Grow+BS+DisjK2+SideSwap` | $n=6\dots 16$, arbitrary degree | 36,000 | 3 Grow+BS cycles; **0** Q2A failures (DQK, SP, or SymProj) |
| Q2A Adversarial SA | $n=8\dots 14$ | 126,000 evals | 1 Grow+BS cycle ($n=8$); **0** Q2A failures |
| Q2B Extremal max-$|V_1|$ | $n=6\dots 10$, all CICs | 1,440 | 470 some $U\neq\emptyset$; **41** ALL max-$|V_1|$ have $U\neq\emptyset$ (`W6_MaxV1_AllU`) |
| Q2B Extremal min-$|K_2|$ | $n=6\dots 10$, all CICs | 1,440 | 724 some $U\neq\emptyset$; **106** ALL min-$|K_2|$ have $U\neq\emptyset$ (`W6_MinK2_AllU`) |
| Q2B $\min |U| > 0$ (all CICs fail $U=\emptyset$) | $n=6\dots 10$, all CICs | 1,440 | **0** |
| Q2B All CICs fail $K_2 \subseteq N^+_D(V_1)$ | $n=6\dots 9$ random + SA | 1,050 + SA | **0** |
| Q2C `SymProj` single-shot comparison | $n=6\dots 16$ random | 36,000 | `topo` fails 8,229; `revNonK2` fails 6,654 (**1,575 saves, 0 losses**) |
| Q2C `SymProj-Block-Swap` (noGrow / withGrow) | $n=6\dots 16$ random + SA + all-CIC nondet ($n=6\dots 12$) | 21,678 + 200k SA + 2,976 nondet | **0 cycles** (max DAG depth 4 noGrow, 2 withGrow) |
| Q2C `revNonK2-Block-Swap` (step on $K_2 \cap \operatorname{src}(D[X])$) | $n=6\dots 16$ random | 5,000 | **0 cycles** (max steps 3) |

- **Exact $n=6$ oriented witness `W6_MaxV1_AllU`** (every globally max-$|V_1|$ CIC has $U \neq \emptyset$): `[(0,1),(0,2),(0,4),(1,2),(2,3),(3,0),(3,5),(4,2),(5,2)]`.
- **Exact $n=6$ oriented witness `W6_MinK2_AllU`** (every globally min-$|K_2|$ CIC has $U \neq \emptyset$): `[(0,1),(0,3),(1,2),(1,4),(2,4),(3,2),(4,5),(5,0),(5,2)]`.

---

## Target 3: New Universal Strong-$P$ Theorems for 2-Dicolorable Digraphs

### Theorem 3.A (Symmetric Projection Strong-$P$ Theorem)
Let $D$ be any finite loopless source-free digraph and $(V_1, V_2)$ any cross-in-covered 2-dicoloring ($V_1 \subseteq N^+_D(V_2)$), with $K_2 = \ker(D[V_2])$ and $X = V_2 \setminus N^+_D(V_1)$. Apply Cross-In-Cover Projection in any valid order to $(V_2, V_1)$ to obtain $(V_2^*, V_1^*) = (V_2 \setminus M, V_1 \cup M)$ with $V_2^* \subseteq N^+_D(V_1^*)$, and set $K_1^{\mathrm{proj}} = \ker(D[V_1^*])$. Then:
1. $K_2$ and $K_1^{\mathrm{proj}}$ are both independent quasi-kernels of $D$.
2. $N^+_D[K_2] \cup N^+_D[K_1^{\mathrm{proj}}] = V(D)$ holds **unconditionally**.
3. $K_2 \cap K_1^{\mathrm{proj}} = K_2 \cap \ker(D[M])$, so $(K_2, K_1^{\mathrm{proj}})$ is a **Strong-$P$ pair** if and only if $K_2 \cap \ker(D[M]) = \emptyset$.
4. When projection runs in topological order of $D[V_2]$, $M = \ker(D[X])$ is an independent set, so $(K_2, K_1^{\mathrm{proj}})$ is a Strong-$P$ pair iff $K_2 \cap \ker(D[X]) = \emptyset$.

**Proof.**
1. Both $(V_1, V_2)$ and $(V_2^*, V_1^*)$ are CIC 2-dicolorings, so $K_2$ and $K_1^{\mathrm{proj}}$ are independent QKs.
2. $N^+_D[K_2] \supseteq V_2$ and $N^+_D[K_1^{\mathrm{proj}}] \supseteq V_1^* = V_1 \cup M \supseteq V_1$, hence $N^+_D[K_2] \cup N^+_D[K_1^{\mathrm{proj}}] \supseteq V_2 \cup V_1 = V(D)$.
3. Every $v \in M$ had $N^-_D(v) \cap V_1 = \emptyset$ when moved, so there are no arcs from $V_1$ to $M$ in $D[V_1 \cup M]$. In any DAG $H$ partitioned as $M \sqcup V_1$ with no arcs from $V_1$ to $M$, $\ker(H) \cap M = \ker(H[M])$. Since $K_2 \subseteq V_2$ and $V_1 \cap V_2 = \emptyset$, $K_2 \cap K_1^{\mathrm{proj}} = K_2 \cap (K_1^{\mathrm{proj}} \cap M) = K_2 \cap \ker(D[M])$.
4. In topological order $v_1, \dots, v_k$ of $D[V_2]$, if $v_i, v_j \in M$ with $i < j$, there is no arc $v_j \to v_i$ (topological order) and no arc $v_i \to v_j$ (else $v_i \in V_1^*$ would block $v_j$ from moving). Thus $v_j \in M \iff v_j \in X \text{ and } N^-_D(v_j) \cap M = \emptyset$, which is the unique greedy definition of $\ker(D[X])$. Since $M$ is independent, $\ker(D[M]) = M = \ker(D[X])$. $\square$

### Theorem 3.B (Source-Kernel-FVS Strong-$P$ Theorem)
If a source-free digraph $D$ admits a CIC 2-dicoloring $(V_1, V_2)$ satisfying $K_2 \subseteq N^+_D(V_1)$ — in particular, whenever $K_2 = \operatorname{src}(D[V_2])$ (e.g., $\mathrm{height}(D[V_2]) \le 1$ or $D[V_2]$ semicomplete) — then $(K_2, K_1^{\mathrm{proj}})$ is an unconditional Strong-$P$ pair.

**Proof.** If $K_2 = \operatorname{src}(D[V_2])$, then every $u \in K_2$ has $N^-_D(u) \cap V_2 = \emptyset$; by source-freeness, $N^-_D(u) \cap V_1 \neq \emptyset$, so $K_2 \subseteq N^+_D(V_1)$. Then $K_2 \cap X = \emptyset$, so $K_2 \cap \ker(D[M]) \subseteq K_2 \cap X = \emptyset$, and Theorem 3.A yields a Strong-$P$ pair. $\square$

### Theorem 3.C (Independent-FVS / $(1,\infty)$-Dicolorable Universal Strong-$P$ Theorem)
Every finite loopless source-free digraph $D$ (arbitrary degrees, arbitrary digons, sinks and non-SC components allowed) that admits an **independent feedback vertex set** $F \subseteq V$ ($F$ independent and $D[V \setminus F]$ acyclic) has an **unconditional Strong-$P$ pair** $(K_2, K_1^{\mathrm{proj}})$.

**Proof.**
1. Start with the 2-dicoloring $(V_1^0, V_2^0) = (V \setminus F, F)$ and run Cross-In-Cover Projection in a topological order of $D[V_1^0]$, moving a subset $M_0 \subseteq V_1^0$ to $V_2 = F \cup M_0$ and leaving $V_1 = V_1^0 \setminus M_0 \subseteq N^+_D(V_2)$.
2. By the topological-order argument of Theorem 3.A(4), $M_0$ is an **independent set**, and no arc goes from $F$ to $M_0$. Since $F$ is also independent, every arc of $D[V_2] = D[M_0 \cup F]$ goes from $M_0$ to $F$, so $D[V_2]$ is a bipartite DAG of height $\le 1$.
3. Consequently, every $v \in M_0$ is in $\operatorname{src}(D[V_2]) \subseteq K_2$, and every $f \in F$ is either dominated by $M_0$ (hence $f \notin K_2$) or has no in-neighbor in $V_2$ (hence $f \in \operatorname{src}(D[V_2]) \subseteq K_2$). Thus $K_2 = \operatorname{src}(D[V_2])$.
4. By Theorem 3.B, $(K_2, K_1^{\mathrm{proj}})$ is a Strong-$P$ pair of $D$. $\square$

### Theorem 3.D (Optimal Reverse-Non-$K_2$ Projection Theorem & No-2-Cycle Lemma)
Let $(V_1, V_2)$ be any CIC 2-dicoloring of a source-free digraph $D$, with $K_2 = \ker(D[V_2])$ and $X = V_2 \setminus N^+_D(V_1)$. Run Cross-In-Cover Projection of $(V_2, V_1)$ in two passes:
- *Pass 1:* Scan $V_2 \setminus K_2$ in **reverse topological order** of $D[V_2]$, moving any vertex with no in-neighbor in the current $V_1^*$.
- *Pass 2:* Scan remaining vertices of $V_2$ in topological order of $D[V_2]$, moving any vertex with no in-neighbor in the current $V_1^*$.

Then:
1. Pass 1 moves **all** of $X \setminus K_2$, and Pass 2 moves **precisely** $S_X := K_2 \cap \operatorname{src}(D[X])$, so $M_4 = (X \setminus K_2) \cup S_X$.
2. $K_2 \cap K_1^{\mathrm{proj}}(M_4) = K_2 \cap \operatorname{src}(D[X])$.
3. **Optimality across all projection orders:** There exists a valid Cross-In-Cover Projection order of $(V_2, V_1)$ yielding a Strong-$P$ pair $(K_2, K_1^{\mathrm{proj}})$ **if and only if** $K_2 \cap \operatorname{src}(D[X]) = \emptyset$. In particular, `revNonK2` strictly dominates topological-order projection ($\operatorname{src}(D[X]) \subseteq \ker(D[X])$).
4. **No-2-Cycle Lemma for `SymProj-Block-Swap`:** In Block-Swap stepping on any $s \in X$, every $v \in S(s)$ satisfies $s \to v$ with $s \in V_1'$, so $S(s) \cap X' = \emptyset$. Hence no 2-cycle $(V_1, V_2) \xrightarrow{s_1} (V_1', V_2') \xrightarrow{s_2} (V_1, V_2)$ can exist (returning to $V_1$ would require $s_2 \in S(s_1) \cap X' = \emptyset$).

**Proof.**
1. For any $v \in X \setminus K_2$, $N^-_D(v) \cap V_1 = \emptyset$, and every in-neighbor $w \in N^-_D(v) \cap V_2$ precedes $v$ in topological order of $D[V_2]$ and therefore appears *after* $v$ in reverse topological order. Hence $N^-_D(v) \cap V_1^* = \emptyset$ when $v$ is visited in Pass 1, so Pass 1 moves every vertex of $X \setminus K_2$. In Pass 2, every remaining vertex of $X$ lies in $X \cap K_2$. Since $K_2$ is independent, for $u \in X \cap K_2$ we have $N^-_D(u) \cap (V_1 \cup (X \setminus K_2)) = N^-_D(u) \cap X$, which is empty iff $u \in \operatorname{src}(D[X])$.
2. Since $M_4 \subseteq X$, every $u \in S_X = K_2 \cap \operatorname{src}(D[X])$ has $N^-_D(u) \cap M_4 = \emptyset$, so $S_X \subseteq \operatorname{src}(D[M_4]) \subseteq \ker(D[M_4])$. Conversely, $K_2 \cap M_4 = S_X$, so $K_2 \cap \ker(D[M_4]) = S_X$. By Theorem 3.A(3), $K_2 \cap K_1^{\mathrm{proj}}(M_4) = S_X$.
3. For *any* valid projection order yielding $M \subseteq X$, every $u \in S_X$ has $N^-_D(u) \cap (V_1 \cup X) = \emptyset$, so $u$ can never be blocked from moving (hence $u \in M$) and has no in-neighbor in $M$ (hence $u \in \operatorname{src}(D[M]) \subseteq \ker(D[M])$). Thus $S_X \subseteq K_2 \cap K_1^{\mathrm{proj}}(M)$ for every projection order, proving necessity and optimality.
4. Immediate from $S(s_1) \subseteq N^+_D(s_1) \subseteq N^+_D(V_1') \implies S(s_1) \cap X' = \emptyset$. $\square$

---

## Open Frontier for Next Lane

- **Conjecture (Universal `revNonK2-Block-Swap` Termination / $K_2 \subseteq N^+_D(V_1)$ Existence):** Does every 2-dicolorable source-free digraph admit a CIC 2-dicoloring with $K_2 \cap \operatorname{src}(D[X]) = \emptyset$ (or even $K_2 \subseteq N^+_D(V_1)$)? Proving termination of `revNonK2-Block-Swap` (which had **0 cycles** across 21,678+ random, 200k+ SA, and 2,976 exhaustive nondeterministic transition graphs, with max depth 4) would **unconditionally prove Strong-$P$ and SQK for ALL 2-dicolorable source-free digraphs** (and hence, via Harutyunyan–Mohar's theorem $\vec{\chi}(D) \le 2$, for ALL oriented $\Delta^+ \le 2$ and $\Delta^- \le 2$ source-free digraphs)!
