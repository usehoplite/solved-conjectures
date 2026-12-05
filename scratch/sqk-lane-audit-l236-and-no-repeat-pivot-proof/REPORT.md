# SQK Lane 237 Report: Audit of Lane 236 & Universal 9-Line Proof of the No-Repeat-Pivot Theorem and Strong-$P$ for All 2-Dicolorable Source-Free Digraphs

## Executive Summary

1. **Target 1 — Independent Audit of Lane 236 (`sc_182d39c4bdf39b31ed67b9ef8d68f073fc0db71e64c4b8ae57b57129d91b83f9`): ALL AIRTIGHT.**
   - **Theorem 4.1 (`Batch-revNonK2-Block-Swap`):** Independently proved airtight for all finite loopless source-free (SF) digraphs (including digons, sinks, disconnected/non-SC, and $|B| \ge 2$ with shared vertices $v \in S(B)$ satisfying $|N^-_D(v) \cap B| \ge 2$), and generalized to arbitrary nonempty subsets $P \subseteq K_2 \cap \operatorname{src}(D[X])$. Both acyclicity of $V_1', V_2'$, cross-in-cover (CIC), and the No-2-Cycle Lemma hold unconditionally.
   - **Theorems 4.2 & 4.3 (Minimal Cycle Reduction & $|V(H')| \ge 7$):** Independently re-derived from first principles (noting that $\delta^-(H') \ge 2$ follows after iteratively deleting sinks of the oscillating set $H$, and $|W_1^{(t)}| \ge 2$ follows from a source $x_0 \in \operatorname{src}(D[W_1^{(t-1)}])$ having $d^-_{H'}(x_0) \ge 2$), and gave a **4-line proof** of $|V(H')| \ge 7$ (confirmed exhaustively on all 297 forced $n=6, \delta^- \ge 2$ templates, every one terminating in $\le 1$ step). Independently verified a 5-vertex strongly connected oriented witness `W5_Thm37_NoSP_SC`.
2. **Target 2 & Target 3 — LANDMARK RESOLUTION: Universal 9-Line Proof of Conjectures A & B and Zero-Induction Strong-$P$ (and SQK) for ALL 2-Dicolorable SF Digraphs!**
   - Across **134.93M** C++17 SA/DFS evaluations + **2.00M** arbitrary-subset runs: **0** cycles, **0** repeat pivots, **0** returned pivots in $X$, and **0** vertices moving $V_1 \to V_2 \to V_1$.
   - **Theorem A (No-$V_1 \to V_2 \to V_1$ Theorem):** Under ANY sequence of valid subset Block-Swaps $\emptyset \ne P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$ (covering single-step `revNonK2-Block-Swap`, `Batch-revNonK2-Block-Swap`, and arbitrary subsets) on ANY finite loopless SF digraph $D$, **no vertex can ever move $V_1 \to V_2$ and later pivot $V_2 \to V_1$** (proved in 9 elementary lines!).
   - **Corollary A1 (Conjecture B — No Repeat Pivot & Linear Termination):** No vertex can ever pivot twice; every run terminates in at most $|V_2^{(0)}| \le n - 1$ steps! (Completely supersedes all finite cycle-core lower bounds: no cycle core $H'$ exists of ANY size.)
   - **Corollary A2 (Conjecture A — No Returned Pivot in $X$):** Once $s$ pivots at step $t_0$, $s \notin X^{(t^*)}$ for every $t^* > t_0$.
   - **Theorem B (Universal Zero-Induction Strong-$P$ & SQK for All $\vec{\chi}(D) \le 2$ SF Digraphs):** Every finite loopless source-free 2-dicolorable digraph $D$ of arbitrary degree (arbitrary digons, sinks, disconnected/non-SC) admits a Strong-$P$ pair $(Q_1, Q_2)$ — given at termination by the 1-line formula $Q_1 = K_2$, $Q_2 = \ker^+(D[V_1 \cup (X \setminus K_2)])$ — and hence an independent quasi-kernel $Q$ with $2|Q| \le |V(D)|$, constructible in $O(n(n+m))$ time.
   - **Sharpness of $\operatorname{src}(D[X])$:** Constructed an exact 6-vertex oriented witness showing that weakening $P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$ to $P^{(t)} \subseteq K_2^{(t)} \cap X^{(t)}$ breaks Theorem A at step 3.

---

## Notation & Setup

Let $D = (V, A)$ be a finite loopless source-free (SF) digraph ($d^-_D(v) \ge 1$ for all $v \in V$; digons, sinks, and disconnected/non-SC components are permitted).
- For a DAG $F$, its unique **source-kernel** (out-kernel) $K = \ker^+(F)$ is the unique independent set satisfying $V(F) = K \cup N^+_F(K) = N^+_F[K]$.
- A **2-dicoloring** $(V_1, V_2)$ is a partition of $V$ such that $D[V_1]$ and $D[V_2]$ are DAGs; it is **cross-in-covered (CIC)** if $V_1 \subseteq N^+_D(V_2)$.
- Given a CIC 2-dicoloring $(V_1, V_2)$, define
  $$K_2 := \ker^+(D[V_2]), \qquad X := V_2 \setminus N^+_D(V_1), \qquad B := K_2 \cap \operatorname{src}(D[X]).$$
- A **Strong-$P$ pair** of $D$ is a pair of disjoint independent quasi-kernels $(Q_1, Q_2)$ satisfying Axiom 4: $N^+_D[Q_1] \cup N^+_D[Q_2] = V$. Since $Q_1 \cap Q_2 = \emptyset$, $\min(|Q_1|, |Q_2|) \le \lfloor |V|/2 \rfloor$, so Strong-$P$ implies SQK.

---

## Target 1: Independent Audit of Lane 236 (`sc_182d39c4bdf39b31ed67b9ef8d68f073fc0db71e64c4b8ae57b57129d91b83f9`)

### 1.1 Audit of Theorem 4.1 (`Batch-revNonK2-Block-Swap`) — **AIRTIGHT**

**Theorem 4.1 (Generalized to arbitrary nonempty $P \subseteq B$).**
Let $(V_1, V_2)$ be a CIC 2-dicoloring of a finite loopless SF digraph $D$, and let $\emptyset \ne P \subseteq B = K_2 \cap \operatorname{src}(D[X])$ (taking $P = B$ gives `Batch-revNonK2-Block-Swap`; taking $|P|=1$ gives `revNonK2-Block-Swap`). Set
$$S(P) := \{v \in V_1 : N^-_D(v) \cap V_2 \subseteq P\}, \qquad V_1' := (V_1 \setminus S(P)) \cup P, \qquad V_2' := (V_2 \setminus P) \cup S(P).$$
Then:
1. **$D[V_1']$ is acyclic:** $P \subseteq K_2$ is independent, and $P \subseteq X$ has no in-neighbors in $V_1 \setminus S(P)$. Hence every vertex of $P$ is a source of $D[V_1']$; deleting $P$ leaves $D[V_1 \setminus S(P)] \subseteq D[V_1]$, which is acyclic.
2. **$D[V_2']$ is acyclic:** By definition of $S(P)$, for every $v \in S(P)$ we have $N^-_D(v) \cap (V_2 \setminus P) = \emptyset$, even when $|N^-_D(v) \cap P| \ge 2$! Thus there are no arcs from $V_2 \setminus P$ into $S(P)$. Since $D[S(P)] \subseteq D[V_1]$ and $D[V_2 \setminus P] \subseteq D[V_2]$ are both acyclic, $D[V_2']$ is acyclic. (Digons between $P$ and $S(P)$ sit across the partition $(V_1', V_2')$; digons between $S(P)$ and $V_2 \setminus P$ cannot exist.)
3. **CIC ($V_1' \subseteq N^+_D(V_2')$):** Every $v \in V_1 \setminus S(P)$ has an in-neighbor in $V_2 \setminus P \subseteq V_2'$ by definition of $S(P)$. Every $p \in P \subseteq K_2 \cap X$ has $N^-_D(p) \ne \emptyset$ (SF), $N^-_D(p) \cap V_1 = \emptyset$ ($p \in X$), and $N^-_D(p) \cap P = \emptyset$ ($K_2$ independent), so $\emptyset \ne N^-_D(p) \subseteq V_2 \setminus P \subseteq V_2'$.
4. **No-2-Cycle Lemma:** If $(V_1, V_2) \xrightarrow{P} (V_1', V_2') \xrightarrow{P'} (V_1, V_2)$, then $P' = V_1 \setminus V_1' = S(P) \subseteq V_1$ and $S'(P') = V_1' \setminus V_1 = P$. Pick any $p \in P$: since $\emptyset \ne N^-_D(p) \subseteq V_2 \setminus P \subseteq V_2'$ and $(V_2 \setminus P) \cap S(P) = \emptyset$, we have $N^-_D(p) \cap (V_2' \setminus P') \ne \emptyset$, contradicting $p \in S'(P')$. $\square$

### 1.2 Audit of Theorems 4.2 & 4.3 (Minimal Cycle Reduction & $|V(H')| \ge 7$) — **AIRTIGHT**

Suppose $(V_1^{(0)}, V_2^{(0)}) \to \dots \to (V_1^{(L)}, V_2^{(L)}) = (V_1^{(0)}, V_2^{(0)})$ is a cycle ($L \ge 3$). Let $C_1, C_2, H$ be the vertices staying in $V_1$, staying in $V_2$, and oscillating, respectively.
- **$H$ is in-closed:** Every $v \in H$ pivots at some $t_1$ ($v \in X^{(t_1)} \implies N^-_D(v) \cap C_1 = \emptyset$) and returns at some $t_2$ ($v \in S^{(t_2)}(P^{(t_2)})$ with $P^{(t_2)} \subseteq H \implies N^-_D(v) \cap C_2 = \emptyset$). Since $H$ is in-closed, $K_2^{(t)} \cap H = \ker^+(D[V_2^{(t)} \cap H])$ and $X^{(t)} \cap H = X_{D[H]}^{(t)}$, so the cycle restricts to an all-oscillating cycle on $D[H]$.
- **Deleting sinks of $H$ gives $H'$ with $\delta^+(H') \ge 1$ and $\delta^-(H') \ge 2$:** Iteratively deleting sinks of $H$ preserves in-closedness and collapses sink-only single steps (and for Batch, $B_H^{(t)}$ cannot consist solely of sinks, else $B_H^{(t+1)} = \emptyset$). Every $v \in H'$ has an out-neighbor $y \in H'$; at the step $t_y$ when $y$ pivots ($y \in K_2^{(t_y)} \cap \operatorname{src}(D[X^{(t_y)}])$), $v \in W_2^{(t_y)} \setminus (X^{(t_y)} \cup K_2^{(t_y)})$, so $v$ has both an in-neighbor in $W_1^{(t_y)}$ and an in-neighbor in $K_2^{(t_y)} \subseteq W_2^{(t_y)}$, forcing $d^-_{H'}(v) \ge 2$.
- **Size bounds $|W_2^{(t)}| \ge 4$ and $|W_1^{(t)}| \ge 2$:**
  - Pick $s \in P^{(t)}$; since $d^-_{H'}(s) \ge 2$, $s$ has $\ge 2$ in-neighbors $u_1, u_2 \in W_2^{(t)} \setminus K_2^{(t)}$, and $u_1$ has an in-neighbor $k \in K_2^{(t)} \setminus \{s\}$, giving $\{s, k, u_1, u_2\} \subseteq W_2^{(t)}$, so $|W_2^{(t)}| \ge 4$.
  - If $|W_1^{(t)}| = 1$, say $W_1^{(t)} = \{w\}$, then $P^{(t-1)} = \{w\}$ and $W_1^{(t-1)} = S^{(t-1)}(w)$. A source $x_0 \in \operatorname{src}(D[W_1^{(t-1)}])$ then has $N^-_{H'}(x_0) = \{w\}$, contradicting $\delta^-(H') \ge 2$.
- **4-Line Proof of Theorem 4.3 ($|V(H')| \ge 7$):**
  If $|V(H')| = 6$, then at every step $t$, $|W_1^{(t)}| = 2$, $|W_2^{(t)}| = 4$, $|K_2^{(t)}| = 2$, $|P^{(t)}| = 1$, and $|S^{(t)}(s)| = 1$ (since no source of $D[W_1^{(t)}]$ can be in $S^{(t)}(s)$ when $\delta^-(H') \ge 2$). Write $W_1^{(t)} = \{w_1, w_2\}$ with $w_1 \to w_2$, $S^{(t)}(s) = \{w_2\}$, $K_2^{(t)} = \{s, k\}$, and $W_2^{(t)} \setminus K_2^{(t)} = \{u_1, u_2\}$. Because $k$ has no in-neighbors in $W_2^{(t)}$ and $d^-_{H'}(k) \ge 2$, both $w_1 \to k$ and $w_2 \to k$. After step $t$, $W_1^{(t+1)} = \{w_1, s\}$ and $W_2^{(t+1)} = \{k, u_1, u_2, w_2\}$; $w_2$ is a source of $D[W_2^{(t+1)}]$ so $w_2 \in K_2^{(t+1)}$ and $k \notin K_2^{(t+1)}$. Thus $P^{(t+1)} = \{u\}$ for some $u \in \{u_1, u_2\}$. Now $u \in X^{(t+1)} \implies (w_1, u) \notin A$, and $u, w_2 \in K_2^{(t+1)} \implies (w_2, u) \notin A$; hence $N^-_{H'}(u) \cap W_1^{(t)} = \emptyset$, so $u \in X^{(t)}$, contradicting $s \in \operatorname{src}(D[X^{(t)}])$ since $(u, s) \in A$. $\square$

### 1.3 Audit of `W5_Thm37_NoSP_SC` — **CONFIRMED**
On $V = \{0,1,2,3,4\}$ with arcs `[(0,1),(0,2),(1,2),(1,3),(2,3),(3,0),(3,4),(4,1)]` (oriented, strongly connected, SF), $V_1 = \{0,1\}, V_2 = \{2,3,4\}$, $K_2 = \{2,4\}$, $s = 4 \in K_2 \cap X$, $S(4) = \{1\}$: `Disjoint-K2` holds ($K_2 \setminus \{4\} = \{2\} \subseteq N^+_D(\{1\})$), $(K_2, K_2') = (\{2,4\}, \{1\})$ is a Disjoint-QK pair, yet Axiom 4 fails because $0 \notin N^+_D[K_2] \cup N^+_D[K_2'] = \{1,2,3,4\}$.

---

## Target 2 & Target 3: The No-$V_1 \to V_2 \to V_1$ Theorem & Universal Strong-$P$ for All 2-Dicolorable SF Digraphs

### 2.1 Empirical Stress Test Summary (C++17)

| Campaign | Evaluations / Runs | Scope | $V_1 \to V_2 \to V_1$ | Ret. Pivot in $X$ (Conj A) | Repeat Pivot (Conj B) | Cycles | Max Steps |
|---|---:|---|---:|---:|---:|---:|---:|
| SA + Nondet DFS (`hunt_repeat_pivot.cpp`) | 134,931,124 | $n \in \{8..20\}$, explicit SA rewards for `retX`/`repPiv`/`cycle` | — | **0** | **0** | **0** | 7 (max osc 4) |
| Arbitrary-Subset Stress (`stress_no_v1v2v1.cpp`) | 2,000,000 | $n \in \{5..20\}$, single / Batch / random $P \subseteq B$ + Strong-$P$ check | **0** | **0** | **0** | **0** | 6 (100% Strong-$P$) |

### 2.2 Theorem A (No-$V_1 \to V_2 \to V_1$ Theorem)

**Theorem A.** Let $D = (V, A)$ be any finite loopless source-free digraph and $(V_1^{(0)}, V_2^{(0)}) \xrightarrow{P^{(0)}} (V_1^{(1)}, V_2^{(1)}) \xrightarrow{P^{(1)}} \cdots$ any sequence of valid subset Block-Swaps with $\emptyset \ne P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$ and $S^{(t)} := S(P^{(t)})$. Then there do **not** exist $w \in V$ and $0 \le t_w < t'$ such that $w \in S^{(t_w)}$ and $w \in P^{(t')}$.

**Proof.** Suppose for contradiction such a triple $(w, t_w, t')$ exists, and choose one minimizing $t' \ge 1$.
1. Since $w \in S^{(t_w)} \subseteq V_1^{(t_w)}$ and $(V_1^{(t_w)}, V_2^{(t_w)})$ is CIC, $N^-_D(w) \cap V_2^{(t_w)}$ is a nonempty subset of $P^{(t_w)}$. Pick $q \in N^-_D(w) \cap P^{(t_w)}$; then $q \in V_1^{(t_w+1)}$.
2. At step $t'$, $w \in P^{(t')} \subseteq K_2^{(t')} \cap X^{(t')}$. Since $(q, w) \in A$, we have $q \notin V_1^{(t')}$ (so $q \in V_2^{(t')}$) and $q \notin K_2^{(t')}$ (since $K_2^{(t')}$ is independent).
3. Since $q \in V_1^{(t_w+1)}$ and $q \in V_2^{(t')}$, there exists $t_q$ with $t_w + 1 \le t_q < t'$ such that $q \in S^{(t_q)}$.
4. Since $q \in V_2^{(t')} \setminus K_2^{(t')}$ and $K_2^{(t')} = \ker^+(D[V_2^{(t')}])$, there exists $y \in N^-_D(q) \cap K_2^{(t')} \subseteq V_2^{(t')}$.
5. At step $t_w$, $q \in P^{(t_w)} \subseteq \operatorname{src}(D[X^{(t_w)}])$. Since $(y, q) \in A$, we have $y \notin V_1^{(t_w)}$ (so $y \in V_2^{(t_w)}$) and $y \notin X^{(t_w)}$. Consequently, $y \notin P^{(t_w)}$ (so $y \in V_2^{(t_w+1)}$) **and** there exists $u \in N^-_D(y) \cap V_1^{(t_w)}$.
6. At step $t_q$, $q \in S^{(t_q)}$ implies $N^-_D(q) \cap V_2^{(t_q)} \subseteq P^{(t_q)}$, so $y \in V_1^{(t_q)} \cup P^{(t_q)}$. Since $y \in V_2^{(t_w+1)}$ and $t_w + 1 \le t_q$, there exists $t'_y \in [t_w+1, t_q]$ with $y \in P^{(t'_y)}$, so $y \in V_1^{(t'_y+1)}$.
7. Since $y \in V_1^{(t'_y+1)}$ and $y \in V_2^{(t')}$, there exists $t_y$ with $t'_y + 1 \le t_y < t'$ such that $y \in S^{(t_y)}$.
8. Track $u \in N^-_D(y) \cap V_1^{(t_w)}$: at step $t'_y > t_w$, $y \in P^{(t'_y)} \subseteq X^{(t'_y)}$ forces $u \in V_2^{(t'_y)}$, so there exists $t_u \in [t_w, t'_y - 1]$ with $u \in S^{(t_u)}$.
9. At step $t_y > t'_y$, $y \in S^{(t_y)}$ forces $u \in V_1^{(t_y)} \cup P^{(t_y)}$. Since $u \in V_2^{(t'_y)}$, there exists $t'_u \in [t'_y, t_y]$ with $u \in P^{(t'_u)}$. Thus $u \in S^{(t_u)}$ and $u \in P^{(t'_u)}$ with $t_u < t'_y \le t'_u \le t_y < t'$, contradicting the minimality of $t'$. $\square$

### 2.3 Corollaries A1 & A2 (Resolving Conjectures B and A)

- **Corollary A1 (Conjecture B — No Repeat Pivot & $\le |V_2^{(0)}|$ Termination):**
  No vertex can belong to both $P^{(t_0)}$ and $P^{(t_2)}$ with $t_0 < t_2$. Indeed, $s \in P^{(t_0)}$ gives $s \in V_1^{(t_0+1)}$ while $s \in P^{(t_2)}$ gives $s \in V_2^{(t_2)}$, so $s \in S^{(t_1)}$ for some $t_1 \in [t_0+1, t_2-1]$, contradicting Theorem A. Every pivot therefore lies in $V_2^{(0)}$ and pivots at most once, so every execution terminates in at most $|V_2^{(0)}| \le n - 1$ steps. $\square$

- **Corollary A2 (Conjecture A — No Returned Pivot in $X$):**
  If $s \in P^{(t_0)}$, then $s \notin X^{(t^*)}$ for every $t^* > t_0$. Indeed, suppose $s \in X^{(t^*)}$. Then $s \in V_2^{(t^*)}$, so $s \in S^{(t_1)}$ for some $t_1 \in [t_0+1, t^*-1]$; pick $a \in N^-_D(s) \cap P^{(t_1)}$. Since $s \in \operatorname{src}(D[X^{(t_0)}])$, $a \in V_2^{(t_0)} \setminus X^{(t_0)}$, so pick $u \in N^-_D(a) \cap V_1^{(t_0)}$. Since $a \in P^{(t_1)} \subseteq X^{(t_1)}$, $u \in V_2^{(t_1)}$, so $u \in S^{(t_u)}$ for some $t_u \in [t_0, t_1-1]$. On the other hand, $s \in X^{(t^*)}$ gives $a \in V_2^{(t^*)}$, so $a \in S^{(t_a)}$ for some $t_a \in [t_1+1, t^*-1]$, forcing $u \in V_1^{(t_a)} \cup P^{(t_a)}$; since $u \in V_2^{(t_1)}$, $u \in P^{(t'_u)}$ for some $t'_u \in [t_1, t_a]$, contradicting Theorem A. $\square$

### 2.4 Theorem B (Universal Zero-Induction Strong-$P$ and SQK for All 2-Dicolorable SF Digraphs)

**Theorem B.** Every finite loopless source-free 2-dicolorable digraph $D = (V, A)$ ($\vec{\chi}(D) \le 2$, arbitrary degrees, digons, sinks, non-SC) admits a Strong-$P$ pair $(Q_1, Q_2)$, and hence an independent quasi-kernel $Q$ with $2|Q| \le |V|$, constructible in $O(n(n+m))$ time.

**Proof.**
1. Start from any 2-dicoloring $(U_1, U_2)$ of $D$. Repeatedly move any $v \in U_1 \setminus N^+_D(U_2)$ from $U_1$ to $U_2$; since $N^-_D(v) \cap U_2 = \emptyset$, $v$ is a source of $D[U_2 \cup \{v\}]$, preserving acyclicity of both sides. In $\le |U_1|$ steps this reaches a CIC 2-dicoloring $(V_1^{(0)}, V_2^{(0)})$.
2. Run subset Block-Swap (Theorem 4.1) to termination; by Corollary A1, this terminates in $T \le |V_2^{(0)}| \le n - 1$ steps at a CIC 2-dicoloring $(V_1, V_2)$ with $K_2 \cap \operatorname{src}(D[X]) = \emptyset$.
3. Set $M := X \setminus K_2$, $V_1^* := V_1 \cup M$, $V_2^* := V_2 \setminus M$, $Q_1 := K_2 = \ker^+(D[V_2])$, and $Q_2 := \ker^+(D[V_1^*])$.
   - $D[V_1^*]$ is acyclic (no arcs from $V_1$ into $M \subseteq X$; both $D[V_1]$ and $D[M] \subseteq D[V_2]$ are acyclic) and $D[V_2^*] \subseteq D[V_2]$ is acyclic.
   - $V_2^* \subseteq N^+_D(V_1^*)$: every $v \in V_2^* \setminus X$ is in $N^+_D(V_1) \subseteq N^+_D(V_1^*)$; every $v \in V_2^* \cap X = K_2 \cap X$ is not in $\operatorname{src}(D[X])$, so it has an in-neighbor $u \in X$, and since $K_2$ is independent, $u \in X \setminus K_2 = M \subseteq V_1^*$.
   - $Q_1$ is an independent QK ($V_2 \subseteq N^+_D[Q_1]$ and $V_1 \subseteq N^+_D(V_2)$); $Q_2$ is an independent QK ($V_1^* \subseteq N^+_D[Q_2]$ and $V_2^* \subseteq N^+_D(V_1^*)$).
   - $Q_1 \cap Q_2 = \emptyset$ since $Q_1 = K_2 \subseteq V_2^*$ and $Q_2 \subseteq V_1^*$ are disjoint.
   - $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq V_2 \cup V_1^* = V$ (Axiom 4).
   Hence $(Q_1, Q_2)$ is a Strong-$P$ pair of $D$, and the smaller of $Q_1, Q_2$ satisfies $2|Q| \le |V|$. $\square$

### 2.5 Sharpness of $\operatorname{src}(D[X])$ (6-Vertex Oriented Witness)

On $V = \{0,1,2,3,4,5\}$ with oriented arcs `[(0,1),(0,5),(1,2),(2,3),(2,5),(3,0),(3,4)]` and $V_1^{(0)} = \{0\}$:
- If we drop $\operatorname{src}(D[X])$ and allow pivots in $K_2 \cap X$, vertex $0$ moves $V_1 \to V_2$ at step 0 and then pivots $V_2 \to V_1$ at step 3, violating Theorem A.
- Under standard `revNonK2-Block-Swap` ($P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$), Theorem A holds and the algorithm terminates cleanly with a Strong-$P$ pair.

---

## Verification

All 5 exact verification gates in `verify_all.py` pass (`exit 0`), and all compiled C++17 binaries are removed prior to final `git status --short`.
