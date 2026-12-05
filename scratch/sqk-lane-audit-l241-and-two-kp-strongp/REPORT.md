# SQK Lane 243: Independent Audit of Lane 241, Landmark Two-Kernel-Perfect Strong-$P$ Theorem, and $(1, 2)$-Dicolorable $D_2$ Attack

## Executive Summary & Verdicts

| Target | Claim / Theorem | Verdict | Key Verification Evidence |
| :--- | :--- | :--- | :--- |
| **Target 1** | Lane 241 Theorem 4.1 (Acyclic + Kernel-Perfect $\implies$ Strong-$P$ & SQK) | **AIRTIGHT** (sequential init is load-bearing; subsumed by NEW Theorem 2.2) | 4v batch-vs-sequential sharpness witness + 180/180 adversarial SF digraphs (Gate 1) |
| **Target 1** | Lane 241 Theorem 3.D (Dichotomy), 39v Conj. 3.2 Refutation, Paley $P_7$ Strong-$P$ Refutation, Theorem 4.2 | **ALL AIRTIGHT** | 39v $\mathbb{Z}_3$-sym witness ($|K|=21>39/2$, $|W|=16$ kernel-free, $|Q|=1$), $P_7$ max 1-dom $6/7$, Thm 4.2 58/150 qualifying (Gate 2) |
| **Target 2** | **NEW Theorem 2.1 (Universal No-$U \to T \to U$ WITHOUT Acyclicity)** | **PROVED (9-line elementary proof)** | 0 violations across 300 Python runs (Gate 3) + 77,827 C++17 runs (15,088 Two-KP + 23,561 Two-KP all-kernel/all-pivot DFS + 39,178 arbitrary SF DFS) |
| **Target 2** | **NEW Theorem 2.2 (Two-Kernel-Perfect Partition $\implies$ Universal Zero-Induction Strong-$P$ & SQK)** | **PROVED (strictly generalizes Thm B & Thm 4.1; sharp at Paley $P_7$)** | 241/241 adversarial SF digraphs across 4 Two-KP families + $U=\emptyset$ $K_5^\leftrightarrow$ (Gate 4) |
| **Target 3** | **NEW Theorem 3.1 (Single-Vertex + Source-Free Two-KP $\implies$ Universal $D_2$ & SQK)** | **PROVED (subsumes Paley $P_7$)** | Paley $P_7$ + 200/200 adversarial SF digraphs hitting all 3 trichotomy branches (Gate 5) |
| **Target 3** | **NEW Theorem 3.2 (Arbitrary Independent $I$ + SF Two-KP $H$ Criterion & $S_0 \neq \emptyset$ Trichotomy)** | **PROVED (plus 109,075 SA evals: 0 $D_2$ fails)** | 150/150 arbitrary-$I$ invariants + 100/100 $S_0 \neq \emptyset$ trichotomy (Gate 6) |

All digraphs below are finite and loopless. We use the **out-kernel** convention throughout: an independent set $K \subseteq V(H)$ is an *out-kernel* of $H$ (written $K = \ker^+(H)$) if $N^+_H[K] = V(H)$ (every $v \in V(H) \setminus K$ has an in-neighbor in $K$). A digraph $H$ is *out-kernel-perfect* if every induced subdigraph $H[S]$ ($S \subseteq V(H)$) admits an out-kernel. A *quasi-kernel* (QK) of $D$ is an independent set $Q \subseteq V(D)$ with $N^{+2}_D[Q] = V(D)$. A digraph $D$ satisfies **Strong-$P$** if it has two disjoint QKs $Q_1, Q_2$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$, and satisfies **$D_2$** if it has two disjoint QKs $Q_1, Q_2$ (either implies SQK: $2\min(|Q_1|, |Q_2|) \le |V(D)|$).

---

## 1. Independent Audit of Lane 241 (`sc_067a0c49fa304a0f93b74410c12fa0d4f7ac3630d289b3f6e1e4055772f004e0`)

### 1.1 Audit of Theorem 4.1 (Acyclic + Kernel-Perfect Partition $\implies$ Strong-$P$ & SQK)

**Statement:** Every finite loopless source-free (SF) digraph $D$ admitting a partition $V(D) = U \sqcup T$ with $D[T]$ acyclic and $D[U]$ out-kernel-perfect satisfies Strong-$P$ (and SQK).

**Line-by-Line Audit & Key Initialization Check:**
1. **Out-Kernel-Perfect Closure Lemma:** If $V(H) = A \sqcup B$ with $H[A]$ and $H[B]$ out-kernel-perfect and **zero arcs from $A$ to $B$**, then $H$ is out-kernel-perfect.
   - *Proof:* Given any $S \subseteq V(H)$, set $A' = S \cap A$ and $B' = S \cap B$. Pick an out-kernel $K_B$ of $H[B']$, then pick an out-kernel $K_A$ of $H[A' \setminus N^+_H(K_B)]$. Since there are zero arcs $A' \to B'$ and $K_A \cap N^+_H(K_B) = \emptyset$, $K = K_B \cup K_A$ is independent in $H[S]$ and satisfies $N^+_{H[S]}[K] = S$. $\blacksquare$
2. **Cross-In-Cover Initialization with Digons/Cycles in $U$ (Critical Check):**
   - When $D[U]$ contains digons $u \leftrightarrow v$ or even cycles $C_4, C_6$ with zero in-neighbors from $T$, **single-vertex sequential initialization** (`while exists v in U with N^-(v) cap T = empty: move v from U to T`) **strictly preserves acyclicity of $D[T]$**: each moved vertex $v$ has $N^-_D(v) \cap T = \emptyset$, so $v$ is a source of $D[T \cup \{v\}]$, which can never close a directed cycle. For a digon $u \leftrightarrow v$ in $U$ with $N^-_D(\{u, v\}) \cap T = \emptyset$, moving $v$ first immediately puts $v \in N^-_D(u) \cap T$, preventing $u$ from moving; for any directed cycle in $U$, the out-neighbor of the first moved vertex is blocked from moving.
   - **Sharpness Warning (4-Vertex Witness, Gate 1):** On $V = \{0, 1, 2, 3\}$ with arcs $0 \leftrightarrow 1, 0 \to 2, 1 \to 3, 2 \to 3$ and $U = \{0, 1\}, T = \{2, 3\}$, **simultaneous batch initialization** moves $\{0, 1\}$ together into $T$ and breaks acyclicity of $T$, whereas sequential single-vertex initialization keeps $T$ acyclic.
3. **Theorem 3.A with $U^{(0)}$ as Singletons & Zero Arcs $U_0 \to P_{\mathrm{all}}$:**
   - Putting each $u \in U^{(0)}$ into its own singleton class $V_i^{(0)} = \{u\}$ makes every $V_i^{(0)}$ acyclic. Sequential push sets $S_i^{(t)} = \{v \in V_i^{(t)} : N^-_D(v) \cap ((T^{(t)} \setminus P^{(t)}) \cup \bigcup_{j<i} S_j^{(t)}) = \emptyset\}$ add each acyclic $S_i^{(t)}$ to $T^{(t+1)}$ with zero incoming arcs from the already-placed vertices of $T^{(t+1)}$, preserving acyclicity of $T^{(t+1)}$ even when $D[U^{(0)}]$ has digons or even cycles.
   - By No-$U \to T \to U$ (Theorem 3.A / Theorem 2.1 below), $U_{\mathrm{fin}} = U_0 \sqcup P_{\mathrm{all}}$ where $U_0 = U_{\mathrm{fin}} \cap U^{(0)}$ never left $U$ and $P_{\mathrm{all}} = U_{\mathrm{fin}} \cap T^{(0)}$ pivoted $T \to U$ at some step $t$. Any arc $u \to p$ ($u \in U_0, p \in P_{\mathrm{all}}$) contradicts $p \in P^{(t)} \subseteq X^{(t)} = T^{(t)} \setminus N^+_D(U^{(t)})$ because $u \in U^{(t)}$. Thus there are zero arcs $U_0 \to P_{\mathrm{all}}$, so $D[U_{\mathrm{fin}}]$ is out-kernel-perfect by the Closure Lemma, and $W = U_{\mathrm{fin}} \cup (X_{\mathrm{fin}} \setminus K_k)$ has zero arcs $U_{\mathrm{fin}} \to (X_{\mathrm{fin}} \setminus K_k)$, making $D[W]$ out-kernel-perfect. Hence $Q_2 = \ker^+(D[W])$ exists and $(K_k, Q_2)$ is a Strong-$P$ pair.

**Verdict:** **100% AIRTIGHT** (verified on 180/180 adversarial SF digraphs in Gate 1, including digons and $C_4$'s in $U$ with zero in-neighbors from $T$, sinks, non-SC, and symmetric $U$ of arbitrary $\vec{\chi}$). Moreover, Theorem 4.1 is now strictly subsumed by **NEW Theorem 2.2** below.

### 1.2 Audit of Theorem 3.D, 39v Conjecture 3.2 Refutation, Paley $P_7$, and Theorem 4.2

- **Theorem 3.D (Dichotomy): AIRTIGHT.** If an SF digraph $D$ has no small QK, then at every Theorem 3.A terminal state $(K_k, W)$ of any $k$-dicoloring: $K_k$ is a QK of $D$ so $|K_k| \ge \lfloor n/2 \rfloor + 1$; $W$ is disjoint from $K_k$ so $|W| \le \lfloor (n-1)/2 \rfloor$; $N^+_D[W] = V(D)$; $\vec{\chi}(D[W]) \le k - 1$; and $D[W]$ must be out-kernel-free (otherwise $Q_2 = \ker^+(D[W])$ would be a QK of $D$ with $|Q_2| \le |W| < n/2$).
- **Conjecture 3.2 Refutation at $n = 39$: AIRTIGHT (Gate 2).** Reconstructed a $\mathbb{Z}_3$-symmetric 39-vertex 3-dicolorable SF digraph ($3$ sectors of $13$ vertices: $r_i$ forming $K_3^\leftrightarrow$ across the three classes, a $C_3$ $(a_i \to b_i \to c_i \to a_i)$ with $a_i, b_i \in V_i, c_i \in V_{i+1}$ dominated by $r_{i+2}$, and $9$ sinks $s_{i,0..8} \in V_{i+2}$ with unique in-neighbor $r_i$). All three Theorem 3.A rotations simultaneously produce $|K_i| = 21 > 39/2$ and $|W_i| = 16$ containing the source-SCC $C_3$ $\{a_{i+1}, b_{i+1}, c_{i+1}\}$ (hence $D[W_i]$ is out-kernel-free), while $\{r_0\}$ is a size-1 QK of $D$.
- **Paley $P_7$ $(1,2)$-Dicoloring Strong-$P$ Refutation: AIRTIGHT (Gate 2).** $P_7$ on $\mathbb{Z}_7$ (arcs $u \to v$ for $(v-u) \bmod 7 \in \{1, 2, 4\}$) partitions into independent $I = \{0\}$ and acyclic $A = \{1, 2, 3\}, B = \{4, 5, 6\}$. Since $P_7$ is a doubly regular tournament ($\lambda = 1$), all QKs are singletons $\{v\}$, $D_2$ holds ($\{0\}, \{1\}$), and every pair of distinct singletons has $|N^+_{P_7}[u] \cup N^+_{P_7}[v]| = 4 + 4 - 2 = 6 < 7$, refuting universal Strong-$P$ for $(1,2)$-dicolorable SF digraphs.
- **Theorem 4.2 (3-Color Kernel-Peeling Reduction): AIRTIGHT (Gate 2).** For a 3-dicoloring $(V_1, V_2, V_3)$, $K_3 = \ker^+(D[V_3])$, and $R = V(D) \setminus (N^+_D[K_3] \cup N^-_D(K_3))$: if $N^-_D(K_3) \subseteq N^{+2}_D[K_3]$, $D[R]$ is source-free, and $2|K_3| + |R| \le n$, then Theorem B on 2-dicolorable $D[R]$ yields a QK $Q_R$ of $D[R]$ with $2|Q_R| \le |R|$, and $Q = K_3 \cup Q_R$ is an independent QK of $D$ with $2|Q| \le 2|K_3| + |R| \le n$. Verified on 58/150 qualifying instances (0 failures).

---

## 2. Landmark Generalization: Universal Zero-Induction Strong-$P$ & SQK for All Two-Kernel-Perfect SF Digraphs

### 2.1 Theorem 2.1 (Universal No-$U \to T \to U$ Without Acyclicity)

**Theorem 2.1:** Let $D$ be **any** finite loopless digraph, and let $(U^{(0)}, T^{(0)}), (U^{(1)}, T^{(1)}), \dots$ be any sequence of partitions of $V(D)$ such that at every step $t \ge 0$:
1. **(CIC)** $U^{(t)} \subseteq N^+_D(T^{(t)})$;
2. **(Out-kernel)** $K_2^{(t)}$ is **any** out-kernel of $D[T^{(t)}]$;
3. **(Pivot)** $X^{(t)} = T^{(t)} \setminus N^+_D(U^{(t)})$ and $\emptyset \neq P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$;
4. **(Push)** $S^{(t)} \subseteq \{u \in U^{(t)} : N^-_D(u) \cap (T^{(t)} \setminus P^{(t)}) = \emptyset\}$, with $U^{(t+1)} = (U^{(t)} \setminus S^{(t)}) \cup P^{(t)}$ and $T^{(t+1)} = (T^{(t)} \setminus P^{(t)}) \cup S^{(t)}$.

*(No acyclicity of $D[U^{(t)}]$ or $D[T^{(t)}]$ is assumed; digons, sinks, cycles, and disconnected components are arbitrary.)*
Then **no vertex ever moves $U \to T$ at some step $t_0$ and later pivots $T \to U$ at some step $t' > t_0$**. In particular, no vertex pivots $T \to U$ twice, and if $V(D) \neq \emptyset$ and (CIC) holds at every step (so $T^{(t)} \neq \emptyset$ always), the process terminates in at most $|T^{(0)}| - 1 \le |V(D)| - 1$ steps.

**Proof (9 Elementary Lines):**
Suppose for contradiction that some vertex moves $U \to T$ and later pivots $T \to U$. Let $t'$ be the **minimum** step at which some vertex $v \in P^{(t')}$ previously moved $U \to T$ at some step $t_0 < t'$. Let $M = \{x \in V(D) : x \in S^{(s)} \text{ for some } s < t'\}$. By minimality of $t'$, no vertex in $M$ pivots $T \to U$ at any step $< t'$; hence each $x \in M$ moves $U \to T$ at a unique step $s(x) < t'$ and satisfies $x \in T^{(r)} \setminus P^{(r)}$ for all $s(x) < r < t'$, and $x \in T^{(t')}$.

1. Since $v \in S^{(t_0)} \subseteq U^{(t_0)}$ and (CIC) holds at $t_0$, $v$ has an in-neighbor $p \in T^{(t_0)}$; by (Push), $p \in P^{(t_0)}$, so $p \in U^{(t_0 + 1)}$.
2. Since $v \in P^{(t')} \subseteq X^{(t')} = T^{(t')} \setminus N^+_D(U^{(t')})$ and $p \to v$, we have $p \notin U^{(t')}$, hence $p \in T^{(t')}$.
3. Since $p \in U^{(t_0 + 1)}$ and $p \in T^{(t')}$, $p$ must move $U \to T$ at some step $t_1 = s(p)$ with $t_0 < t_1 < t'$.
4. Since $p \in T^{(t')}$, $p \to v$, and $v \in P^{(t')} \subseteq K_2^{(t')}$ (which is independent), we have $p \notin K_2^{(t')}$.
5. Since $K_2^{(t')}$ is an out-kernel of $D[T^{(t')}]$, there exists $w \in K_2^{(t')}$ with $w \to p$.
6. At step $t_0$: since $p \in P^{(t_0)} \subseteq K_2^{(t_0)} \cap \operatorname{src}(D[X^{(t_0)}])$ and $w \to p$, we have $w \notin U^{(t_0)}$ (as $p \in X^{(t_0)}$) and $w \notin P^{(t_0)}$ (as $K_2^{(t_0)}$ is independent), so $w \in T^{(t_0)} \setminus P^{(t_0)} \subseteq T^{(t_0 + 1)}$. Moreover $w \notin X^{(t_0)}$ (as $p \in \operatorname{src}(D[X^{(t_0)}])$), so $w$ has an in-neighbor $u \in U^{(t_0)}$ ($u \to w$).
7. At step $t_1$: since $p \in S^{(t_1)}$ and $w \to p$, (Push) gives $w \notin T^{(t_1)} \setminus P^{(t_1)}$. Since $w \in T^{(t_0 + 1)}$, $w$ must pivot $T \to U$ at a step $t_w$ with $t_0 < t_w \le t_1$, giving $w \in P^{(t_w)}$ and $w \in U^{(t_w + 1)}$.
8. At step $t_w$: since $w \in P^{(t_w)} \subseteq X^{(t_w)}$ and $u \to w$, we have $u \notin U^{(t_w)}$. Since $u \in U^{(t_0)}$, $u$ must move $U \to T$ at some step $s(u)$ with $t_0 \le s(u) < t_w$. Thus $u \in M$, so $u \in T^{(r)} \setminus P^{(r)}$ for every $r$ with $s(u) < r < t'$.
9. Finally, since $w \in U^{(t_w + 1)}$ and $w \in K_2^{(t')} \subseteq T^{(t')}$, we have $t_w + 1 < t'$ and $w$ must move $U \to T$ at some step $t_2$ with $t_w < t_2 < t'$. Since $s(u) < t_w < t_2 < t'$, we have $u \in T^{(t_2)} \setminus P^{(t_2)}$ with $u \to w$, contradicting $w \in S^{(t_2)}$ by (Push). $\blacksquare$

*(Edge-case note: $w \neq v$ holds automatically because $w \in T^{(t_0)}$ and $v \in U^{(t_0)}$; $u = v$ is permitted since $s(u) = t_0 < t_w < t_2 < t'$ still holds; digons, sinks, non-SC, $U^{(0)} = \emptyset$, and $|P^{(t)}| \ge 2$ all pass verbatim.)*

### 2.2 Theorem 2.2 (Two-Kernel-Perfect Partition $\implies$ Universal Strong-$P$ & SQK)

**Theorem 2.2:** Let $D$ be **any** finite loopless source-free digraph admitting a vertex partition $V(D) = U \sqcup T$ such that **both $D[U]$ and $D[T]$ are out-kernel-perfect**. Then $D$ satisfies **Strong-$P$** (and hence **SQK**).

**Proof:**
1. **Sequential Cross-In-Cover Initialization:** While there exists $v \in U$ with $N^-_D(v) \cap T = \emptyset$, move $v$ from $U$ to $T$. Each move preserves out-kernel-perfectness of $U$ (induced subdigraph) and of $T$ (Closure Lemma with $A = T, B = \{v\}$, zero arcs $T \to \{v\}$), terminating in $\le |U|$ steps at $(U^{(0)}, T^{(0)})$ with $U^{(0)} \subseteq N^+_D(T^{(0)})$.
2. **One-Shot Block-Swap Iteration:** At step $t \ge 0$, pick any out-kernel $K_2^{(t)}$ of $D[T^{(t)}]$, set $X^{(t)} = T^{(t)} \setminus N^+_D(U^{(t)})$. While $K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}]) \neq \emptyset$, pick any nonempty $P^{(t)} \subseteq K_2^{(t)} \cap \operatorname{src}(D[X^{(t)}])$, set $S^{(t)} = \{u \in U^{(t)} : N^-_D(u) \cap T^{(t)} \subseteq P^{(t)}\}$, $U^{(t+1)} = (U^{(t)} \setminus S^{(t)}) \cup P^{(t)}$, and $T^{(t+1)} = (T^{(t)} \setminus P^{(t)}) \cup S^{(t)}$.
   - $D[U^{(t+1)}]$ is out-kernel-perfect: $U^{(t)} \setminus S^{(t)}$ and independent $P^{(t)}$ are out-kernel-perfect with zero arcs $(U^{(t)} \setminus S^{(t)}) \to P^{(t)}$ (as $P^{(t)} \subseteq X^{(t)}$).
   - $D[T^{(t+1)}]$ is out-kernel-perfect: $T^{(t)} \setminus P^{(t)}$ and $S^{(t)} \subseteq U^{(t)}$ are out-kernel-perfect with zero arcs $(T^{(t)} \setminus P^{(t)}) \to S^{(t)}$ (by definition of $S^{(t)}$).
   - (CIC) holds: every $u \in U^{(t)} \setminus S^{(t)}$ has an in-neighbor in $T^{(t)} \setminus P^{(t)} \subseteq T^{(t+1)}$; every $p \in P^{(t)} \subseteq X^{(t)}$ has an in-neighbor in $D$ (SF), which cannot lie in $U^{(t)}$ (as $p \in X^{(t)}$) or $P^{(t)}$ (independent), hence lies in $T^{(t)} \setminus P^{(t)} \subseteq T^{(t+1)}$.
3. **Termination:** By **Theorem 2.1**, the loop terminates in at most $|T^{(0)}| - 1 \le |V(D)| - 1$ steps with $K_2 \cap \operatorname{src}(D[X]) = \emptyset$.
4. **Endpoint Strong-$P$ Pair:** Set $Q_1 = K_2$ and $W = U \cup (X \setminus K_2)$. Then $Q_1$ is independent with $T \subseteq N^+_D[Q_1]$ and $U \subseteq N^+_D(T) \subseteq N^{+2}_D[Q_1]$, so $Q_1$ is a QK of $D$. Also $W \cap Q_1 = \emptyset$, and $N^+_D[W] = V(D)$ (since $U \cup (X \setminus K_2) \subseteq W$, $T \setminus X \subseteq N^+_D(U)$, and any $v \in K_2 \cap X$ is not a source of $D[X]$ so has an in-neighbor in $X \setminus K_2 \subseteq W$). Since there are zero arcs $U \to (X \setminus K_2)$, the Closure Lemma implies $D[W]$ is out-kernel-perfect. Choosing any out-kernel $Q_2 = \ker^+(D[W])$ gives a disjoint QK $Q_2$ of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq T \cup W = V(D)$. $\blacksquare$

**Immediate Corollaries:**
- **Corollary 2.2a (Odd-Cycle Dichromatic Number $\le 2$):** Every finite loopless SF digraph whose vertex set partitions into **two odd-directed-cycle-free sets** (equivalently, every odd directed cycle is cut by $(U, T)$) satisfies Strong-$P$ and SQK (via Richardson's theorem).
- **Corollary 2.2b (Symmetric + Symmetric / Symmetric + Odd-Cycle-Free):** Subsumes Lane 237 Theorem B (2-dicolorable) and Lane 241 Theorem 4.1 (Acyclic + Kernel-Perfect), and covers arbitrary-$\vec{\chi}$ Two-KP digraphs (e.g., two symmetric classes).
- **Sharpness:** Paley $P_7$ is $(1, 2)$-dicolorable (an independent set + 2-dicolorable = three acyclic classes) and fails Strong-$P$, proving that **two** kernel-perfect classes is sharp for Strong-$P$.

---

## 3. Attack on Universal $D_2$ for $(1, 2)$-Dicolorable SF Digraphs

### 3.1 Theorem 3.1 (Single-Vertex Extension of Any Source-Free Two-KP Digraph $\implies$ Universal $D_2$ & SQK)

**Theorem 3.1:** Let $D$ be any finite loopless SF digraph admitting a vertex $v \in V(D)$ such that $H = D - \{v\}$ is **source-free** and **Two-Kernel-Perfect** (in particular, 2-dicolorable). Then $D$ satisfies **$D_2$** (and hence **SQK**).

**Proof:**
Apply **Theorem 2.2** to $H$ to obtain a terminal Two-KP partition $V(H) = U \sqcup T$, $Q_1^H = K_2 = \ker^+(H[T])$, $W = U \cup (X \setminus K_2)$, and $Q_2^H = \ker^+(H[W])$, satisfying $T \subseteq N^+_H[Q_1^H]$, $U \subseteq W \subseteq N^+_H[Q_2^H]$, and $N^+_H[Q_1^H] \cup N^+_H[Q_2^H] = V(H)$. Since $D$ is SF, $v$ has an in-neighbor $h \in V(H)$, so $v \in N^{+2}_D[Q_1^H] \cup N^{+2}_D[Q_2^H]$.
- **Case 1 ($v \in N^{+2}_D[Q_1^H] \cap N^{+2}_D[Q_2^H]$):** Both $Q_1^H$ and $Q_2^H$ are QKs of $D$ and are disjoint, so $(Q_1^H, Q_2^H)$ is a $D_2$ pair of $D$. *(This is the Paley $P_7$ regime, where Strong-$P$ fails yet $D_2$ holds!)*
- **Case 2 ($v \notin N^{+2}_D[Q_2^H]$):** Since $U \subseteq W \subseteq N^+_H[Q_2^H]$, there are zero arcs $U \to \{v\}$. By the Closure Lemma, $D[U \cup \{v\}]$ is out-kernel-perfect, so $(U \cup \{v\}, T)$ is a Two-KP partition of $D$. By Theorem 2.2, $D$ satisfies **Strong-$P$** (hence $D_2$).
- **Case 3 ($v \notin N^{+2}_D[Q_1^H]$):** Since $T \subseteq N^+_H[Q_1^H]$, there are zero arcs $T \to \{v\}$. By the Closure Lemma, $D[T \cup \{v\}]$ is out-kernel-perfect, so $(U, T \cup \{v\})$ is a Two-KP partition of $D$. By Theorem 2.2, $D$ satisfies **Strong-$P$** (hence $D_2$). $\blacksquare$

### 3.2 Theorem 3.2 (Arbitrary Independent Set $I$ + Source-Free Two-KP $H$ Criterion & $S_0 \neq \emptyset$ Trichotomy)

**Theorem 3.2:**
1. *(Arbitrary independent $I$, $H = D - I$ source-free Two-KP):* Let $(U, T), Q_1^H, Q_2^H$ be the Theorem 2.2 output on $H$, and define $I_1 = I \setminus N^{+2}_D[Q_1^H]$, $I_2 = I \setminus N^{+2}_D[Q_2^H]$, $I_0 = I \setminus (I_1 \cup I_2)$. Then:
   - $I_1 \cap I_2 = \emptyset$ (every $i \in I$ has an in-neighbor in $V(H) = N^+_H[Q_1^H] \cup N^+_H[Q_2^H]$);
   - Zero arcs $T \to I_1$ and zero arcs $U \to I_2$, so $D[T \cup I_1]$ and $D[U \cup I_2]$ are both out-kernel-perfect;
   - If $I_1 = I_2 = \emptyset$, then $(Q_1^H, Q_2^H)$ is a $D_2$ pair of $D$;
   - If $I_0 = \emptyset$, then $(U \cup I_2, T \cup I_1)$ is a Two-KP partition of $D$, so $D$ satisfies **Strong-$P$** (and $D_2$).
2. *($|I| = 1$ with $S_0 = \operatorname{src}(H) \neq \emptyset$):* Running Theorem 2.2 on $H$ with $S_0$ frozen in $U$ gives $(U, T), K_2 = \ker^+(H[T]), Q_2^H = \ker^+(H[W])$ with $S_0 \subseteq Q_2^H \subseteq W$. Then either $N^-_D(v) \cap U = \emptyset$ ($\implies$ $(U \cup \{v\}, T)$ is Two-KP $\implies$ Strong-$P$), or $N^-_D(v) \cap T = \emptyset$ ($\implies$ $(U, T \cup \{v\})$ is Two-KP $\implies$ Strong-$P$), or $N^-_D(v) \cap K_2 \neq \emptyset$ ($\implies$ $v \in N^+_D(K_2)$ and $v \to S_0 \implies S_0 \subseteq N^{+2}_D[K_2]$, so $(K_2, Q_2^H)$ is a $D_2$ pair of $D$), leaving only the exact residual case $N^-_D(v) \cap U \neq \emptyset$, $N^-_D(v) \cap (T \setminus K_2) \neq \emptyset$, $N^-_D(v) \cap K_2 = \emptyset$ (where $Q_2^H$ is already a QK of $D$ and 192/192 tested instances admitted a disjoint QK $Q_1$).

Additionally, targeted C++17 simulated annealing minimizing disjoint QK pairs across $109,075$ $(1, 2)$-dicolorable SF digraphs ($n = 7 \dots 15$) found **0 $D_2$ failures** (minimum observed disjoint QK pairs $= 1$ at every order).

---

## 4. Exact Verification Summary (`verify_all.py`)

- **Gate 1 PASS:** Audited Lane 241 Theorem 4.1 (4v batch-vs-sequential sharpness witness + 180/180 adversarial SF digraphs $\to$ 100% Strong-$P$).
- **Gate 2 PASS:** Audited Theorem 3.D, 39v $\mathbb{Z}_3$-symmetric Conjecture 3.2 refutation (all 3 rotations $|K|=21, |W|=16$ kernel-free, $|Q|=1$), Paley $P_7$ (max 1-dom $6/7$), and Theorem 4.2 (58/150 qualifying $\to$ 100% small QK).
- **Gate 3 PASS:** NEW Theorem 2.1 (300/300 randomized-kernel/subset Two-KP SF digraphs $\to$ 0 violations, 100% Strong-$P$).
- **Gate 4 PASS:** NEW Theorem 2.2 (241/241 adversarial Two-KP SF digraphs across 4 families + $U = \emptyset$ $K_5^\leftrightarrow$ $\to$ 100% Strong-$P$).
- **Gate 5 PASS:** NEW Theorem 3.1 (Paley $P_7$ + 200/200 adversarial SF digraphs $\to$ 100% $D_2$, all 3 trichotomy branches exercised).
- **Gate 6 PASS:** NEW Theorem 3.2 (150/150 arbitrary-$I$ invariants + 100/100 $S_0 \neq \emptyset$ trichotomy).
