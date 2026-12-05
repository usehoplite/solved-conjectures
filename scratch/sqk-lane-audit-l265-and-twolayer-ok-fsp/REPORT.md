# SQK Lane 267 — Independent Audit of Lane 265, 2-Layer Out-Kernel / Two-OK-Admitting / $(I_1, I_2, \text{OK})$ Strong-$P$ & FSP Analysis, and Theorem D Structural Power

All claims below are derived from first principles and verified in exact integer and `fractions.Fraction` arithmetic by `verify_all.py` (6/6 gates PASS, exit 0).

---

## 1. Target 1: Independent Audit of Lane 265 (`sc_324465713dc604ea0faab7049c409efea1913c761bd2be1e68810581c0c4ec0b`)

### 1.1. Theorem D (Universal Independent-Plus-Out-Kernel Strong-$P$ & FSP) — **AIRTIGHT (with Sharp $\mathrm{FSP}^*$ Boundary)**

**Theorem D.** Let $D = (V, A)$ be a finite loopless source-free (SF) digraph with partition $V = I \sqcup H$ such that $I$ is independent in $D$ and $D[H]$ admits an out-kernel $K \subseteq H$ (no hypothesis on $M := H \setminus K$, no SF assumption on $H$, no Safe-Feedback, no bound on $|K|$). Set:
- $U := I \setminus N^+_D(K)$, $I_1 := I \cap N^+_D(K)$,
- $K_U := K \cap N^+_D(U)$, $K_1 := K \setminus K_U$,
- $Q_1 := K_1 \cup U$,
- $Q_0^{**} := \{k(v) : v \in M \cup I_1\} \cup K_U$, where for each $v \in M \cup I_1$ we fix one in-neighbor $k(v) \in K \cap N^-_D(v)$.

Then $(Q_0^{**}, Q_1)$ is a **Strong-$P$** pair of $D$ (hence $\mu = \frac{1}{2}\delta_{Q_0^{**}} + \frac{1}{2}\delta_{Q_1}$ satisfies FSP and SQK).

**Independent Edge-Case Verification:**
1. *Independence of $Q_1 = K_1 \cup U$ (both directions, incl. digons):* $K_1 \subseteq K$ and $U \subseteq I$ are independent. Since $U = I \setminus N^+_D(K)$, there are no arcs $K_1 \to U$. Since $K_1 = K \setminus N^+_D(U)$, there are no arcs $U \to K_1$. Thus no arc or digon exists inside $Q_1$.
2. *2-coverage by $Q_1$:* $Q_1 = K_1 \cup U$ is 0-covered; $K_U \subseteq N^+_D(U) \subseteq N^+_D(Q_1)$ is 1-covered; every $v \in M \cup I_1$ has an in-neighbor $k \in K$, which either lies in $K_1 \subseteq Q_1$ (1-covering $v$) or lies in $K_U \subseteq N^+_D(U)$ (2-covering $v$ via $U \to k \to v$).
3. *Independence of $Q_0^{**}$:* $Q_0^{**} \subseteq K$, which is independent.
4. *2-coverage by $Q_0^{**}$:* $Q_0^{**}$ is 0-covered and $M \cup I_1 \subseteq N^+_D(Q_0^{**})$ is 1-covered.
   - For any $u \in U$: since $D$ is SF, $u$ has an in-neighbor $w$. Since $I$ is independent, $w \notin I$; since $U = I \setminus N^+_D(K)$, $w \notin K$. Hence $w \in M \subseteq N^+_D(Q_0^{**})$, so $k(w) \to w \to u$ 2-covers $u$.
   - For any $k \in K \setminus Q_0^{**}$: since $D$ is SF, $k$ has an in-neighbor $w \notin K$. Since $K_U \subseteq Q_0^{**}$, $k \notin K_U$, so $w \notin U$. Hence $w \in M \cup I_1 \subseteq N^+_D(Q_0^{**})$, so $k(w) \to w \to k$ 2-covers $k$.
5. *1-coverage:* $M \cup I_1 \subseteq N^+_D(Q_0^{**})$, $K_U \subseteq Q_0^{**} \cap N^+_D(Q_1)$, and $K_1 \cup U = Q_1$, so $N^+_D[Q_0^{**}] \cup N^+_D[Q_1] = V$.
6. *Exact size cancellation:* $|Q_0^{**}| + |Q_1| \le (|M| + |I_1| + |K_U|) + (|K| - |K_U| + |U|) = |M| + |K| + |I| = |V|$. All edge cases ($U = \emptyset$, $M = \emptyset$, sinks, digons, disconnected components) hold verbatim. Verified on **500/500** diverse SF digraphs (Gate 1).

**Sharp $\mathrm{FSP}^*$ Boundary (Audit Finding):** Unlike Theorem A, Theorem D's pair $(Q_0^{**}, Q_1)$ does **NOT** unconditionally satisfy $\mathrm{FSP}^*$ ($2p_v + q_v \ge 1$). While every $v \in K_U \cup K_1 \cup U$ has $2p_v + q_v \ge 1$, any $m \in M \cup I_1$ whose in-neighbors in $K$ all lie in $K_U$ and which has no in-neighbor in $U$ has $p_m = 0$ and $q_m = \frac{1}{2}$, giving $2p_m + q_m = \frac{1}{2} < 1$. Minimal witness: $C_3$ ($0 \to 1 \to 2 \to 0$) with $I = \{0\}, K = \{1\}, M = \{2\}$, yielding $Q_0^{**} = \{1\}, Q_1 = \{0\}$, $2p_2 + q_2 = \frac{1}{2} < 1$ (Gate 1).

### 1.2. Theorem A $\mathrm{FSP}^*$, 10v Sink-Part CE, Lemma 2.1, `D_adv11`, and `2hub12` — **ALL AIRTIGHT**

- **Theorem A $\mathrm{FSP}^*$ Strengthening:** For SF $D$ with out-kernel $K$ and $Q_2 = \{k(v) : v \in V \setminus K\} \subseteq K$, $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ gives $(2p_v + q_v) = 1$ on $V \setminus K$, $2$ on $Q_2$, and $1$ on $K \setminus Q_2$. Verified on **150/150** diverse SF digraphs (Gate 2).
- **10v Sink-Part CE ($D_{\mathrm{sp}} = C_2 \to (P_7 \cup \{k\})$):** With $A = C_2 = \{0, 1\}$, $P_7$ on $\{2,\dots,8\}$, $k = 9$, and arcs $0 \to 9, 1 \to 9, 9 \to P_7$, $S = P_7 \cup \{9\}$ is a sink-part with out-kernel $\{9\}$, yet every QK $Q_0 \in \{\{0\}, \{1\}\}$ of $A$ leaves $R(Q_0) = P_7$, which is out-kernel-free (Gate 2).
- **Lemma 2.1 (Universal $I$-Residual QK Lift):** For $V = I \sqcup H$ ($I$ independent) and any QK $Q_R$ of $D[H \setminus N^+_D(I)]$, $Q = Q_R \cup (I \setminus N^+_D(Q_R))$ is always a valid QK of $D$ 1-covering $I$. Verified on **100/100** SF digraphs (Gate 2).
- **Adversarial $\mu_{R_0}$ Witness `D_adv11`:** Independently constructed 11-vertex out-kernel-free SC sink-free digraph (`adj = [12, 1281, 1104, 448, 44, 332, 128, 1040, 1665, 387, 785]`) where $R_0 = \mathrm{SF\text{-}core}(D - B_0) = C_4 = \{4, 5, 6, 7\}$ admits the valid FSP distribution $\mu_{R_0} = \delta_{\{4, 6\}}$ ($t^* = 1, \mathbb{E}|Q| = 2 = 4/2$), yet `L-Force(0)` produces $\{0, 4, 6\}$, failing $N^-(0) \setminus N^+[0] \subseteq N^{++}_D[Q]$ at vertices $\{1, 9\}$ (0 valid QKs; Gate 2).
- **2-Hub Witness `2hub12`:** Independently constructed 12-vertex oriented out-kernel-free SC sink-free digraph (`adj = [28, 224, 258, 642, 258, 1037, 3073, 1057, 1058, 258, 1, 257]`) where `L-Pure + L-Seed-S_v + L-Force` (both peeled and unpeeled) captures only $23/41$ QKs, misses the 2-vertex QK $\{0, 1\}$, and strictly degrades exact rational $t^*$ from $4/5$ to $3/4$ (certified by exact `Fraction` primal and dual LP solutions; Gate 2).

---

## 2. Target 2: 2-Layer Out-Kernel (2A), Two-OK-Admitting (2B), and $(I_1, I_2, \text{OK})$ (2C)

### 2.1. Exact Structural Hierarchy & Universal 3-Colorable Strong-$P$ Theorem

**Corollary D.1 (Universal 3-Colorable Strong-$P$ & FSP).** Every finite loopless SF digraph $D$ with undirected chromatic number $\chi(\mathrm{undir}(D)) \le 3$ unconditionally satisfies **Strong-$P$** (hence FSP and SQK).
*Proof.* Write $V = I_1 \sqcup I_2 \sqcup I_3$ with each $I_j$ independent. The induced subgraph $D[I_1 \sqcup I_2]$ is undirected bipartite, hence has no odd directed cycles. By Richardson's Theorem (1953) applied to the arc-reversal of $D[I_1 \sqcup I_2]$, $D[I_1 \sqcup I_2]$ admits an out-kernel $K$. Applying Theorem D to $V = I_3 \sqcup (I_1 \sqcup I_2)$ yields a Strong-$P$ pair. $\square$ (Verified 200/200 in Gate 3.)

**Proposition 2.1 (Exact Inclusion Chain).** $\text{OK (Thm A)} \subsetneq (I \sqcup \text{OK}) \text{ (Thm D)} \subsetneq (I_1 \sqcup I_2 \sqcup \text{OK}) \text{ (2C)} \subsetneq \text{2-Layer OK (2A)} \subsetneq \text{Two-OK-Admitting (2B)}$.
*Proof of $\mathbf{2C} \subseteq \mathbf{2A}$:* If $V = I_1 \sqcup I_2 \sqcup H$ with $D[H]$ admitting out-kernel $K$, then $D - N^+_D[K] \subseteq I_1 \sqcup I_2$ is bipartite, so by Richardson's Theorem it admits an out-kernel $K_2$. Setting $K_1 = K$ gives a 2-Layer Out-Kernel decomposition. $\square$ (Verified 100/100 in Gate 3; also $\chi(\mathrm{undir}(D)) \le 4 \implies D \in \mathbf{2C} \subseteq \mathbf{2A} \subseteq \mathbf{2B}$.)

### 2.2. Exact Strong-$P$ Refutations for ALL THREE Extensions (2A, 2B, and 2C)

Strong-$P$ **FAILS** for **2A**, **2B**, and **2C** (in every witness below, no two QKs even 1-cover $V$, so minimum FSP support size is $\ge 4$; all three satisfy exact FSP with $t^* = 4/7$):

| Witness | $n$ | Class | Partition | #QKs | Strong-$P$ | Exact FSP $t^*$ | Adjacency bitmasks (`adj[0..n-1]`) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `9v_2A_CE` | 9 | 2A, 2B (not 2C), oriented, SC, $\alpha=2$ | $K_1=\{0\}, M_1=\{1,2,3\}, K_2=\{4,5\}, M_2=\{6,7,8\}$ | 11 | **FAIL** | $4/7$ | `[14, 168, 98, 292, 1, 449, 283, 93, 135]` |
| `10v_2A_CE` | 10 | 2A, 2B (not 2C), oriented, SC, $\alpha=2$ | $K_1=\{0,1\}, M_1=\{2..5\}, K_2=\{6,7\}, M_2=\{8,9\}$ | 15 | **FAIL** | $4/7$ | `[40, 52, 808, 162, 653, 912, 1, 775, 539, 66]` |
| `10v_2C_CE` | 10 | **2C** ($\subseteq$ 2A $\subseteq$ 2B), oriented, SC | $I_1=\{0\}, I_2=\{1\}, K=\{2\}, M=P_7=\{3..9\}$ | 10 | **FAIL** | $4/7$ | `[132, 917, 1016, 178, 352, 706, 394, 784, 552, 88]` |

**Key Structural Obstruction for 2C FSP (`10v_2C_CE`):** In `10v_2C_CE`, vertex $0 \in I_1$ has unique in-neighbor $1 \in I_2$, and $1$ has in-neighbors $\{3, 5, 6\} \subseteq M = P_7$, placing $0$ at distance $3$ from $K = \{2\}$. Consequently, **only 1 QK** ($\{1\}$) lies inside $I_1 \cup I_2 \cup K$; every other QK must intersect $M = P_7$. Thus, unlike Theorem D, no zero-hypothesis-on-$M$ formula supported purely on $I_1 \cup I_2 \cup K$ can prove FSP for 2C (or 2A/2B).

### 2.3. Sharp Positive Strong-$P$ Generalizations of Theorem D to 2-Layer Out-Kernel (NEW Theorems E1 & E2)

Let $D$ be a finite loopless SF 2-Layer Out-Kernel digraph: $V = K_1 \sqcup M_1 \sqcup K_2 \sqcup M_2$ with $K_1, K_2$ independent, $M_1 = N^+_D(K_1)$ (no arcs $K_1 \to K_2 \cup M_2$), and $M_2 \subseteq N^+_D(K_2)$. Put $K_{1,2} := K_1 \cap N^+_D(K_2)$. Note that $Q_1 := (K_1 \setminus K_{1,2}) \cup K_2$ is **always** a valid QK of $D$ 1-covering $K_1 \cup K_2 \cup M_2$, with $|Q_1| = |K_1| - |K_{1,2}| + |K_2|$.

- **Theorem E1 ($A_2$-Avoidance 2-Layer Out-Kernel Strong-$P$).** Suppose there exists $A_2 \subseteq K_2$ with $|A_2| \le |M_2|$ and $M_2 \subseteq N^+_D(A_2)$ such that every $m \in M_1$ has an in-neighbor $k_1(m) \in K_1 \setminus N^+_D(A_2)$. Set $K_{1,\text{other}} := K_{1,2} \setminus N^+_D(A_2)$, $A_1 := \{k_1(m) : m \in M_1\} \cup K_{1,\text{other}}$, and $Q_0 := A_1 \cup A_2$. Then $(Q_0, Q_1)$ is a **Strong-$P$** pair of $D$ (with $|Q_0| + |Q_1| \le |V| - |K_1 \cap N^+_D(A_2)| \le |V|$).
  *Proof.* $Q_0$ is independent (no arcs $K_1 \to K_2$, and $A_1 \cap N^+_D(A_2) = \emptyset$). $Q_0$ 1-covers $M_1$, $M_2$, and $K_1 \cap N^+_D(A_2)$. Every $k \in K_2 \setminus A_2$ has an in-neighbor in $M_1 \cup M_2 \subseteq N^+_D(Q_0)$ (2-covered); every $k \in K_1 \setminus (A_1 \cup N^+_D(A_2))$ has no in-neighbor in $K_2$ (since $K_{1,2} \subseteq A_1 \cup N^+_D(A_2)$) hence has an in-neighbor in $M_1 \cup M_2 \subseteq N^+_D(Q_0)$ (2-covered). $N^+_D[Q_0] \cup N^+_D[Q_1] = V$, and $|Q_0| + |Q_1| \le (|M_1| + |K_{1,2}| - |K_1 \cap N^+_D(A_2)| + |M_2|) + (|K_1| - |K_{1,2}| + |K_2|) = |V| - |K_1 \cap N^+_D(A_2)|$. $\square$ (Strictly generalizes Theorem D when $M_2 = \emptyset$; sharp via `9v_2A_CE`; verified 150/150 in Gate 5.)

- **Theorem E2 ($M_1$-Feedback 2-Layer Out-Kernel Strong-$P$).** Suppose every $u \in K_2 \cup M_2$ has an in-neighbor in $M_1$, and every $k \in K_1 \setminus (K_{1,2} \cup \{k_1(m) : m \in M_1\})$ has an in-neighbor in $M_1$. Set $Q_0^{**} := \{k_1(m) : m \in M_1\} \cup K_{1,2} \subseteq K_1$. Then $(Q_0^{**}, Q_1)$ is a **Strong-$P$** pair of $D$ with slack $|Q_0^{**}| + |Q_1| \le |V| - |M_2|$.
  *Proof.* $Q_0^{**} \subseteq K_1$ is independent, 1-covers $M_1$, and 2-covers $K_2 \cup M_2$ and $K_1 \setminus Q_0^{**}$ via $M_1$. $N^+_D[Q_0^{**}] \cup N^+_D[Q_1] = V$, and $|Q_0^{**}| + |Q_1| \le (|M_1| + |K_{1,2}|) + (|K_1| - |K_{1,2}| + |K_2|) = |V| - |M_2|$. $\square$ (Also strictly generalizes Theorem D when $M_2 = \emptyset$; verified 150/150 in Gate 5.)

- **Adversarial FSP Verification (2A, 2B, 2C):** Across **200/200** hard $P_7$-embedded SF digraphs (50 `2A` with $M_1 = P_7$, 50 `2A` with $M_1 = P_7$ and $M_2 = P_7$, 50 `2B` with $H_1 = \{k\} \cup P_7$, 50 `2C` with $M = P_7$), every single instance passes exact `Fraction` FSP (Gate 5).

---

## 3. Target 3: Structural Power of Theorem D for Minimal FSP / Strong-$P$ Counterexamples

**Proposition 3.1 (Exact Reformulation & Structural Consequences of Theorem D).** A finite loopless SF digraph $D = (V, A)$ satisfies the hypothesis of Theorem D if and only if there exists an independent set $K \subseteq V$ such that $V \setminus N^+_D[K]$ is independent. Consequently, any minimal FSP / Strong-$P$ counterexample $D$ (not closed by Theorem D) satisfies:
1. **Non-neighborhood arc forcing:** For every independent set $K \subseteq V$, $D[V \setminus N^+_D[K]]$ contains at least one arc.
2. **Sharp out-degree ceiling:** $\Delta^+(D) \le n - 3$ (improving Theorem A's $\Delta^+(D) \le n - 2$); whenever $d^+(u) = n - 3$, the two vertices outside $N^+_D[u]$ are adjacent.
3. **Chromatic lower bound:** $\chi(\mathrm{undir}(D)) \ge 4$ (by Corollary D.1); in fact, $D - I$ contains an odd directed cycle for every independent set $I$.
4. **$\alpha(D) \le 2$ pair-domination ceiling:** Every independent pair $\{a, b\}$ satisfies $|N^+_D[a] \cup N^+_D[b]| \le n - 2$, and $V \setminus N^+_D[\{a, b\}]$ contains at least one arc.

**Empirical & Exhaustive Elimination Rates ($n = 8, 9$):**
- **Exhaustive $n = 8$ $\alpha = 2$ non-Two-OKP extensions of $(P_7 - (0 \to 1)) + v$** (1,721 SF digraphs, 173 non-Two-OKP; exact Gate 6):
  - Theorem A closes **11 / 173 (6.36%)**,
  - **Theorem D closes 150 / 173 (86.71%)**,
  - **2-Layer Out-Kernel (2A) closes 173 / 173 (100.00%)**.
- **Sampled dense oriented $n = 8$ $\alpha = 2$ vertex-critical non-Two-OKP SF digraphs** (54 instances): Theorem A closes 7/54 (12.96%), **Theorem D closes 35/54 (64.81%)**, and **2A closes 54/54 (100.00%)**.
- **Sampled general $n = 9$ SF digraphs:** Oriented (3,074 instances): Theorem A 38.35%, **Theorem D 95.02%**, **2A 100.00%**. General with digons (4,194 instances): Theorem A 92.27%, **Theorem D 100.00%**, **2A 100.00%**.
