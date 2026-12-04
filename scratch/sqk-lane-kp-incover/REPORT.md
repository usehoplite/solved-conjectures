# Audit & Extensions of Max-Weight-IS Split + Out-Kernel-Perfect In-Cover Avoidance

## Executive Summary

We audited Lemmas A and B, their consequences for Full FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$) and Simultaneous FSQK+WLQK ($\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$), the exact 2-kernel-perfect vertex threshold $n_0$, the Universal Pair-Split Conjecture, and fractional generalizations.

**Headline outcomes:**

1. **Lemma A (2-QK Max-Weight-IS Split) and Lemma B (Universal Out-Kernel-Perfect In-Cover Avoidance) are both unconditionally true** for all finite loopless digraphs (including digons and all empty-set edge cases), with the explicit terminology clarification that Lemma B requires **out-kernel-perfectness** (every induced subdigraph has an out-dominating 1-kernel $K$ with $V \subseteq N^+[K]$).
2. **Lemma C (Universal 2-KP Theorem for $|V| \le 6$) — PROVED UNCONDITIONALLY (4-line pigeonhole proof, zero computer assistance):** Every finite loopless digraph on $n \le 6$ vertices (allowing arbitrary non-edges and digons) partitions into two out-kernel-perfect subdigraphs. Moreover, **$n_0 = 7$ is the exact sharpness threshold** ($\mathrm{Paley}_7$ is non-2-KP; exhaustively, 7,520 of $2^{21} = 2,097,152$ labeled 7-vertex tournaments are non-2-KP).
3. **Theorem 1 (2-KP / 4-Colorable / $\vec{\chi} \le 2$ Full FSQK & Simultaneous FSQK+WLQK) and Theorem 2 ($\alpha(D) \le 6$ Full FSQK) — BOTH PROVED UNCONDITIONALLY:**
   - Every 2-out-kernel-perfect source-free digraph $D$ (including all 4-colorable and all $\vec{\chi}(D) \le 2$ digraphs) satisfies both $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ and $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$.
   - **Every source-free digraph $D$ with $\alpha(D) \le 6$ satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$** (and hence Full SQK $2|Q| \le |V|$).
4. **Universal Pair-Split Conjecture — REFUTED by an infinite family ($\mathrm{Paley}_p^+$, $p \equiv 3 \pmod 4, p \ge 7$), including $\vec{\chi}(\mathrm{Paley}_7^+) = 3$:** On $\mathrm{Paley}_7^+$ ($|V|=14$), no two QKs avoid $Q = \{l_0, \dots, l_6\}$ simultaneously (best 2-QK cover of $V(\mathrm{Paley}_7)$ is $6/7 < 1$); on $\mathrm{Paley}_{11}^+$, best 2-QK cover is $9/11 < 1$; in general, $3(p+1)/4 < p$. Empirical stress tests on 5-colorable source-free digraphs found 0/3,500 Pair-Split failures (unproved; open for $\chi \le 5$).
5. **BREAKTHROUGH — Lemma A\* (Fractional Max-Weight-IS Split Criterion) & Exact IS-Support Equivalence — PROVED UNCONDITIONALLY (8-line step-function integral proof):**
   - For ANY graph $G$, ANY $w \in \Delta(V)$, ANY max-$w$-weight IS $Q$, and ANY $\mu \in \Delta(\mathcal{I}(G))$ with marginals $p(v) = \Pr_{F \sim \mu}[v \in F]$:
     $$\mathbb{E}_{F \sim \mu}[w(F)] \le \frac{1}{2} + \sum_{q \in Q} w(q) \max\!\left(0,\, p(q) - \frac{1}{2}\right).$$
     In particular, **$p(q) \le 1/2$ for all $q \in Q \implies \mathbb{E}_{F \sim \mu}[w(F)] \le 1/2$**.
   - **Exact Equivalence (Theorem 4):** $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ holds **if and only if** every independent set $Q \in \mathcal{I}(D)$ admits $\mu \in \Delta(\mathcal{Q}(D))$ with $\Pr_{F \sim \mu}[q \in F] \le 1/2$ for all $q \in Q$ (equivalently, it suffices to verify $\min_{F \in \mathcal{Q}(D)} w'(F) \le 1/2$ only for weightings $w'$ supported on an independent set!).
   - **Theorem 3 ($\chi_{\mathrm{KP}, f}(D) \le 2 \implies \mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$):** Strictly generalizes 2-KP and 4-colorable digraphs to fractional 2-out-KP digraphs, including 5-chromatic digraphs such as orientations of the Kneser graph $KG(7, 2)$ ($\chi = 5$, $\chi_{\mathrm{KP}, f} \le 21/11 < 2$).
   - **Sharp barrier for 1-step KP in-cover avoidance:** On $\mathrm{Paley}_7^+$, Lemma A\* succeeds with exact $\mathrm{val}_{\mathrm{FSQK}}(\mathrm{Paley}_7^+) = 3/7 < 1/2$, while 1-step KP in-cover avoidance (Lemma B alone) caps at $3/7 < 1/2$ because $\alpha_{\mathrm{KP}}(\mathrm{Paley}_7) = 3$. For $k$-KP / $\vec{\chi} \le 3$ / 6-colorable digraphs, Lemma A\* + Lemma B unconditionally gives $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1 - 1/k$ (i.e. $2/3$ for $k = 3$); reaching $1/2$ for $\vec{\chi} \le 3$ requires 2-step / king-domination avoidance beyond Lemma B.

---

## 1. Complete Proofs of Core Lemmas and Theorems

### Lemma A (2-QK Max-Weight-IS Split Criterion)
Let $D$ be any finite loopless digraph, $w \in \Delta(V(D))$, and $Q \in \mathcal{I}(D)$ a maximum-$w$-weight independent set. If $F_1, F_2 \in \mathcal{I}(D)$ satisfy $F_1 \cap F_2 \cap Q = \emptyset$, then $w(F_1) + w(F_2) \le 1$ and $\min(w(F_1), w(F_2)) \le 1/2$.

**Audit:** Completely valid, including digons and degenerate cases ($F_1 = F_2$, $Q = \emptyset$, zero weights). Let $I = F_1 \cap F_2$, $A = F_1 \cap Q$, $B = F_2 \cap Q$. Pairwise disjointness holds since $F_1 \cap F_2 \cap Q = \emptyset$. Any two vertices of $I \cup A \cup B$ lie together in one of the three independent sets $F_1 \supseteq I \cup A$, $F_2 \supseteq I \cup B$, or $Q \supseteq A \cup B$, so $I \cup A \cup B$ is independent even in the presence of digons. Maximality of $w(Q)$ gives $w(I) \le w(Q \setminus (A \cup B))$, and since $Q \setminus (A \cup B)$ is disjoint from $F_1 \cup F_2$, $w(F_1) + w(F_2) = w(F_1 \cup F_2) + w(I) \le w(V) = 1$.

### Lemma A\* (Fractional Max-Weight-IS Split Criterion — New Universal Theorem)
Let $G$ be any finite graph, $w \in \Delta(V(G))$, $Q \in \mathcal{I}(G)$ a maximum-$w$-weight independent set, and $\mu \in \Delta(\mathcal{I}(G))$ any probability distribution over independent sets with vertex marginals $p(v) := \Pr_{F \sim \mu}[v \in F]$. Then

```math
\mathbb{E}_{F \sim \mu}[w(F)] \le \frac{1}{2} + \sum_{q \in Q} w(q)\,\max\!\left(0,\, p(q) - \frac{1}{2}\right).
```

In particular, if $p(q) \le 1/2$ for all $q \in Q$, then $\mathbb{E}_{F \sim \mu}[w(F)] \le 1/2$.

**Proof:**
For each $t \in [0, 1/2)$, define
$$X_t := \{x \in V \setminus Q : p(x) > 1 - t\}, \qquad Y_t := \{q \in Q : p(q) > t\}.$$
Then $X_t \cap Y_t = \emptyset$ and $X_t \cup Y_t$ is an independent set in $G$:
- $Y_t \subseteq Q$ is independent.
- For distinct $x, x' \in X_t$, $p(x) + p(x') > 2(1 - t) > 1$, so $\Pr_{F \sim \mu}[x, x' \in F] > 0$; thus $x, x'$ lie in a common independent set and are non-adjacent.
- For $x \in X_t$ and $q \in Y_t$, $p(x) + p(q) > (1 - t) + t = 1$, so $\Pr_{F \sim \mu}[x, q \in F] > 0$; thus $x, q$ are non-adjacent.

By maximality of $w(Q)$, $w(X_t) + w(Y_t) = w(X_t \cup Y_t) \le w(Q)$ for all $t \in [0, 1/2)$. Integrating this piecewise-constant inequality over $t \in [0, 1/2)$ (a finite sum over intervals between critical thresholds) gives:
- $\int_0^{1/2} \mathbf{1}[p(x) > 1 - t]\,dt = \max(0, p(x) - 1/2)$ for every $x \in V \setminus Q$;
- $\int_0^{1/2} \mathbf{1}[p(q) > t]\,dt = \min(p(q), 1/2) = p(q) - \max(0, p(q) - 1/2)$ for every $q \in Q$.

Hence
$$\sum_{x \in V \setminus Q} w(x)\max\!\left(0, p(x) - \frac{1}{2}\right) + \sum_{q \in Q} w(q)p(q) \le \frac{1}{2}w(Q) + \sum_{q \in Q} w(q)\max\!\left(0, p(q) - \frac{1}{2}\right).$$
Using $p(x) \le \frac{1}{2} + \max(0, p(x) - \frac{1}{2})$ for all $x \in V \setminus Q$ and $w(V \setminus Q) + w(Q) = 1$ yields the claimed bound. $\square$

*(Notice that Lemma A is the special case of Lemma A\* with $\mu = \frac{1}{2}\delta_{F_1} + \frac{1}{2}\delta_{F_2}$, where $F_1 \cap F_2 \cap Q = \emptyset \iff p(q) \le 1/2$ for all $q \in Q$!)*

### Lemma B (Universal Out-Kernel-Perfect In-Cover Avoidance)
In any finite loopless digraph $D$, for any $E \subseteq V(D)$ and any $U \subseteq V(D) \setminus E$ such that $E \subseteq N^+_D(U)$ and $D[U]$ is **out-kernel-perfect**, there exists $F \in \mathcal{Q}(D)$ with $F \cap E = \emptyset$.

**Audit:** Completely valid, including digons and all empty-set edge cases ($E = \emptyset$, $U = \emptyset$, $R = \emptyset$, $U' = \emptyset$).
- Set $R = V(D) \setminus N^+_D[U]$ and take any $Q' \in \mathcal{Q}(D[R])$ (with $Q' = \emptyset$ if $R = \emptyset$).
- Set $U' = U \setminus N^+_D(Q')$. Since $D[U]$ is out-kernel-perfect, $D[U']$ has an out-kernel $K_U$ (with $K_U = \emptyset$ if $U' = \emptyset$).
- Set $F = Q' \cup K_U$.
- $F \cap E = \emptyset$: $Q' \subseteq R$ is disjoint from $N^+_D[U] \supseteq E$, and $K_U \subseteq U$ is disjoint from $E$.
- Independence (digon-safe): $Q'$ and $K_U$ are independent; there are no arcs $Q' \to K_U$ since $K_U \subseteq U \setminus N^+_D(Q')$, and no arcs $K_U \to Q'$ since $Q' \subseteq V \setminus N^+_D[U]$ and $K_U \subseteq U$.
- 2-domination: $R$ is 2-dominated by $Q'$; $U \cap N^+_D(Q')$ is 1-dominated by $Q'$; $U'$ is 1-dominated by $K_U$; hence all of $U$ is 1-dominated by $F$, and therefore all of $N^+_D(U) \supseteq E$ is 2-dominated by $F$.

### Lemma C (Universal 2-Out-KP Theorem for $|V| \le 6$)
Every finite loopless digraph $D$ on $n \le 6$ vertices (allowing arbitrary non-edges and digons) admits a partition $V(D) = U_1 \sqcup U_2$ with both $D[U_1]$ and $D[U_2]$ out-kernel-perfect.

**Proof:**
1. For $n \le 5$, pad with $6 - n$ isolated vertices (out-KP is hereditary).
2. A 3-vertex loopless digraph $H$ is out-KP if and only if $H \not\cong \vec{C}_3$ (exact 3 single arcs, 0 digons, 0 non-edges): every 1- and 2-vertex digraph has an out-kernel; on 3 vertices, if some $v$ has $d^+(v)=2$ then $\{v\}$ is an out-kernel, and if all $d^+(v) \le 1$, any non-edge $\{a,b\}$ yields an out-kernel ($\{a,b\}$, $\{b,c\}$, $\{a,c\}$, or $\{a,b,c\}$), leaving only semicomplete digraphs with $d^+ \equiv 1$, i.e. $\vec{C}_3$.
3. Given any 6-vertex digraph $D$, convert each non-edge and each digon arbitrarily into a single directed arc to obtain a 6-vertex tournament $T$. Every induced $\vec{C}_3$ of $D$ has 3 single arcs and 0 digons/non-edges, so it remains a directed 3-cycle of $T$.
4. By convexity of $x \mapsto \binom{x}{2}$ with $\sum_{v \in V(T)} d^+_T(v) = \binom{6}{2} = 15$,
   $$c_3(D) \le c_3(T) = \binom{6}{3} - \sum_{v \in V(T)} \binom{d^+_T(v)}{2} \le 20 - \left(3\binom{3}{2} + 3\binom{2}{2}\right) = 8.$$
5. Each induced $\vec{C}_3$ spoils at most one of the $\frac{1}{2}\binom{6}{3} = 10$ unordered partitions $\{U_1, U_2\}$ of $V(D)$ into two 3-subsets. Since $c_3(D) \le 8 < 10$, at least 2 partitions have neither part isomorphic to $\vec{C}_3$, so both parts are out-KP. $\square$

*(Note on 4-vertex digraphs: an earlier draft claimed 4-vertex digraphs are out-KP iff induced-$\vec{C}_3$-free. Exhaustive verification of all $4^6 = 4,096$ 4-vertex digraphs shows this holds for **oriented** 4-vertex graphs, but fails for general digraphs with digons on exactly 6 labeled copies of the semicomplete $C_4$ with 2 diagonal digons. Lemma C does not use 4-vertex parts at all — it uses a 3+3 partition, where the 3-vertex characterization holds for ALL digraphs including digons.)*

### Consequences (Theorems 1–4)

- **Theorem 1 (2-Out-KP / 4-Colorable / $\vec{\chi} \le 2$):** If $V(D) = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ out-KP and $D$ is source-free, then for every $Q \in \mathcal{I}(D)$, $U_i = V_i \setminus Q$ are out-KP and cover $Q$, so Lemmas A + B yield $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. Since $H^+$ remains 2-out-KP (for any partition $V(H) = V_1 \sqcup V_2$, placing each sink $l_v$ in the opposite part keeps both parts out-KP, as sinks have out-degree 0 and cannot lie on any directed cycle), **$\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$** (simultaneous FSQK+WLQK) holds for all 2-out-KP / 4-colorable / $\vec{\chi} \le 2$ source-free digraphs.
- **Theorem 2 ($\alpha(D) \le 6$ Full FSQK):** For every finite loopless source-free digraph $D$ with $\alpha(D) \le 6$, every independent set $Q$ has an in-cover $U \subseteq V \setminus Q$ of size $|U| \le |Q| \le 6$. By Lemma C, $U = U_1 \sqcup U_2$ is 2-out-KP; Lemmas A + B immediately give $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ (and Full SQK).
- **Theorem 3 (Fractional 2-Out-KP: $\chi_{\mathrm{KP}, f}(D) \le 2$):** If $D$ is source-free and admits a distribution $\nu$ over out-KP subsets $U \subseteq V(D)$ with $\Pr_{U \sim \nu}[v \in U] \ge 1/2$ for all $v \in V(D)$, then for any $Q \in \mathcal{I}(D)$, $U \setminus Q$ is out-KP and covers each $q \in Q$ via an in-neighbor with probability $\ge 1/2$. Lemmas A\* + B yield $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. This strictly extends beyond 4-colorable graphs — e.g., any source-free orientation of the 5-chromatic Kneser graph $KG(7, 2)$ ($\chi = 5$, $\chi_{\mathrm{KP}, f} \le 21/11 < 2$).
- **Theorem 4 (Exact IS-Support Equivalence for Full FSQK):** For every finite loopless digraph $D$:
  $$\mathrm{val}_{\mathrm{FSQK}}(D) \le \frac{1}{2} \iff \forall Q \in \mathcal{I}(D),\; \exists \mu \in \Delta(\mathcal{Q}(D)) \text{ s.t. } \forall q \in Q,\; \Pr_{F \sim \mu}[q \in F] \le \frac{1}{2} \iff \max_{w' \in \Delta(V):\,\mathrm{supp}(w') \in \mathcal{I}(D)} \min_{F \in \mathcal{Q}(D)} w'(F) \le \frac{1}{2}.$$
  Proof: $(\Rightarrow)$ is trivial; $(\Leftarrow)$ follows directly from von Neumann's minimax theorem on $(\Delta(Q), \Delta(\mathcal{Q}(D)))$ combined with Lemma A\*.

---

## 2. Computational Verification & Stress-Test Results

All exact-`Fraction` verifications are in `scratch/sqk-lane-kp-incover/verify_all.py`, and the exhaustive $2^{21}$ 7-vertex tournament scan plus Pair-Split stress tests are in `scratch/sqk-lane-kp-incover/probe_suite.cpp`.

| Check | Scope | Result |
| --- | --- | --- |
| `find_out_kernel` vs brute force | All $64 + 4,096$ digraphs ($n = 3, 4$) | **PASS** (0 discrepancies) |
| 3-vertex out-KP characterization | All $4^3 = 64$ digraphs | **PASS** (out-KP $\iff \not\cong \vec{C}_3$; 2 labeled $\vec{C}_3$) |
| 4-vertex out-KP characterization | All $4^6 = 4,096$ digraphs | **PASS** (oriented: out-KP $\iff$ no induced $\vec{C}_3$; with digons: 6 labeled $C_4$ + 2 digons) |
| Lemma C ($n = 6$ 2-KP) | All $2^{15} = 32,768$ tournaments + 2,000 random digraphs w/ digons | **PASS** ($\max c_3 = 8$, 0 non-2-KP) |
| Sharpness at $n_0 = 7$ | All $2^{21} = 2,097,152$ labeled 7-vertex tournaments (`probe_suite.cpp`) | **7,520 non-2-KP** (240 $\cong \mathrm{Paley}_7$ with 0 transitive 4-sets; 7,280 with $\ge 1$ transitive 4-set) |
| Lemma A\* step-function proof | 400 exact `Fraction` trials (234 with $p(q) \le 1/2$) | **PASS** (all $X_t \cup Y_t$ independent; exact bound holds) |
| Lemma B + edge cases | Empty $E/U$, empty $R$, empty $U'$, digons + 500 random digraphs | **PASS** |
| Theorem 1 (4-col $H^+$) | 100 exact `Fraction` trials | **PASS** |
| Theorem 2 ($\alpha \le 6$) | 300 exact `Fraction` trials | **PASS** |
| Theorem 3 ($KG(7, 2)$, $\chi = 5$) | Exact `Fraction` check on 21-vertex source-free orientation | **PASS** ($\max_{q \in Q} \Pr[q \in F] = 1/7 \le 10/21 < 1/2$) |
| $\mathrm{Paley}_7^+$, $\mathrm{Paley}_{11}^+$ | Exact `Fraction` audit | **Pair-Split REFUTED** ($6/7, 9/11 < 1$; $\vec{\chi}(\mathrm{Paley}_7^+)=3$); **Lemma A\* SUCCEEDS** ($\mathrm{val}_{\mathrm{FSQK}} = 3/7, 5/11$) |
| $C_7(1,2)^+, C_9(1,4)^+, C_{11}(1,3,4,5)^+$ | Exact QK enumeration (`probe_suite.cpp`) | Pair-Split SUCCEEDS ($7/7, 9/9, 11/11$) |
| 5-colorable & general $H^+$ Pair-Split | 1,500 random 5-col ($n=8..11$) + 2,000 5-col $H^+$ + 2,000 gen $H^+$ | 0/5,500 failures (empirical only; Pair-Split is already refuted in general by $\mathrm{Paley}_p^+$) |

## 3. Open Directions Unlocked by Lemma A\*

- By Theorem 4, proving Full FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$) is **exact-equivalent** to proving that for every independent set $Q \in \mathcal{I}(D)$ and every $w' \in \Delta(Q)$, some $F \in \mathcal{Q}(D)$ satisfies $w'(F \cap Q) \le 1/2$.
- For $\mathrm{Paley}_7^+$ (and $\vec{\chi} \le 3$ in general), 1-step KP in-cover avoidance (Lemma B) caps at $3/7 < 1/2$ because $\alpha_{\mathrm{KP}}(\mathrm{Paley}_7) = 3$. Overcoming this barrier requires avoiding $Q$ via **2-step / king-domination** (as in $\mathrm{Paley}_7^+$, where $F_i$ avoids $l_k$ for all $k \in N^+[i]$ of size $4/7 > 1/2$) rather than only 1-step in-covers $U$.
