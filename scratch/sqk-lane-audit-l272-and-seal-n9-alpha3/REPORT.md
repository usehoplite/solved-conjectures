# SQK Lane 275: Independent Audit of Lane 272 & Structural Reductions Toward Sealing $n = 9, \alpha(D) = 3$ SF FSP

All claims below are independently derived from first principles and verified in exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (7/7 gates PASS, exit 0).

---

## 1. Target 1 — Independent Audit of Lane 272 (`sc_25073e7c8478175ca69d01cdeac619d6c23ac1d2f38ce2948269737b41b3c82f`)

### 1.1 Theorem F1 Audit Catch, Repaired Theorem F1' **New Sharp Catch**, and Exact Airtight Scope

- **Lane 272's Catch Confirmed (`W_F1_fail`):** On a 10-vertex oriented SF 2C digraph with $R = \{0, 1\}$ ($1 \to 0$, out-kernel $S = \{1\}$, $|S| = 1 \le |R|/2$), $K = \{2\} \to M_1 = P_7 = \{3, \dots, 9\}$, $1 \to 2$, $0 \to 2$, $M_1 \to 0$, and $k = 3$ arcs $\{3, 4, 5\} \to 1$ (no $S \to M_1$ arcs), every singleton $\{q\}$ ($q \in M_1$) and every shifted $Q' = \{q\} \cup (\{1\} \setminus N^+(q))$ is a genuine QK of $D$. Under $\mu_{M_1} = \mathrm{Unif}(M_1)$:
  - Plain $\mu_{M_1}$ gives $\Pr[2 \in N^+[Q]] = 0$.
  - Pure shifted $\mu_{M_1} \oplus S$ ($\lambda = 1$) gives $\Pr[2 \in N^+[Q']] = 4/7 \ge 1/2$ ($\min_v \Pr[v \in N^+[Q']] = 4/7$).
  - The 50/50 mixture $\frac{1}{2}\mu_{M_1} + \frac{1}{2}(\mu_{M_1} \oplus S)$ ($\lambda = 1/2$) gives $\Pr[2 \in N^+[Q]] = 2/7 < 1/2$, confirming Lane 272's catch.
- **NEW Sharp Audit Catch on Repaired Theorem F1' (`W_F1_prime_fail`):** Changing $k = 3$ to $k = 5$ arcs $\{3, 4, 5, 6, 7\} \to 1$ preserves **all** stated hypotheses of Repaired Theorem F1' (SF, oriented, 2C, no $S \to M_1$ arcs, $|S| = 1 \le |R|/2$), yet **even the pure shifted $\lambda = 1$ distribution $\mu_{M_1} \oplus S$ fails FSP** at vertex $2 \in K$:
  $$\Pr_{Q \sim \mu_{M_1}}[2 \in N^+_D[Q \cup (S \setminus N^+(Q))]] = \frac{2}{7} < \frac{1}{2}.$$
  Reason: whenever $q \in M_1$ has an arc $q \to s \in S$, vertex $s$ is dropped from $Q \oplus S$, which can strip 1-coverage from $(R \setminus S) \cup K$.
- **Exact Airtight Statement of Repaired Theorem F1' ($\lambda = 1$):** Assume no $S \to M_1$ arcs, $|S| \le |R|/2$, and for every $v \in (R \setminus S) \cup K$,
  $$\Pr_{Q \sim \mu_{M_1}}\!\big[v \in N^+_D[Q] \text{ or } (N^-_D(v) \cap S) \not\subseteq N^+_D(Q)\big] \ge \frac{1}{2}$$
  (in particular, this holds unconditionally whenever no arcs exist in either direction between $S$ and $\mathrm{supp}(\mu_{M_1})$ and $K \subseteq N^+(S)$, or whenever at most $1/2$-weight of $\mu_{M_1}$ dominates $S$). Verified in Gate 1 on `10v_2C_CE` (oriented, SF, 2C, Strong-$P$ = False, 2-QK-cover = False, exact $t^* = 4/7$) and 100/100 diverse 2C instances.

### 1.2 Theorem 2.4 (Universal $\alpha_2(D) \ge n - 3$ / $V = I \sqcup J \sqcup T$, $|T| \le 3$, Strong-$P$ & FSP) — **AIRTIGHT**

**Lemma (Source-in-2-Arc OKP Lemma):** Let $J$ be an independent set and $a \to b$ (no $b \to a$), with arbitrary digons between $J$ and $\{a, b\}$. If $a$ has no in-neighbor in $J$, then $D[J \sqcup \{a, b\}]$ is OKP.
*Proof:* For any induced subgraph $S \subseteq J \sqcup \{a, b\}$: if $a \notin S$, $D[S]$ is bipartite hence admits an out-kernel by Richardson's Theorem; if $a \in S$, then $d^-_S(a) = 0$, so $S' := S \setminus N^+_S[a] \subseteq J$ is independent with no arcs to or from $a$, making $\{a\} \cup S'$ an out-kernel of $D[S]$. $\blacksquare$

**Proof of Theorem 2.4 (6 lines, arbitrary $n$, arbitrary digons):** Let $D$ be SF with $V = I \sqcup J \sqcup T$, $I, J$ independent, $|T| \le 3$.
1. If $D[T]$ is OKP, then $D = (I \sqcup J) \sqcup T$ is Two-OKP (since $D[I \sqcup J]$ is bipartite hence OKP by Richardson, even with digons) $\implies$ Strong-$P$ & FSP.
2. Otherwise, by the exhaustive **3-Vertex Digon OKP Lemma** ($4^3 = 64$ digraphs: only the 2 oriented $\vec{C}_3$'s are non-OKP), $|T| = 3$ and $D[T] \cong \vec{C}_3$ ($t_0 \to t_1 \to t_2 \to t_0$, no digons in $T$).
3. If $D[J \sqcup (T - t_i)]$ is OKP for some $i \in \{0, 1, 2\}$, then $D = (I \sqcup \{t_i\}) \sqcup (J \sqcup (T - t_i))$ is Two-OKP $\implies$ Strong-$P$ & FSP.
4. Otherwise, $D[J \sqcup (T - t_i)]$ is non-OKP for all $i \in \{0, 1, 2\}$. Applying the Source-in-2-Arc OKP Lemma to each arc $t_{i+1} \to t_{i+2}$ forces every $t \in T$ to have an in-neighbor in $J$.
5. Hence $J$ itself is an out-kernel of $D[J \sqcup T]$, so $D = I \sqcup (J \sqcup T)$ satisfies Theorem D $\implies$ Strong-$P$ & FSP. $\blacksquare$

Verified in Gate 2: 64/64 3v Digon OKP, 500/500 Source-in-2-Arc OKP, and 200/200 diverse SF digraphs (actively exercising both the Two-OKP and Theorem D branches, with digons, sinks, and disconnected components).

### 1.3 Theorem 2.3 (6-Vertex Dichotomy & $n = 9, \alpha(D) = 3$ Reduction) — **AIRTIGHT**

- **6-Vertex Dichotomy (exhaustive over all $2^{15} - 1 = 32{,}767$ non-$K_6$ 6-vertex graphs, Gate 3):** Exactly $32{,}596$ have $\chi \le 4$ ($2{,}877$ with $\chi = 4, \alpha = 2$; $2{,}165$ with $\chi = 4, \alpha \ge 3$), $171$ have $\chi = \omega = 5$, and **0** others.
- **Digon-Plus-Independent OKP Lemma:** Independently verified on 300/300 arbitrary-digon instances $I \sqcup \{u \leftrightarrow v\}$.
- **Exact 6-Vertex Core Reproduction (C++17 exhaustive over all $11{,}050{,}911$ orientations/digons of the 23 non-isomorphic non-$K_6$ 6-vertex graphs with $\chi \ge 4, \alpha \le 2$):**
  - **Case A ($\chi = \omega = 5$, $B_4 \sqcup S_5$):** **258 oriented + 733 digon** $H_6$ cores (exact match with Lane 272).
  - **Case B ($\chi = 4, \alpha = 2$, 5-colorable $(3, 2, 2, 1, 1)$):** **38 oriented + 28 digon = 66** $H_6$ cores, with edge counts $|E| = 11$ (1 core), $|E| = 12$ (24 cores), $|E| = 13$ (13 cores), all 38/38 source-free (exact match with Lane 272).

### 1.4 Target 3 Refutation (`9v_2A_CE`) — **AIRTIGHT**

Verified in Gate 4: `9v_2A_CE = [14, 168, 98, 292, 1, 449, 283, 93, 135]` is SF, oriented, $\alpha = 2$, $\chi = \omega = 8$, $|QKs| = 11$, Strong-$P$ = False, 2-QK-cover = False, exact $t_{\mathrm{FSP}} = t_{\mathrm{WLQK}} = 4/7$, and belongs to **both** $(I \sqcup \text{Two-OKP})$ ($I = \{1\}$) and $(\text{OKP} \sqcup \text{Semicomplete})$ ($|S| = 4$), refuting universal Strong-$P$ for both superclasses.

---

## 2. Target 2 — New Structural Theorems Reducing $n = 9, \alpha(D) = 3$ SF FSP

### 2.1 Proposition 2.1 (Source-Peeling for WLQK) & Theorem 2.2 (Unconditional Digon-Elimination for WLQK / $\alpha \le \lfloor n/2 \rfloor$ FSP)

**Proposition 2.1 (Source-Peeling for WLQK):** Let $D$ be any finite loopless digraph with a source $s$ ($d^-_D(s) = 0$). If $R := D - N^+_D[s]$ satisfies WLQK, then $D$ satisfies WLQK.
*Proof:* Given $w : V \to \mathbb{R}_{\ge 0}$, let $Q_R$ be a QK of $R$ with $w(N^+_R[Q_R]) \ge \frac{1}{2} w(V(R))$. Since $s$ has no in-neighbors in $R$ and $R \cap N^+_D(s) = \emptyset$, $Q := \{s\} \cup Q_R$ is an independent QK of $D$ with $N^+_D[Q] = N^+_D[s] \sqcup N^+_R[Q_R]$, so $w(N^+_D[Q]) \ge w(N^+_D[s]) + \frac{1}{2} w(V \setminus N^+_D[s]) \ge \frac{1}{2} w(V)$. $\blacksquare$

**Theorem 2.2 (Unconditional Digon-Elimination for WLQK & $\alpha \le \lfloor n/2 \rfloor$ FSP):** Let $D$ be any finite loopless digraph (no SF hypothesis needed), and let $D'$ be obtained by deleting one arc from each digon of $D$. Then $\mathrm{WLQK}(D') \implies \mathrm{WLQK}(D)$. In particular, whenever $\alpha(D) \le \lfloor n/2 \rfloor$, $\mathrm{WLQK}(D') \implies \mathrm{FSP}(D)$ — **even if $D'$ has sources**.
*Proof:* Since $\mathrm{undir}(D') = \mathrm{undir}(D)$, every independent QK $Q$ of $D'$ is an independent QK of $D$ with $N^+_{D'}[Q] \subseteq N^+_D[Q]$ and $|Q| \le \alpha(D) \le n/2$. $\blacksquare$

**Consequence for $n = 9, \alpha(D) = 3$:** Eliminates all **733 digon Case A cores** and all **28 digon Case B cores** in 1 line, reducing 100% of $n = 9, \alpha(D) = 3$ SF FSP strictly to **oriented** digraphs (258 oriented Case A cores + 38 oriented Case B cores).

### 2.2 Corollary 2.3 (100% Universal $n \le 8$ WLQK without SF) & $n = 9, \alpha(D) = 3$ Peeling Barrier

**Corollary 2.3:** Combining Proposition 2.1 (induction on $|V|$) with Lane 264 Theorem 2.4 ($n \le 8$ SF FSP), **every finite loopless digraph on $\le 8$ vertices (arbitrary digons, no SF needed) satisfies WLQK**.

**Consequence for $n = 9, \alpha(D) = 3$:** By Independent-Set Weight-Peeling (Lane 266 Thm 2.12), in any hypothetical 9-vertex $\alpha(D) = 3$ WLQK/FSP counterexample $(D, w)$:
- Every nonempty independent set $X \subseteq V(D)$ satisfies $w(N^+_D(X)) > w(X)$ (hence $D$ is sink-free and source-free, and $w(v) < 1/2$ for all $v \in V$).
- By Lane 266 Thm 2.14, $|\mathrm{supp}(w)| \ge 6$.

### 2.3 Theorem 2.4 (4-Line Universal Independent-Set Half-Coverage Lemma)

For every finite loopless digraph $D$ (arbitrary digons, no SF needed) and every $w : V \to \mathbb{R}_{\ge 0}$, there exists an independent set $J \subseteq V(D)$ with $w(N^+_D[J]) \ge \frac{1}{2} w(V)$.
*Proof:* By induction on $|V|$. Since $\sum_{u \in V} w(u)\big(w(N^+_D(u)) - w(N^-_D(u))\big) = 0$, pick $u \in V$ with $w(N^+_D(u)) \ge w(N^-_D(u))$. Let $R := V \setminus (N^+_D[u] \cup N^-_D(u))$, pick an independent $J_R \subseteq R$ with $w(N^+_R[J_R]) \ge \frac{1}{2} w(R)$, and set $J := \{u\} \cup J_R$. Then $w(N^+_D[J]) \ge w(u) + w(N^+_D(u)) + \frac{1}{2} w(R) = \frac{1}{2} w(V) + \frac{1}{2} w(u) + \frac{1}{2}(w(N^+_D(u)) - w(N^-_D(u) \setminus N^+_D(u))) \ge \frac{1}{2} w(V)$. $\blacksquare$ (Verified constructively on 200/200 instances in Gate 5.)

### 2.4 Case A ($B_4 \sqcup S_5$) Sharp Strong-$P$ Boundary & Constructive `C1 u C2 u C3` Evidence

- **Sharp Strong-$P$ Refutation for General $B_4 \sqcup S_5$ (`P_7 + 2 sinks`):** The 9-vertex oriented SF digraph `out = [0, 0, 336, 197, 105, 270, 417, 53, 152]` has $B_4 = \{0, 1, 2\} \sqcup \{3\}$, $S_5 = \{4, 5, 6, 7, 8\}$, $\alpha = 3$, $\chi = 7$ ($H_6 = K_6$, closed by Thm 4.1), $|QKs| = 13$, **Strong-$P$ = False**, **2-QK-cover = False**, and exact $t_{\mathrm{FSP}} = 4/7$ (Gate 6). Thus general $B \sqcup S$ cannot be sealed via Strong-$P$.
- **Non-$K_6$ Case A ($\chi \le 6$, 258 oriented cores):** Across 387,000+ C++17 SA steps on all 258 oriented Case A cores + $I_3$, **0 Strong-$P$ failures** were found ($\min \text{sp\_pairs} = 2$). Moreover, on 60/60 exact `Fraction` Simplex checks (Gate 6), the purely constructive subfamily `C1 u C2 u C3` (peeling $I_3$, peeling $\{u\}$, and lifting from $D - \{u\} = I_3 \sqcup S_5$) achieved $\min t^* = 2/3 \ge 1/2$ (and on 150 random instances, $\min t^* = 1/2$, 0 failures).

---

## 3. Target 3 — 5-Colorable ($\chi \le 5$) & 6-Colorable ($\chi \le 6$) Strong-$P$ / FSP Frontier

- **Extensive SA & Exact Verification:** Over **2.85M+ C++17 SA evaluations** across $\chi = 5$ ($n = 9\dots 12$) and $\chi = 6$ ($n = 9\dots 11$), plus **304,000 SA steps** seeded directly on all 38 oriented Case B cores + $I_3$, found **0 Strong-$P$ counterexamples** ($\min \text{sp\_pairs} = 2$ on all 38 Case B cores; $\min \text{sp\_pairs} = 1$ on general $\chi \in \{5, 6\}$). In Gate 7, 60/60 Case B core-seeded $(3, 2, 2, 1, 1)$ and 40/40 general $\chi = 5$ digon SF digraphs all passed both Strong-$P$ and exact `Fraction` FSP ($\min t^* = 2/3$).
- **Honest Scope & Remaining Gap to Unconditional $n = 9, \alpha(D) = 3$ Seal:** Full unconditional sealing of $n = 9, \alpha(D) = 3$ SF FSP is now reduced to **strictly oriented** sink-free, source-free digraphs satisfying $w(N^+(X)) > w(X)$ for every nonempty independent $X$ and $|\mathrm{supp}(w)| \ge 6$ in just two classes: oriented non-$K_6$ Case A (258 cores) and oriented Case B (38 cores, $\chi = 5$). Proving universal WLQK for $B \sqcup S$ (e.g. closing `C1 u C2 u C3` algebraically) and universal Strong-$P$ / WLQK for $\chi \le 5$ remain the two clean, self-contained open theorems needed to complete the unconditional seal.
