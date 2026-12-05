# SQK Lane 265: Independent Audit of Lane 263, Universal Independent-Plus-Out-Kernel Strong-$P$ (Theorem D), and Adversarial `L-Force` Analysis

## Executive Summary

1. **Target 1 — Independent Audit of Lane 263 (`thr_b67dbbdb6db742039079ec7d0631cc47`) — ALL AIRTIGHT (with Strengthening & Sharp Boundaries):**
   - **Theorem A (Universal Dominating-Kernel Strong-$P$ & FSP):** Independently re-derived and verified 100% airtight across all edge cases (digons, sinks, disconnected components, $|K| > n/2$, $|K| = n/2$, $Q_2 = K$). **New Strengthening:** $(K, Q_2)$ unconditionally satisfies **$\mathrm{FSP}^*$** ($2p_v + q_v \ge 1$ for every $v \in V$), not just FSP. **Sink-Part Lift Boundary:** Theorem A's direct $(K, Q_2)$ construction does **not** lift across general out-kernel-admitting sink-parts $S$ (certified 10-vertex counterexample $D_{\mathrm{sp}} = C_2 \to (P_7 \cup \{k\})$ where $S = P_7 \cup \{k\}$ has out-kernel $\{k\}$ yet $R(Q_0) = P_7$ is out-kernel-free).
   - **Theorem B (Safe-Feedback / Digon-Back Independent-Set FSP Lift):** Independently re-derived and verified 100% airtight; strictly generalizes Sink-Deletion (Thm 2.C), directly recovers `D15_SC` FSP ($\mathbb{E}|Q| = 4, \min_v \mathbb{P}(v \in N^+[Q]) = 4/7$) via $I' = \{7,\dots,13\}, H' = P_7 \cup \{14\}$, and passes 120/120 diverse exact `Fraction` instances hitting all three probability branches. (Sharpening: Safe-Feedback is only required on $C(Q_H)$ and on $B(Q_H)$ when $p_A(x) + p_C(x) < 1/2$.)
   - **`D15_SC` Minimum FSP Support Size = 4 & `L-Force(u)`:** Independently proved algebraically in 4 lines (and exhaustively verified on all 56 QKs and all $\binom{7}{1}+\binom{7}{2}+\binom{7}{3}$ projections onto $P_7$) that no support-2 or support-3 FSP distribution exists on `D15_SC`; gave a tighter uniform support-4 FSP witness with $\mathbb{E}|Q| = 17/4 = 4.25 \le 15/2$. Audited `L-Force(u)` validity ($N^-(u) \setminus N^+[u] \subseteq N^{++}_D[Q]$ for unpeeled $D - B_u$, plus $W_u \subseteq N^{++}_D[Q]$ when peeling to $R_u$) on `W7_Pure` ($5/6$), `P_7` ($4/7$), and `D15_SC` ($4/7$).
2. **Target 2 — Breakthrough Theorem D (Universal Independent-Plus-Out-Kernel Strong-$P$ & FSP):**
   - **NEW Theorem D:** Every finite loopless SF digraph $D = (V, A)$ admitting a partition $V = I \sqcup H$ where $I$ is independent and $D[H]$ admits an out-kernel $K$ (**zero** hypothesis on $M = H \setminus K$, **zero** SF hypothesis on $H$, **zero** Safe-Feedback, **zero** bound on $|K|$) satisfies **Strong-$P$** (hence **FSP** and **SQK**) via an explicit 2-QK pair $(Q_0^{**}, Q_1)$. Strictly generalizes Theorem A (the $I = \emptyset$ case). Verified on **500/500** diverse adversarial SF digraphs (including $M = P_7$, $|K| \gg |M|$, digons, sinks, disconnected components).
   - **Corollary D.1:** Every minimal FSP / Strong-$P$ / SQK counterexample $D$ satisfies that **$D - I$ is out-kernel-free for EVERY independent set $I \subseteq V$** (in particular, $D - v$ is out-kernel-free for every $v \in V$, and $D - I$ has no king for every independent set $I$).
   - **NEW Lemma 2.1 (Universal $I$-Residual QK Lift):** For any independent set $I \subseteq V$, $R = V \setminus N^+_D[I]$, and any QK $Q_R$ of $D[R]$, $Q_R \cup (I \setminus N^+_D(Q_R))$ is a valid QK of $D$ that 1-covers all of $I$ (verified 100/100).
   - **$(1,2)$-Dicolorable Benchmark:** 200/200 hard $(1,2)$-dicolorable SF digraphs without Safe-Feedback (100 with $H$ SF, 100 with $\mathrm{src}(H) \neq \emptyset$) pass exact `Fraction` FSP.
3. **Target 3 — Adversarial Audit of `L-Pure + L-Seed-S_v + L-Force` on Out-Kernel-Free Sink-Free SF Digraphs:**
   - **All-QKs-of-$R$ model:** 148,935 C++17 SA evaluations (114,874 out-kernel-free sink-free SF digraphs, $n = 8 \dots 13$, including $P_7$-attachments, $C_3[C_3,C_3,C_3]$-attachments, sparse oriented graphs, and asymmetric condensations) found **0 failures** (`global_min = +0.06`). However, our certified 12-vertex out-kernel-free SC sink-free **2-Hub Obstruction** `2hub12` proves that `L-Pure + L-Seed-S_v + L-Force` (both peeled and unpeeled) strictly misses the 2-vertex QK `(0, 1)` and strictly degrades the FSP optimum from $6/7$ to $5/6$.
   - **Adversarial residual $\mu_R$ model (actual inductive FSP proof):** Certified 11-vertex out-kernel-free SC sink-free witness `D_adv11` where $R_0 = C_4$ admits a valid FSP distribution $\mu_{R_0} = \delta_{\{4, 6\}}$ ($t^* = 1$) whose `L-Force(0)` lift produces **0 valid QKs** (100% failure of $N^-(0) \setminus N^+[0] \subseteq N^{++}_D[Q]$ at vertex $1$), proving `L-Force(u)` cannot serve as a black-box inductive FSP lift without controlling $\mu_{R_u}$.

---

## Section 1: Independent Audit of Lane 263 (Target 1)

### 1.1 Theorem A (Universal Dominating-Kernel Strong-$P$, FSP, and NEW $\mathrm{FSP}^*$ Strengthening)

**Theorem A (Strengthened).** *Let $D = (V, A)$ be a finite loopless source-free digraph on $n = |V|$ vertices admitting an out-kernel (dominating independent set) $K \subseteq V$ ($N^+[K] = V$). For each $h \in V \setminus K$, choose one in-neighbor $k(h) \in K$ with $(k(h), h) \in A$, and set $Q_2 := \{k(h) : h \in V \setminus K\} \subseteq K$. Then $(K, Q_2)$ is a Strong-$P$ pair of $D$, and $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ satisfies **$\mathrm{FSP}^*$** ($2p_v + q_v \ge 1$ for all $v \in V$ and $\mathbb{E}|Q| \le n/2$).*

**Proof.**
1. *Independence & QK validity:* $K$ is independent and $N^+[K] = V$, so $K$ is a QK. Since $Q_2 \subseteq K$, $Q_2$ is independent. Every $h \in V \setminus K$ satisfies $h \in N^+(Q_2)$ via $k(h) \to h$. Every $k \in K$ has an in-neighbor $h \in N^-(k)$ (as $D$ is SF); because $K$ is independent, $h \in V \setminus K \subseteq N^+(Q_2)$, so $k \in N^{++}[Q_2]$. Thus $N^{++}[Q_2] = V$.
2. *Size bound:* Since $Q_2$ is the image of $V \setminus K$ under $h \mapsto k(h)$, $|Q_2| \le |V \setminus K| = n - |K|$, hence $|K| + |Q_2| \le n$ and $\mathbb{E}|Q| = (|K| + |Q_2|)/2 \le n/2$.
3. *$\mathrm{FSP}^*$ coverage:* Let $p_v = \mathbb{P}_\mu(v \in Q)$ and $q_v = \mathbb{P}_\mu(v \in N^+(Q) \setminus Q)$:
   - $v \in V \setminus K$: $v \in N^+(K) \setminus K$ and $v \in N^+(Q_2) \setminus Q_2$, so $p_v = 0, q_v = 1 \implies 2p_v + q_v = 1 \ge 1$.
   - $v \in Q_2$: $v \in K \cap Q_2$, so $p_v = 1, q_v = 0 \implies 2p_v + q_v = 2 \ge 1$.
   - $v \in K \setminus Q_2$: $v \in K \setminus Q_2$ and $v \notin N^+(Q_2)$ (as $K$ is independent), so $p_v = 1/2, q_v = 0 \implies 2p_v + q_v = 1 \ge 1$.
4. *Edge cases:* Digons cannot lie inside $K$ and are harmless elsewhere; sinks in $V \setminus K$ or $K$ preserve $d^-(k) \ge 1$; disconnected components work independently; $|K| > n/2$, $|K| = n/2$, and $Q_2 = K$ (which forces $|K| \le n/2$) all satisfy $|K| + |Q_2| \le n$. $\square$

**Sink-Part Lift Counterexample ($D_{\mathrm{sp}}$, $n = 10$):** Let $D_0 = C_2$ on $\{0, 1\}$, $S = \{2\} \cup P_7$ on $\{2, \dots, 9\}$ with $2 \leftrightarrow P_7$ (so $S$ is an SC SF sink-part admitting out-kernel $K = \{2\}$), and add arcs $0 \to 2, 1 \to 2$. For every QK $Q_0 \in \{\{0\}, \{1\}\}$ of $D_0$, $2 \in N^+_D(Q_0)$, so $R(Q_0) = S \setminus N^+_D(Q_0) = P_7$, which is out-kernel-free. Thus Theorem A's direct $(K, Q_2)$ construction does not lift across general out-kernel-admitting sink-parts without out-kernel-perfection.

### 1.2 Theorem B (Safe-Feedback / Digon-Back Independent-Set FSP Lift)

**Theorem B.** *Let $D = (V, A)$ be a finite loopless SF digraph with partition $V = I \sqcup H$ such that $I$ is independent, $D[H]$ admits an FSP distribution $\mu_H$, and for every $x \in I, Q_H \in \mathrm{supp}(\mu_H)$, $N^+_D(x) \cap Q_H \neq \emptyset \implies N^-_D(x) \cap Q_H \neq \emptyset$. Then $D$ admits an explicit finite rational FSP distribution $\mu_D$.*

**Proof.** For each $Q_H \in \mathrm{supp}(\mu_H)$, partition $I$ into $A(Q_H) = I \cap N^+_D(Q_H)$, $B(Q_H) = (I \setminus A(Q_H)) \cap N^{++}_D[Q_H]$, and $C(Q_H) = I \setminus N^{++}_D[Q_H]$. Since $D$ is SF and $I$ is independent, each $x \in I$ has an in-neighbor $h_x \in H$; whenever $h_x \in N^+_H[Q_H]$, we have $x \in A(Q_H) \cup B(Q_H)$, so $p_A(x) + p_B(x) \ge \mathbb{P}_{\mu_H}(h_x \in N^+_H[Q_H]) \ge 1/2$ and $p_C(x) = 1 - p_A(x) - p_B(x) \le 1/2$. By Safe-Feedback, for any $S \subseteq B(Q_H)$, $Q_H \cup C(Q_H) \cup S$ is independent and 2-dominates $V$ (since $B(Q_H) \subseteq N^{++}_D[Q_H]$). Setting $\alpha_x = 0$ if $p_B(x) = 0$ or $p_A(x) + p_C(x) \ge 1/2$, and $\alpha_x = (\frac{1}{2} - p_A(x) - p_C(x))/p_B(x) \in (0, 1)$ otherwise, and coupling $S_u = \{x \in B(Q_H) : \alpha_x \ge u\}$ over uniform $u \in [0, 1]$ yields a finite rational mixture with $\mathbb{P}(x \in Q) = p_C(x) + \alpha_x p_B(x) \le 1/2$ and $\mathbb{P}(x \in N^+[Q]) = p_A(x) + p_C(x) + \alpha_x p_B(x) \ge 1/2$ for all $x \in I$, while $H$ retains coverage $\ge 1/2$ and $\mathbb{E}|Q| \le |H|/2 + |I|/2 = |V|/2$. $\square$

On `D15_SC`, taking $I' = \{7,\dots,13\}$ and $H' = P_7 \cup \{14\}$ with $\mu_{H'}$ uniform on $\{\{0\},\dots,\{6\}\}$ satisfies Safe-Feedback vacuously ($N^+(I') = \{14\}$ is disjoint from $\mathrm{supp}(\mu_{H'})$) and yields exact $\mathbb{E}|Q| = 4 \le 15/2$, $\min_v \mathbb{P}(v \in N^+[Q]) = 4/7$.

### 1.3 `D15_SC` Minimum FSP Support Size = 4 & `L-Force(u)`

Every QK $Q$ of `D15_SC` avoids vertex $14$ (if $14 \in Q$, $Q = \{14\}$ misses $\{3,5,6,8,\dots,13\}$) and intersects $P_7$ in a unique singleton $\{i\}$ ($56 = 7 \times 2^3$ QKs total). For $v \in P_7$, $v \in N^+[Q] \iff Q \cap P_7 \subseteq N^-[v]$. Any support-$k$ ($k \le 3$) FSP distribution projects to $T \subseteq P_7$ with $|T| \le 3$:
- $|T| = 1$: any $v \in N^-(i)$ has coverage $0$.
- $|T| = 2$: any pair $\{i, j\}$ in $P_7$ has $|N^+[i] \cup N^+[j]| = 6 < 7$, leaving a vertex with coverage $0$.
- $|T| = 3$: $T$ is either a $C_3$ (equals $N^+(v)$ for a unique $v \in P_7$, giving $v$ coverage $0$) or a transitive triple (up to automorphism $\{0,1,2\}$, where $0 \notin N^+[1] \cup N^+[2]$, $5 \notin N^+[0] \cup N^+[2]$, $6 \notin N^+[0] \cup N^+[1]$, forcing $p_0 + p_1 + p_2 \ge 3/2 > 1$).

Hence the minimum FSP support size on `D15_SC` is **4**, achieved uniformly by $Q_0 = \{0,9,10,12,13\}$, $Q_1 = \{1,7,11,13\}$, $Q_2 = \{2,7,8,12\}$, $Q_5 = \{5,8,10,11\}$ with $\mathbb{E}|Q| = 17/4 = 4.25 \le 15/2$ and $\min_v \mathbb{P}(v \in N^+[Q]) = 1/2$.

For `L-Force(u)` ($B_u = N^+[u] \cup N^-(u)$), $Q = \{u\} \cup Q'$ ($Q'$ a QK of $D - B_u$) is always independent and is a valid QK of $D$ iff $N^-(u) \setminus N^+[u] \subseteq N^{++}_D[Q]$ (and when peeling $D - B_u$ to $R_u = \mathrm{core}(D - B_u)$, additionally $W_u \subseteq N^{++}_D[Q]$). Verified on `W7_Pure` ($t_{\mathrm{LP}} = 0, t_{\mathrm{PS}} = t_{\mathrm{All}} = 5/6$), `P_7` ($4/7$), and `D15_SC` ($4/7$).

---

## Section 2: Breakthrough Theorem D & $(1,2)$-Dicolorable FSP (Target 2)

### 2.1 NEW Theorem D (Universal Independent-Plus-Out-Kernel Strong-$P$ & FSP Theorem)

**Theorem D.** *Let $D = (V, A)$ be ANY finite loopless source-free digraph admitting a partition $V = I \sqcup H$ such that $I$ is an independent set in $D$ and $D[H]$ admits an out-kernel $K \subseteq H$ ($K$ independent, $H \subseteq N^+_D[K]$). Write $M := H \setminus K$ and $U := I \setminus N^+_D(K)$. Define:*
- $Q_1 := (K \setminus N^+_D(U)) \cup U$,
- *For each $v \in M \cup (I \cap N^+_D(K))$, choose one $k(v) \in K$ with $(k(v), v) \in A$, and set*
  $$Q_0^{**} := \{k(v) : v \in M \cup (I \cap N^+_D(K))\} \cup (K \cap N^+_D(U)) \subseteq K.$$
*Then $(Q_0^{**}, Q_1)$ is a **Strong-$P$ pair** of $D$ (hence $D$ satisfies Strong-$P$, FSP, and SQK), with **zero** hypothesis on $M$, **zero** SF hypothesis on $H$, **zero** Safe-Feedback, and **zero** bound on $|K|$.*

**Proof.**
1. *$Q_1$ is an independent QK of $D$:* $U \subseteq I$ and $K \setminus N^+_D(U) \subseteq K$ are independent; no arcs go $K \to U$ (by definition of $U = I \setminus N^+_D(K)$) and no arcs go $U \to K \setminus N^+_D(U)$, so $Q_1$ is independent. For 2-domination: every $u \in U$ is in $Q_1$; every $k \in K$ is either in $Q_1$ or in $N^+_D(U) \subseteq N^+_D[Q_1]$; hence $K \subseteq N^+_D[Q_1]$. Every $v \in M \cup (I \cap N^+_D(K))$ has an in-neighbor in $K \subseteq N^+_D[Q_1]$, so $v \in N^{++}_D[Q_1]$. Thus $N^{++}_D[Q_1] = V$.
2. *$Q_0^{**}$ is an independent QK of $D$:* $Q_0^{**} \subseteq K$, so $Q_0^{**}$ is independent. Let $Q_0^* := \{k(v) : v \in M \cup (I \cap N^+_D(K))\} \subseteq Q_0^{**}$.
   - Every $v \in M \cup (I \cap N^+_D(K))$ is 1-covered by $k(v) \in Q_0^*$.
   - Every $u \in U$: since $D$ is SF, $I$ is independent, and $u \notin N^+_D(K)$, $u$ has an in-neighbor $m \in M \subseteq N^+_D(Q_0^*)$, so $u \in N^{++}_D[Q_0^{**}]$.
   - Every $k \in K \cap N^+_D(U)$ is in $Q_0^{**}$ (0-covered).
   - Every $k \in K \setminus Q_0^{**}$: since $k \notin K \cap N^+_D(U)$, $k$ has no in-neighbor in $U$; since $D$ is SF and $K$ is independent, $k$ has an in-neighbor $y \in M \cup (I \cap N^+_D(K)) \subseteq N^+_D(Q_0^*)$, so $k \in N^{++}_D[Q_0^{**}]$.
   Thus $N^{++}_D[Q_0^{**}] = V$.
3. *Size bound:* $|Q_0^{**}| \le |Q_0^*| + |K \cap N^+_D(U)| \le |M| + (|I| - |U|) + |K \cap N^+_D(U)|$, and $|Q_1| = |U| + |K| - |K \cap N^+_D(U)|$. Adding them cancels both $|U|$ and $|K \cap N^+_D(U)|$ identically:
   $$|Q_0^{**}| + |Q_1| \le |M| + |I| + |K| = |V|.$$
4. *1-coverage:* $M \cup (I \cap N^+_D(K)) \subseteq N^+_D[Q_0^{**}]$, while $U \cup K \subseteq N^+_D[Q_1]$, so $N^+_D[Q_0^{**}] \cup N^+_D[Q_1] = V$. $\square$

**Corollary D.1 (Universal Reduction).** *In any minimal FSP, Strong-$P$, or SQK counterexample $D$, for EVERY independent set $I \subseteq V$, the induced subgraph $D - I$ is out-kernel-free (in particular, $D - v$ is out-kernel-free for every $v \in V$, and $D - I$ has no king for every independent set $I$).*

**Lemma 2.1 (Universal $I$-Residual QK Lift).** *For any finite digraph $D$, any independent set $I \subseteq V$, and $R := V \setminus N^+_D[I]$, if $Q_R$ is any independent QK of $D[R]$, then $Q(Q_R) := Q_R \cup (I \setminus N^+_D(Q_R))$ is an independent QK of $D$ with $I \subseteq N^+_D[Q(Q_R)]$.*

---

## Section 3: Adversarial Audit of `L-Pure + L-Seed-S_v + L-Force` (Target 3)

1. **Large-Scale C++17 Adversarial Search (All-QKs-of-$R$ Model):** Across 148,935 SA evaluations (114,874 out-kernel-free sink-free SF digraphs of order $n = 8 \dots 13$, including $P_7$-attachments, $C_3[C_3,C_3,C_3]$-attachments, sparse oriented graphs, and asymmetric condensations), the union `L-Pure + L-Seed-S_v + L-Force` (both peeled and unpeeled) achieved **0 failures** (`global_min = +0.06`).
2. **Certified Structural Degradation (`2hub12`, $n = 12$ OK-free SC sink-free):**
   - $h_1 = 0 \to X_1 = \{2,3,4\}$ ($C_3$) $\to R_1 = \{5,6\}$ ($C_2$) $\to h_2 = 1 \to X_2 = \{7,8,9\}$ ($C_3$) $\to R_2 = \{10,11\}$ ($C_2$) $\to h_1 = 0$.
   - `(0, 1)` is a 2-vertex QK of `2hub12`, yet neither `L-Pure`, `L-Seed-S_v`, nor `L-Force` (peeled or unpeeled) generates `(0, 1)` (because in $D - B_0$, $R_1 \to 1$ prevents $\{1\}$ from 2-covering $R_1$, and symmetrically in $D - B_1$). Consequently, `L-Pure + L-Seed-S_v + L-Force` strictly degrades the FSP optimum from $t^*_{\mathrm{Full}} = 6/7$ to $t^*_U = 5/6$.
3. **Certified Inductive Refutation under Adversarial Residual $\mu_{R_u}$ (`D_adv11`, $n = 11$ OK-free SC sink-free):**
   - Arcs: $(0,2), (2,3), (2,8), (2,9), (2,10), (8,9), (9,10), (10,8), (8,0), (9,0), (10,0), (3,4), (4,5), (5,6), (6,3), (3,7), (7,1), (1,0), (7,0), (1,8), (6,2)$.
   - Here $B_0 = N^+[0] \cup N^-(0) = \{0,1,2,7,8,9,10\}$, leaving $R_0 = \{3,4,5,6\} = C_4$. Both $\mu_{\mathrm{good}} = \delta_{\{3,5\}}$ and $\mu_{\mathrm{bad}} = \delta_{\{4,6\}}$ are exact FSP distributions on $R_0$ ($t^* = 1$). Under $\mu_{\mathrm{good}}$, $\{0,3,5\}$ is a valid QK of `D_adv11`; under $\mu_{\mathrm{bad}}$, $\{0,4,6\}$ fails 2-coverage at vertex $1 \in N^-(0) \setminus N^+[0]$ (distance 3). Thus `L-Force(u)` cannot be used as a black-box inductive FSP lift.

---

## Section 4: Verification Summary (`verify_all.py`)

| Gate | Scope | Exact Result |
|------|-------|--------------|
| Gate 1 | Thm A + NEW $\mathrm{FSP}^*$ (150 SF digraphs, all edge cases) + 10v Sink-Part CE | **PASS** (150/150 + CE) |
| Gate 2 | Thm B Safe-Feedback FSP Lift (`D15_SC` $\mathbb{E}\|Q\|=4, 4/7$ + 120 SF digraphs) | **PASS** (120/120) |
| Gate 3 | `D15_SC` min support=4 (56 QKs, $\mathbb{E}\|Q\|=17/4$) + `L-Force` validity (`W7_Pure`, `P_7`, `D15_SC`) | **PASS** |
| Gate 4 | NEW Theorem D (500 diverse SF digraphs, 5 modes) + Lemma 2.1 (100 SF digraphs) | **PASS** (500/500 + 100/100) |
| Gate 5 | 200 hard $(1,2)$-dicolorable SF digraphs without Safe-Feedback | **PASS** (200/200 exact FSP) |
| Gate 6 | Target 3: 12v OK-free SC `2hub12` ($6/7 \to 5/6$) & 11v OK-free SC `D_adv11` (adversarial $\mu_{R_0}$) | **PASS** |
