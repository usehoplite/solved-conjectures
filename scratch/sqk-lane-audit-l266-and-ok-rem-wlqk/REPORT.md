# SQK Lane 268 Report: Independent Audit of Lane 266 (Theorems 2.12–2.15), Out-Kernel-Remainder Obstruction & $k$-Step Peeling (Theorem 2.16), $\Delta(\overline{D}) \le 3$ 1-Step Obstruction ($G_{12}^{2\text{-step}}$), and `repair_qw` Short-Cycle Impossibility (Theorem 2.18)

All proofs below are self-contained and derived from first principles. Every constructive verification, counterexample, and exact rational bound is checked in exact integer/`fractions.Fraction` arithmetic by `verify_all.py` (7/7 gates pass, exit code 0).

---

## 1. Independent Audit of Lane 266 (`sc_3b058d9884ed60566f08fc67ecc8d3c7c7c7c0da615e25fd24503f490a2f06b9`)

| Theorem | Verdict | Key Audit Notes |
| :--- | :--- | :--- |
| **Theorem 2.12** (Universal IS Weight-Peeling) | **AIRTIGHT** | Holds for all finite loopless digraphs (arbitrary $\alpha(D)$, arbitrary digons, sinks, disconnected, partial hits $Q_H \cap N^-_D(S) \neq \emptyset$). |
| **Theorem 2.13** (Acyclic-Remainder 100%-Coverage & Peeling) | **AIRTIGHT** | Holds for all finite loopless digraphs whose support $T$ induces a DAG (arbitrary digons outside $T$ or between $T$ and $V \setminus T$); relies on peeling a **sink** of $D[T]$. |
| **Theorem 2.14** (Universal $|\mathrm{supp}(w)| \le 5$ Closure & $T_6^*$ Sharpness) | **AIRTIGHT** | Pure algebraic closure for all oriented digraphs (arbitrary $\alpha(D)$); 1-step peeling is sharp at $|T|=6$ via $T_6^*$ (`adj=[36,17,10,35,13,22]`) under $w=(\frac{1}{5},\frac{1}{5},\frac{1}{5},\frac{2}{15},\frac{2}{15},\frac{2}{15})$. |
| **Theorem 2.15** (Disjoint-$Z_i$ & Deg-0-$Z_i$ Singleton-King Rescue) | **STRUCTURAL HALF AIRTIGHT; DEG-0 CLAIM NEEDS REPAIR** | Disjointness of $Z_1, Z_2, Z_3$, disjointness from $M^-_0$, and unique in-neighbor $b_{i-1} \in B$ are **airtight**. The unqualified claim "$N_{\overline{D}}(z) = \emptyset \implies \{z\}$ is a singleton king" is **FALSE** when $|Z_i| \ge 2$ and $z$ is not a king of $D[Z_i]$ (8-vertex counterexample below). Repaired cleanly below. |

### 1.1 Audit Proof of Theorem 2.12 (Universal Independent-Set Weight-Peeling)
**Statement.** Let $D=(V,A)$ be any finite loopless digraph (arbitrary digons, arbitrary $\alpha(D)$), $w: V \to \mathbb{R}_{\ge 0}$, and $S \subseteq V$ a nonempty independent set with $w(N^+_D(S)) \le w(S)$. Let $H = D - N^+_D[S]$. If $H = \emptyset$, $S$ is an independent QK of $D$ with $w(N^+_D[S]) = w(V)$. If $H \neq \emptyset$ and $Q_H \in \mathrm{QK}(H)$ satisfies $w(N^+_H[Q_H]) \ge \frac{1}{2}w(V(H))$, then $Q := Q_H \cup (S \setminus N^+_D(Q_H))$ is an independent QK of $D$ with $w(N^+_D[Q]) \ge \frac{1}{2}w(V)$.

**Edge-case verification.**
1. *Independence (with arbitrary digons):* $Q_H$ and $S' := S \setminus N^+_D(Q_H)$ are each independent. No arc $s \to q$ ($s \in S', q \in Q_H$) exists because $Q_H \subseteq V \setminus N^+_D[S]$ (even a digon $s \leftrightarrow q$ would place $q \in N^+_D(S)$, impossible). No arc $q \to s$ exists by definition of $S'$.
2. *Quasi-kernel 2-coverage (including partial hits):* Every $v \in V(H)$ is in $N^{++}_H[Q_H] \subseteq N^{++}_D[Q]$. Every $s \in S$ is either in $S' \subseteq Q$ (0-covered) or in $S \cap N^+_D(Q_H)$ (1-covered). Every $u \in N^+_D(S)$ has an in-neighbor $s \in S$; if $s \in S'$ then $u \in N^+_D(Q)$ (1-covered), and if $s \in S \cap N^+_D(Q_H)$ then $q \to s \to u$ for some $q \in Q_H$ (2-covered).
3. *Weight bound:* Since $N^+_H[Q_H] \subseteq V(H)$ and $S \subseteq N^+_D[Q]$ are disjoint (and $V = V(H) \sqcup S \sqcup N^+_D(S)$ as $S$ is independent),
$$w(N^+_D[Q]) \ge w(N^+_H[Q_H]) + w(S) \ge \frac{1}{2}\big(w(V) - w(S) - w(N^+_D(S))\big) + w(S) = \frac{1}{2}w(V) + \frac{w(S) - w(N^+_D(S))}{2} \ge \frac{1}{2}w(V).$$
Verified in Gate 1 across 100 exact-`Fraction` lifts (89 with digons, 38 with partial hits on $S$).

### 1.2 Audit Proof of Theorem 2.13 (Acyclic-Remainder 100%-Coverage & Peeling)
**Statement.** If $D=(V,A)$ is a finite loopless digraph and $T \subseteq V$ induces a DAG $D[T]$, then $D$ admits an independent QK $Q$ with $T \subseteq N^+_D[Q]$. Consequently, if $S \subseteq V$ is independent and $D[T \setminus N^+_D[S]]$ is acyclic, then $D$ admits $Q \in \mathrm{QK}(D)$ with $w(N^+_D[Q]) \ge w(V) - w(N^+_D(S))$.

**Proof (sink-peeling induction on $|V|$).** If $T = \emptyset$, any QK of $D$ (Chvátal–Lovász) works. Otherwise $D[T]$ is a nonempty DAG and has a **sink** $t \in T$, so $N^+_D(t) \cap T = \emptyset$ (note: digons between $t$ and $V \setminus T$ are allowed). Let $H = D - N^+_D[t]$; then $T_H := T \cap V(H) = T \setminus \{t\}$ still induces a DAG. By induction, $H$ has an independent QK $Q_H$ with $T \setminus \{t\} \subseteq N^+_H[Q_H]$. Set $Q := Q_H$ if $Q_H \cap N^-_D(t) \neq \emptyset$ (then $Q_H$ 1-covers $t$ as well as $T \setminus \{t\}$), and $Q := Q_H \cup \{t\}$ otherwise (then $t \in Q$). In both cases $Q \in \mathrm{QK}(D)$ and $T \subseteq N^+_D[Q]$. For the peeling corollary, apply 100%-coverage to $H = D - N^+_D[S]$ with $T_H = T \setminus N^+_D[S]$ and lift via $Q = Q_H \cup (S \setminus N^+_D(Q_H))$, which 1-covers $T_H \sqcup S = T \setminus N^+_D(S)$ and loses at most $w(N^+_D(S))$.
Verified constructively in Gate 2 on 120 digraphs (108 with digons outside $T$).

### 1.3 Audit of Theorem 2.14 ($|\mathrm{supp}(w)| \le 5$ & $T_6^*$ Sharpness)
In a minimal oriented counterexample with $w(V) = 1$, Theorem 2.12 yields $w(N^+_T(x)) > w(x)$ (so $d^+_T(x) \ge 1$ and $w(x) < 1/2$) for all $x \in T$, and Theorem 2.13 yields $w(N^+_T(x)) > 1/2$ whenever $R_x = T \setminus N^+_T[x]$ is acyclic.
- If $|T| \le 4$: for every $x \in T$, $|R_x| \le 2$ is automatically acyclic, so $w(N^+_T(x)) > 1/2$ for all $x$; summing $w(x)w(N^+_T(x))$ gives $\frac{1}{2} < \sum_x w(x)w(N^+_T(x)) \le \frac{1 - \sum w(x)^2}{2}$, impossible.
- If $|T| = 5$: any $x$ with $d^+_T(x) \ge 2$ has $|R_x| \le 2$ (acyclic), so $w(N^+_T(x)) > 1/2$. Any $x$ with $d^+_T(x) = 1$ (say $x \to u$) has $|R_x| = 3$; if $R_x$ were acyclic then $w(u) > 1/2$, impossible, so $D[R_x] = C_3$. Splitting $T = H \sqcup L$ ($d^+ \ge 2$ vs $d^+ = 1$) yields an immediate algebraic contradiction (verified across 200 lifts in Gate 3).
- Sharpness at $|T| = 6$: $T_6^*$ with `adj = [36, 17, 10, 35, 13, 22]` under $w = (\frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{2}{15}, \frac{2}{15}, \frac{2}{15})$ fails Theorem 2.12 at every vertex and fails 1-step Theorem 2.13 at every vertex with acyclic $R_x$, while its own max QK coverage is $2/3$ (Gate 3).

### 1.4 Audit & Repair of Theorem 2.15 (Disjoint-$Z_i$ Structure & Deg-0-$Z_i$ Rescue at $\Delta(\overline{D}) \le 3$)
Let $D$ be an oriented SC $\alpha(D) \le 2$ digraph with $\Delta(\overline{D}) \le 3$, $S$ a non-QK IS-maximizer with $U = V \setminus N^{++}_D[S] = \{u^*\}$, $B = N_{\overline{D}}(u^*) = \{b_1, b_2, b_3\}$ ($b_1 \to b_2 \to b_3 \to b_1$), and $Z_i = V \setminus N^{++}_D[\{u^*, b_i\}]$.
- **Structural Half (AIRTIGHT):** Every $z \in Z_i$ cannot be beaten by $b_i$ or $b_{i+1}$ (since $b_i \to b_{i+1}$), and $z \notin M^-_0$ (as $S$ 2-covers $z$ via $B$); hence $b_{i-1}$ is the **unique** in-neighbor of $z$ in $B$. Since $b_{i-1}$ determines $i$ uniquely, $Z_1, Z_2, Z_3$ are pairwise disjoint and disjoint from $M^-_0$ (verified on 200/200 instances in Gate 4).
- **Precision Defect Refuted:** The unqualified claim *"whenever $z \in Z_i$ satisfies $N_{\overline{D}}(z) = \emptyset$, $\{z\}$ is a singleton king"* is **FALSE** when $|Z_i| \ge 2$ and $z$ is not a king of $D[Z_i]$.
  - **Explicit 8-vertex counterexample (Gate 4):**
    `adj = [16, 68, 168, 2, 14, 153, 181, 27]` (oriented, SC, $\alpha(D) = 2$, $\Delta(\overline{D}) \le 3$).
    Here $S = \{4\}$ has $U = \{0\}$, $B = \{1, 2, 3\}$ ($1 \to 2 \to 3 \to 1$), and $Z_3 = V \setminus N^{++}_D[\{0, 3\}] = \{5, 7\}$.
    Vertex $z = 7 \in Z_3$ has $N_{\overline{D}}(7) = \emptyset$, yet $V \setminus N^{++}_D[\{7\}] = \{5\} \neq \emptyset$ (because $5 \to 7$ and $7$ has no 2-path to $5$). Vertex $5$ beats $7$ (king of $D[Z_3]$), has $N_{\overline{D}}(5) \neq \emptyset$, and forms a pair QK $\{5, k\}$.
- **Repaired Theorem 2.15 (Proved & Verified):** If $z \in Z_i$ satisfies $N_{\overline{D}}(z) = \emptyset$, then $z$ beats every vertex of $N^+_D[\{u^*, b_i\}]$ (since $z \notin N^{++}_D[\{u^*, b_i\}]$ and $z$ has no non-neighbors), and therefore $z$ 2-covers **all of $V \setminus Z_i = N^{++}_D[\{u^*, b_i\}]$**. Consequently, $\{z\}$ is a singleton king of $D$ **if and only if** $z$ 2-covers $Z_i$ in $D$ (in particular, sufficient whenever $z$ is a king of $D[Z_i]$ or $|Z_i| = 1$).

---

## 2. Target 2A: Out-Kernel Refutation, Out-Kernel-Perfect Evidence, and NEW Theorem 2.16 ($k$-Step Acyclic-Remainder Peeling)

### 2.1 Refutation of Naive Out-Kernel 100%-Coverage
Merely assuming $D[T]$ admits an out-kernel $K$ does **NOT** guarantee a 100%-covering QK of $D$: if $Q' \in \mathrm{QK}(D - N^+_D[K])$ hits $k \in K$, dropping $k$ leaves $N^+_D(k) \cap T$ only 2-covered.
- **5-vertex witness (Gate 5):** `adj = [14, 4, 8, 2, 1]`, $T = \{0, 1, 2, 3\}$ ($0 \to 1, 2, 3$; $1 \to 2 \to 3 \to 1$; source $4 \to 0$). Out-kernel $K = \{0\}$ exists in $D[T]$, yet all 4 QKs of $D$ fail to 1-cover $T$.
- **6-vertex strongly connected witness (Gate 5):** `adj = [14, 4, 24, 2, 35, 1]`, same $T = \{0, 1, 2, 3\}$ with out-kernel $\{0\}$. Strongly connected, yet 0 of its QKs 1-cover $T$.

### 2.2 Out-Kernel-Perfect (OKP) 100%-Coverage Evidence
When $D[T]$ is **out-kernel-perfect** (every induced subdigraph of $D[T]$ has an out-kernel), computational tests found **0 counterexamples**:
- $T = (0 \leftrightarrow 1)$ (digon): exhaustive over all 1,024 4-vertex digraphs with arbitrary digons (0 failures, Gate 5), plus 20,000 random $n=5$ and 50,000 adversarial $n \in \{5, 6\}$ digon+$C_3$ trials (0 failures).
- $T = C_4$: exhaustive over all 81 $n=5$ (Gate 5) and 19,683 $n=6$ oriented extensions, plus 30,000 random $n \in \{6, 7\}$ oriented and 20,000 $n=6$ digon-outside trials (0 failures).
*(Status: strong computational evidence, open proof — sink-peeling of Theorem 2.13 does not directly apply when $D[T]$ has no sink.)*

### 2.3 NEW Theorem 2.16 ($k$-Step Acyclic-Remainder Independent-Set Peeling)
**Statement.** Let $D=(V,A)$ be any finite loopless digraph (arbitrary digons, arbitrary $\alpha(D)$), $w: V \to \mathbb{R}_{\ge 0}$, $T = \mathrm{supp}(w)$. Let $H_0 = D$ and for $j = 1, \dots, k$, let $S_j \subseteq V(H_{j-1})$ be a nonempty independent set, $B_j = N^+_{H_{j-1}}(S_j)$, and $H_j = H_{j-1} - (S_j \cup B_j)$. If $D[T \cap V(H_k)]$ is **acyclic**, then $D$ admits an independent QK $Q$ satisfying
$$w(N^+_D[Q]) \ge w(V) - \sum_{j=1}^k w(B_j).$$

**Proof (induction on $k \ge 0$).** Base case $k=0$ is Theorem 2.13. For $k \ge 1$, induction on $H_1 = D - (S_1 \cup B_1)$ produces $Q_1 \in \mathrm{QK}(H_1)$ with $w(N^+_{H_1}[Q_1]) \ge w(V(H_1)) - \sum_{j=2}^k w(B_j)$. Lifting via $Q = Q_1 \cup (S_1 \setminus N^+_D(Q_1))$ yields an independent QK of $D$ with disjoint $N^+_{H_1}[Q_1], S_1 \subseteq N^+_D[Q]$, hence $w(N^+_D[Q]) \ge w(V(H_1)) + w(S_1) - \sum_{j=2}^k w(B_j) = w(V) - \sum_{j=1}^k w(B_j)$. $\blacksquare$

### 2.4 Breaking the $|\mathrm{supp}(w)| = 6$ Barrier & Exact Sharpness at $|\mathrm{supp}(w)| = 7$
1. **$T_6^*$ is unconditionally sealed by 2-step peeling (Theorem 2.16):**
   - Under $w^* = (\frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{2}{15}, \frac{2}{15}, \frac{2}{15})$, peeling $S_1 = \{0\}$ ($B_1 = \{2, 5\}$, $R_0 = \{1, 3, 4\} = C_3$) then $S_2 = \{1\}$ ($B_2 = \{4\}$, $R_{0,1} = \{3\}$ acyclic) gives $w(N^+_D[Q]) \ge 1 - \frac{4}{15} - \frac{1}{5} = \frac{8}{15} > \frac{1}{2}$ in **every** ambient digraph $D$ containing $T_6^*$ (Gate 5).
   - **For ALL weights $w$ on $T_6^*$:** Let $H = \{3,4,5\}$ ($d^+=3$) and $M = \{0,1,2\}$ ($d^+=2$). Each $h \in H$ has $|R_h|=2$ (acyclic), so $w(N^+(h)) > 1/2$; summing over $H$ gives $w(H) + 2w(M) = 1 + w(M) > 3/2 \implies w(M) > 1/2$. Each $m \in M$ has $R_m = H$ ($C_3$), so 2-step peeling gives $w(N^+(m)) + \min_{h \in H} w(h) > 1/2$; summing over $M$ gives $1 + w(H) \ge \sum_{m \in M} w(N^+(m)) + 3\min_{h \in H} w(h) > 3/2 \implies w(H) > 1/2$, contradicting $w(H) + w(M) = 1$.
2. **Computational closure at $|\mathrm{supp}(w)| = 6$:** In an exhaustive C++ simplex sweep over all **32,768** 6-vertex tournaments, 1-step peeling leaves 1,440 survivors whereas **2-step peeling leaves 0 survivors**; across **11,410** random sink-free 6-vertex oriented digraphs, 1-step leaves 74 survivors and **2-step leaves 0 survivors**. *(Full algebraic proof for all 6-vertex oriented digraphs remains a clean follow-up; $T_6^*$ and all 6-vertex tournaments are completely cleared.)*
3. **Exact sharpness at $|\mathrm{supp}(w)| = 7$ via $QR_7$ (Gate 5):** In the Paley tournament $QR_7$ under uniform weights $w = (\frac{1}{7}, \dots, \frac{1}{7})$, every vertex has $d^+(x)=3$ ($3/7 > 1/7$, failing Theorem 2.12), every $R_x = N^-(x)$ is a $C_3$ (failing 1-step Theorem 2.13), and every $k$-step peel ($k \ge 1$) removes $B_1 = N^+(x)$ (weight $3/7$) plus at least one vertex of $R_x$ to kill the $C_3$ (weight $\ge 1/7$), so $\sum w(B_j) \ge 4/7 > 1/2$. Thus $k$-step acyclic-remainder peeling + Theorem 2.12 is **exact sharp at $|T|=7$**.

---

## 3. Target 2B: Refutation of 1-Step $Z_i$-Seed Replacement at $\Delta(\overline{D}) \le 3$ ($G_{12}^{2\text{-step}}$)

When $z \in Z_i$ has $N_{\overline{D}}(z) \neq \emptyset$, replacing $\{u^*, b_i\}$ by a 1-step King-Repair pair $\{z, k\}$ ($k \in N_{\overline{D}}(z)$) does **NOT** always produce a QK, even when $|Z_i| = 1$.

**Explicit 12-vertex witness $G_{12}^{2\text{-step}}$ (Gate 6):**
`adj = [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]`
- Oriented, strongly connected, $\alpha(D) = 2$, $\overline{D} = K_{1,3} \sqcup K_{1,3}$ (non-edges $\{0\}\times\{1,2,3\}$ and $\{5\}\times\{6,7,8\}$), $\Delta(\overline{D}) = 3$.
- $S = \{4\}$ has $U = \{0\}$; $B = \{1, 2, 3\}$ ($1 \to 2 \to 3 \to 1$).
- $\{0, 1\}$ has $|Z_1| = 1$ with $Z_1 = \{5\}$; $N_{\overline{D}}(5) = \{6, 7, 8\}$ induces $6 \to 7 \to 8 \to 6$.
- **All three** 1-step pairs seeded at $z = 5$ fail to be QKs: $\{5,6\}$ misses $\{9\}$, $\{5,7\}$ misses $\{10\}$, $\{5,8\}$ misses $\{11\}$.
- Meanwhile $\{9\}, \{10\}, \{11\}$ are singleton kings of $D$, so `repair_qw` terminates in 2 steps ($0 \to 5 \to 9/10/11$).

---

## 4. Target 2C: `repair_qw` Analysis & NEW Theorem 2.18 (No Short Cycles)

### 4.1 NEW Theorem 2.18 (No 2-Cycles or 3-Cycles in `repair_qw`)
**Statement.** Let $D=(V,A)$ be any oriented $\alpha(D) \le 2$ digraph and $w: V \to \mathbb{R}_{\ge 0}$. Along any `repair_qw` trajectory $x_0, x_1, x_2, \dots$ (where $x_{t+1} \in Z_{x_t} = V \setminus N^{++}_D[Q_w(x_t)]$ and $Q_w(x)$ is a king pair $\{x, k\}$ 2-covering $N_{\overline{D}}(x)$, or $\{x\}$ if $N_{\overline{D}}(x) = \emptyset$):
1. $x_t \in N^+_D(x_{t+1})$ for all $t \ge 0$ (hence **no 2-cycles**);
2. $x_t \in N^+_D(x_{t+2}) \cup N_{\overline{D}}(x_{t+2}) \subseteq N^{++}_D[Q_w(x_{t+2})]$ for all $t \ge 0$ (hence **no 3-cycles**).
3. Any cycle of length $\ge 4$ requires a non-edge $x_t \in N_{\overline{D}}(x_{t+2})$ along the trajectory.

**Proof.**
1. Since $x_{t+1} \notin N^{++}_D[Q_w(x_t)]$ and $Q_w(x_t)$ covers $N^+_D[x_t] \cup N_{\overline{D}}(x_t)$, we must have $x_{t+1} \to x_t$, so $x_t \in N^+_D(x_{t+1})$ (hence $x_t \notin Z_{x_{t+1}}$, ruling out 2-cycles).
2. Since $x_{t+2} \notin N^{++}_D[Q_w(x_{t+1})]$ and $x_t \in N^+_D(x_{t+1})$, the arc $x_t \to x_{t+2}$ is impossible. Thus either $x_{t+2} \to x_t$ or $x_t \in N_{\overline{D}}(x_{t+2})$; in both cases $x_t \in N^{++}_D[Q_w(x_{t+2})]$, so $x_t \notin Z_{x_{t+2}}$, ruling out 3-cycles.
3. If $x_{t+2} \to x_t$, then the same argument gives $x_t \in N^{++}_D[Q_w(x_{t+3})]$, so $x_t$ can only escape $N^{++}_D[Q_w(x_{t+3})]$ if $x_t \in N_{\overline{D}}(x_{t+2})$. $\blacksquare$

### 4.2 Stress Testing & Exact `Fraction` Verification
- **C++17 large-scale stress tests** (10,043 oriented SC $\alpha(D) \le 2$ digraphs total: 8,000 random $n=6..15$ + 2,043 adversarial including `D6*=C_6(1,2)`, `G_8^{noKR}`, `G_9^{KR}`, 200 SC orientations each of Petersen, Grötzsch, and Clebsch, bipartite complements, and $K_{1,d}$ star complements; 44,490 weight trials): **0 cycles**, **0 below-half averages**, `max_steps = 3`, minimum average $0.55$ (star-complement family).
- **Exact `Fraction` Gate 7 (`verify_all.py`):** 59 graphs (all named witnesses including $G_{12}^{2\text{-step}}$, plus 10 SC orientations each of Petersen, Grötzsch, Clebsch, and $K_{1,d}$ stars), 236 exact rational trials, 332 non-QK repairs: **0 cycles**, `max_steps = 3`, all Theorem 2.18 trajectory invariants verified, exact minimum weighted average $\mathbf{4/7 \ge 1/2}$.
