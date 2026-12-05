# SQK Lane 263: Independent Audit of Lane 260 & Global Kernel-Averaging FSP Routes

**Repository revision:** `f58b5be56e1e9dae20f08c559ff863d82795f5ed`  
**Verification script:** `scratch/sqk-lane-audit-l260-and-global-fsp-routes/verify_all.py` (exact integer & `fractions.Fraction` arithmetic, 6/6 gates PASS, exit 0)

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 260 (`sc_53cf976d0ff2d201145ce4faa2cfa78b6f64b64a336c1c0e9ca997ca051a12c9`) — ALL CLAIMS CONFIRMED AIRTIGHT:**
   - Re-derived and verified the sink-free SF family `U_p^split` ($n = 3p + 10$: `U_7^split` at $n=31$ odd, `U_8^split` at $n=34$ even), confirming $v=0$ is a global minimizer of $f(u) = |S_{\mathrm{init}}(u)| - |U(u)|$, $S_{\mathrm{both}} = \emptyset$, and every independent QK $Q \supseteq S_0$ satisfies $|Q| \ge 2p+2 > n/2$ ($16 > 15.5$ and $18 > 17$), refuting all $S_v$-seeded repairs of Theorem 1.2.
   - Proved and verified the **Unconditional Seed-$S_v$ Theorem** ($W_{\mathrm{bad}} = \emptyset$ unconditionally; $f(v) \ge d^+(v) + e$ in any order-minimal SQK counterexample; 120 SF digraphs / 848 non-sink vertices, 0 failures) and constructed the 9-vertex strongly connected sink-free SF witness `C9_fd` with $f(u) - d^+(u) = 0$ for every $u \in V$.
   - Constructed and certified in exact `Fraction` primal+dual LP arithmetic `W7_Pure` ($n=7$ strictly oriented SC: `L-Pure` $t^* = 1/3 < 1/2$, `L-Pure + L-Seed-S_v` $t^* = 5/6 = \text{Full FSP}$) and `W10_PureSeed` ($n=10$ SC: `L-Pure + L-Seed-S_v` $t^* = 1/3 < 1/2$, adding `{0, 4}` restores $t^* = 3/5$, Full FSP $= 1$).

2. **Target 2 — Global Kernel Decomposition & $(1,2)$-Dicolorable FSP Frontier:**
   - **Refutation of Universal Strong-$P_3$ for $(1,2)$-Dicolorable Digraphs (`D15_SC`):** Proved algebraically (and confirmed over all 56 QKs) that `D15_SC` has **exact minimum FSP support size 4** (zero support-2 or support-3 FSP distributions; explicit uniform support-4 FSP distribution achieves $\mathbb{E}|Q| = 9/2 \le 15/2$ and $\min_v \mathbb{P}(v \in N^+[Q]) = 1/2$). Verified 200/200 adversarial $(1,2)$-dicolorable SF digraphs with $\mathrm{src}(H) \neq \emptyset$ (100 general + 100 hard $P_7$-based) satisfy FSP with 0 failures.
   - **NEW Theorem A (Universal Dominating-Kernel Strong-$P$ & FSP):** Every finite loopless source-free digraph $D$ admitting a dominating independent set $K$ ($N^+[K] = V$) satisfies **Strong-$P$** (hence Universal FSP and SQK), with **zero structural hypothesis on $D - K$** (arbitrary digons, sinks, disconnectedness, or non-Two-KP $D - K$ such as $P_7$). Verified constructively on 150/150 diverse SF digraphs.
   - **NEW Theorem B (Safe-Feedback / Digon-Back Independent-Set FSP Lift):** For any SF digraph $V = I \sqcup H$ where $I$ is independent, $H$ is SF with FSP distribution $\mu_H$, and every $x \in I, Q_H \in \mathrm{supp}(\mu_H)$ satisfies $N^+(x) \cap Q_H \neq \emptyset \implies N^-(x) \cap Q_H \neq \emptyset$ (automatically holding for sinks, digon-back arcs, or feedback into $H \setminus \bigcup \mathrm{supp}(\mu_H)$), an explicit finite rational lift yields an FSP distribution on $D$. This generalizes Sink-Deletion (Thm 2.C) and directly proves FSP on `D15_SC` ($t^* = 4/7, \mathbb{E}|Q| = 4$) in one line. Verified constructively on 120/120 diverse instances + `D15_SC`.

3. **Target 3 — Bypassing `W10_PureSeed` via Kernel-Averaging & Hub-Forced Lifts (`L-Force`):**
   - `W7_Pure` is Two-KP; `W10_PureSeed` admits a dominating kernel $K = \{2, 3, 5, 7, 8\}$ (so **Theorem A** immediately closes `W10_PureSeed` at $t^* = 1$!) and is $(1,2)$-dicolorable ($I = K$, $H = \{0,1,4,6,9\}$ Two-KP).
   - Adding the **Hub-Forced Lift `L-Force(u)`** (deleting $B = N^+[u] \cup N^-(u)$ to force $u$ into $Q$ instead of surrendering to Case 1) produces `{0, 4}` directly on `W10_PureSeed` and closes `W7_Pure` ($5/6$), `W10_PureSeed` ($2/3$), `P_7` ($4/7$), `D15_SC` ($4/7$, generating all 56/56 QKs), and 150/150 random $n \le 9$ SF sink-free digraphs (0 failures), with clean exact validity condition $N^-(u) \setminus N^+[u] \subseteq N^{++}[Q]$.

---

## 1. Target 1: Independent Audit of Lane 260

### 1.1 Refutation of All $S_v$-Seeded Repairs of Theorem 1.2 (`U_p^split`)

For integer $p \ge 7$, define `U_p^split` on $n = 3p + 10$ vertices:
- Fixed core (10 vertices): $0$, $1a$, $1b$, $u_3$, $u_0$, $x$, and $R = \{r_0, r_1, r_2, r_3\}$ forming a directed 4-cycle $r_0 \to r_1 \to r_2 \to r_3 \to r_0$.
- Three $p$-element layers: $S = \{s_0, \dots, s_{p-1}\}$, $F = \{4_0, \dots, 4_{p-1}\}$, $W = \{w_0, \dots, w_{p-1}\}$.
- Arcs:
  - $r_i \to r_{(i+1)\bmod 4}$, $r_i \to 0$, $r_i \to 1a$ for all $i \in \{0,1,2,3\}$; $r_0 \to u_0$.
  - $0 \to 1a, 1b$; $1a \to u_3$; $1b \to u_3, s_0$; $u_3 \to 1a$; $u_0 \to x, 1a, 1b$; $x \to 0, 1a$.
  - For each $j \in \{0, \dots, p-1\}$: $1a \to s_j$, $1b \to w_j$, $s_j \to u_3, u_0$, $u_3 \to 4_j$, $4_j \to w_j, 1a$, $w_j \to 0, 1a$.

**Proof of Properties (verified in Gate 1 for $p=7, n=31$ and $p=8, n=34$):**
1. **SF and sink-free:** Every vertex has $d^-(u) \ge 1$ and $d^+(u) \ge 1$.
2. **$v=0$ is a global minimizer of $f(u) = |S_{\mathrm{init}}(u)| - |U(u)|$:**
   - $A_0 = \{0, 1a, 1b\}$, $S_0 = S$ (size $p$), $U_0 = \{u_3\}$ (size 1, since $r_0 \to u_0$ keeps $u_0 \notin U_0$), so $f(0) = p - 1$.
   - Every $u \in R \cup F \cup W \cup \{u_3, u_0, x\}$ has $u \to 1a$ and $1b \notin A_u \cup S_u$ (since $u_0 \to 1b$ blocks $1b$ from $S_r$ for $r \in R$), so $S \setminus \{s_0\} \subseteq S_u$ (size $\ge p - 1$) while $s_0 \notin A_u \cup S_u$ blocks $u_3$ from $U_u$, giving $f(u) \ge p - 1$.
   - For $1a$ and $1b$, $u_3 \in A_u$ forces $F \subseteq S_u$ (size $p$) and $f(1a) = f(1b) = p \ge p - 1$.
   - For each $s_j \in S_0$, $A_{s_j} = \{s_j, u_3, u_0\}$ gives $S_{s_j} = F \cup \{x\}$ (size $p+1$), $U_{s_j} = \emptyset$, so $f(s_j) = p + 1 > f(0)$ and $S_{\mathrm{both}}(0, s_j) = S_0 \cap S_{s_j} = \emptyset$.
3. **Every independent QK $Q \supseteq S_0$ has $|Q| \ge 2p + 2 > n/2$:**
   - $R = C_4$ has zero external in-arcs, so $|Q \cap R| \ge 2$ (no single vertex 2-covers $C_4$).
   - Since $R \to 0$, $0 \notin Q$. Since $1a \to S_0$, $1b \to s_0$, and $S_0 \to \{u_3, u_0\}$, none of $\{0, 1a, 1b, u_3, u_0\}$ lies in $Q$.
   - For each $j \in \{0, \dots, p-1\}$, $N^-(w_j) = \{1b, 4_j\}$, $N^-(1b) = \{0, u_0\}$, $N^-(4_j) = \{u_3\}$, so the vertices within distance $\le 2$ to $w_j$ outside $\{0, 1a, 1b, u_3, u_0\}$ are precisely $\{4_j, w_j\}$.
   - Hence $Q \cap \{4_j, w_j\} \neq \emptyset$ for all $j = 0, \dots, p-1$. Because $S_0$, $R$, and the $p$ pairs $\{4_j, w_j\}$ are pairwise disjoint, $|Q| \ge p + p + 2 = 2p + 2 > (3p + 10)/2$ for all $p \ge 7$.

### 1.2 Unconditional Seed-$S_v$ Theorem & Refutation Witness `C9_fd`

**Theorem (Unconditional Seed-$S_v$).** *In any order-minimal counterexample $D$ to SQK (order $n$, $e = 1$ if $n$ even and $0$ if $n$ odd), every non-sink vertex $v \in V(D)$ satisfies $f(v) \ge d^+(v) + e$.*

*Proof.* Set $A_v = \{v\} \cup N^+(v)$, $S_v = \mathrm{src}(D - A_v)$, $U_v = \mathrm{src}(D - (A_v \cup S_v)) \subseteq N^+(S_v) \setminus A_v$, and $B_2 = A_v \cup S_v \cup N^+(S_v)$, so $|B_2| \ge 1 + d^+(v) + |S_v| + |U_v|$. Run NIF peeling on $D - B_2$ to obtain $(I_2, J_2, W_2, R_2)$ with $|I_2| \le |J_2|$ and $R_2$ SF ($|R_2| < n$). Let $Q_{R_2}$ be an independent QK of $R_2$ with $2|Q_{R_2}| \le |R_2|$, and set $Q_{\mathrm{part}} = S_v \cup I_2 \cup Q_{R_2}$.
- **Zero $W_{\mathrm{bad}}$:** Every $w \in W_2$ has $N^-(w) \subseteq B_2 \cup J_2$. Since $w \notin S_v = \mathrm{src}(D - A_v)$, we have $N^-(w) \not\subseteq A_v$, so $N^-(w)$ intersects $S_v \cup (N^+(S_v) \setminus A_v) \cup J_2 \subseteq N^+[Q_{\mathrm{part}}]$. Thus every $w \in W_2$ is already 2-covered by $Q_{\mathrm{part}}$ in **both** Case 1 and Case 2.
- **Size bound:** Set $Q = Q_{\mathrm{part}}$ in Case 1 ($Q_{\mathrm{part}} \cap N^-(v) \neq \emptyset$) and $Q = Q_{\mathrm{part}} \cup \{v\}$ in Case 2 ($Q_{\mathrm{part}} \cap N^-(v) = \emptyset$). In both cases $Q$ is an independent QK of $D$ with
  ```math
  2|Q| \le 2|S_v| + 2 + (|I_2| + |J_2|) + |R_2| \le 2|S_v| + 2 + n - |B_2| \le n + f(v) - d^+(v) + 1.
  ```
  Since $D$ is a counterexample, $2|Q| \ge n + 1 + e$, yielding $f(v) \ge d^+(v) + e$. $\square$

**Witness `C9_fd` (9v SC sink-free SF, Gate 2):**  
Three hubs $\{1, 4, 7\}$ forming a complete digon triangle $K_3^{\leftrightarrow}$, each with two private digon leaves: $7 \leftrightarrow \{0, 2\}$, $1 \leftrightarrow \{3, 5\}$, $4 \leftrightarrow \{6, 8\}$. Every leaf has $d^+ = 1, |S| = 1, |U| = 0, f = 1$; every hub has $d^+ = 4, |S| = 4, |U| = 0, f = 4$. Thus $f(u) - d^+(u) = 0 \ge 0$ for all $u \in V$, proving Seed-$S_v$ alone cannot eliminate all sink-free minimal counterexamples.

### 1.3 Refutation of 1-Step $v$-Deletion FSP Lifts (`W7_Pure` & `W10_PureSeed`)

- **`W7_Pure` (7v strictly oriented, SC, sink-free SF, Gate 3):**
  $0 \to \{1, 3\}$, $1 \to \{2, 3\}$, $2 \to \{0, 3\}$, $3 \to \{4, 5, 6\}$, $4, 5, 6 \to 0$.
  - `L-Pure` produces only $\{(0,), (1,), (1,4), (1,5), (1,6), (2,)\}$ — every QK 1-covers at most 1 of $\{4, 5, 6\}$, certified by dual $w = (0,0,0,0,1/3,1/3,1/3), \lambda = 0$, so exact $t^* = 1/3 < 1/2$.
  - `L-Pure + L-Seed-S_v` adds $(1,4,5,6)$ and $(2,4,5,6)$, restoring exact $t^* = 5/6$ (matching Full FSP).
- **`W10_PureSeed` (10v SC, sink-free SF, Gate 3):**
  `0:[1,2,3,5,6,8,9], 1:[0,2,5,6], 2:[0,1], 3:[0,1,4,6], 4:[2,5,6,8], 5:[6], 6:[0,2,5,7], 7:[0,4,6,9], 8:[1,6,9], 9:[2,5,6]`.
  - `L-Pure + L-Seed-S_v` stalls at exact $t^* = 1/3 < 1/2$, certified by dual $w = (0,0,1/3,0,0,1/3,0,0,1/3,0), \lambda = 0$ (every lifted QK 1-covers at most 1 of $\{2, 5, 8\}$).
  - Adding the single 2-vertex independent QK `{0, 4}` restores exact $t^* = 3/5 \ge 1/2$; Full FSP is $t^* = 1$.

---

## 2. Target 2: Global Kernel Decomposition & $(1,2)$-Dicolorable FSP Routes

### 2.1 `D15_SC`: Exact Minimum FSP Support Size Is 4 (Refuting Universal Strong-$P_3$)

Recall `D15_SC` ($n=15$ strictly oriented, SC, sink-free, $(1,2)$-dicolorable via $I = \{0, 8, 9, 10, 11, 12, 13\}$ and Two-KP $H = \{1..6, 7, 14\}$ with $\mathrm{src}(H) = \{7\}$): Paley $P_7$ on $\{0..6\}$, $i \to i+7$ and $i+7 \to 14$ for $i \in \{0..6\}$, $14 \to 0$, and $i \to 14$ for $i \in \{1..6\}$.

**Proposition 2.1 (Gate 4).** *`D15_SC` admits no FSP distribution of support size $\le 3$, and has an explicit uniform support-4 FSP distribution.*

*Proof.* Every independent QK $Q$ of `D15_SC` (56 total) satisfies $|Q \cap P_7| = 1$ (since $\alpha(P_7) = 1$ and $14 \in Q$ cannot 2-cover $\{3, 5, 6\}$), so $|N^+[Q] \cap P_7| = 4$. Suppose a support-3 FSP distribution $(Q_1, Q_2, Q_3)$ with weights $p_1 \ge p_2 \ge p_3 > 0$, $p_1 + p_2 + p_3 = 1$ existed.
- If $p_1 < 1/2$, then every $v \in P_7$ must be 1-covered by at least 2 of $Q_1, Q_2, Q_3$, requiring $\sum_{r=1}^3 |N^+[Q_r] \cap P_7| \ge 2 \cdot 7 = 14$, contradicting $3 \cdot 4 = 12 < 14$.
- If $p_1 \ge 1/2$, then $Q_1$ misses 3 vertices of $P_7$, each of which must be covered by $Q_2$ (if $p_2 = 1/2$, impossible since no two vertices of $P_7$ cover all 7 vertices) or by both $Q_2$ and $Q_3$ (so $N^+[Q_1] \cup (N^+[Q_2] \cap N^+[Q_3]) = P_7$, implying $N^+[Q_1] \cup N^+[Q_2] = P_7$, again impossible).

Conversely, the 4 independent QKs
```math
Q_1 = \{2, 7, 8, 12, 13\},\quad Q_2 = \{4, 7, 9, 10, 13\},\quad Q_3 = \{5, 8, 10, 11\},\quad Q_4 = \{6, 9, 11, 12\}
```
with uniform weights $1/4$ each achieve $\mathbb{E}|Q| = 18/4 = 9/2 \le 15/2$ and 1-cover every vertex of `D15_SC` at least $2/4 = 1/2$ of the time (exact counts $[2,2,2,2,2,2,4,2,2,3,2,3,3,3,4]$). $\square$

In addition, 200/200 adversarial $(1,2)$-dicolorable SF digraphs with $\mathrm{src}(H) \neq \emptyset$ (100 general + 100 hard $P_7$-based) passed exact `Fraction` FSP with 0 failures (Gate 4).

### 2.2 NEW Theorem A: Universal Strong-$P$ & FSP for Dominating-Kernel-Admitting SF Digraphs

**Theorem A (Gate 5).** *Let $D = (V, E)$ be any finite loopless source-free digraph (digons, sinks, disconnectedness allowed) admitting a dominating independent set $K \subseteq V$ (i.e., $K$ is independent and $N^+[K] = V$). Then $D$ satisfies Strong-$P$, Universal FSP, and SQK — with NO hypothesis on $H = D - K$.*

*Proof.* Let $H = V \setminus K$. Since $D$ is SF and $K$ is independent, every $x \in K$ has an in-neighbor $h_x \in H$ (so $H \neq \emptyset$ whenever $V \neq \emptyset$). Since $N^+[K] = V$, each $h \in H$ has an in-neighbor $k(h) \in K$. Define
```math
Q_2 := \{k(h) : h \in H\} \subseteq K.
```
1. **Independence:** $Q_2 \subseteq K$ is independent.
2. **Size:** $|Q_2| \le |H| = n - |K|$, so $|K| + |Q_2| \le n$.
3. **2-covering:** Every $h \in H$ is 1-covered by $k(h) \in Q_2$ ($H \subseteq N^+(Q_2)$). Every $x \in K$ has an in-neighbor $h_x \in H \subseteq N^+(Q_2)$, so either $x \in Q_2$ or $k(h_x) \to h_x \to x$ 2-covers $x$. Thus $Q_2$ is an independent QK of $D$.
4. **Strong-$P$ & FSP:** Both $K$ and $Q_2$ are independent QKs with $|K| + |Q_2| \le n$ and $N^+[K] \cup N^+[Q_2] = V$ (in fact $N^+[K] = V$). The distribution $\mu = \frac{1}{2}\delta_K + \frac{1}{2}\delta_{Q_2}$ (or $\delta_K$ if $Q_2 = K$) satisfies $\mathbb{E}|Q| \le n/2$, $\mathbb{P}(v \in N^+[Q]) \ge 1/2$ for all $v \in K$, and $\mathbb{P}(h \in N^+[Q]) = 1$ for all $h \in H$. $\square$

*Corollary A.1.* No counterexample to Universal FSP (or SQK) can admit a dominating independent set $K$ of **any** size (even $|K| > n/2$).

### 2.3 NEW Theorem B: Safe-Feedback / Digon-Back Independent-Set FSP Lift

**Theorem B (Gate 5).** *Let $D = (V, E)$ be a finite loopless SF digraph with $V = I \sqcup H$, where $I$ is independent and $H = D - I$ is SF and admits an FSP distribution $\mu_H$. Suppose that for every $x \in I$ and every $Q_H \in \mathrm{supp}(\mu_H)$,*
```math
N^+(x) \cap Q_H \neq \emptyset \implies N^-(x) \cap Q_H \neq \emptyset.
```
*(This holds automatically if $I$ is a set of sinks, or every arc from $I$ to $H$ is a digon, or $N^+(I) \cap \bigcup_{Q_H \in \mathrm{supp}(\mu_H)} Q_H = \emptyset$.) Then $D$ satisfies Universal FSP.*

*Proof.* For each $x \in I$, partition $\mathrm{supp}(\mu_H)$ into three disjoint events:
- $E_1(x) = \{N^-(x) \cap Q_H \neq \emptyset\}$ (prob $p_1(x)$),
- $E_2(x) = \{N^-(x) \cap Q_H = \emptyset \text{ and } N^-(x) \cap N_H^+(Q_H) \neq \emptyset\}$ (prob $p_2(x)$),
- $E_3(x) = \{N^-(x) \cap N_H^+[Q_H] = \emptyset\}$ (prob $p_3(x)$).

Since $D$ is SF and $I$ is independent, $x$ has an in-neighbor $h_x \in H$. Because $\mu_H$ is FSP on $H$, $p_3(x) \le \mathbb{P}(h_x \notin N_H^+[Q_H]) \le 1/2$. Set $r_x = 0$ if $p_1(x) + p_3(x) \ge 1/2$, else $r_x = (1/2 - p_1(x) - p_3(x))/p_2(x) \in (0, 1)$ (well-defined since $p_2(x) = 1 - p_1(x) - p_3(x) > 1/2$). Draw $Q_H \sim \mu_H$ and an independent uniform $U \in [0, 1]$, and form $Q_D = Q_H \cup A(Q_H, U)$ where $x \in A(Q_H, U)$ iff $E_3(x)$ holds or ($E_2(x)$ holds and $U < r_x$). (Since $U$ only crosses finitely many breakpoints $\{r_x : x \in I\}$, this is a finite exact rational convex combination of QKs.)
- **Independence:** Every $x \in A(Q_H, U)$ satisfies $N^-(x) \cap Q_H = \emptyset$, so by hypothesis $N^+(x) \cap Q_H = \emptyset$; hence $A(Q_H, U) \subseteq I$ has no arcs to or from $Q_H$.
- **2-covering:** Every $h \in H$ is 2-covered by $Q_H$; every $x \in I$ is either in $E_1 \cup E_2$ (2-covered by $Q_H$) or in $E_3$ (included in $Q_D$).
- **Expected size:** $\mathbb{P}(x \in A) = p_3(x) + r_x p_2(x) = \max(p_3(x), 1/2 - p_1(x)) \le 1/2$, so $\mathbb{E}|Q_D| = \mathbb{E}|Q_H| + \sum_{x \in I} \mathbb{P}(x \in A) \le |H|/2 + |I|/2 = n/2$.
- **1-coverage:** For $h \in H$, $\mathbb{P}(h \in N_D^+[Q_D]) \ge \mathbb{P}(h \in N_H^+[Q_H]) \ge 1/2$. For $x \in I$, $\mathbb{P}(x \in N_D^+[Q_D]) \ge p_1(x) + \max(p_3(x), 1/2 - p_1(x)) = \max(p_1(x) + p_3(x), 1/2) \ge 1/2$. $\square$

*Application to `D15_SC`:* Take $H = P_7 \cup \{14\}$ (SF, with $\mu_H$ uniform on the 7 singletons $\{0\}, \dots, \{6\}$) and $I = \{7, \dots, 13\}$. Since $N^+(I) = \{14\}$ is disjoint from $\bigcup \mathrm{supp}(\mu_H) = P_7$, Theorem B applies immediately and recovers the exact optimal FSP distribution on `D15_SC` ($t^* = 4/7, \mathbb{E}|Q| = 4$).

---

## 3. Target 3: Structural Classification of `W10_PureSeed` & Hub-Forced Lifts (`L-Force`)

1. **Classification (Gate 6):**
   - `W7_Pure` is **Two-KP** ($V_1 = \{0\}, V_2 = \{1..6\}$), hence already closed by Two-KP Strong-$P$.
   - `W10_PureSeed` admits the **dominating kernel** $K = \{2, 3, 5, 7, 8\}$ ($|K| = 5 = n/2$, $N^+[K] = V$), so **Theorem A** immediately closes `W10_PureSeed` at $t^* = 1$. It is also $(1,2)$-dicolorable with $I = K$ and Two-KP $H = \{0, 1, 4, 6, 9\}$.
2. **Why `{0, 4}` rescued `W10_PureSeed` and the Hub-Forced Lift `L-Force(u)`:**
   In `L-Pure` and `L-Seed-S_v`, hub `4` (which 1-covers all three dual-active vertices `{2, 5, 8}`) is starved by Case 1 whenever $A_4$ is deleted. Defining **`L-Force(u)`** by deleting $B = \{u\} \cup N^+(u) \cup N^-(u)$ (forcing $u$ into $Q$ independently of $D - B$), NIF-peeling $D - B$ to $(I, J, W, R)$, and forming $Q = \{u\} \cup I \cup Q_R \cup W_{\mathrm{bad}}$ (keeping valid independent QKs, which holds whenever $N^-(u) \setminus N^+[u] \subseteq N^{++}[Q]$):
   - Generates `{0, 4}` directly at $u = 4$ on `W10_PureSeed`, raising `L-Pure + L-Seed-S_v + L-Force` to $t^* = 2/3 \ge 1/2$.
   - Simultaneously closes `W7_Pure` ($t^* = 5/6$), `P_7` ($t^* = 4/7$), `D15_SC` ($t^* = 4/7$, generating all 56/56 QKs), and **150/150** random $n \in \{7, 8, 9\}$ SF sink-free digraphs (0 failures; Gate 6).
   - **Exact scope boundary:** `L-Force(u)` is not unconditionally guaranteed to produce a QK when $N^-(u) \setminus N^+[u]$ contains a source-free core with zero in-arcs from outside; universal inductive FSP closure for arbitrary non-kernel-admitting Three-KP / $(1,2)$-dicolorable digraphs with arbitrary feedback arcs from $I$ into $\bigcup \mathrm{supp}(\mu_H)$ remains the clean next frontier.
