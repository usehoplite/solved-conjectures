# SQK Lane 260 — Audit of Lane 258, Complete $W_{\mathrm{cross}}$ Repair/Refutation of Theorem 1.2, and 1-Step $v$-Deletion FSP Lift Obstructions

## Executive Summary

1. **Target 1 (Independent Audit of Lane 258 `thr_a1a5d5b19abf46f58606c0f5f5e0d9fb` — 100% Confirmed):**
   - Independently verified $D_9$ and the infinite strictly oriented, strongly connected, sink-free SF family $D_{6+k}$ ($k \ge 3$): $f(0) = f(2) = 0$ is a global minimizer, $S_{\mathrm{both}} = \emptyset$, $S_{\mathrm{new}} = \{4\}$, $W_{\mathrm{cross}} = \{6, 7, 8\}$, and exhaustive search over all $2^9 = 512$ subsets proves $\{2, 5, 6, 7, 8\}$ ($|Q| = 5 > 9/2$) is the unique independent QK of $D_9$ with $2 \in Q$ and $4 \notin Q$.
   - Independently re-derived and audited Lane 258's **Target 3 Theorems 3.4 & 3.5** ($y$-Hub sink-covering bounds): **100% airtight** (verified constructively across 100 sink-free SF cores / 654 vertices with 0 failures; moreover, the Seed-$S_H(y)$ branch yields $f_H(y)$ directly without needing $\max(0, f_H(y))$).
   - Diagnosed why Lanes 250/253/256 missed $D_9$: the $W_{\mathrm{cross}}$ bug only fires when $|W_{\mathrm{cross}}|$ exceeds the lift slack **and** every $w \in W_{\mathrm{cross}}$ is an isolated source after NIF peeling **and** Case 1 triggers simultaneously ($0/3,000$ hits in random $n \le 13$ sampling).

2. **Target 2 (Theorem 1.2 Repair vs. Universal Refutation):**
   - **Unconditional Refutation of ALL $S_v$-Seeded Repairs (R1a `keep_Snew`, R1b `selective_Snew`, R2-i drop-$N^-(v)$/add-$v$, R2-ii dominating $S^* \subseteq S_{\mathrm{new}}$):** Constructed the explicit sink-free SF family $U_p^{\mathrm{split}}$ ($p = 7, n = 31$ odd; $p = 8, n = 34$ even), where $v = 0$ is a **global minimizer of $f$** ($f(0) = p - 1 < f(s_1) = p + 1$ for all $s_1 \in S_0$, $S_{\mathrm{both}} = \emptyset$), and **every independent QK $Q$ containing $S_0$ satisfies $|Q| \ge 2p + 2 > n/2$** ($16 > 31/2$ and $18 > 34/2$).
   - **Unconditional Seed-$S_v$ Theorem (Zero $W_{\mathrm{cross}}$) & Refutation of Pure Seed-$S_v$ Sink-Free Elimination (`(R3)` $f(u) - d^+(u)$):** Proved unconditionally in 8 lines (zero $W_{\mathrm{cross}}$, verified on 899 non-sink vertices) that every non-sink $v$ in an order-minimal SQK counterexample satisfies $f(v) \ge d^+(v) + e$. However, while exhaustive search over all 593,959 sink-free SF digraphs on $n \in \{4, 5\}$ finds zero connected examples with $f(u) \ge d^+(u)$ for all $u$, C++17 search discovered the 9-vertex strongly connected sink-free SF witness `C9_fd` where $f(u) - d^+(u) = [0, 0, 1, 0, 1, 2, 2, 2, 0] \ge 0$ for every $u \in V$, proving Seed-$S_v$ alone cannot eliminate all sink-free minimal counterexamples.
   - **Exact Surviving Scope of Theorem 1.2:** Theorem 1.2 holds airtight whenever $W_{\mathrm{cross}} = \emptyset$ in Case 1 (e.g., $S_{\mathrm{new}} = \emptyset$, $N^+(v) \subseteq N^+(s_1)$, or $N^+(N^+(v) \setminus A_{s_1}) \cap N^+(S_{\mathrm{new}}) = \emptyset$). Universal elimination of sink-free and even-order minimal SQK counterexamples via Theorem 1.2 is **not** currently established.

3. **Target 3 (1-Step $v$-Deletion FSP Lifts & Exact Dual Obstructions):**
   - Derived the exact dual potential $\Phi_{w,\lambda}(Q) = 2w(N^+[Q]) - w(V) - \lambda(2|Q| - n)$ for the two clean 1-step $v$-deletion FSP lifts **`L-Pure(v)`** (delete $A_v$, NIF peel, lift $\mu_R$) and **`L-Seed-S_v(v)`** (put $S_v \subseteq Q$, delete $A_v \cup N^+[S_v]$, NIF peel, lift $\mu_R$). Both automatically include all king singletons (eliminating `W7_ori_H2`-type king-singleton starvation).
   - **Refuted `L-Pure` alone:** 7-vertex strictly oriented, strongly connected, sink-free SF digraph `W7_Pure` achieves exact $t^* = 1/3 < 1/2$ under `L-Pure` (dual $w = (0,0,0,0,1/3,1/3,1/3), \lambda = 0$), while `L-Pure + L-Seed-S_v` immediately restores $t^* = 5/6$ (matching Full FSP).
   - **Refuted `L-Pure + L-Seed-S_v` combined:** 10-vertex strongly connected, sink-free SF digraph `W10_PureSeed` achieves exact $t^* = 1/3 < 1/2$ under **all** `L-Pure(v)` and `L-Seed-S_v(v)` lifts combined (dual $w = (0,0,1/3,0,0,1/3,0,0,1/3,0), \lambda = 0$), while adding the single 2-vertex independent QK `{0, 4}` immediately restores FSP to $t^* = 3/5 \ge 1/2$ (Full FSP $t^* = 1$).

---

## Target 1: Independent Audit of Lane 258 (`thr_a1a5d5b19abf46f58606c0f5f5e0d9fb`)

### 1.1 Verification of $D_9$ and $D_{6+k}$ ($k \ge 3$)

For $k \ge 3$, define $D_{6+k}$ on $V = \{0, 1, 2, 3, 4, 5\} \cup \{6, \dots, 5+k\}$ with arcs:
- 6-cycle $0 \to 1 \to 2 \to 3 \to 4 \to 5 \to 0$,
- for each $w \in \{6, \dots, 5+k\}$: $1 \to w$, $4 \to w$, and $w \to 0$.

Then $D_{6+k}$ is strictly oriented, strongly connected, sink-free, and source-free. On $D_9$ ($k = 3$):
- $A_0 = \{0, 1\}$, $S_0 = \{2\}$, $U_0 = \{3\} \implies f(0) = 0$.
- $A_2 = \{2, 3\}$, $S_2 = \{4\}$, $U_2 = \{5\} \implies f(2) = 0$.
- $f(3) = 1$, and $f(u) = 0$ for all $u \in V(D_9) \setminus \{3\}$. Hence $v = 0$ is a global minimizer of $f$ with $s_1 = 2 \in S_0$, $S_{\mathrm{both}} = \emptyset$, and $S_{\mathrm{new}} = \{4\}$.
- Under `delete_Snew`, deleting $B_1 = A_0 \cup A_2 \cup S_2 = \{0, 1, 2, 3, 4\}$ leaves $I_1 = J_1 = R_1 = \emptyset$ and isolated sources $W_1 = \{5, 6, 7, 8\}$, where $5 \in U_2$ and $W_{\mathrm{cross}} = \{6, 7, 8\} \not\subseteq U_2 \cup U_0 \cup S_0$. Because $5 \to 0$ triggers Case 1 ($v = 0$ is not added), $Q_1 = \{2, 5, 6, 7, 8\}$ has $2|Q_1| - 9 = 1 > 0$ (and in general $2|Q_1| - (6+k) = k - 2 > 0$).
- Exhaustive enumeration of all $2^9 = 512$ subsets of $V(D_9)$ confirms there are 6 independent QKs total (`{0,3}`, `{1,3}`, `{1,4}`, `{0,2,4}`, `{1,3,5}`, `{2,5,6,7,8}`), and `{2,5,6,7,8}` is the **unique** independent QK with $2 \in Q$ and $4 \notin Q$.

### 1.2 Why Lanes 250/253/256 Missed $D_9$ (Exact Structural Signature of $W_{\mathrm{cross}}$)

A vertex $w \in W_i$ belongs to $W_{\mathrm{cross}}$ if and only if:
1. $w \notin B_i \cup I_i \cup J_i$ is an **isolated source** after NIF peeling $D - B_i$ (so $N^+_D(w) \subseteq B_i \cup I_i \cup J_i$, with zero out-arcs into $R_i$),
2. $N^-_D(w) \subseteq (A_v \setminus A_{s_1}) \cup S_{\mathrm{both}} \cup S_{\mathrm{new}}$,
3. $N^-_D(w) \cap (A_v \setminus (A_{s_1} \cup S_{s_1})) \neq \emptyset$ (so $w \notin U_{s_1}$), AND
4. $N^-_D(w) \cap S_{\mathrm{new}} \neq \emptyset$ (so $w \notin U_v \cup S_v$).

For `delete_Snew` to actually fail $2|Q_i| \le n$ at a minimizer $v$, we additionally require Case 1 ($Q_{\mathrm{part}, i} \cap N^-(v) \neq \emptyset$) and $|W_{\mathrm{cross}}|$ strictly exceeding the lift's slack (e.g. $|W_{\mathrm{cross}}| \ge 3$ in $D_9$). In random $n \le 13$ SF digraphs, this conjunction has negligible probability ($0/3,000$ random hits), explaining why Lanes 253 and 256 saw zero failures across 2,006 and 819 sampled graphs.

### 1.3 Independent Audit of Lane 258 Target 3 Theorems 3.4 & 3.5

Let $D$ be an odd-order minimal SQK counterexample with sink set $Z \neq \emptyset$ and sink-free SF core $H = D - Z$ ($h = |V(H)|$, $n = h + |Z|$ odd). For $y \in V(H)$, let $Z(y) = Z \cap N^+_D(y)$.

**Theorem 3.4 (Audited Airtight + Sharpened):** For every $y \in V(H)$,
$$2|Z(y)| \le |Z| - d^+_H(y) + \min\bigl(\max(0, |S_{\mathrm{init}}^H(y)| - 2),\ f_H(y)\bigr) \le |Z| - d^+_H(y) + \min\bigl(\max(0, |S_{\mathrm{init}}^H(y)| - 2),\ \max(0, f_H(y))\bigr).$$

*Proof:*
- **Pure $y$-Hub lift on $H$:** Delete $A_H(y)$ and NIF-peel $H - A_H(y) = I_1 \sqcup J_1 \sqcup W_1 \sqcup R_1$. Take a small QK $Q_{R_1}$ of $R_1$ ($2|Q_{R_1}| \le |R_1|$) and let $Q_{\mathrm{part}} = I_1 \cup Q_{R_1}$.
  - If $Q_{\mathrm{part}} \cap N^-_H(y) = \emptyset$: $Q_H = Q_{\mathrm{part}} \cup \{y\}$ is an independent QK of $H$ with $2|Q_H| \le h - d^+_H(y) + 1$, and $y \in Q_H$ 1-covers $Z(y)$.
  - If $Q_{\mathrm{part}} \cap N^-_H(y) \neq \emptyset$: $Q_H = Q_{\mathrm{part}} \cup W_{1,\mathrm{bad}}$ (with $W_{1,\mathrm{bad}} \subseteq S_{\mathrm{init}}^H(y)$) is an independent QK of $H$ with $2|Q_H| \le h - d^+_H(y) - 1 + |S_{\mathrm{init}}^H(y)|$, and $Q_{\mathrm{part}} \cap N^-_H(y)$ 2-covers $Z(y)$ via $y$.
  - In both cases $Q_H \cup Z^{\mathrm{unc}}(Q_H)$ is an independent QK of $D$ avoiding $Z(y)$, so $h + |Z| + 1 \le 2|Q_H| + 2(|Z| - |Z(y)|)$ yields $2|Z(y)| \le |Z| - d^+_H(y) + \max(0, |S_{\mathrm{init}}^H(y)| - 2)$.
- **Seed-$S_{\mathrm{init}}^H(y)$ lift on $H$:** Put $S_{\mathrm{init}}^H(y)$ into $Q_H$, delete $A_H(y) \cup N^+_H[S_{\mathrm{init}}^H(y)]$, and NIF-peel into $I_2 \sqcup J_2 \sqcup W_2 \sqcup R_2$. Every $w \in W_2$ has $N^-_H(w) \cap (N^+_H(S_{\mathrm{init}}^H(y)) \cup J_2) \neq \emptyset$ (else $w \in S_{\mathrm{init}}^H(y)$, already deleted), so $W_{2,\mathrm{bad}} = \emptyset$. Both Case 1 and Case 2 2-cover $Z(y)$ and satisfy $2|Q_H| \le h - d^+_H(y) + 1 + f_H(y)$, giving $2|Z(y)| \le |Z| - d^+_H(y) + f_H(y)$. $\square$

**Theorem 3.5 (Audited Airtight):** If $v \in V(H)$ has $S_{\mathrm{init}}^D(v) \subseteq Z$ and $\min(|S_{\mathrm{init}}^H(y)| - 2, f_H(y)) \le 0$ for all $y \in N^+_H(v)$, then $|Z| \ge 5$ for all $d = d^+_H(v) \ge 1$, and $|Z| \ge 7$ when $d = 1$.

*Proof:* Let $k = |Z(v)|$. From the residual graph $R_v = D - (A_D(v) \cup S_v)$ (source-free since $S_v \subseteq Z$ are sinks), any small QK $Q_R$ of $R_v$ must hit $N^-_D(v)$ (otherwise $Q_R \cup \{v\}$ is a small QK of $D$), so $n + 1 \le 2|Q_R| + 2|S_v| \le n - 1 - d - k + |S_v|$, forcing $|S_v| \ge d + k + 2$. By Theorem 3.4, every $y \in N^+_H(v)$ satisfies $2|Z(y)| \le |Z| - d^+_H(y) \le |Z| - 1$, hence $|Z(y)| \le \lfloor (|Z| - 1)/2 \rfloor$. Since $S_v \subseteq \bigcup_{y \in N^+_H(v)} Z(y)$:
- If $d = 1$ ($N^+_H(v) = \{y\}$): $|Z| \ge 2|Z(y)| + 1 \ge 2|S_v| + 1 \ge 2(3 + k) + 1 \ge 7$.
- If $d \ge 2$ and $|Z| \le 4$: $|Z(y)| \le 1$ for all $y \in N^+_H(v)$, giving $d + 2 \le |S_v| \le d$, contradiction. Thus $|Z| \ge 5$. $\square$

---

## Target 2: Complete Repair vs. Refutation of Theorem 1.2

### 2.1 Unconditional Seed-$S_v$ Theorem (Zero $W_{\mathrm{cross}}$)

**Theorem 2.1 (Unconditional Seed-$S_v$ Bound):** Let $D$ be any order-minimal SQK counterexample of order $n$ in any hereditary class $\mathcal{C}$, with $e = \mathbf{1}[n \text{ even}]$. Then for **every** non-sink vertex $v \in V(D)$:
$$f(v) = |S_v| - |U_v| \ge d^+(v) + e \ge 1.$$

*Proof:* Set $B = A_v \cup N^+[S_v]$ (which contains the disjoint sets $A_v \sqcup S_v \sqcup U_v$, so $|B| \ge |A_v| + |S_v| + |U_v|$), and NIF-peel $D - B = I \sqcup J \sqcup W \sqcup R$. Take a small QK $Q_R$ of $R$ ($2|Q_R| \le |R|$) and set $Q_{\mathrm{part}} = S_v \cup I \cup Q_R$. Every $w \in W$ has $N^-_D(w) \subseteq B \cup J$; since $w \notin A_v \cup S_v$, $N^-_D(w) \not\subseteq A_v$, and since $w \notin N^+(S_v)$, $N^-_D(w) \cap S_v = \emptyset$; hence $N^-_D(w) \cap (N^+(S_v) \cup J) \neq \emptyset$, so $W$ is completely 2-covered by $S_v \cup I$ ($W_{\mathrm{bad}} = \emptyset$ identically). Adding $v$ if $Q_{\mathrm{part}} \cap N^-(v) = \emptyset$ (Case 2) or omitting $v$ if $Q_{\mathrm{part}} \cap N^-(v) \neq \emptyset$ (Case 1) gives an independent QK $Q$ of $D$ with
$$1 + e \le 2|Q| - n \le 2|S_v| + 2 - (|A_v| + |S_v| + |U_v|) = f(v) - d^+(v) + 1 \implies f(v) \ge d^+(v) + e. \quad \square$$

### 2.2 Universal Refutation of ALL $S_v$-Seeded Repairs of Theorem 1.2 ($U_p^{\mathrm{split}}$)

Although `keep_Snew` solves $D_9$ (giving $Q = \{0, 2, 4\}$ of size $3 \le 4$), we prove that **none** of the repairs (R1a) `keep_Snew`, (R1b) `selective_Snew`, (R2-i) drop-$N^-(v)$/add-$v$, or (R2-ii) adding any subset $S^* \subseteq S_{\mathrm{new}}$ (even 2-covering $W_{\mathrm{cross}}$) can rescue Theorem 1.2.

**Theorem 2.2 (Universal Refutation of $S_v$-Seeded Theorem 1.2 Repairs):** For every integer $p \ge 7$, there exists a sink-free SF digraph $U_p^{\mathrm{split}}$ of order $n = 3p + 10$ ($n = 31$ odd at $p = 7$; $n = 34$ even at $p = 8$) such that:
1. $v = 0$ is a **global minimizer of $f$** ($f(0) = p - 1 = \min_{u \in V} f(u)$), and every $s_1 \in S_0$ is a non-sink with $f(s_1) = p + 1 > f(0)$ and $S_{\mathrm{both}} = \emptyset$.
2. **Every** independent QK $Q$ of $U_p^{\mathrm{split}}$ containing $S_0$ satisfies $|Q| \ge 2p + 2 > n/2$.
3. Consequently, `delete_Snew`, (R1a) `keep_Snew`, (R1b) `selective_Snew`, (R2-i), and (R2-ii) all fail simultaneously at $(0, s_1)$ for every $s_1 \in S_0$.

*Construction & Proof:* Define $U_p^{\mathrm{split}}$ on $n = 3p + 10$ vertices:
- $v = 0$, split hubs $1a = 1$ and $1b = 2$, with $0 \to 1a, 1b$;
- $S_0 = \{2_0, \dots, 2_{p-1}\}$ with $1b \to 2_j \to u_3$ for all $j$, plus $1a \to 2_0$;
- $u_3$ with $1a \to u_3$, $1b \leftrightarrow u_3$;
- $S_{\mathrm{new}} = \{4_0, \dots, 4_p\}$ (size $p + 1$) with $u_3 \to 4_j \to 1b$ for all $j$;
- $W_{\mathrm{cross}} = \{w_0, \dots, w_{p-1}\}$ (size $p$) with $1a \to w_j$, $4_j \to w_j$, $w_j \to 0$, $w_j \to u_3$ for $j = 0, \dots, p - 1$;
- $R = \{r_0, r_1, r_2, r_3\}$ forming a directed $C_4$ with **zero external in-arcs** and $r_i \to 0, u_3$ for all $i$;
- $u_0$ with $2_0 \to u_0$ and $u_0 \to 1a, 1b$.

Check the $f$-values: $f(0) = p - 1$ ($S_0$ size $p$, $U_0 = \{u_0\}$), $f(u_3) = f(4_j) = p - 1$, $f(u_0) = p$, $f(2_j) = f(w_j) = f(r_i) = p + 1$, $f(1a) = f(1b) = p + 2$, so $v = 0$ is a global minimizer of $f$. Now let $Q$ be **any** independent QK of $U_p^{\mathrm{split}}$ with $S_0 \subseteq Q$:
- Since $R = C_4$ has zero external in-arcs, $Q \cap R$ must be a QK of $C_4$, hence $|Q \cap R| \ge 2$.
- Since every $r \in R$ has $r \to 0$, $0 \notin Q$ (ruling out (R2-i)).
- Since $S_0 \subseteq Q$, independence forbids $1a$ ($1a \to 2_0$), $1b$ ($1b \to S_0$), $u_3$ ($S_0 \to u_3$), and $u_0$ ($2_0 \to u_0$).
- For each $j \in \{0, \dots, p - 1\}$, $N^-(w_j) = \{1a, 4_j\}$ and $N^-(4_j) = \{u_3\}$. Avoiding $\{0, 1a, 1b, u_3, u_0\}$, the **only** vertices in $U_p^{\mathrm{split}}$ at distance $\le 2$ to $w_j$ are $\{4_j, w_j\}$.
- Hence $|Q \cap \{4_j, w_j\}| \ge 1$ for each $j = 0, \dots, p - 1$, giving $|Q| \ge |S_0| + |Q \cap R| + p = 2p + 2 > (3p + 10)/2$ for all $p \ge 7$. $\square$

### 2.3 Refutation of Pure Seed-$S_v$ Sink-Free Elimination (`C9_fd`) & Surviving Scope

Can `(R3)` (minimizing $f^*(u) = f(u) - d^+(u)$) eliminate all sink-free minimal counterexamples via Theorem 2.1 alone? Exhaustive search over all 593,959 sink-free SF digraphs on $n \in \{4, 5\}$ finds zero connected examples with $f(u) \ge d^+(u)$ for all $u$. However, on $n = 9$, the strongly connected sink-free SF digraph **`C9_fd`**:
```
0 -> [8], 1 -> [2,3,6,8], 2 -> [8], 3 -> [1,4,7,8], 4 -> [3,8],
5 -> [1,3,8], 6 -> [1,3,8], 7 -> [1,8], 8 -> [0,1,3,5]
```
satisfies $f(u) - d^+(u) = [0, 0, 1, 0, 1, 2, 2, 2, 0] \ge 0$ for **every** $u \in V$. Thus Theorem 2.1 alone cannot eliminate sink-free minimal counterexamples.

**Exact Surviving Scope of Theorem 1.2 ($W_{\mathrm{cross}}$-Free Theorem 1.2):** For any hereditary class $\mathcal{C}$ and order-minimal counterexample $D \in \mathcal{C}$, if a non-sink minimizer $v$ of $f$ and non-sink $s_1 \in S_v$ satisfy $W_{\mathrm{cross}} = \emptyset$ in Case 1 (in particular if $S_{\mathrm{new}} = \emptyset$, $N^+(v) \subseteq N^+(s_1)$, or $N^+(N^+(v) \setminus A_{s_1}) \cap N^+(S_{\mathrm{new}}) = \emptyset$), then the original averaged `delete_Snew` proof is 100% airtight and yields the contradiction $f(v) \ge f(s_1) + \min(d^+(v), 2) + e$.

---

## Target 3: 1-Step $v$-Deletion FSP Lifts & Exact Dual Obstructions

By LP duality, a sink-free SF digraph $D$ satisfies FSP iff for every $w \in \mathbb{R}_{\ge 0}^V$ ($\sum w = 1$) and $\lambda \ge 0$, some independent QK $Q$ satisfies $\Phi_{w,\lambda}(Q) := 2w(N^+[Q]) - w(V) - \lambda(2|Q| - n) \ge 0$.

For any $v \in V(D)$, consider the two natural 1-step $v$-deletion inductive FSP lifts (using an FSP distribution $\mu_R$ on the smaller SF residual $D[R]$):
1. **`L-Pure(v)`:** Delete $A_v$, NIF-peel $D - A_v = I \sqcup J \sqcup W \sqcup R$, lift $\mu_R$.
   - Case 2 ($v$ added): $2\mathbb{E}|Q| - n \le -|W| \le 0$; 1-covers $A_v \cup I \cup J$ (prob 1) and $R$ (prob $\ge 1/2$), starving only $W \subseteq S_v$.
   - Case 1 ($v$ omitted): starves $N^+(v)$ and $W \setminus W_{\mathrm{bad}}$.
2. **`L-Seed-S_v(v)`:** Put $S_v \subseteq Q$, delete $A_v \cup N^+[S_v]$, NIF-peel into $I' \sqcup J' \sqcup W' \sqcup R'$, lift $\mu_{R'}$.
   - Case 2 ($v$ added): **zero starved vertices** (1-covers all of $V$ with prob $\ge 1/2$), with size $2\mathbb{E}|Q| - n \le f(v) - d^+(v) + 1$.
   - Case 1 ($v$ omitted): starves only $N^+(v)$, with size $2\mathbb{E}|Q| - n \le f(v) - d^+(v) - 1$.

Both lifts automatically include all king singletons (when $I = R = \emptyset$), rescuing `W7_ori_H2`-type obstructions, and achieve $0/600+$ failures on random $n \le 8$ sink-free SF digraphs (including $P_7$ at $t^* = 4/7$). However, both are unconditionally refuted by exact `Fraction` witnesses:

| Witness | Order / Class | `L-Pure` $t^*$ | `L-Pure + L-Seed-S_v` $t^*$ | Exact Dual $(w, \lambda)$ | Full FSP $t^*$ / Rescue |
|---|---|---|---|---|---|
| **`W7_Pure`** | $n = 7$, oriented, SC, sink-free | **$1/3 < 1/2$** | **$5/6 \ge 1/2$** | $w = (0,0,0,0,1/3,1/3,1/3), \lambda = 0$ | $5/6$ (rescued by `L-Seed-S_v`) |
| **`W10_PureSeed`** | $n = 10$, SC, sink-free | **$1/3 < 1/2$** | **$1/3 < 1/2$** | $w = (0,0,1/3,0,0,1/3,0,0,1/3,0), \lambda = 0$ | $1$ (**`{0, 4}`** restores $t^* = 3/5$) |

**Exact Dual Obstruction Mechanism (`W10_PureSeed`):**
- Adjacency list: `0:[1,2,7], 1:[4,6,9], 2:[7], 3:[0,7], 4:[2,5,7,8,9], 5:[0,7,9], 6:[4,7], 7:[0,3,8], 8:[7,9], 9:[7,8]`.
- The three dual-weighted targets $T = \{2, 5, 8\}$ are all 1-covered by hub $4$ ($4 \to \{2, 5, 8\}$).
- At $v = 4$, both `L-Pure(4)` and `L-Seed-S_v(4)` land in Case 1 ($4$ is never added, starving $T$).
- No single vertex $v$ captures all three of $\{2, 5, 8\}$ in $S_v$ (preventing `L-Seed-S_v` from covering $T$).
- For other $v$ (such as $v = 7$), NIF peeling peels $1 \to \{4, 6, 9\}$, which drops $T$ into $W \setminus W_{\mathrm{bad}}$ (2-covered via $1 \to 4 \to T$) instead of leaving $T$ inside $R$ for $\mu_R$ to 1-cover.
- **Lesson for Universal Sink-Free FSP:** Any universal inductive FSP lift must be able to **force a high-weight hub $h$ (like $4$ in `W10_PureSeed`) into $Q$** by deleting $N^+[h] \cup N^-(h)$ (or choosing an independent partner like `0` avoiding $N^-(h)$), rather than surrendering to Case 1 whenever $Q_R \cap N^-(h) \neq \emptyset$.

---

## Verification Receipts

All claims and witnesses are certified in exact integer and `fractions.Fraction` arithmetic by `verify_all.py` (3/3 suites passing, exit 0, zero tracked files modified).
