# SQK Lane 276 Report: Audit of Lane 273, 7-Vertex Theorem 2.20 Classification, Semicomplete-Support WLQK Analysis, and SF-OKP FSP/Strong-$P$ Lifting

**Directory:** `scratch/sqk-lane-audit-l273-and-okp100-wlqk-fsp/`
**Verifier:** `verify_all.py` (7/7 exact integer/`fractions.Fraction` gates PASS)

---

## 1. Independent Audit of Lane 273 (`thr_015ad8d318ed4f56b26031627b15cd56`) — ALL 4 THEOREMS AIRTIGHT

All four theorems of Lane 273 were re-derived from first principles and independently verified in exact arithmetic.

### 1.1 Theorem 2.19 (Universal OKP-Support 100%-Coverage) — AIRTIGHT

**Statement.** Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons, arbitrary $\alpha(D)$, sinks and disconnected components allowed) and $T \subseteq V$ any subset whose induced subdigraph $D[T]$ is out-kernel-perfect (OKP: every induced subdigraph $D[T']$ with $T' \subseteq T$ admits an independent set $K' \subseteq T'$ with $T' \subseteq N^+_{D[T']}[K']$). Then $D$ admits an independent quasi-kernel $Q$ such that $T \subseteq N^+_D[Q]$ (100% 1-coverage of $T$).

**Proof.**
1. Set $U = V \setminus N^+_D[T]$. By definition, there are no arcs from $T$ to $U$ (in particular, no digons between $T$ and $U$).
2. Let $Q_U$ be any independent quasi-kernel of $D[U]$ (exists by Chvátal–Lovász; if $U = \emptyset$, take $Q_U = \emptyset$).
3. Set $T' = T \setminus N^+_D(Q_U)$. Since $D[T]$ is OKP, $D[T']$ has an out-kernel $K' \subseteq T'$ (if $T' = \emptyset$, take $K' = \emptyset$).
4. Put $Q = Q_U \cup K'$.
5. **Independence:** $Q_U$ is independent in $D[U]$ and $K'$ is independent in $D[T']$ (so no arcs or digons inside $Q_U$ or inside $K'$). No arcs $K' \to Q_U$ exist since $K' \subseteq T$ and $Q_U \subseteq U = V \setminus N^+_D[T]$. No arcs $Q_U \to K'$ exist since $K' \subseteq T' = T \setminus N^+_D(Q_U)$. Hence $Q$ is independent in $D$.
6. **1-coverage of $T$:** Every $t \in T \cap N^+_D(Q_U)$ lies in $N^+_D[Q_U] \subseteq N^+_D[Q]$, and every $t \in T'$ lies in $N^+_{D[T']}[K'] \subseteq N^+_D[Q]$. Thus $T \subseteq N^+_D[Q]$.
7. **2-coverage of $V$:** $U$ is 2-covered by $Q_U \subseteq Q$; $T$ is 1-covered by $Q$; and every $x \in N^+_D(T) \setminus T$ has an in-neighbor $t \in T \subseteq N^+_D[Q]$, so $x$ is 2-covered by $Q$. Since $V = U \sqcup T \sqcup (N^+_D(T) \setminus T)$, $Q$ is an independent quasi-kernel of $D$. $\square$

**Edge cases checked:** digons inside $T$ and between $T$ and $N^+_D(T) \setminus T$, empty $U$, empty $T'$, sources in $D[U]$, and disconnected components. Verified on 2 explicit edge-case constructions + 300/300 diverse arbitrary-digon OKP-support digraphs (Gate 1).

### 1.2 Theorem 2.20 ($k$-Step OKP-Remainder Independent-Set Peeling) — AIRTIGHT

**Statement.** Let $D = (V, A)$ be any finite loopless digraph and $T \subseteq V$. Suppose $S_1, \dots, S_k$ ($k \ge 0$) is a sequence where $T_0 = T$, each $S_j$ is an independent set in $D[T_{j-1}]$, $T_j = T_{j-1} \setminus N^+_{T_{j-1}}[S_j]$, and $D[T_k]$ is OKP. Then $D$ admits an independent QK $Q$ such that every vertex of $T \setminus B$ is 1-covered by $Q$, where the bad set is
$$B = \bigcup_{j=1}^k N^+_{T_{j-1}}(S_j) = T \setminus \Big(T_k \cup \bigcup_{j=1}^k S_j\Big).$$

**Proof (induction on $k$).** Base $k = 0$: Theorem 2.19 gives $B = \emptyset$. Inductive step $k \ge 1$: set $H = D - N^+_D[S_1]$. Then $T \cap V(H) = T_1$, and $(S_2, \dots, S_k)$ is a $(k-1)$-step OKP-remainder peeling of $T_1$ in $H$ with bad set $B' = \bigcup_{j=2}^k N^+_{T_{j-1}}(S_j)$. By induction, $H$ has an independent QK $Q_H$ 1-covering $T_1 \setminus B'$. Set $Q = Q_H \cup (S_1 \setminus N^+_D(Q_H))$. Then $Q$ is independent (no arcs $S_1 \to V(H)$, no arcs $Q_H \to S_1 \setminus N^+_D(Q_H)$), 2-covers $V(H)$ via $Q_H$, 1-covers $S_1$ (each $s \in S_1$ lies in $Q$ or $N^+_D(Q_H)$), and hence 2-covers $N^+_D(S_1)$. Every vertex of $T_1 \setminus B'$ and every vertex of $S_1$ is 1-covered by $Q$, so the missed subset of $T$ is contained in $N^+_{T_0}(S_1) \cup B' = B$. $\square$

Verified on 150/150 non-acyclic OKP-remainder lifts ($C_4$ and digon-$K_2$ remainders, arbitrary digons) in exact `Fraction` (Gate 2).

### 1.3 Theorem 2.21 (Universal $|\mathrm{supp}(w)| \le 6$ Oriented WLQK) — AIRTIGHT

Exhaustive independent audit of all $2^{15} = 32,768$ labeled 6-vertex tournaments confirms the exact partition:
- $6,144$ have a sink (closed by Theorem 2.12),
- $26,304$ admit two disjoint $\le 2$-step acyclic-remainder bad sets (closed by Theorem 2.20),
- $320$ survivors split into exactly $80$ copies of $C_3 \to C_3$ (score sequence $(1,1,1,4,4,4)$, closed by Theorem 2.12 on the sink $C_3$) and $240$ copies of $T_6^*$ (score sequence $(1,2,3,3,3,3)$, closed by 4 balanced $\le 2$-step bad sets with exact LP value $t^* = 1/2$).

Verified across all 32,768 6-vertex tournaments plus 250/250 constructive lifts of $T_6^*$ ($n = 7..12$) in exact `Fraction` (Gate 3).

### 1.4 Theorem 2.22 (No 4-Cycles in `repair_qw` at $\Delta(\overline{D}) \le 3$ & $G_{16}^{\text{4-cyc}}$) — AIRTIGHT

**Proof.** Suppose $x_0 \to x_1 \to x_2 \to x_3 \to x_0$ is a 4-cycle of `repair_qw` on an $\alpha(D) \le 2$ oriented digraph $D$, where at step $t \in \mathbb{Z}_4$, $k_t \in N_{\overline{D}}(x_t)$ maximizes $w(N^+_D[y] \cap N_{\overline{D}}(x_t))$ (hence is a king of $D[N_{\overline{D}}(x_t)]$) and $x_{t+1} \in Z_{x_t} = V \setminus N^{++}_D[\{x_t, k_t\}]$.
1. Since $k_t$ 2-covers $N_{\overline{D}}(x_t)$ and $x_{t+1} \notin N^+_D[x_t]$, we have $x_{t+1} \to x_t$ for all $t$.
2. $x_{t+2} \in N_{\overline{D}}(x_t)$: if $x_t \to x_{t+2}$ then $x_t \to x_{t+2} \to x_{t+1}$ contradicts $x_{t+1} \in Z_{x_t}$; if $x_{t+2} \to x_t$ then $x_{t+3} \to x_{t+2} \to x_t$ contradicts $x_t \in Z_{x_{t+3}}$.
3. $k_t \neq x_{t+2}$ and $k_t \not\to x_{t+2}$ (else $k_t \to x_{t+1}$ or $k_t \to x_{t+2} \to x_{t+1}$ contradicts $x_{t+1} \in Z_{x_t}$). Since $k_t$ is a king of $D[N_{\overline{D}}(x_t)]$, there exists $u_t \in N_{\overline{D}}(x_t) \setminus \{k_t, x_{t+2}\}$ with $k_t \to u_t \to x_{t+2}$.
4. Shifting indices to $t-1$, we have $u_{t-1} \in N_{\overline{D}}(x_{t-1})$ with $k_{t-1} \to u_{t-1} \to x_{t+1}$. Then $u_{t-1} \in N_{\overline{D}}(x_t)$: $x_t \to u_{t-1}$ gives $x_t \to u_{t-1} \to x_{t+1}$ (contradicting $x_{t+1} \in Z_{x_t}$), and $u_{t-1} \to x_t$ gives $k_{t-1} \to u_{t-1} \to x_t$ (contradicting $x_t \in Z_{x_{t-1}}$).
5. $u_{t-1}$ is distinct from $\{x_{t+2}, k_t, u_t\}$: $u_{t-1} \neq x_{t+2}$ since $x_{t+3} = x_{t-1} \to x_{t+2}$ implies $x_{t+2} \notin N_{\overline{D}}(x_{t-1})$; $u_{t-1} \neq k_t$ since $u_{t-1} \to x_{t+1}$ while $k_t \not\to x_{t+1}$; $u_{t-1} \neq u_t$ else $k_t \to u_t = u_{t-1} \to x_{t+1}$ contradicts $x_{t+1} \in Z_{x_t}$.
6. Thus $\{x_{t+2}, k_t, u_t, u_{t-1}\} \subseteq N_{\overline{D}}(x_t)$ has size $\ge 4$, proving **no 4-cycles when $\Delta(\overline{D}) \le 3$**.
7. **Tie-free bound $\Delta(\overline{D}) \ge 5$:** If $\deg_{\overline{D}}(x_t) = 4$, then $k_t$ beats only $u_t$ inside $N_{\overline{D}}(x_t)$ (as $k_t \not\to x_{t+2}$ and $k_t \not\to u_{t-1}$, while $\alpha \le 2$ forces $u_{t-1} \to k_t$). Hence $w(N^+_D[k_t] \cap N_{\overline{D}}(x_t)) = w(k_t) + w(u_t)$ whereas $w(N^+_D[u_{t-1}] \cap N_{\overline{D}}(x_t)) \ge w(u_{t-1}) + w(k_t)$. Strict dominance of $k_t$ over $u_{t-1}$ forces $w(u_t) > w(u_{t-1})$ for all $t \in \mathbb{Z}_4$, impossible. $\square$

Verified `G_16^{4-cyc}` (`adj = [57576, 53457, 45234, 28788, 4448, 8896, 17536, 34832, 52460, 39385, 12979, 25718, 27104, 50128, 34480, 7280]`, $w = \frac{1}{80}(1^4, 10^4, 6^4, 3^4)$) is oriented, SC, $\alpha(D) = 2$, $\Delta(\overline{D}) = 5$, and executes the strict tie-free 4-cycle $0 \to 1 \to 2 \to 3 \to 0$ with margin $19/80 > 17/80$ and singleton $Z_{x_t} = \{x_{t+1}\}$ (Gate 4).

---

## 2. Target 2: Exact 7-Vertex Theorem 2.20 Classification & Semicomplete-Support Lifting

### 2.1 NEW Theorem 2.23 (Exact Exhaustive 7-Tournament Classification under Theorem 2.20)

**Theorem 2.23.** Among all $2^{21} = 2,097,152$ labeled 7-vertex tournaments (456 non-isomorphic tournaments), **455 of 456** ($2,096,912 / 2,097,152 = 99.9886\%$) satisfy universal WLQK $\ge 1/2$ in **every** finite loopless superdigraph $D \supseteq T$ (arbitrary $n$, arbitrary $\alpha(D)$, arbitrary digons) and for **every** weight $w \in \Delta(T)$ by Theorem 2.20 ($k$-step OKP-remainder peeling) alone. The **unique** 7-vertex tournament survivor of Theorem 2.20 is the Paley tournament $QR_7$.

**Exact classification (exhaustive C sweep + exact `Fraction` simplex LP, Gate 5):**

| Category | Labeled count | Isomorphism classes | Exact LP $\min_{\mu} \max_v \Pr[v \in B]$ | Status |
| :--- | ---: | ---: | :---: | :--- |
| 0-step (transitive) | 5,040 | 1 | $0$ | Closed (100% cov) |
| 2 disjoint $k$-step bad sets | 2,084,592 | 451 | $\le 1/2$ | Closed |
| Class 1: scores $(2,3,3,3,3,3,4)$ | 5,040 | 1 | $1/2$ (4 bad sets, $p_j = 1/4$) | Closed |
| Class 2: scores $(3,3,3,3,3,3,3)$, non-$QR_7$ | 1,680 | 1 | $1/2$ (6 bad sets, $p_j = 1/6$) | Closed |
| Class 3: scores $(2,2,2,3,4,4,4)$ | 560 | 1 | $1/2$ (4 bad sets, $p_j = 1/4$) | Closed |
| **Class 4: $QR_7$, scores $(3,3,3,3,3,3,3)$** | **240** | **1** | **$4/7$ (dual $w = (1/7)^7$)** | **Unique survivor** |

**7-Vertex Non-Tournaments:** Deleting any single arc from $QR_7$ ($QR_7 - e$) immediately closes via two disjoint 2-step OKP-remainder bad sets. In addition, 500/500 dense random 7-vertex non-tournament oriented supports ($16..20$ edges) closed under full $k$-step Theorem 2.20 (Gate 5).

### 2.2 NEW Theorems 2.24–2.25 (Semicomplete-Support Lifting & $QR_7$ Blocker Analysis)

**Theorem 2.24 (Universal Semicomplete-Superdigraph Weighted King).** Let $D = (V, A)$ be any finite loopless **semicomplete** digraph, $T \subseteq V$ any subset, and $w \in \Delta(T)$. Let $v^* \in V$ maximize $(w(N^+_D[v]), |N^+_D[v]|)$ lexicographically. Then $\{v^*\}$ is a singleton independent QK of $D$ satisfying
$$w(N^+_D[v^*]) \ge \frac{1}{2} + \frac{1}{2}\sum_{t \in T} w(t)^2 \ge \frac{|T| + 1}{2|T|}.$$

**Proof.** Since $D$ is semicomplete, if some $u \in V$ were not 2-covered by $v^*$, then $u \to v^*$ and $u \to x$ for every $x \in N^+_D(v^*)$, so $N^+_D[u] \supseteq N^+_D[v^*] \cup \{u\}$, contradicting the lexicographic maximality of $v^*$. Moreover,
$$\max_{v \in V} w(N^+_D[v]) \ge \sum_{t \in T} w(t)\, w(N^+_T[t]) = \sum_{t, s \in T} w(t) w(s)\mathbf{1}_{s \in N^+_T[t]} \ge \frac{1}{2} + \frac{1}{2}\sum_{t \in T} w(t)^2,$$
since for every distinct pair $\{t, s\} \subseteq T$ at least one of $t \to s, s \to t$ holds. $\square$

**Theorem 2.25 (Reductions & Exact Obstruction for General Semicomplete-Support Lifting).** For an arbitrary finite loopless digraph $D$ containing a semicomplete support $T \subseteq V$:
1. **Source-Free & IS-Weight Reduction:** Any minimal counterexample $(D, T, w)$ to $\max_{Q \in \mathrm{QK}(D)} w(N^+_D[Q]) \ge 1/2$ is source-free and satisfies $w(N^+_D(S)) > w(S)$ for every non-empty independent set $S \subseteq V$. (If $s$ is a source, induction on $D - N^+_D[s]$ keeps $T \setminus N^+_D[s]$ semicomplete and yields $w(N^+_D[s] \cap T) + \frac{1}{2} w(T \setminus N^+_D[s]) \ge 1/2$; similarly for any $S$ with $w(N^+_D(S)) \le w(S)$.)
2. **Single-King Blocking Obstruction ($B_{10}^{QR_7}$):** Individual vertices of $QR_7$ CAN be completely excluded from all QKs of $D$ by a 3-vertex $C_3$-blocker $X_0 = \{7, 8, 9\}$ ($7 \to 8 \to 9 \to 7$, each $x \in X_0$ beating $0$ and 2 vertices of $N^-_{QR_7}(0) = \{3, 5, 6\}$ while losing to the third, with no arcs between $X_0$ and $N^+_{QR_7}(0) = \{1, 2, 4\}$). In $B_{10}^{QR_7}$, **0 of 12** QKs contain $0$, and $\{7\}, \{8\}, \{9\}$ each cover only $3/7 < 1/2$ of $QR_7$; however, the 9 size-2 QKs $\{v, x\}$ ($v \in \{1,2,4\}, x \in X_0$) cover $5/7$ or $6/7$ of $QR_7$.
3. **Simultaneous Blocking Failure (28v $\alpha = 2$ Blocker & Empirical Sweep):** Combining 7 $C_3$-blockers $X_0, \dots, X_6$ with inter-block tournament oriented as $QR_7$ eliminates **all 7** singleton QKs in $QR_7$ (leaving only $\{7\}, \dots, \{27\}$ as singletons, each covering $3/7$), yet 63 size-2 QKs $\{t, x\}$ still intersect $QR_7$ and achieve coverage $6/7$. Across 32,000+ adversarial hill-climbing steps ($n = 8..11$), 500 perturbations of 14v $QR_7$-$X$ graphs, and 500 fresh random embeddings in Gate 6, **zero** instances fell below $4/7$.

---

## 3. Target 3: Exploiting Theorem 2.19 for FSP and Strong-$P$ ($\mathbb{E}|Q| \le n/2$)

### 3.1 NEW Theorem 3.1 (Unconditional SF-OKP Sink-Part & Arc-Covered-Out-Neighborhood Lift)

**Theorem 3.1.** Let $D = (V, A)$ be any finite loopless digraph (arbitrary digons, arbitrary $\alpha(D)$, no SC assumption). Let $T \subseteq V$ induce a **source-free OKP** subdigraph $D[T]$, let $W = N^+_D(T) \setminus T$, and let $U = V \setminus N^+_D[T] = V \setminus (T \sqcup W)$. Assume that for every $w \in W$, the induced subdigraph $D[N^-_D(w) \cap T]$ contains at least one directed arc (this holds **vacuously** when $W = \emptyset$, i.e. $T$ is a sink-part, and holds **automatically** whenever $T$ is an out-module of size $\ge 2$).

Then for every independent QK $Q_U$ of $D[U]$, setting $T' = T \setminus N^+_D(Q_U)$, $K_1$ any out-kernel of $D[T']$, and $K_2$ any out-kernel of $D[T' \setminus K_1]$:
1. Both $Q_1 = Q_U \cup K_1$ and $Q_2 = Q_U \cup K_2$ are independent QKs of $D$.
2. $K_1 \cap K_2 = \emptyset$, $T \subseteq N^+_D[Q_1]$, and $|Q_1| + |Q_2| \le 2|Q_U| + |T|$.
3. Consequently, averaging $\frac{1}{2} Q_1 + \frac{1}{2} Q_2$ over $Q_U \sim \mu_U$:
   - **(Strong-$P$ / Membership Lift):** If $\mu_U$ satisfies $\Pr[u \in Q_U] \le 1/2$ for all $u \in U$ (resp. $\mathbb{E}|Q_U| \le |U|/2$), then the lifted distribution $\mu$ on $D$ satisfies $\Pr[v \in Q] \le 1/2$ for all $v \in V$ (with $\Pr[w \in Q] = 0$ for $w \in W$) and $\mathbb{E}|Q| \le \frac{|U| + |T|}{2} = \frac{|V| - |W|}{2} \le \frac{|V|}{2}$.
   - **(Full FSP Lift when $W = \emptyset$):** If $T$ is a sink-part ($W = \emptyset$) and $\mu_U$ satisfies full FSP ($\mathbb{E}|Q_U| \le |U|/2$ and $\Pr[u \in N^+_{D[U]}[Q_U]] \ge 1/2$ for all $u \in U$), then $\mu$ satisfies **full FSP** on $D$: $\mathbb{E}|Q| \le |V|/2$, $\Pr[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$, and $\Pr[t \in Q] \le 1/2$ for all $t \in T$.

**Proof.**
- $Q_1 = Q_U \cup K_1$ is an independent QK of $D$ 1-covering $T$ by Theorem 2.19.
- $Q_2 = Q_U \cup K_2$ is independent in $D$ because $K_2 \subseteq T' \setminus K_1 \subseteq T'$ is independent, there are no arcs $T \to U$, and there are no arcs $Q_U \to T'$.
- **2-coverage of $Q_2$:** $U$ is 2-covered by $Q_U$; $T \cap N^+_D(Q_U)$ is 1-covered by $Q_U$; $T' \setminus K_1$ is 1-covered by $K_2$. For any $t \in K_1$, since $D[T]$ is source-free, $t$ has an in-neighbor $x \in T$; since $K_1$ is independent, $x \notin K_1$, so $x \in (T \cap N^+_D(Q_U)) \sqcup (T' \setminus K_1) \subseteq N^+_D[Q_2]$, whence $t$ is 2-covered by $Q_2$. For any $w \in W$, $N^-_D(w) \cap T$ contains an arc $a \to b$; since $K_1$ is independent, at least one of $a, b$ lies outside $K_1$, hence in $N^+_D[Q_2]$, so $w$ is 2-covered by $Q_2$.
- **Size & probabilities:** $K_1, K_2$ are disjoint subsets of $T' \subseteq T$, so $|K_1| + |K_2| \le |T|$ and every $t \in T$ belongs to at most one of $Q_1, Q_2$ ($\Pr[t \in Q] \le 1/2$). Every $w \in W$ lies in neither $Q_1$ nor $Q_2$ ($\Pr[w \in Q] = 0$). Finally, since $T \subseteq N^+_D[Q_1]$, every $t \in T$ has $\Pr[t \in N^+_D[Q]] \ge 1/2$ (and when $W = \emptyset$, $u \in U$ has $\Pr[u \in N^+_D[Q]] = \Pr[u \in N^+_{D[U]}[Q_U]] \ge 1/2$). $\square$

**Sharpness of $D[T]$ source-free:** On the 4-vertex source-free digraph $U = \{0,1,2\}$ ($0 \to 1 \to 2 \to 0$), $T = \{3\}$ (OKP sink-part, not SF), with arc $2 \to 3$, taking $Q_U = \{0\}$ gives $K_1 = \{3\}$, $K_2 = \emptyset$, and $Q_2 = \{0\}$ fails to 2-cover $3$ (distance 3: $0 \to 1 \to 2 \to 3$). Verified on 125/125 sink-part FSP lifts + 125/125 arc-covered-$W$ Strong-$P$ lifts + the 4v sharpness witness in exact `Fraction` (Gate 7).
