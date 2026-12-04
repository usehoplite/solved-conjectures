# Oriented Sink-Free Theorem 2.1+ Refutation & Independent Audit of Lane 141 Theorems 2.2–2.3

All artifacts live under `scratch/sqk-lane-thm21plus-oriented-sf/` with zero modifications to tracked repository files.

---

## Executive Summary

1. **Target 1 — REFUTED (Constructive Family $G(k, m, L)$):** The conjecture that *no oriented sink-free digraph satisfies Lane 141 Theorem 2.1+* is **FALSE**. For $k \ge 3$ cyclic layers of $m$-hub / $L$-leaf $I_m$-blocks, the oriented, sink-free, source-free family $G(k, m, L)$ satisfies **Theorem 2.1+ at every vertex for every greedy peeling order**, has **zero digons**, **zero transitive-out arcs** (Lane 138 Thm 2.1), and **survives Theorem U+**:
   - **Minimal order & $\Delta^+$ in $G(k, m, L)$:** $G(3, 3, 4)$ ($n = 45$, $\Delta^+ = 7$, $\Delta^- = 11$) and $G(3, 5, 2)$ ($n = 45$, $\Delta^+ = 7$, $\Delta^- = 13$) achieve exact `0` minimum margin on Theorem 2.1+ (`+5` / `+3` on Theorem U+, explicit QK of size $15 \le 22$), while failing 2-Seed CL Repair at `-2`.
   - **Simultaneous Theorem 2.1+ + 2-Seed CL Repair + Theorem U+ Obstructions:** $G(3, 4, 4)$ ($n = 60$, $\Delta^+ = 8$, $\Delta^- = 16$) and $G(3, 3, 6)$ ($n = 63$, $\Delta^+ = 9$, $\Delta^- = 15$) simultaneously pass **Theorem 2.1+** (`+2`), **Lane 141 Theorem 2.3 (2-Seed CL Source-Repair)** (`0` across all `1,530` / `1,764` independent pairs), **Theorem U+** (`+8` / `+9`), **0 digons**, and **0 transitive-out arcs**, while admitting explicit QKs of size $n/3 \le \lfloor n/2 \rfloor$ ($20 \le 30$ and $21 \le 31$).
   - **Sharpness & $\Delta^+ \le 6$ Frontier:** Inside $G(k, m, L)$, the leaf inequality $(m - 2)(L - 1) \ge 3$ forces $\Delta^+ = m + L \ge 7$ and layer size $m(1 + L) \ge 15$ ($n \ge 45$). Whether *any* oriented sink-free $\Delta^+(D) \le 6$ digraph satisfies Theorem 2.1+ remains **open** (empirically `0` in C++17 SA on $n = 25 \dots 45$, best deficit `45`).
   - **Proved Special-Case Impossibility ($R_0 \equiv \emptyset$):** We also prove unconditionally that **no** oriented, source-free, sink-free digraph with $R_0(v) = \emptyset$ at every vertex can even satisfy $|S_{\mathrm{iso}}(v)| \ge d^+(v) + 1$ at every vertex (so non-trivial peeling $R_0(v) \neq \emptyset$ at leaves, as in $G(k, m, L)$, is strictly necessary).
2. **Target 2 — Independent Audit of Lane 141 Theorems 2.2 & 2.3:**
   - **Lane 141 Theorem 2.2 (Refined Pair-Counting & 8-Line $B_1$-Discharging):** **100% AIRTIGHT** (arbitrary digons; Part 1 arbitrary sinks; Part 2 sink-free $\Delta^- \le 4$ and even sink-free $\Delta^- \le 5$).
   - **Lane 141 Theorem 2.3 (Exact $k$-Seed CL Source-Repair):** Main greedy $(X, Y)$ repair proof, inequality, and $k$-out-twin $B' = A$ forcing are **100% AIRTIGHT**, with **one exact parity-sign catch in the base condition**: the base condition ensuring $|Q_1| \le \lfloor n/2 \rfloor$ in Case 1 is $\Sigma \ge k - \mathbf{1}[n \text{ is even}]$, **not** $k - \mathbf{1}[n \text{ is odd}]$ (exact 5-vertex witness $D_5$ has $n = 5$ odd, $k = 2$, $\Sigma = 1 = k - \mathbf{1}[n \text{ odd}]$, $B_0 = \emptyset$, yet $|Q_1| = 3 > 2 = \lfloor 5/2 \rfloor$).

---

## (a) PROVED Theorems & Audits

### Theorem 1.1 (Constructive Oriented Sink-Free Family $G(k, m, L)$)
For integers $k \ge 3$, $m \ge 3$, $L \ge 1$, define $G(k, m, L)$ on $n = k m (1 + L)$ vertices partitioned into $k$ layers $c \in \mathbb{Z}_k$, each consisting of $m$ hubs $H_c = \{h_{c,0}, \dots, h_{c,m-1}\}$ and $m$ leaf sets $L_{c,j}$ ($|L_{c,j}| = L$):
- **Inter-layer arcs:** $h_{c,j} \to h_{c+1, j'}$ for all $j, j' \in \{0, \dots, m-1\}$.
- **Intra-layer arcs:** $h_{c,j} \to l$ for all $l \in L_{c,j}$, and $l \to h_{c,j'}$ for all $l \in L_{c,j}$ and $j' \neq j$.

**Proof of properties:**
1. **Oriented, source-free, sink-free, 0 transitive-out arcs:** Inter-layer arcs follow the directed $k$-cycle ($k \ge 3$), and intra-layer arcs go $h_{c,j} \to L_{c,j} \to H_c \setminus \{h_{c,j}\}$, so there are zero digons. Every hub has $d^+(h) = m + L$, $d^-(h) = m + (m - 1)L$; every leaf has $d^+(l) = m - 1 \ge 2$, $d^-(l) = 1$. No arc $u \to v$ with $d^-(v) \ge 2$ satisfies $N^+(v) \subseteq N^+[u]$: if $u = h_{c,j}, v = h_{c+1,j'}$, then $L_{c+1,j'} \subseteq N^+(v) \setminus N^+[u]$; if $u \in L_{c,j}, v = h_{c,j'}$ ($j' \neq j$), then $H_{c+1} \subseteq N^+(v) \setminus N^+[u]$.
2. **Exact Theorem 2.1+ evaluation (invariant under ALL greedy peeling orders):**
   - *At any hub $h_{c,j}$:* $N^+(h_{c,j}) = L_{c,j} \cup H_{c+1}$. In $J(h_{c,j})$, $S_{h_{c,j}} = L_{c+1}$ (size $mL$), and every $l \in L_{c+1}$ has $N^+(l) \subseteq H_{c+1} \subseteq N^+(h_{c,j})$, so $L_{c+1}$ is isolated in $J(h_{c,j})$. Every other vertex of $J(h_{c,j})$ retains an in-neighbor inside $J(h_{c,j})$, so peeling terminates in 0 steps for every order: $Q_0 = R_0 = I_{\mathrm{cov}} = \emptyset$, $|S_{\mathrm{iso}}| = mL$, giving
     $$M(h_{c,j}) = mL - (m + L) = (m - 1)L - m.$$
   - *At any leaf $l \in L_{c,j}$:* $N^+(l) = H_c \setminus \{h_{c,j}\}$ (size $m - 1$). In $J(l)$, $S_l = \bigcup_{j' \neq j} L_{c,j'}$ (size $(m - 1)L$), and every $s \in S_l$ has its unique out-neighbor in $J(l)$ equal to $h_{c,j}$. Every other vertex in $J(l)$ retains an in-neighbor in $J(l)$. Thus **every** greedy peeling order picks a single $s^* \in S_l$, sets $Q_0 = \{s^*\}$, $R_0 = \{s^*, h_{c,j}\}$ ($|R_0| - 2|Q_0| = 0$), and terminates with $S_{\mathrm{iso}}(l) = S_l \setminus \{s^*\}$ (size $(m - 1)L - 1$) and $I_{\mathrm{cov}}(l) = L_{c,j} \setminus \{l\}$ (size $L - 1$), giving
     $$M(l) = \big((m - 1)L - 1\big) - (m - 1) - 0 - (L - 1) = (m - 2)L - m + 1 = (m - 2)(L - 1) - 1.$$
   - Hence $G(k, m, L)$ satisfies Theorem 2.1+ at every vertex iff $(m - 2)(L - 1) \ge 3 + e$ (where $e = \mathbf{1}[n \text{ even}]$) and $(m - 1)L - m \ge 2 + e$. For $e = 0$, $(m - 2)(L - 1) \ge 3$ forces $\Delta^+ = m + L \ge 7$ and $m(1 + L) \ge 15$ (equality at $(m, L) = (3, 4)$ and $(5, 2)$, giving $n = 45$ at $k = 3$).
3. **Explicit small quasi-kernel:** For $k = 3$, $Q = H_0 \cup L_2$ is independent (no arcs inside $H_0$, inside $L_2$, or between $H_0$ and $L_2$) and 2-dominates $V$ ($H_0$ 1-dominates $L_0 \cup H_1$ and 2-dominates $L_1 \cup H_2$; $L_2$ 0-dominates itself), with $|Q| = m(1 + L) = n/3 \le \lfloor n/2 \rfloor$. $\square$

### Proposition 1.2 (Unconditional $R_0 \equiv \emptyset$ Impossibility)
No oriented, source-free, sink-free digraph $D$ satisfying $R_0(v) = \emptyset$ for all $v \in V(D)$ can satisfy $|S_{\mathrm{iso}}(v)| \ge d^+(v) + 1$ for all $v \in V(D)$.

**Proof:** Pick $v \in V(D)$ minimizing $d^+(v) = \delta^+ \ge 1$. Since $R_0(v) = \emptyset$, every $s \in S_{\mathrm{iso}}(v) = S_v$ is isolated in $J(v)$, so $N^+(s) \subseteq \{v\} \cup (N^+(v) \setminus N^-(s))$ (orientedness). Since $d^+(s) \ge \delta^+ = d^+(v)$ and $d^-(s) \ge 1$, we get $d^-(s) = 1$ (say $N^-(s) = \{w_s\} \subseteq N^+(v)$) and $N^+(s) = N^+[v] \setminus \{w_s\}$ for every $s \in S_v$. Fix $s \in S_v$. If some $s' \in S_v \setminus \{s\}$ has $w_{s'} \neq w_s$, then $s' \in S_s$ and $s' \to w_s \in J(s)$, contradicting $R_0(s) = \emptyset$. Thus all $s' \in S_v$ share $N^-(s') = \{w_s\}$ (with $|S_v| \ge \delta^+ + 1 \ge 2$). Now consider any $t \in S_{\mathrm{iso}}(s)$: since $R_0(s) = \emptyset$ and $d^+(t) \ge \delta^+ = d^+(s)$, the same argument gives $N^+(t) = N^+[s] \setminus \{u_t\}$ for the unique $u_t \in N^-(t) \subseteq N^+(s)$. Since $s \notin N^+(s)$, we have $t \to s$. Because $s$ is isolated in $J(v)$, $t$ cannot lie in $J(v)$, so $t \in N^+[v]$. Since $N^+[v] \setminus N^+[s] = \{w_s\}$, the only candidate is $t = w_s$; but $w_s \to S_v \setminus \{s\} \subseteq J(s)$ (non-empty), contradicting $R_0(s) = \emptyset$. Hence $S_{\mathrm{iso}}(s) = \emptyset$, contradicting $|S_{\mathrm{iso}}(s)| \ge \delta^+ + 1$. $\square$

### Audit of Lane 141 Theorem 2.2 (100% AIRTIGHT)
- **Part 1 (arbitrary digons & sinks):** Double-counting $(v, s)$ with $v \in V_{\mathrm{ns}}, s \in S_v$ gives $|A| + (2 + e)|V_{\mathrm{ns}}| \le \sum_{v \in V_{\mathrm{ns}}} |S_v| = \sum_{s \in V} |\{v \in V_{\mathrm{ns}} : s \in S_v\}| \le \sum_{s \in V} \min_{w \in N^-(s)} d^-(w) \le n \Delta^-$. Verified airtight.
- **Part 2 (sink-free, arbitrary digons):** With $W_1 = \{w : d^-(w) = 1\}$ and $B_1 = N^+(W_1)$, Part 1 gives $|A| + (\Delta^- - 1)|B_1| \le (\Delta^- - 2 - e)n$. Since $D$ is sink-free, $|W_1| \le \sum_{w \in W_1} d^+(w) = \sum_{b \in B_1} |N^-(b) \cap W_1| \le \sum_{b \in B_1} d^-(b)$, yielding
  $$|A| + (\Delta^- - 1)|B_1| - 2n \ge (\Delta^- - 2)|B_1 \cap W_1| + (\Delta^- - 3)|B_1 \setminus W_1|.$$
  For $\Delta^- \le 4$ (any $n$) or $\Delta^- = 5$ with $e = 1$, the RHS of Part 2 is $\le 2n$, forcing $B_1 = W_1 = \emptyset$ and $d^-(v) = 2$ for all $v$, which contradicts Part 1 ($4n \le 2n$ or $5n \le 2n$). Verified 100% airtight.

### Audit of Lane 141 Theorem 2.3 (Airtight after Base-Condition Parity Fix)
- **Parity-sign catch:** In Case 1 ($B_0 = \emptyset$), $Q_1 = A \cup Q_0 \cup Q_{\mathrm{res}}$ has size $\le k + |Q_0| + \lfloor (n - k - |N^+(A)| - |R_0| - |S_{\mathrm{iso}}| - |I_{\mathrm{cov}}|)/2 \rfloor \le \lfloor n/2 \rfloor$ iff
  $$\Sigma := |N^+(A)| + |S_{\mathrm{iso}}(A)| + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(A)| \ge k - \mathbf{1}[n \text{ is even}],$$
  **not** $k - \mathbf{1}[n \text{ is odd}]$. Witness $D_5$ ($n = 5$ odd, $k = 2$, $A = \{0, 1\}$, $N^+(A) = \{2\}$, $H' = \{3 \leftrightarrow 4\}$) has $\Sigma = 1 = k - \mathbf{1}[n \text{ odd}]$ and $B_0 = \emptyset$, yet $|Q_1| = 3 > 2 = \lfloor 5/2 \rfloor$.
- **Case 2 & out-twin corollary:** Under the corrected base condition $\Sigma \ge k - \mathbf{1}[n \text{ is even}]$, the monotone fixed-point $(X, Y)$ repair loop terminates at non-empty $B' \subseteq A$ with valid QK $Q^* = (A \setminus B') \cup Q_0 \cup Q_{\mathrm{res}} \cup S_{\mathrm{iso}}(A; B')$, forcing
  $$|S_{\mathrm{iso}}(A; B')| - |S_{\mathrm{iso}}(A) \setminus S_{\mathrm{iso}}(A; B')| \ge |N^+(A)| + 2|B'| - k + 1 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(A)| + \mathbf{1}[n \text{ is even}],$$
  and for $k$ out-twins, $B' \subsetneq A$ would give $S_{\mathrm{iso}}(A; B') = \emptyset$ and $0 \ge \Sigma + 2|B'| - k + 1 + e \ge 2|B'| + 1 \ge 3$, contradiction, so $B' = A$ is forced. Verified 100% airtight.

---

## (b) Exact Finite Certificates (`verify_all.py`, Exit Code 0)

| Witness | $n$ | $\Delta^+$ | $\Delta^-$ | Digons | Trans-Out | Thm 2.1+ min | 2-Seed min | Thm U+ min | Explicit QK |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `G(3,3,4)` | 45 | 7 | 11 | 0 | 0 | `0` | `-2` (855 pairs) | `+5` | $15 \le 22$ |
| `G(3,5,2)` | 45 | 7 | 13 | 0 | 0 | `0` | `-2` (765 pairs) | `+3` | $15 \le 22$ |
| `G(3,4,4)` | 60 | 8 | 16 | 0 | 0 | `+2` | `0` (1,530 pairs) | `+8` | $20 \le 30$ |
| `G(3,3,6)` | 63 | 9 | 15 | 0 | 0 | `+2` | `0` (1,764 pairs) | `+9` | $21 \le 31$ |
| `C5_2_hub_4leaves_prev` | 25 | 6 | 6 | 0 | 0 | `-12` (weak `0`, L139 `0`) | — | `+2` | — |
| `D5` (Thm 2.3 parity catch) | 5 | 2 | 2 | 3 | — | $k=2, \Sigma=1, \|Q_1\|=3 > 2$ | — | — | — |

`verify_all.py` passes all 4 exact-integer suites (exit code 0): Suite 1 (all 4 $G(k,m,L)$ witnesses + algebraic bound), Suite 2 (exhaustive $n = 3 \dots 5$, 8,066 oriented sink-free digraphs), Suite 3 (200/200 random digon sink-free $\Delta^- \le 4$ & even $\Delta^- \le 5$ digraphs + `C5_2_hub_4leaves_prev`), Suite 4 (5-vertex parity witness + 176 constructive $k$-Seed $k = 1 \dots 3$ digon/sink executions, 57 Case-2 repairs).

---

## (c) Empirical Search Evidence (NOT Proof)

- **Oriented sink-free $\Delta^+(D) \le 6$ Theorem 2.1+:** C++17 SA (`probe_d6_and_min_n.cpp`, $n \in \{25, 31, 35, 37, 41, 45\}$, 8 trials $\times$ 25,000 steps each) found **0** witnesses (best `sum_deficit = 45`, `min_margin = -4`; `G(3,3,3)` at $n = 36, \Delta^+ = 6$ has `min_margin = -2`).
- **Circulant tournament hubs + leaves (`probe_ori_sf.cpp`, $m \in \{5, 7, 9\}$, $L \le 10$, all masks):** 0 witnesses (best `min_margin = -4`).
- **Regular tournament blowups (`probe_deep_search.cpp`, $B \in \{3, 5, 7\}$, $n \le 120$):** 0 witnesses (best `min_margin = -2` at $C_3$).
- **Unconstrained oriented sink-free SA (`probe_ori_sf.cpp`, `probe_minM_exact.cpp`, $n \le 41$):** 0 witnesses found by local arc-flip SA (even for $C = 1$), demonstrating why random SA missed the $n = 45$ structured 3-layer $G(3, 3, 4)$ family.
