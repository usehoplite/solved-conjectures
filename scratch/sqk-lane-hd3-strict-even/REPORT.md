# Lane Report: `Hd3_any` & Cluster-QK Pivoting, Strict Even-Order SQK, and Tight-Digraph `H2_allmin`

All scripts, C++17 searchers, and exact integer verification (`verify_all.py`) live in `scratch/sqk-lane-hd3-strict-even/`. No tracked repository or Lean files were modified.

## Executive Summary

| Target | Outcome | Key Result / Evidence |
|---|---|---|
| **1A. `Hd3_any` Refutation vs Obstruction** | **Survives (0 CEs)** + **Proved Obstruction** | **Theorem 1.1 (OKP Sink-Bag Obstruction):** attaching arbitrary sink bags $S_w$ to any independent / out-kernel-perfect set $W$ (forced whenever $\mathrm{dist}(S_w, S_{w'}) \ge 4$ via $\mathrm{dist}_H(w,w') \ge 2$) can *never* refute `Hd3_any`. **Theorem 1.2:** `Hd3_any` holds unconditionally for 1-KP/out-kernel digraphs and equals SQK on undirected diameter-$\le 3$ digraphs. 0 CEs across SA ($n=12..18$) & coupled distance-$\ge 4$ gadgets ($n \le 48$). |
| **1B. Cluster-QK `Hd3` Pivoting** | **Refuted `B_1(A)` / `B_{\le 2}(A)` via exact cycles**; **Upgraded to `N^-(A)` Pivot (0 cycles)** | Standard `B_1(A)` Cluster-QK pivoting (`v0, v1, v4`) **1-cycles (fixed point)** on an exact **10-vertex** digraph (`[4,320,0,32,36,775,32,0,156,260]`, $Q = \{0,1,3,4,7,9\}$) AND on `CH1_ANY_CE(d=1, n=25)`; `B_{\le 2}(A)` (`v2`) **6-cycles** on `Petal(2,4)` ($n=33$) and 3-cycles at $n=14$. Replacing $A$ by $\mathrm{CL\_QK}(D[N^-(A) \setminus A])$ (**`v3`**) **provably has no fixed points (Theorem 1.3)** and achieved **100% convergence / 0 cycles** across **13,150+ random digraphs** ($n=10..24$), all 360 bad-`Hd3` QKs on 900 random digraphs, brutal SA from all bad-`Hd3` QKs ($n=8..14$), and all 12 structured gadgets (max 2 steps). |
| **2A. Strict Even-Order SQK** | **Proved for 3 broad classes**; **0 CEs in 272k+ tests** | **Proved unconditionally (incl. digons):** (1) **Theorem 2.1:** ALL functional digraphs ($d^-(v)=1$); (2) **Theorem 2.2:** ALL bipartite source-free digraphs (6 lines); (3) **Theorem 2.3:** ALL cycle-union + 1 arc digraphs (cross-arc or chord, even or odd cycles). 0 CEs across 180,388 SA digraphs ($n=8..20$), ALL 16,256 1-vertex extensions of $T(K_2^*, 2)$ ($n=8$), and 75,811 out-kernel even digraphs ($n=6..12$). |
| **2B. Tight-Digraph `H2_allmin` & `M+\gamma` Hierarchy** | **Survives (0/7,839 fails)** + **Proved Threshold** | **Theorem 2.4 ($M + \gamma$ Hierarchy):** for any source-free $(H, t)$ of order $m$ with $M = \min_{t \in N^+[Q]} |Q| > \lfloor m/2 \rfloor$ and $\gamma = \gamma_{QK}(H)$, $M + \gamma \ge m - 1$ implies a Tight-Digraph `H2_allmin` CE, $M + \gamma \ge m$ implies a Strict Even-Order SQK CE, and $M + \gamma \ge m + 1$ implies a Full Integral SQK CE. 0 `H2_allmin`/`Hd2_allmin` failures across 7,839 tight digraphs at $n=11..21$ (seeded from `T(K_2^*, k)` and corrected oriented `T(C_4, k)`). |

---

## Target 1 — `Hd3_any` & Cluster-QK `Hd3` Pivoting

### 1.1 Why Distance-$\ge 4$ Sink-Bag Attacks Fail: Theorem 1.1 (OKP Sink-Bag Obstruction)

To refute `Hd3_any`, a natural construction takes a base source-free digraph $H$ and attaches huge sink bags $S_w$ ($w \to S_w$, $|S_w| > |V(H)|$) to a subset $W \subseteq V(H)$ whose pairs are separated so that $\mathrm{dist}_{U(D)}(S_w, S_{w'}) \ge 4$ (preventing unchosen bags from matching into chosen bags within distance 3).

**Theorem 1.1 (Unconditional, incl. digons).** *Let $H$ be any finite loopless source-free digraph and $W \subseteq V(H)$ be any out-kernel-perfect subset — in particular, any independent set in $U(H)$ (which is forced whenever $\mathrm{dist}_{U(D)}(S_w, S_{w'}) = 2 + \mathrm{dist}_{U(H)}(w, w') \ge 4$). Form $D$ by attaching arbitrary sink bags $S_w$ ($w \to S_w$) to each $w \in W$. Then $D$ ALWAYS has a quasi-kernel $Q_H \subseteq V(H)$ avoiding every sink bag $S_w$.*

*Proof.* Apply Lane 63's Universal OKP 1-Cover QK Theorem (Theorem 2.3) to $(H, W)$: let $U = V(H) \setminus N^+_H[W]$, pick any $Q_U \in \mathcal{Q}(H[U])$, and let $K'$ be an out-kernel of $H[W \setminus N^+_H(Q_U)]$. Then $Q_H = Q_U \cup K' \in \mathcal{Q}(H)$ satisfies $W \subseteq N^+_H[Q_H]$, so $Q_H$ 2-dominates every sink bag $S_w$ in $D$. $\square$

**Theorem 1.2 (Unconditional `Hd3_any` Classes).**
1. Every finite loopless source-free digraph with an out-kernel (including all bipartite / 1-KP digraphs) satisfies `Hd3_any` (via Lane 54 Out-Kernel Pruning $\implies$ Strict Out-Hall $\implies$ `H2` $\implies$ `Hd3`).
2. On every digraph of undirected diameter $\le 3$, the `Hd3` bipartite graph $G_3(Q)$ is complete ($K_{|Q|, |V\setminus Q|}$), so `Hd3_any` is equivalent to Full Integral SQK (hence holds for all semicomplete, complete $k$-partite, universal-vertex, and unblocked diameter-$\le 3$ digraphs).

### 1.2 Cycling Refutation of `B_1(A)` / `B_{\le 2}(A)` Pivoting & Upgrade to `N^-(A)` Pivoting

Testing all five variants of Cluster-QK `Hd3` Pivoting (replacing the König violator $A \subseteq Q$ of $G_3(Q)$ by $\mathrm{CL\_QK}(D[\text{target}])$, keeping non-adjacent $Q \setminus A$, and applying CL-repair `QW | (P \ N^+(QW))`):

- **Standard `B_1(A)` Pivoting (`v0`, `v1`, `v4`) CYCLES (fixed point, cycle length 1):**
  - **Minimal 10-vertex witness:** `out_masks = [4, 320, 0, 32, 36, 775, 32, 0, 156, 260]` (source-free), starting from $Q = \{0, 1, 3, 4, 7, 9\}$ ($|Q| = 6$, `Hd3` matching $= 4$, violator $A = Q$). Because $B_1(A)$ includes *out-neighbors* of $A$, $\mathrm{CL\_QK}(D[B_1(A) \setminus A])$ selects vertices that fail to 1-dominate $A$, so $A \subseteq W = V \setminus N^+[P]$ and CL-repair re-inserts $A$ and evicts $N^+(A)$, returning the exact same $Q$.
  - Also 1-cycles on `CH1_ANY_CE(d=1, n=25)` and `CH1_ANY_CE(d=2, n=32)` for all of `v0, v1, v2, v4`.
- **`B_{\le 2}(A)` Pivoting (`v2`) CYCLES:** 6-cycle on `Petal(2, 4)` ($n=33$) and `Petal(3, 4)` ($n=48$), plus a 3-cycle on a 14-vertex random digraph (`[0,10240,256,1,1028,4096,0,0,17,32,10,1032,704,0]`).
- **Upgraded In-Neighborhood Cluster-QK Pivoting (`v3`, target $= N^-_D(A) \setminus A$):**

**Theorem 1.3 (No Fixed Points for `N^-(A)` Cluster-QK Pivoting, unconditional incl. digons).** *For every finite loopless source-free digraph $D$ and every `Hd3`-failing QK $Q$ with nonempty König violator $A \subseteq Q$, one step of `v3` produces $Q_{\mathrm{next}} \in \mathcal{Q}(D)$ with $A \not\subseteq Q_{\mathrm{next}}$ (hence $Q_{\mathrm{next}} \neq Q$).*

*Proof.* Since $D$ is source-free and $A$ is independent, every $a \in A$ has an in-neighbor in $N^-_D(A) \setminus A$, so $T = N^-_D(A) \setminus A \neq \emptyset$. Hence $Q_{\mathrm{rep}} = \mathrm{CL\_QK}(D[T]) \neq \emptyset$. Every $u \in Q_{\mathrm{rep}} \subseteq N^-_D(A)$ has at least one out-neighbor $a \in A$, so $a \in N^+_D(Q_{\mathrm{rep}}) \subseteq N^+_D[P]$. Thus $a \notin W = V \setminus N^+_D[P]$ and $a \notin P$, so $a \notin Q_{\mathrm{next}} = Q_W \cup (P \setminus N^+_D(Q_W))$. $\square$

**Empirical Stress Test of `v3` (`attack_hd3.cpp`, `probe_round2..4.cpp`, `attack_hd3_deep.cpp`):**
- **13,150 random source-free digraphs** ($n = 10..24$, oriented & general): **13,150 / 13,150 converged**, **0 cycles**, max **2 steps**.
- **All 360 bad-`Hd3` QKs** across 900 random digraphs ($n = 10, 12, 14$): **360 / 360 converged**, **0 cycles**, max **2 steps**.
- **Brutal SA** searching for cycles of `v3` from *all* bad-`Hd3` QKs ($n = 8, 10, 12, 14$): **0 cycles**, max **2 steps**.
- **All 12 structured gadgets** (`SC_Bridge_T2..T4`, `CH1_ANY_CE(d=1,2)`, `Petal(2,4)`, `Petal(3,4)`, `Petal3(1,2,3)`, `Petal3(2,2,2)`, `Coupled_CH1(4,6,8)`): **12 / 12 converged**, max **2 steps**.

---

## Target 2 — Strict Even-Order SQK & Tight-Digraph `H2_allmin`

### 2.1 Unconditional Proofs of Strict Even-Order SQK (including digons)

**Theorem 2.1 (Functional Digraphs).** *Every finite loopless functional digraph ($d^-_D(v) = 1$ for all $v$) of even order $n \ge 4$ that is not a disjoint union of directed cycles satisfies $\gamma_{QK}(D) \le \frac{n}{2} - 1$.*

*Proof.* By induction on $n$ (it suffices to prove it for a connected non-cycle component $C_k$ with rooted out-trees attached; other components contribute $\le \lfloor |V_i|/2 \rfloor$, and even parity with any odd component already saves $\ge 1$). Take a deepest sink leaf $x$ with parent $y$.
- *Case 1 ($y \notin C_k$, parent $z$):* Let $C(y)$ be the $r \ge 1$ sink children of $y$, and $D' = D - (\{y\} \cup C(y))$ (functional, order $n' = n - r - 1$). If $r \ge 2$, take $Q' \in \mathcal{Q}(D')$ of size $\le \lfloor n'/2 \rfloor \le \frac{n}{2} - 2$; then $Q'$ (if $z \in Q'$) or $Q' \cup \{y\}$ (if $z \notin Q'$) is a QK of $D$ of size $\le \frac{n}{2} - 1$. If $r = 1$, $n' = n - 2$ is even: if $D'$ is not an even cycle, induction gives $|Q'| \le \frac{n}{2} - 2 \implies |Q| \le \frac{n}{2} - 1$; if $D' = C_{2p}$, pick $Q' \in \mathcal{Q}(C_{2p})$ of size $p$ containing $z$, which 2-dominates $\{y, x\}$ giving $|Q'| = p = \frac{n}{2} - 1$.
- *Case 2 ($y \in C_k$, all $m = n - k \ge 1$ tree vertices are leaves on $C_k$):* If $k = 2p$ is even ($m \ge 2$), any QK $Q_C$ of $C_{2p}$ of size $p$ 1-dominates all of $C_{2p}$ and hence 2-dominates all leaves, giving $|Q_C| = p \le \frac{n}{2} - 1$. If $k = 2p + 1$ is odd ($m \ge 1$ odd), pick $u \in C_k$ with minimum leaf count $c_{\min} \le \lfloor m/k \rfloor \le m/3$, and choose $Q_C \in \mathcal{Q}(C_k)$ of size $p$ 1-dominating $C_k \setminus \{u\}$; then $Q_C \cup L(u)$ has size $\frac{k-1}{2} + c_{\min} \le \frac{k-1}{2} + \frac{m}{3} < \frac{n}{2}$, hence $\le \frac{n}{2} - 1$. $\square$

**Theorem 2.2 (Bipartite Source-Free Digraphs, 6 lines).** *Every finite loopless source-free bipartite digraph $D = (X \sqcup Y, A)$ of even order $n \ge 4$ that is not a disjoint union of directed cycles satisfies $\gamma_{QK}(D) \le \frac{n}{2} - 1$.*

*Proof.* Since $D$ is source-free and $X, Y$ are independent, $N^+(X) = Y$ and $N^+(Y) = X$, so both $X$ and $Y$ are out-kernels of $D$. If $|X| \neq |Y|$, then $\gamma_{QK}(D) \le \min(|X|, |Y|) \le \frac{n}{2} - 1$. If $|X| = |Y| = \frac{n}{2}$ and $\gamma_{QK}(D) = \frac{n}{2}$, then every $x \in X$ has a private out-neighbor $p(x) \in Y$ (otherwise $X \setminus \{x\}$ still 1-dominates $Y$ and hence 2-dominates $X$, giving a QK of size $\frac{n}{2} - 1$). Since $|X| = |Y|$, $p$ is a bijection, forcing $d^+(x) = 1$ for all $x \in X$ and $d^-(y) = 1$ for all $y \in Y$. By symmetry on $Y$, $d^+(v) = d^-(v) = 1$ for all $v \in V$, so $D$ is a disjoint union of directed cycles. $\square$

**Theorem 2.3 (Cycle-Union + 1 Arc).** *Every finite loopless digraph $D = F + e$ of even order $n \ge 4$ obtained by adding any single arc $e = (u, v)$ to a disjoint union of directed cycles $F$ satisfies $\gamma_{QK}(D) \le \frac{n}{2} - 1$.*

*Proof.*
- If $F$ contains an odd cycle, then since $n$ is even $F$ contains at least two odd cycles; picking a minimum QK of each cycle of $F$ such that the cycle containing $v$ avoids $v$ (possible on every cycle $C_l$) gives an independent set in $F + e$ of size $\sum \lfloor l_i/2 \rfloor \le \frac{n}{2} - 1$.
- Otherwise all cycles of $F$ are even. If $e = (u, v)$ is a cross-arc from $C_{2p}$ to $C_{2q}$, pick a QK $Q_a$ of $C_{2p}$ of size $p$ containing $u$ (1-dominating $v$ and 2-dominating $v^+$) and take $Q_b = \emptyset$ (if $q = 1$) or $\{v_2, v_4, \dots, v_{2q-2}\}$ (if $q \ge 2$, size $q - 1$, avoiding $v$), giving $p + q - 1$ on $C_{2p} \cup C_{2q}$.
- If $e = (0, d)$ ($2 \le d \le 2p - 1$) is a chord on $C_{2p}$ ($p \ge 2$): for $d = 2$ or $d = 2p - 1$, $Q = \{0\}$ ($p = 2$) or $\{0, 4, 6, \dots, 2p-2\}$ / $\{0, 3, 5, \dots, 2p-3\}$ ($p \ge 3$) has size $p - 1$; for even $d = 2r$ ($2 \le r \le p - 1$), $0$ covers $\{0,1,2,2r,2r+1\}$, path $\{3,\dots,2r-1\}$ needs $\lceil (2r-3)/3 \rceil$ (or $1$ for $r=2$) and path $\{2r+2,\dots,2p-1\}$ uses $\{2r+2, 2r+4, \dots, 2p-2\}$ (size $p - r - 1$), totaling $\le p - 1$; for odd $d = 2r + 1$: if $d = 2p - 3$, pick $\{2p - 1, 2p - 4\} \cup \{2, 4, \dots, 2p - 6\}$ (size $p - 1$); otherwise $\{0\} \cup \{3, 5, \dots, 2r - 1\} \cup \{2r + 3, 2r + 5, \dots, 2p - 3\}$ has size $p - 2 \le p - 1$. $\square$

### 2.2 The $M + \gamma$ Threshold Hierarchy & Computational Census

**Theorem 2.4 ($M + \gamma$ Threshold Hierarchy).** *Let $(H, t)$ be a source-free digraph of order $m$ with $\gamma = \gamma_{QK}(H)$ and $M = \min_{Q \in \mathcal{Q}(H),\, t \in N^+[Q]} |Q| > \lfloor m/2 \rfloor$ (a V1D-SQK counterexample). Attaching a sink bag $S$ of size $a$ to $t$ ($t \to S$) gives $D$ of order $n = m + a$ with $\gamma_{QK}(D) = \min(M, \gamma + a)$, yielding:*
- *If $M + \gamma \ge m - 1$: choosing $a = 2M - m + 1 \ge 2$ gives a **tight** digraph ($\gamma_{QK}(D) = \lfloor n/2 \rfloor$) **refuting Tight-Digraph `H2_allmin`** (via $S \subseteq Q^*$, $|N_{\mathrm{undir}}(S)| = 1 < a$).*
- *If $M + \gamma \ge m$: choosing $a = 2M - m \ge 1$ gives an **even-order** non-cycle-union ($n = 2M$) with $\gamma_{QK}(D) = M = n/2$, **refuting Strict Even-Order SQK**.*
- *If $M + \gamma \ge m + 1$: choosing $a = 2M - m - 1$ gives an **odd-order** ($n = 2M - 1$) **Full Integral SQK counterexample**.*

*(Note: Lane 61's V1D-SQK counterexample $D_{\mathrm{sink}}(8, 4)$ has $m = 25, M = 13, \gamma = 1$, so $M + \gamma = 14$, far below $m - 1 = 24$.)*

**Computational Census (0 Counterexamples Found):**
- **Strict Even-Order SQK:** 0 CEs across **180,388** SA digraphs ($n = 8, 10, 12, 14, 16, 18, 20$), **ALL 16,256** 1-vertex extensions of $T(K_2^*, 2)$ ($n = 8$), and **75,811** out-kernel even-order digraphs ($n = 6, 8, 10, 12$).
- **Tight-Digraph `H2_allmin` & `Hd2_allmin`:** 0 failures across **7,839** tight digraphs visited at $n = 11, 13, 15, 17, 19, 21$ (5,565 seeded from $T(K_2^*, k)$ and 2,274 oriented seeded from corrected $T(C_4, k)$ with $0 \to v, 1 \to v$), plus exact verification of $T(K_2^*, k)$ and $T(C_4, k)$ for $k = 2..6$.

## Verification

Run `python3 scratch/sqk-lane-hd3-strict-even/verify_all.py` (all 4 exact integer suites pass, exit 0).
