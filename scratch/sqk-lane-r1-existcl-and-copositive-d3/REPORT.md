# Lane Report: Sharp Refutations of `R1` on Tournaments and Full-$H$ Copositivity on $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$

All artifacts live strictly under `scratch/sqk-lane-r1-existcl-and-copositive-d3/` with zero tracked repository modifications. Every theorem and counterexample certificate is verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (exit code 0).

---

## Executive Summary

Both surviving conjectures isolated by Lane 132 (`sc_4d87d45a82b516cf936094e33833242605eee3b642a3fff2a1a0240fb887602b`) are **sharply refuted** by explicit oriented (zero-digon) constructions, while positive structural theorems pinpoint the exact remaining boundaries:

1. **Target 1 (`R1` & Existential-over-$Q'$ Weighted CL Safe Lift):**
   - **PROVED (Theorem 1.1 — Sharp Refutation of `R1` on Strict Tournaments Down to $1/4$):** Both an explicit 26-vertex strict tournament $T^{\mathrm{R1}}_{26}$ (zero digons, `R1 = 3/7 < 1/2` at uniform $P_7$, `R1 = 34/75 < 1/2` with unique $k^* = 7$, and `R1 = 487/1074 ≈ 0.45345 < 1/2` with strictly positive $w > 0$ and unique $k^* = 7$) and an infinite Paley tournament family $T^{\mathrm{R1}}(P_p)$ ($p \equiv 3 \pmod 4 \ge 11$, smallest $n = 41$ at $p = 11$ with `R1 = 5/11`, and `R1 = 2658/5765` for $w > 0$, unique $k^* = 0$) drive `R1 -> 1/4 < 1/2`.
   - **PROVED (Theorem 1.2 — Union of $\ge 1/2$-King Out-Neighborhoods):** In every weighted tournament $(T, w)$, $U(T) = \bigcup_{g \in K_{1/2}(T)} N^+_T[g]$ satisfies $w(U(T)) > \frac{1}{2} W(T)$.
   - **Surviving Frontier (Empirical SA, not proof):** `Exist-CL` ($\exists v \in V$), `R_in` ($\exists v \in N^-_D[k^*]$), and `R_min_inB` ($\exists v \in B$ minimizing $|N^-_B(v)|$) survive $T^{\mathrm{R1}}_{26}$ (`4/7`), $T^{\mathrm{R1}}(P_{11})$ (`6/11`), and 167,391+ new SA evaluations (84,335 targeted tournament + 83,056 general/semicomplete SA).

2. **Target 2 (Full-$H$ Copositivity & Multi-Level Blocker-Chain Absorption on $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$):**
   - **PROVED (Theorem 2.1 — Sharp Refutation of Full-$H$ Copositivity on $\mathbb{R}_{\ge 0}^n$ Even in the One-Step Regime):** The 30-vertex oriented $B$-covered-irreducible digraph $W_{30}^{\mathrm{noncop}}$ ($\alpha(D^*) \le 2$, $\Delta(\overline{D^*}) \le 3$, zero digons, $T = \{0, 1, 2\}$, $B(u) \subseteq S_{\mathrm{ok}}$ one-step with $k_u = 2$ and $M(b) \cap T = \emptyset$) satisfies exact **$w^\top H w = -6 < 0$** at $w_T = (4, 4, 4)$, $w_Y = (3^6)$, $w_{\text{rest}} = 0 \ge 0$. Hence the naive blocker-averaged test vector $\lambda(w)$ fails to certify $w^\top A \lambda \ge \frac{1}{2} W$, **yet** the exact $V \times S_{\mathrm{ok}}$ LP value remains **`139/241 ≈ 0.576763 > 1/2`**.
   - **PROVED (Theorem 2.2 — Exact Sharpness Threshold: Unconditional $k_u = 3$ Sum-of-Squares Copositivity):** Whenever $B(u) \subseteq S_{\mathrm{ok}}$, $M(b) \cap T = \emptyset$, $k_u = 3$ for all $u \in T$, and $D^*[T]$ is semicomplete (covering `SBS(d)` for all $d \ge 1$), $w^\top H w \ge \frac{3}{4} \sum_{x \in S_{\mathrm{ok}}} \mu_x^2 \ge 0$ for all $w \ge 0$ via an explicit sum-of-squares + nonnegative decomposition. The exact $k_u = 3$ vs $k_u = 2$ threshold is $3 - \frac{9}{4} = +\frac{3}{4}$ vs $2 - \frac{9}{4} = -\frac{1}{4}$.
   - **PROVED (Proposition 2.3 — Multi-Level Blocker-Chain Diagonal & Cycle Obstructions):** Depth-2 chains satisfy $H_{u, u} \ge 1/2 > 0$; depth-3 backward arcs $u \to s$ force both $c \in M(u)$ and $s \in M(b)$ (giving $Q_{u, u} \ge +1/8$ when sibling branches exit to $S_{\mathrm{ok}}$); any blocker cycle in a closed $T$-SCC $C$ requires $\sum_{i=0}^{L-1} |M(u_{i+1}) \cap N^+_C(u_i)| \ge L$. Exhaustive circulant search ($\mathbb{Z}_7 \dots \mathbb{Z}_{13}$) and 21,043 valid seeded SA evaluations found 0 closed $T$-SCCs (general non-circulant existence remains open).

---

## Target 1 — `R1` and Existential-over-$Q'$ Weighted CL Safe Lift

### 1.1 Exact Definitions and Implications
Let $D = (V, A)$ be a finite loopless digraph with vertex weights $w: V \to \mathbb{R}_{\ge 0}$, $W = \sum_{u \in V} w(u) > 0$.
- For any pivot $v \in V$, let $H_v = D - N^+_D[v]$ with $W(H_v) = \sum_{u \in V(H_v)} w(u)$.
- Let $\mathrm{QK}_{1/2}(H_v, w)$ be the set of quasi-kernels $Q'$ of $H_v$ satisfying $w(N^+_{H_v}[Q']) \ge \frac{1}{2} W(H_v)$. (In a tournament or semicomplete digraph, every quasi-kernel is a singleton king $\{q\}$.)
- The **CL lift** of $Q' \in \mathrm{QK}_{1/2}(H_v, w)$ is $\mathrm{lift}_v(Q') = Q'$ if $v \in N^+_D(Q')$, and $Q' \cup \{v\}$ otherwise; in both cases $\mathrm{lift}_v(Q')$ is a quasi-kernel of $D$. (In semicomplete digraphs, every $q \in H_v$ has $q \to v$, so $\mathrm{lift}_v(\{q\}) = \{q\}$.)
- Define $\mathrm{best\_lift}(v) = 1$ if $V(H_v) = \emptyset$, and otherwise
  $$\mathrm{best\_lift}(v) = \max\left\{ \frac{w(N^+_D[\mathrm{lift}_v(Q')])}{W} : Q' \in \mathrm{QK}_{1/2}(H_v, w) \right\}.$$
- The four invariants are:
  - **`Exist-CL`:** $\max_{v \in V} \mathrm{best\_lift}(v) \ge 1/2$.
  - **`P0`:** $\sum_{v \in V} \frac{w(v)}{W} \mathrm{best\_lift}(v) \ge 1/2$ (refuted on $T(P_p) \to 1/4$ and $SC_{2k} \to 0$ in Lane 132).
  - **`R0`:** $\max_{v \in \mathrm{supp}(w)} \mathrm{best\_lift}(v) \ge 1/2$ (refuted on $T(P_p) \to 1/4$ and $SC_{2k} \to 0$ in Lane 132).
  - **`R1`:** $\min_{k^* \in \arg\max_u w(N^+_D[u])} \max_{v \in N^+_D[k^*]} \mathrm{best\_lift}(v) \ge 1/2$.

**Implication to Plain WLQK $\ge 1/2$ and SQK:**
- `Exist-CL` for all induced subdigraphs implies **universal Plain WLQK $\ge 1/2$** ($\forall D, w \ge 0, \exists Q \in \mathrm{QK}(D)$ with $w(N^+_D[Q]) \ge W/2$) by immediate induction on $|V(D)|$: if $H_v = \emptyset$, $\{v\}$ covers $W \ge W/2$; otherwise by IH on $(H_v, w|_{H_v})$, $\mathrm{QK}_{1/2}(H_v, w) \neq \emptyset$, and `Exist-CL` chooses $v \in V$ and $Q' \in \mathrm{QK}_{1/2}(H_v, w)$ whose CL lift is a QK of $D$ covering $\ge W/2$.
- By von Neumann minimax / LP duality, universal Plain WLQK $\ge 1/2$ is equivalent to the fractional covering game value $\mathrm{val}(V \times \mathrm{QK}(D)) \ge 1/2$ (a probability distribution $p$ over $\mathrm{QK}(D)$ covering every vertex with probability $\ge 1/2$). Note that Plain WLQK $\ge 1/2$ alone gives a QK with $|N^+[Q]| \ge n/2$ (at $w \equiv 1$), which does **not** directly imply integral SQK $|Q| \le \lfloor n/2 \rfloor$ without the simultaneous condition $w(Q) \le w(N^+(Q))$ (`Sim(D)`).

---

### 1.2 PROVED — Theorem 1.1 (Sharp Refutation of `R1` on Strict Tournaments Down to $1/4$)

**Theorem 1.1.** *`R1` fails on strict tournaments (zero digons), even when $k^*$ is the unique coverage maximizer and all vertex weights are strictly positive:*
1. *(Smallest witness $T^{\mathrm{R1}}_{26}$, $n = 26$):* There exists a 26-vertex strict tournament $T^{\mathrm{R1}}_{26}$ such that:
   - at $w = (1^7, 0^{19})$: $\mathrm{R1} = 3/7 < 1/2$ (at $k^* = 7$), while $\mathrm{Exist\text{-}CL} = 4/7$;
   - at $w = (11, 11, 11, 10, 11, 10, 10, 1, 0^{18})$: $k^* = 7$ is the **unique** coverage maximizer and $\mathrm{R1} = 34/75 < 1/2$;
   - at strictly positive $w = (1100, 1100, 1100, 1000, 1100, 1000, 1000, 100, 1^{18}) > 0$: $k^* = 7$ is **unique** and $\mathrm{R1} = 487/1074 \approx 0.45345 < 1/2$.
2. *(Infinite Paley tournament family $T^{\mathrm{R1}}(P_p)$, $p \equiv 3 \pmod 4 \ge 11$):* For every prime $p \equiv 3 \pmod 4 \ge 11$, there is a strict tournament $T^{\mathrm{R1}}(P_p)$ on $n = p + \frac{p^2 - 1}{4}$ vertices (zero digons) achieving exact $\mathrm{R1} = \frac{p + 9}{4p} \to \frac{1}{4}$ (smallest $n = 41$ at $p = 11$: $\mathrm{R1} = 5/11$, and $\mathrm{R1} = 2658/5765 < 1/2$ with unique $k^* = 0$ and strictly positive $w > 0$).

**Proof.**
Let $C = P_p$ be the Paley tournament on $\mathbb{Z}_p$ ($p \equiv 3 \pmod 4 \ge 11$) with $w(c) = 1$ for $c \in C$, so every $c \in C$ has $w(N^+_C[c]) = (p+1)/2$. Fix $k^* = 0 \in C$, so $N^+_C[0] = \{0\} \cup \mathrm{QR}_p$ has size $(p+1)/2$. For every $v \in N^+_C[0]$ and every $u \in N^-_C(v)$ (there are $\frac{p+1}{2} \cdot \frac{p-1}{2} = \frac{p^2-1}{4}$ such pairs), introduce a zero-weight killer vertex $z_{v, u} \in Z$ whose out-neighborhood in $C$ is
$$S_{v, u} = \{0, v, u\} \cup \big(N^+_C(u) \cap N^-_C(v)\big).$$
Since $0 \in S_{v, u}$ for **every** $z \in Z$, every $z \in Z$ beats $0$, hence $N^+_D[0] = N^+_C[0] \subseteq C$ contains zero vertices of $Z$. Moreover, because $P_p$ is doubly regular with $p \equiv 3 \pmod 4$, for every arc $u \to v$ in $P_p$ we have $|N^+_C(u) \cap N^-_C(v)| = \frac{p-3}{4}$, so
$$|S_{v, u}| \le 3 + \frac{p-3}{4} = \frac{p+9}{4} \le \frac{p-1}{2} \qquad \text{for all } p \ge 11.$$
Hence every $z \in Z$ satisfies $\mathrm{cov}_D(z) \le \frac{p+9}{4p} < 1/2$, and $0 \in \arg\max_x w(N^+_D[x])$.

**Zero Mutual Conflicts inside $Z$:** Killer $i = (v_i, u_i)$ kills $u_i$ in $H_{v_i}$ provided $z_i \to z_j$ whenever $z_j \in H_{v_i}$ and $u_i \to z_j$, i.e., $v_i \in S_j$ and $u_i \notin S_j$. Suppose for contradiction that $i$ and $j$ mutually conflict: $(v_i \in S_j \land u_i \notin S_j)$ and $(v_j \in S_i \land u_j \notin S_i)$.
- If $v_i = v_j$: both $u_i, u_j \in N^-_C(v_i)$ are distinct, so either $u_i \to u_j$ (forcing $u_j \in N^+_C(u_i) \cap N^-_C(v_i) \subseteq S_i$) or $u_j \to u_i$ (forcing $u_i \in S_j$), contradiction.
- If $v_i \neq v_j$: since $v_i, v_j \in N^+_C[0]$ and $S_j \subseteq \{0, v_j\} \cup N^-_C(v_j)$, we cannot have $v_j = 0$ (else $v_i \in N^+_C(0)$ could not lie in $S_j$). Thus $v_i \in S_j$ implies either $v_i = 0$ (so $v_i \to v_j$) or $v_i \in N^-_C(v_j)$ (so $v_i \to v_j$). By symmetry $v_j \in S_i$ implies $v_j \to v_i$, impossible in a tournament.

Therefore we can orient all required arcs inside $Z$ (and remaining pairs arbitrarily) to obtain a strict tournament $T^{\mathrm{R1}}(P_p)$. For every $v \in N^+_D[0] = N^+_C[0]$ and every $u \in C \cap H_v = N^-_C(v)$, the vertex $z_{v, u} \in H_v$ beats $\{u\} \cup N^+_{H_v}(u)$, so no vertex of $C \cap H_v$ is a king of $H_v$. Thus every king of $H_v$ lies in $Z$, giving $\mathrm{best\_lift}(v) \le \max_{z \in Z} \mathrm{cov}_D(z) = \frac{p+9}{4p} < 1/2$.

For $T^{\mathrm{R1}}_{26}$ ($p = 7$), adding a single vertex $7$ with $w(7) = 0$ beating $\{0, 1, 2, 4\} = N^+_{P_7}[0]$ makes adding $7$ to $S_{v, u}$ cost zero weight, so $w(S_{v, u}) \le 3 < 7/2$ already at $p = 7$; dropping the redundant killer $(v = 0, u = 7)$ (since $7$ has 0 out-neighbors in $H_0 \cap P_7$) yields $n = 8 + 18 = 26$. Giving weight $11$ (resp. $1100$) to $N^+_{P_7}[0]$, $10$ (resp. $1000$) to $\{3, 5, 6\}$, $1$ (resp. $100$) to $7$, and $0$ (resp. $1$) to $Z$ makes $k^* = 7$ the unique maximizer while preserving $\mathrm{R1} < 1/2$. Exact verification is in `verify_all.py`. $\square$

### 1.3 PROVED — Theorem 1.2 (Union of $\ge 1/2$-King Out-Neighborhoods in Weighted Tournaments)

**Theorem 1.2.** *In every finite weighted tournament $(T, w)$ with $W = \sum_{u \in T} w(u) > 0$, let $K = \{g \in T : w(N^+_T[g]) \ge W/2\}$ and $U = \bigcup_{g \in K} N^+_T[g]$. Then $w(U) > \frac{1}{2} W$.*

**Proof.** Let $\alpha = w(K)/W$, $\beta = w(U \setminus K)/W$, and $\gamma = w(T \setminus U)/W$, so $\alpha + \beta + \gamma = 1$. Suppose for contradiction that $\alpha + \beta \le 1/2$, so $\gamma \ge 1/2$ and $\beta \le 1 - \gamma \le 1/2$. By definition of $U$, every $x \in B' := T \setminus U$ beats every $g \in K$. For every $x \in B'$, $x \notin K$ implies $w(N^+_T[x]) < W/2$, so $w(N^+_{A}(x)) < W/2 - \alpha W - w(N^+_{B'}[x])$ where $A := U \setminus K$. Summing $w(x) w(N^+_A(x))$ over $x \in B'$ and using $\sum_{x \in B'} w(x) w(N^+_{B'}[x]) \ge \frac{1}{2} \gamma^2 W^2$ gives
$$\sum_{x \in B', a \in A, x \to a} w(x) w(a) < \gamma W^2 \left(\frac{1}{2} - \alpha - \frac{\gamma}{2}\right).$$
Hence the total weight of arcs from $A$ to $B'$ exceeds $\beta \gamma W^2 - \gamma W^2(\frac{1}{2} - \alpha - \frac{\gamma}{2}) = \frac{\gamma(1 - \gamma)}{2} W^2$. If $\beta = 0$, this contradicts $0 > \frac{\gamma(1-\gamma)}{2} W^2 \ge 0$ (and if $\gamma = 1$, $K$ has weight $0$, so $w(N^+_{B'}[x^*]) \ge W/2$ puts $x^* \in K$, contradiction). Otherwise, the $w$-weighted average of $w(N^+_{A \cup B'}[a])$ over $a \in A$ strictly exceeds
$$\frac{\beta}{2} W + \frac{\gamma(1 - \gamma)}{2\beta} W \ge \frac{1}{2} W \quad \Longleftrightarrow \quad \gamma(1 - \gamma) \ge \beta(1 - \beta),$$
which holds since $0 < \beta \le 1 - \gamma \le 1/2$ and $t(1-t)$ is increasing on $[0, 1/2]$. Thus some $a \in A$ has $w(N^+_T[a]) \ge W/2$, contradicting $a \notin K$. $\square$

### 1.4 Structural Diagnosis & Empirical SA (Not Proof)
- **Why `R1` failed:** Placing all killers $Z \subseteq N^-(k^*)$ traps $N^+[k^*] \subseteq C$, hiding every succeeding pivot inside $N^-(k^*) \cap B$.
- **Surviving replacement subsets & `Exist-CL`:** On $T^{\mathrm{R1}}_{26}$, $T^{\mathrm{R1}}(P_{11})$, and across 84,335 targeted tournament SA evaluations (`min Exist-CL = 0.5556`) plus 83,056 general/semicomplete SA evaluations (`min Exist-CL = 0.5752` tournaments, `0.6154` semicomplete+digons, `0.6296` oriented general), `Exist-CL`, `R_in` ($\exists v \in N^-_D[k^*]$), and `R_min_inB` ($\exists v \in B$ minimizing $|N^-_B(v)|$) all had **0 failures**.

---

## Target 2 — Full-$H$ Copositivity and Multi-Level Blocker-Chain Absorption for $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$

### 2.1 PROVED — Theorem 2.1 (Sharp Refutation of Full-$H$ Copositivity on $\mathbb{R}_{\ge 0}^n$, One-Step Regime)

**Theorem 2.1.** *There exists a 30-vertex oriented (zero-digon) $B$-covered-irreducible digraph $W_{30}^{\mathrm{noncop}}$ with $\alpha(D^*) \le 2$, $\Delta(\overline{D^*}) \le 3$, $T = \{0, 1, 2\}$, and one-step disjoint blockers $B(0) = \{12, 13\}$, $B(1) = \{14, 15\}$, $B(2) = \{16, 17\} \subseteq S_{\mathrm{ok}}$ (with $k_u = 2$ and $M(b) \cap T = \emptyset$ for all $b \in \bigcup_{u \in T} B(u)$) such that the symmetrized blocker-averaged quadratic form $H = Q + Q^\top$ is **NOT copositive on $\mathbb{R}_{\ge 0}^{30}$**:*
$$w^\top H w = -6 < 0 \qquad \text{at } w_T = (4, 4, 4),\; w_Y = (3, 3, 3, 3, 3, 3),\; w_{\text{rest}} = 0 \in \mathbb{R}_{\ge 0}^{30}.$$
*Nevertheless, the exact $V \times S_{\mathrm{ok}}$ LP value of $W_{30}^{\mathrm{noncop}}$ is $\frac{139}{241} \approx 0.576763 > \frac{1}{2}$.*

**Proof (Mechanism and Exact Certificate).**
Place two disjoint $K_{3, 3}$ non-edge blocks between the 6 blockers $X = \{12, \dots, 17\}$ and 6 vertices $Y = \{18, \dots, 23\} \subseteq S_{\mathrm{ok}}$: $\{12, 13, 14\} \times \{18, 19, 20\}$ and $\{15, 16, 17\} \times \{21, 22, 23\}$ (triangle-free, $\deg_{\mathrm{ne}} = 3$ on $X \cup Y$). Orient $T = \{0, 1, 2\}$ transitively ($0 \to 1 \to 2$, $0 \to 2$) with $0 \to \{14, 15, 16, 17\}$, $1 \to \{16, 17\}$, $\{12, 13\} \to \{1, 2\}$, $\{14, 15\} \to 2$, and $T \to Y$. Then on the 9-vertex principal submatrix $T \cup Y$:
- $H_{u, u} = 1$ for $u \in T$, $H_{u, v} = 0$ for $u \neq v \in T$ (disjoint blockers with $u \to B(v)$ and $B(u) \to v$ cancel to $-\frac{1}{2} + \frac{1}{2} = 0$);
- $H_{y, y} = 1$ for $y \in Y$, $H_{y, y'} = 0$ for $y \neq y' \in Y$ (zero digons);
- $H_{0, y} = -1/2$ for $y \in Y_1 = \{18, 19, 20\}$, $H_{1, y} = -1/4$ for all $y \in Y$, and $H_{2, y} = -1/2$ for $y \in Y_2 = \{21, 22, 23\}$.
Evaluating at $w_T = (4, 4, 4)$, $w_Y = (3^6)$ gives
$$w^\top H w = 3 \cdot 16 + 6 \cdot 9 - 2\big(3 \cdot 12 \cdot \tfrac{1}{2} + 6 \cdot 12 \cdot \tfrac{1}{4} + 3 \cdot 12 \cdot \tfrac{1}{2}\big) = 48 + 54 - 108 = -6 < 0.$$
Adding the three $M$-helpers $\{24, 25, 26\}$, hub $27$, and routing helpers $\{28, 29\}$ yields a 30-vertex oriented $B$-covered-irreducible digraph with $\alpha \le 2$, $\Delta(\overline{D^*}) \le 3$, and exact $V \times S_{\mathrm{ok}}$ LP $= 139/241 > 1/2$, verified in `verify_all.py`. $\square$

### 2.2 PROVED — Theorem 2.2 (Exact Sharpness: Unconditional $k_u = 3$ Sum-of-Squares Copositivity)

**Theorem 2.2.** *Let $D^*$ be a $B$-covered-irreducible digraph with $\alpha(D^*) \le 2$ and $\Delta(\overline{D^*}) \le 3$ such that for every $u \in T$, $u$ has $k_u = 3$ essential blockers $E(u) \subseteq B(u) \cap S_{\mathrm{ok}}$ with $M(x) \cap T = \emptyset$ for all $x \in \bigcup_{u \in T} E(u)$, and $D^*[T]$ is semicomplete (covering `SBS(d)` for all $d \ge 1$). Then $H$ is unconditionally copositive on $\mathbb{R}_{\ge 0}^n$: for every $w \in \mathbb{R}_{\ge 0}^n$,*
$$w^\top H w \ge \frac{3}{4} \sum_{x \in S_{\mathrm{ok}}} \mu_x^2 + \sum_{y \in S_{\mathrm{ok}}} \left(w_y - \frac{1}{2} \sum_{x \in M(y) \cap S_{\mathrm{ok}}} \mu_x\right)^2 \ge 0, \qquad \mu_x := \sum_{u \in T : x \in E(u)} \frac{w_u}{3}.$$

**Proof.**
1. *On $T \times T$:* For $u = v$, $H_{u, u} = 1 = 3 \sum_{x \in E(u)} (1/3)^2$. For $u \neq v \in T$, assume $u \to v$ (if $u \leftrightarrow v$, $H_{u, v} = 1$ is even larger). For every $x \in E(u)$, $x \in B(u)$ forbids $v \to x$, and $M(x) \cap T = \emptyset$ forbids $v \in M(x)$, so $x \to v$ ($F(v, x) = +1/2$). For $x' \in E(v)$, $F(u, x') = +1/2$ if $x' \in E(u)$ and $\ge -1/2$ otherwise. Thus
   $$H_{u, v} \ge \frac{1}{2} + \frac{1}{3}\left(\frac{|E(u) \cap E(v)|}{2} - \frac{3 - |E(u) \cap E(v)|}{2}\right) = \frac{|E(u) \cap E(v)|}{3} = 3 \sum_{x \in E(u) \cap E(v)} \frac{1}{9},$$
   so $\sum_{u, v \in T} w_u H_{u, v} w_v \ge 3 \sum_{x \in S_{\mathrm{ok}}} \mu_x^2$.
2. *On $S_{\mathrm{ok}} \times S_{\mathrm{ok}}$:* $H_{y, y} = 1$ and $H_{y, z} \ge 0$ for $y \neq z$, giving $\ge \sum_{y \in S_{\mathrm{ok}}} w_y^2$.
3. *On $T \times S_{\mathrm{ok}}$:* For every $u \in T$ and $y \in S_{\mathrm{ok}}$: if $y \to u$, $H_{u, y} \ge 0$; if $u \to y$ (single arc), $y \not\to x$ for all $x \in E(u)$, so $H_{u, y} = -\frac{1}{6} |\{x \in E(u) : y \in M(x)\}|$; if $y \in M(u)$, at most one $x_1 \in E(u)$ has $y \to x_1$, so $H_{u, y} < 0$ only if $y \in M(x_2) \cap M(x_3)$, giving $H_{u, y} = -1/6 \ge -\frac{1}{6} \cdot 2$. In every case $H_{u, y} \ge -\frac{1}{6} \sum_{x \in E(u)} \mathbf{1}_{y \in M(x)}$, so
   $$2 \sum_{u \in T} \sum_{y \in S_{\mathrm{ok}}} w_u H_{u, y} w_y \ge -\sum_{y \in S_{\mathrm{ok}}} w_y \sum_{x \in M(y) \cap S_{\mathrm{ok}}} \mu_x.$$
4. *Completing the square + Cauchy-Schwarz ($\Delta(\overline{D^*}) \le 3$):* Using $|M(y)| \le 3$ and $|M(x)| \le 3$,
   $$w^\top H w \ge 3 \sum_{x \in S_{\mathrm{ok}}} \mu_x^2 + \sum_{y \in S_{\mathrm{ok}}} \left(w_y - \frac{1}{2} \sum_{x \in M(y)} \mu_x\right)^2 - \frac{1}{4} \sum_{y \in S_{\mathrm{ok}}} 3 \sum_{x \in M(y)} \mu_x^2 \ge \left(3 - \frac{9}{4}\right) \sum_{x \in S_{\mathrm{ok}}} \mu_x^2 = \frac{3}{4} \sum_{x \in S_{\mathrm{ok}}} \mu_x^2 \ge 0. \quad \square$$

### 2.3 PROVED — Proposition 2.3 (Multi-Level Blocker-Chain Obstructions & Closed $T$-SCCs)
1. **Depth-2 diagonal bound:** For any $u \in T$ and essential blocker $b \in E(u) \cap T$, $M(u) \cong \vec{C}_3$ has a unique vertex $m_0$ with $m_0 \to b$, so $|B(b) \cap M(u)| \le 1$, and every $s \in B(b) \setminus M(u)$ satisfies $s \to u$ (since $s \to b \in B(u)$ forbids $u \to s$). Hence for every depth-2 chain, $H_{u, u} \ge +1/2 > 0$.
2. **Depth-3 backward-arc obstruction:** For any 3-step chain $u \xrightarrow{B} b \xrightarrow{B} c \xrightarrow{B} s$, an arc $u \to s$ ($F(u, s) = -1/2$) forces: (i) $c \in M(u)$ (since $b \to u$ and $c \in B(b)$ forbid $u \to c$, while $u \to s$ and $s \in B(c)$ forbid $c \to u$), and (ii) $s \in M(b)$ (since $c \to b$ and $s \in B(c)$ forbid $b \to s$, while $u \to s$ and $b \in B(u)$ forbid $s \to b$). Thus at most one $c \in B(b)$ and one $s \in B(c)$ can yield $F(u, s) = -1/2$, while every other $c' \in B(b) \setminus \{c\}$ has $c' \to u$ and at most one blocker in $M(u)$ (namely $c$, which is in $T$), so if $B(c') \subseteq S_{\mathrm{ok}}$ then $Q_{u, u} \ge \frac{1}{2}(-\frac{1}{4}) + \frac{1}{2}(+\frac{1}{2}) = +\frac{1}{8} > 0$.
3. **Closed $T$-SCC non-edge requirement & empirical status (not proof):** For any $b \in B(u)$ in a closed $T$-SCC $C \subseteq T$, $N^+_C[u] \subseteq N^+_C(b) \cup (M(b) \cap N^+_C(u))$, so any directed blocker cycle $u_0 \to \dots \to u_{L-1} \to u_0$ in $C$ requires $\sum_{i=0}^{L-1} |M(u_{i+1}) \cap N^+_C(u_i)| \ge L$ (hence $C$ cannot be semicomplete). Exhaustive search over all circulant candidates on $\mathbb{Z}_7 \dots \mathbb{Z}_{13}$ (0 valid candidates) and 21,043 valid seeded SA evaluations (`W20_allT`: 10,596; `SBS(3)` arc+nonedge+digon: 10,447) found **0** closed $T$-SCCs; general non-circulant existence remains open.
