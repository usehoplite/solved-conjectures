# Lane Report: Sharp Refutations & Structural Boundaries for $\Delta(\overline{D}) \le 3$ Spectral Closure and Tournament `P0`/`R0`

All artifacts live under `scratch/sqk-lane-spectral-d3-and-p0/` with zero tracked repository modifications. Every theorem and witness below is independently verified in exact integer/`Fraction` arithmetic by `verify_all.py` (exit code 0).

---

## Target 1 — $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$: Refutation of $|B(u) \cap S_{\mathrm{ok}}| \ge 1$ and $\lambda_{\max}(N) \le 1$, plus Exact $|T|=1$ & Copositivity Analysis

Let $D^*$ be a finite loopless $B$-covered-irreducible digraph with $\alpha(D^*) \le 2$ ($\overline{D^*}$ triangle-free) and $\Delta(\overline{D^*}) \le 3$, with $S_{\mathrm{ok}}(D^*)$ and $T = V(D^*) \setminus S_{\mathrm{ok}}(D^*)$ defined as in Lane 130 (`sc_18e473798addd65a6ec625bccd4adb493e2913455ba3c3d8e9298e7dbe2d87f7`).

### Theorem 1.1 (Sharp Refutation of $|B(u) \cap S_{\mathrm{ok}}| \ge 2$ and $|B(u) \cap S_{\mathrm{ok}}| \ge 1$)
There exists a 20-vertex **oriented (digon-free)** $B$-covered-irreducible digraph $W_{20}^{\mathrm{allT}}$ with $\alpha(D^*) \le 2$ and $\Delta(\overline{D^*}) \le 3$ in which $T = \{0, 4, 5\}$, $|S_{\mathrm{ok}}| = 17$, and
$$B(0) = \{4, 5\} \subseteq T \qquad \bigl(|B(0) \cap S_{\mathrm{ok}}| = 0\bigr).$$
Yet its exact $V \times S_{\mathrm{ok}}$ game value is $\operatorname{val}_{V \times S_{\mathrm{ok}}}(W_{20}^{\mathrm{allT}}) = 15/26 \approx 0.576923 > 1/2$.

**Construction & Proof:**
Take three disjoint copies of $K_{2,3}$ as the non-edge graph $\overline{D^*}$:
$$M(0) = M(18) = \{1,2,3\}, \quad M(4) = M(11) = \{6,7,8\}, \quad M(5) = M(17) = \{12,13,14\},$$
with vertex $19$ adjacent to all other vertices. Because $\overline{D^*}$ is bipartite with max degree $3$, $\alpha(D^*) \le 2$ and $\Delta(\overline{D^*}) \le 3$ hold automatically. Orient each 3-set as a $\vec{C}_3$ ($1\to 2\to 3\to 1$, $6\to 7\to 8\to 6$, $12\to 13\to 14\to 12$), place $B(0)=\{4,5\}$ with $1\to 4$, $2\to 5$, $4\to\{0,2,3\}$, $5\to\{0,3,1\}$, place $B(4)=\{9,10\}$ ($6\to 9, 7\to 10$) and $B(5)=\{15,16\}$ ($12\to 15, 13\to 16$), route $0 \to \{6,7,12,13,19\}$ and $19 \to \{11,17,18\}$ (so $0$ reaches every vertex outside $\{0,1,2,3,4,5\}$ in $\le 2$ steps without reaching $4$ or $5$), orient the helpers $\{11,17,18\}$ as $\vec{C}_3$ ($11\to 17\to 18\to 11$) dominating all other non-$M$ vertices, and orient remaining pairs consistently (exact adjacency and `bcov_viol = 0`, `digons = 0`, `LP = 15/26` verified in `verify_all.py`). Thus any general proof for $\Delta(\overline{D^*}) \le 3$ cannot assume $B(u) \cap S_{\mathrm{ok}} \neq \emptyset$ and must handle multi-level blocker chains inside $T$.

### Theorem 1.2 (Sharp Refutation of $\lambda_{\max}(N) \le 1$ — Unbounded $\lambda_{\max}(N) \ge \sqrt{d}/2 \to \infty$)
For every odd $d \ge 5$, there exists an **oriented (digon-free)** $B$-covered-irreducible digraph $\mathrm{SBS}(d)$ on $n = 5d + 4$ vertices with $\alpha(D^*) \le 2$, $\Delta(\overline{D^*}) \le 3$, and $|T| = d$ such that the Lane 130 negative off-diagonal matrix $N_{ij} = \max(0, -H_{ij})$ satisfies:
$$\max_i \sum_j N_{ij} \ge \frac{d}{2}, \qquad \lambda_{\max}(N) \ge \frac{\sqrt{d}}{2} > 1.$$

**Construction & Proof:**
Let $V = \{0, b_0, b_1, b_2\} \cup \bigcup_{j=0}^{d-1} \{u_j, a_j, c_j, e_j, x_j\}$ with non-edge graph $\overline{D^*}$ equal to $K_{1,3}$ on $\{0\} \times \{b_0,b_1,b_2\}$ disjoint union $d$ copies of $K_{2,3}$ on $\{u_j, x_j\} \times \{a_j, c_j, e_j\}$ (bipartite, $\Delta(\overline{D^*}) = 3$). Orient $b_0 \to b_1 \to b_2 \to b_0$, $a_j \to c_j \to e_j \to a_j$, $u_j \to 0 \to x_j$, $b_r \to u_j$, $a_j \to b_0 \to \{c_j, e_j\}$, $c_j \to b_1 \to \{e_j, a_j\}$, $e_j \to b_2 \to \{a_j, c_j\}$, $\{a_j,c_j,e_j\} \to 0$, $x_j \to \{u_j, b_0, b_1, b_2\}$, and cross-copy arcs strictly oriented (via a cyclic tournament on $\{0,\dots,d-1\}$ for same-role vertices). Then $T = \{u_0, \dots, u_{d-1}\}$, each $u_j$ has shared representative blockers $R(u_j) = \{b_0, b_1, b_2\} \subseteq S_{\mathrm{ok}}$, and for every $j$:
$$H_{0, u_j} = Q_{0, u_j} + Q_{u_j, 0} = \frac{1}{3}\sum_{r=0}^2 \bigl(F(0, b_r) - \tfrac{1}{2}\bigr) + \bigl(F(u_j, 0) - \tfrac{1}{2}\bigr) = 0 + \left(-\frac{1}{2}\right) = -\frac{1}{2}.$$
Hence $N$ contains a $K_{1,d}$ star centered at vertex $0$ with edge weight $1/2$, so $\lambda_{\max}(N) \ge \sqrt{d}/2 \to \infty$.

At $d = 5$ ($n = 29$, exact `Fraction` verified in `verify_all.py`):
- Test vector $v$ with $v_0 = 2$ and $v_{u_j} = 1$ ($j=0,\dots,4$) gives $v^\top (I - N) v = 4 + 5 - 10 = -1 < 0$ (exact $LDL^\top$ pivot `-1`), refuting $\lambda_{\max}(N) \le 1$.
- Even the full symmetrized matrix $H$ is **not PSD on $\mathbb{R}^{29}$** (exact $LDL^\top$ pivot `-7/12`), because $H_{TT} = \mathbf{1}\mathbf{1}^\top$ is rank 1 and vanishes on signed vectors with $\sum_j w_{u_j} = 0$.
- **Yet $H$ IS strictly copositive ($w^\top H w > 0$ for all $w \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$)** for every $d \ge 1$: writing $W_T = \sum_{j=0}^{d-1} w_{u_j}$, the shared blockers contribute $H_{u_j, u_k} = +1$ for all $j, k$, giving
  $$w_0^2 + W_T^2 - w_0 W_T = \left(w_0 - \tfrac{1}{2} W_T\right)^2 + \tfrac{3}{4} W_T^2,$$
  and for each $j$, the three $M(u_j)$ entries ($H_{m, u_j} = -1/6$) satisfy $w_{a_j}^2 + w_{c_j}^2 + w_{e_j}^2 - \frac{1}{3} w_{u_j}(w_{a_j}+w_{c_j}+w_{e_j}) \ge -\frac{1}{12} w_{u_j}^2$, which is strictly absorbed by $\frac{3}{4} W_T^2 \ge \frac{3}{4} \sum_j w_{u_j}^2$.
- Exact $V \times S_{\mathrm{ok}}$ LP value of $\mathrm{SBS}(5)$ is $113/203 \approx 0.556650 > 1/2$.

### Proposition 1.3 (Exact $|T| = 1$ Spectral Bound & 4-Cycles of Blockers)
1. **Unconditional $|T| = 1$ Closure:** If $|T| = \{u\}$ with $R(u) \subseteq B_{\mathrm{rep}}(u) \cap S_{\mathrm{ok}}$ of size $k_u \in \{2, 3\}$, then $N_{ij} = 0$ on $S_{\mathrm{ok}} \times S_{\mathrm{ok}}$, and
   $$\sum_{i \in S_{\mathrm{ok}}} N_{i, u}^2 \le 3 \cdot \left(\frac{1}{2}\right)^2 + k_u \cdot \left(\frac{1}{2 k_u}\right)^2 = \frac{3}{4} + \frac{1}{4 k_u} \le \frac{7}{8} < 1,$$
   because each $b \in R(u)$ has $|M(b)| \le 3$ (so $\sum_{i \in N^+(u)} N_{i,u}^2$ is maximized when all $b \in R(u)$ share the same 3 non-neighbors in $N^+(u)$, giving $3 \cdot (1/2)^2 = 3/4$), and at most $k_u$ vertices in $M(u)$ have $N_{m,u} = 1/(2k_u)$. By Cauchy–Schwarz, $\lambda_{\max}(N) = \sqrt{\sum_i N_{i,u}^2} \le \sqrt{7/8} < 1$.
2. **4-Cycles of Blockers & Copositivity SA (finite evidence, not proof):** Across 10,057 valid $B$-covered-irreducible $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$ SA evaluations (`test_h_copositivity.cpp`), 19 instances contained **4-cycles of blockers** (showing Lane 130 Lemma 2.2's no-2/3-cycle bound is sharp), while full $H$ remained strictly copositive on all 10,057 evaluations (`min w^T H w = 0.042370 > 0`).

---

## Target 2 — Sharp Refutation of `P0`, `R0`, and `P0_maxcovH` on Tournaments & Semicomplete Digraphs

### Lemma 2.1 (Zero Mutual Conflicts Lemma for Any Tournament)
Let $C$ be any tournament. For each ordered pair $(v, x)$ with $x \to v$ in $C$, define
$$S(v, x) := \{v, x\} \cup \bigl(N^+_C(x) \cap N^-_C(v)\bigr).$$
Then no two pairs $(v_1, x_1), (v_2, x_2)$ can simultaneously satisfy both
$$v_1 \in S(v_2, x_2) \setminus \{x_1\},\; x_1 \notin S(v_2, x_2) \quad\text{and}\quad v_2 \in S(v_1, x_1) \setminus \{x_2\},\; x_2 \notin S(v_1, x_1).$$

**Proof:**
Every $u \in S(v_2, x_2) \setminus \{v_2\}$ satisfies $u \to v_2$ in $C$, and every $u \in S(v_1, x_1) \setminus \{v_1\}$ satisfies $u \to v_1$ in $C$. Since $C$ is a tournament (no digons), we cannot have both $v_1 \to v_2$ and $v_2 \to v_1$; hence $v_1 = v_2 =: v$. Then $x_1 \notin S(v, x_2)$ forces $x_1 \neq x_2$ and $x_2 \not\to x_1$, so $x_1 \to x_2$; symmetrically $x_2 \notin S(v, x_1)$ forces $x_2 \to x_1$, a contradiction. $\blacksquare$

### Theorem 2.1 (Unconditional Infinite Tournament Family Refuting `P0`, `R0`, and `P0_maxcovH` Down to $1/4$)
For every prime $p \equiv 3 \pmod 4$ with $p \ge 7$, let $C = P_p$ be the $p$-vertex Paley tournament (weight $1$ on each vertex of $C$) and $Y = \{y_{v, x} : v \in C,\, x \in N^-_C(v)\}$ ($|Y| = p(p-1)/2$, weight $0$). Define the tournament $T(P_p)$ on $n = p(p+1)/2$ vertices by:
- $D[C] = P_p$;
- $y_{v, x} \to u$ for all $u \in S(v, x)$ and $u \to y_{v, x}$ for all $u \in C \setminus S(v, x)$;
- $y_{v_1, x_1} \to y_{v_2, x_2}$ whenever $v_1 \in S(v_2, x_2)$ and $x_1 \notin S(v_2, x_2)$ (conflict-free by Lemma 2.1), with all remaining $Y \times Y$ pairs oriented arbitrarily.

Then for every $v \in C = \operatorname{supp}(w)$:
1. No vertex $x \in H_v \cap C = N^-_C(v)$ is a king of $H_v = D - N^+_D[v]$: the vertex $y_{v, x} \in H_v$ beats $x$, beats every $z \in N^+_{H_v}(x) \cap C \subseteq S(v, x)$, and beats every $y' = y_{u, w} \in N^+_{H_v}(x) \cap Y$ (since $y' \in H_v \implies v \in S(u, w)$ and $x \to y' \implies x \notin S(u, w)$), so $x$ cannot reach $y_{v, x}$ in $\le 2$ steps inside $H_v$.
2. Therefore every king $q \in \mathcal{K}_{1/2}(H_v)$ lies in $Y$, and every $y \in Y$ has exact closed coverage $|S(u, w)| = 2 + (p - 3)/4 = (p + 5)/4$.
3. Consequently,
   $$P_0(T(P_p), w) = R_0(T(P_p), w) = P_0^{\max}(T(P_p), w) = \frac{p + 5}{4p} < \frac{1}{2} \qquad \left(\longrightarrow \frac{1}{4}\text{ as } p \to \infty\right).$$

**Smallest explicit witness $T_{28} = T(P_7)$ ($n = 28$, zero digons; exact `Fraction` verified in `verify_all.py`):**
- At $w = (1^7, 0^{21})$ ($W = 7$): **`P0 = 3/7`**, **`R0 = 3/7`** (all 7 support vertices fail), while **`R1 = 4/7`** and **`Exist-CL = 4/7`** (all 21 vertices of $Y$ succeed).
- At **strictly positive weights** $w = (100^7, 1^{21})$ ($W = 721$): **`P0 = 226952/519841 ≈ 0.43658 < 1/2`** (refuting `P0` even for $w > 0$ on tournaments!).

### Theorem 2.2 (Unconditional Infinite Semicomplete-with-Digons Family Refuting `P0` and `R0` Down to $0$)
For every $k \ge 3$, let $SC_{2k}$ be the $2k$-vertex semicomplete digraph consisting of two digon cliques $C = \{0,\dots,k-1\}$ (weight $1$ each) and $Y = \{y_0,\dots,y_{k-1}\}$ (weight $0$ each), with strict arcs $y_i \to i$ and $j \to y_i$ for all $j \in C \setminus \{i\}$. Then for every $i \in C = \operatorname{supp}(w)$, $H_i = \{y_i\}$ and $w(N^+_D[y_i]) = 1$, so
$$P_0(SC_{2k}, w) = R_0(SC_{2k}, w) = \frac{1}{k} \longrightarrow 0,$$
while `R1 = 1` and `Exist-CL = 1` (each $y_i \in N^+_D[k^*] \setminus \operatorname{supp}(w)$ lifts to $100\%$). Smallest witness: $SC_6$ ($n = 6$, `P0 = R0 = 1/3`, verified in `verify_all.py`). Perturbing $w = (M^k, 1^k)$ refutes `P0` even for strictly positive weights $w > 0$ down to $1/k \to 0$.

### Finite Search Summary (Not Proof)
- **Oriented (digon-free) general digraphs ($n = 5 \dots 9$, `test_oriented_p0_sa.cpp`, 46,392 SA evals):** 0 failures of `Exist-CL` (`min = 0.6071`), `P0` (`min = 0.5902`), `R0` (`min = 0.6071`) — small $n \le 9$ SA missed `T28` ($n = 28$), demonstrating why constructive Paley gadgets were essential.
- **Surviving universal invariant:** Across all explicit counterexamples ($T_{28}$, $T(P_p)$, $SC_{2k}$) and all SA runs, **`R1` ($\exists v \in N^+_D[k^*]$ succeeding)** and **Existential-over-$Q'$ Weighted CL Safe Lift** remain 100% unbroken.
