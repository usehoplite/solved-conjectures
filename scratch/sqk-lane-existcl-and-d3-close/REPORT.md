# Existential-over-$Q'$ Weighted CL Safe Lift & $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$ Edge-Case Closure

All artifacts reside under `scratch/sqk-lane-existcl-and-d3-close/` with zero tracked repository modifications. Every theorem certificate and explicit witness below is independently verified in exact integer / `Fraction` arithmetic by `verify_all.py` (exit code 0).

---

## Target 1 — Existential-over-$Q'$ Weighted Chvátal–Lovász Safe Lift

Let $D = (V, A)$ be a finite loopless digraph ($n = |V| \ge 2$) and $w \in \mathbb{R}_{\ge 0}^V$ with $W := w(V) > 0$. For $v \in V$, let $H_v := D - N^+_D[v]$. A pivot $v \in V$ **succeeds** for Existential-over-$Q'$ Weighted CL Safe Lift if either $H_v = \emptyset$, or there exists $Q' \in \mathcal{Q}(H_v)$ with $w(N^+_{H_v}[Q']) \ge \frac{1}{2} w(V(H_v))$ whose Chvátal–Lovász lift $Q$ ($Q'$ if $v \in N^+_D(Q')$, else $Q' \cup \{v\}$) satisfies $w(N^+_D[Q]) \ge \frac{1}{2} W$.

For a semicomplete digraph $D$, let
$$S := \left\{ u \in V : w(N^+_D[u]) \ge \frac{1}{2} W \right\}, \qquad B := V \setminus S = \left\{ u \in V : w(N^+_D[u]) < \frac{1}{2} W \right\}.$$
Every quasi-kernel of an induced subdigraph $H_v$ is a singleton $\{q\}$ (a king of $H_v$), and whenever $H_v \neq \emptyset$, every $q \in V(H_v)$ satisfies $q \to v$ strictly, so its CL lift is always $Q = \{q\}$.

### Theorem 1.1 (Unconditional Semicomplete Existential-over-$Q'$ Reductions, Arbitrary Digons & Sinks)
Let $D = (V, A)$ be a finite loopless semicomplete digraph ($n \ge 2$) and $w \in \mathbb{R}_{\ge 0}^V$ with $W > 0$.
1. **(Non-Strongly-Connected Reduction — Sink-SCC Pivot):** If $D$ is not strongly connected, let $K_1 \to \dots \to K_r$ ($r \ge 2$) be the unique linear order of its strongly connected components. Then **every** pivot $v \in K_r$ succeeds (and in fact **every** $\ge 1/2$-king $q$ of $H_v$ lifts to $\ge 1/2$ of $D$).
2. **(Dominating-$B$ Pivot, covering $|B| \le 2$ and acyclic $D[B]$):** If $B = \emptyset$ then every pivot $v \in V$ succeeds. If $B \neq \emptyset$ and there exists $b \in B$ with $B \subseteq N^+_D[b]$ (in particular, whenever $|B| \le 2$ or $D[B]$ has a dominating vertex), then pivot $v = b$ succeeds (universally over all $\ge 1/2$-kings of $H_b$).
3. **(Exact Semicomplete Failure Inequalities):** If a pivot $v \in V$ fails, then $H_v \neq \emptyset$ and every $\ge 1/2$-king $q$ of $H_v$ satisfies:
   - $q \in B$, $q \to v$ strictly, and $w(N^+_D[q] \cap N^+_D[v]) < \frac{1}{2} w(N^+_D[v])$ (in particular $w(v) < w(N^+_D(v))$).
   - If $v \in B$, then $w(V(H_v)) > \frac{1}{2} W$, so **no** vertex $b' \in B \cap V(H_v)$ can dominate $H_v$.

**Proof.**
1. Pick any $v \in K_r$. Since $K_r$ is the sink SCC, $N^+_D[v] \subseteq K_r$, so $K_1 \subseteq V(H_v)$. Every vertex of $K_1$ has arcs to all of $V \setminus K_1$ and receives no arcs from $V \setminus K_1$, so every king $q$ of $H_v$ must lie in $K_1$. Hence $N^+_D[v] \subseteq K_r \subseteq N^+_D(q)$, giving
   $$w(N^+_D[q]) = w(N^+_{H_v}[q]) + w(N^+_D[v]) \ge \frac{1}{2} w(V(H_v)) + w(N^+_D[v]) = \frac{1}{2} W + \frac{1}{2} w(N^+_D[v]) \ge \frac{1}{2} W.$$
2. If $B = \emptyset$ then $V(H_v) \subseteq S$ for every $v$; if $B \subseteq N^+_D[b]$ then $V(H_b) = V \setminus N^+_D[b] \subseteq S$. In either case, if $H_v = \emptyset$ we are done; otherwise any $\ge 1/2$-king $q$ of $H_v$ lies in $S$, so $w(N^+_D[q]) \ge \frac{1}{2} W$.
3. Since $w(N^+_D[q]) = w(N^+_{H_v}[q]) + w(N^+_D[q] \cap N^+_D[v]) \ge \frac{1}{2}(W - w(N^+_D[v])) + w(N^+_D[q] \cap N^+_D[v])$, failure ($w(N^+_D[q]) < \frac{1}{2} W$) forces $w(N^+_D[q] \cap N^+_D[v]) < \frac{1}{2} w(N^+_D[v])$. Since $v \in N^+_D[q] \cap N^+_D[v]$, this gives $w(v) < \frac{1}{2} w(N^+_D[v])$, i.e., $w(v) < w(N^+_D(v))$. Finally, if $v \in B$, then $w(V(H_v)) = W - w(N^+_D[v]) > \frac{1}{2} W$; any $b' \in B \cap V(H_v)$ dominating $H_v$ would satisfy $w(N^+_D[b']) \ge w(V(H_v)) > \frac{1}{2} W$, contradicting $b' \in B$. $\square$

### Theorem 1.2 (Sharp Refutation of Universal-over-$Q'$ Best-Pivot Weighted CL Safe Lift on Tournaments)
Even on **tournaments**, Universal-over-$Q'$ Best-Pivot Weighted CL Safe Lift fails at $n = 8$. On the 8-vertex tournament $T_8^{\mathrm{univ}}$ with weights $w = (4, 2, 1, 12, 8, 7, 9, 10)$ ($W = 53$) and arc set
$$A(T_8^{\mathrm{univ}}) = \{(0,3),(0,4),(0,6),(0,7),(1,0),(1,2),(1,6),(1,7),(2,0),(2,4),(2,7),(3,1),(3,2),(3,4),(3,7),$$
$$(4,1),(4,5),(4,6),(5,0),(5,1),(5,2),(5,3),(6,2),(6,3),(6,5),(6,7),(7,4),(7,5)\},$$
**every** pivot $v \in \{0, \dots, 7\}$ has a $\ge 1/2$-king $q$ of $H_v$ whose CL lift covers at most $26/53 < 1/2$ of $D$ (exact $\max_v \min_{q \in \mathcal{K}_{1/2}(H_v)} w(N^+_D[q])/W = 26/53$), whereas Existential-over-$Q'$ succeeds on 7 of the 8 pivots (best lift $43/53$).

*(Verified in exact `Fraction` arithmetic by `verify_all.py`; this strengthens Lane 123 Theorem 1.2 from $\alpha \le 2$ to $\alpha = 1$ tournaments.)*

### Theorem 1.3 (Sharp Refutation of Natural Deterministic Tournament Pivot Rules)
In addition to Lane 127's refutation of `min w(N^+(v))`, `min w(N^+[v])`, and `min w(N^+(v)) - w(v)` on $T_7^{\mathrm{minout}}$ (which also refutes `max w(N^-(v))`, `max w(N^-[v])`, and `max w(N^-[v]) - w(N^+[v])` since $w(N^-(v)) + w(N^+[v]) = W$), every tested single-vertex deterministic rule on $S$, $B$, or $N^+(k^*)$ fails on tournaments:
- **Rule 8 (`max_{v in B} |N^+[v] cap B|`):** Sharply refuted by the 11-vertex tournament $T_{11}^{\mathrm{R8}}$ with $w = (0, 8, 5, 0, 10, 0, 3, 0, 0, 1, 0)$ ($W = 27$), where $v = 10$ is the unique maximizer ($|N^+[10] \cap B| = 6$) and lifts all $\ge 1/2$-kings of $H_{10}$ to at most $13/27 < 1/2$, while 9/11 other pivots succeed (up to $26/27$). (Verified in exact `Fraction` arithmetic in `verify_all.py`.)
- **Also refuted by adversarial SA:** `max_{v in B} w(N^+[v] cap B)` ($n=10$, `0.4694`), `max_{v in B} w(N^+[v])` ($n=6$, `0.4211`), `max_{v in V} w(N^+[v] cap B)` ($n=6$, `0.4815`), `exists v in S` ($n=5$, `0.4211`), `min_{v in V} |N^+[v] cap S|` ($n=9$, `0.4643`), `exists v in N^+(k*)` keeping $k^*$ itself a $\ge 1/2$-king of $H_v$ ($n=7$), $w$-average of worst-lift ($n=7$, `0.4986`), and uniform average of best-lift ($n=5$, `0.4750`).

### Finite Adversarial Search Evidence (Not Proof) for Target 1
- **Existential-over-$Q'$ on tournaments ($n = 5 \dots 10$):** 0 failures across 350,000+ adversarial SA evaluations (`min_good_pivots = 2/n` always; `global_min = 0.5758`).
- **Surviving stronger tournament invariants (0 / 240,600 adversarial SA failures each):**
  - `R0`: $\exists v \in \operatorname{supp}(w)$ that succeeds (`gmin = 0.5769`).
  - `R1`: $\exists v \in N^+_D[k^*]$ (where $k^*$ is a max-coverage king of $D$) that succeeds (`gmin = 0.5769`).
  - `P0`: $\frac{1}{W} \sum_{v \in V} w(v) \cdot \max_{q \in \mathcal{K}_{1/2}(H_v)} \frac{w(N^+_D[q])}{W} \ge \frac{1}{2}$ (`gmin = 0.5573`).
- **Existential-over-$Q'$ on dense general digraphs targeting small $|\mathcal{Q}(H_v)|$ ($n = 6 \dots 10$):** 0 / 238,380 oriented failures (`gmin = 0.5902`, `min_good = 2`) and 0 / 238,380 digon failures (`gmin = 0.6140`, `min_good = 2`).
- **Open:** Proving Existential-over-$Q'$ unconditionally for strongly connected semicomplete digraphs with $|B| \ge 3$ (and general digraphs); `P0` / `R0` / `R1` are the sharpest surviving proof targets.

---

## Target 2 — $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$ Edge-Case Realizability & Closure

Let $D^*$ be a $B$-covered-irreducible $\alpha(D^*) \le 2$ digraph with $\Delta(\overline{D^*}) \le 3$, $S := S_{\mathrm{ok}}(D^*)$, and $T := V(D^*) \setminus S$. For every $u \in T$, $|M(u)| = 3$, $D^*[M(u)] \cong \vec{C}_3$, and $|M_{\mathrm{QK}}(u)| \le 1$.

### Theorem 2.1 (Sharp Structural Realizability of ALL 4 Edge Cases)
All four structural edge cases left open by Lane 127 Theorem 1.1 **actually occur** in $B$-covered-irreducible $\alpha(D^*) \le 2$, $\Delta(\overline{D^*}) \le 3$ digraphs — in particular, **$T$ is NOT always semicomplete**, and $u \in T$ need not have 3 distinct blockers (it can have $|M_{\mathrm{QK}}(u)| = 1$ and only 2 blockers):
1. **$W_8^{\mathrm{mqk1}}$ ($n = 8$, $|T| = 1$):** $T = \{0\}$, $M(0) = \{3, 5, 7\}$, $|M_{\mathrm{QK}}(0)| = 1$ ($M_{\mathrm{QK}}(0) = \{3\}$). Exact $V \times S_{\mathrm{ok}}$ LP = `2/3`.
2. **$W_{10}^{MbT}$ ($n = 10$, $|T| = 2$):** $T = \{2, 4\}$, $M(b) \cap T \neq \emptyset$ (e.g., $0 \in B(4)$ has $2 \in M(0) \cap T$). Exact $V \times S_{\mathrm{ok}}$ LP = `3/4`.
3. **$W_{11}^{BuT}$ ($n = 11$, $|T| = 2$):** $T = \{0, 4\}$, $4 \in B(0) \cap T$. Exact $V \times S_{\mathrm{ok}}$ LP = `5/7`.
4. **$W_{12}^{\mathrm{nonedgeT}}$ ($n = 12$, $|T| = 2$):** $T = \{0, 1\}$, $(0, 1)$ is a **non-edge inside $T$**. Exact $V \times S_{\mathrm{ok}}$ LP = `130/211 ≈ 0.6161`.

*(All four witnesses are verified in exact `Fraction` arithmetic in `verify_all.py`, including $\alpha \le 2$, $\Delta(\overline{D^*}) \le 3$, zero $B$-covered vertices, exact $V \times S_{\mathrm{ok}}$ LP value, and exact $I - N \succ 0$ via $LDL^T$.)*

### Lemma 2.2 (No 2-Cycle or 3-Cycle of Blockers)
In any $B$-covered-irreducible $\alpha(D^*) \le 2$ digraph, there is no 2-cycle ($v \in B(u), u \in B(v)$) and no 3-cycle ($u_1 \in B(u_0), u_2 \in B(u_1), u_0 \in B(u_2)$) of blockers.

**Proof.** A 2-cycle is impossible since $v \in B(u) \implies v \to u$ and $u \not\to v$. For a 3-cycle, $u_1 \in B(u_0) \implies u_0 \in N^+(u_1)$, and $u_2 \in B(u_1) \implies N^+(u_1) \cap N^-(u_2) = \emptyset$, so $u_0 \notin N^-(u_2)$, contradicting $u_0 \in B(u_2)$ (which requires $u_0 \to u_2$). $\square$

### Theorem 2.3 (Unconditional Spectral Negative-Part Closure & Mixed-$k_u \in \{2, 3\}$ Shared-Blocker Closure)
Let $D^*$ be any $B$-covered-irreducible $\alpha(D^*) \le 2$ digraph (arbitrary digons & sinks) with $D^*[M(u)] \cong \vec{C}_3$ for all $u \in T$, such that every $u \in T$ has a set $\mathcal{B}(u) \subseteq B(u) \cap S_{\mathrm{ok}}(D^*)$ of $k_u \in \{2, 3\}$ representative blockers (each $b \in \mathcal{B}(u)$ having a distinct unique in-neighbor in $M(u)$). For any $w \in \Delta(V(D^*))$, define the blocker-averaged test vector
$$\lambda_x := w_x + W_x, \qquad W_x := \sum_{u \in U_x} \frac{w_u}{k_u}, \qquad U_x := \{u \in T : x \in \mathcal{B}(u)\} \quad (x \in S).$$
Let $2 \sum_{x \in S} \lambda_x \Phi(x) = w^T H w$ where $H = Q + Q^T$, and let $N_{ij} := \max(0, -H_{ij})$ ($i \neq j$), $N_{ii} := 0$. Then:
1. **(Universal Structural Bounds on $H$):**
   - $H_{ii} = 1$ for every $i \in V$, and $H_{xy} \ge 0$ for every $x, y \in S$.
   - For $u \in T, x \in S$: $H_{ux} \ge 0$ if $x \in N^-(u)$; $H_{ux} = -\frac{1}{2 k_u}|\{b \in \mathcal{B}(u) : x \in M(b)\}|$ if $x \in P(u)$; and if $x \in M(u)$, then $H_{ux} < 0$ **only if** $x \in M(b')$ for all $k_u - 1$ blockers $b' \in \mathcal{B}(u)$ not beaten by $x$, in which case $H_{ux} \ge -\frac{1}{2 k_u}$.
   - For $u \neq v \in T$: $H_{uv} \ge 0$ if $u \leftrightarrow v$; if $v \to u$ strictly then $H_{uv} \ge \sum_{b \in \mathcal{B}(u) \cap \mathcal{B}(v)} \frac{1}{k_u} - \frac{1}{2}\sum_{b' \in \mathcal{B}(v) : u \in M(b')} \frac{1}{k_v}$; and if $v \in M(u)$ (non-edge in $T$) and $\mathcal{B}(u) \cap \mathcal{B}(v) \neq \emptyset$, then $H_{uv} \ge 0$ (any shared blocker $b \to u, v$ cancels the unique $M$-in-neighbor deficit on both sides!).
2. **(Part A — Universal Spectral Negative-Part Closure, covering ALL 4 edge cases):**
   Whenever $\lambda_{\max}(N) \le 1$ (equivalently $I - N \succeq 0$), we have $w^T H w \ge w^T (I - N) w \ge 0$ for all $w \in \mathbb{R}_{\ge 0}^{V(D^*)}$, proving $\operatorname{val}_{V(D^*) \times S_{\mathrm{ok}}(D^*)}(D^*) \ge 1/2$ — hence `Plain WLQK >= 1/2`, `Sim(D)` (when source-free), and Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$).
   *(Certifies all 4 edge-case witnesses $W_8^{\mathrm{mqk1}}$, $W_{10}^{MbT}$, $W_{11}^{BuT}$, $W_{12}^{\mathrm{nonedgeT}}$ with exact $LDL^T$ min pivots $\ge 7/8 > 0$.)*
3. **(Part B — Unconditional Mixed-$k_u \in \{2, 3\}$ Shared-Blocker Closure):**
   If $M(b) \cap T = \emptyset$ for all $b \in \mathcal{B} := \bigcup_{u \in T} \mathcal{B}(u)$ and $T$ is semicomplete (or no two non-adjacent $u, v \in T$ share blockers), then the shared-blocker quadratic terms satisfy
   $$\sum_{u \in U_b} \frac{1}{k_u} w_u^2 + 2 \sum_{u < v \in U_b} \min\!\left(\frac{1}{k_u}, \frac{1}{k_v}\right) w_u w_v \ge 2 W_b^2$$
   for all $k_u \in \{2, 3\}$ (upgrading to $3 W_b^2$ when $k_u = 3$ for all $u$). By AM-GM against $+\sum_{x \in S} w_x^2$, this proves $\operatorname{val}_{V(D^*) \times S_{\mathrm{ok}}(D^*)}(D^*) \ge 1/2$ unconditionally whenever $d_B \cdot d_S \le 8$ (for mixed $k_u \in \{2, 3\}$, closing $|M_{\mathrm{QK}}(u)| = 1$ and $B(u) \cap T \neq \emptyset$ for arbitrary $|T|$ whenever $d_B \le 2$ or $d_S \le 2$), and recovers Lane 127 Theorem 1.1 ($d_B \cdot d_S \le 12$) when $k_u = 3$.

**Proof.**
1. For $x \in S$, $Q_{xx} = F[x,x] - \frac{1}{2} = \frac{1}{2}$, so $H_{xx} = 1$; for $u \in T$, $b \in B(u) \implies b \to u \implies F[u,b] - \frac{1}{2} = \frac{1}{2}$, so $Q_{uu} = \frac{1}{2}$ and $H_{uu} = 1$. For $x, y \in S$, $H_{xy} = F[x,y] + F[y,x] - 1 \ge 0$. For $u \in T, x \in S$: $Q_{ux} = F[u,x] - \frac{1}{2}$ and $Q_{xu} = \frac{1}{k_u}\sum_{b \in \mathcal{B}(u)}(F[x,b] - \frac{1}{2})$; if $x \in N^-(u)$, $Q_{ux} = \frac{1}{2}$ and $Q_{xu} \ge -\frac{1}{2}$, so $H_{ux} \ge 0$; if $x \in P(u)$, $Q_{ux} = -\frac{1}{2}$ and $b \in B(u) \implies x \notin N^-(b)$, so $F[x,b] - \frac{1}{2}$ is $\frac{1}{2}$ if $x \notin M(b)$ and $0$ if $x \in M(b)$; if $x \in M(u)$, $Q_{ux} = 0$, at most one $b \in \mathcal{B}(u)$ has $x \to b$ (giving $-\frac{1}{2}$), and every other $b' \in \mathcal{B}(u)$ gives $+\frac{1}{2}$ if $b' \to x$ and $0$ if $x \in M(b')$, so $H_{ux} < 0$ iff $x \in M(b')$ for all $k_u - 1$ other blockers. For $u \neq v \in T$: if $v \to u$ strictly, $Q_{vu} = \frac{1}{k_u}\sum_{b \in \mathcal{B}(u)}(F[v,b]-\frac{1}{2}) \ge -\frac{1}{2} + \sum_{b \in \mathcal{B}(u)\cap\mathcal{B}(v)}\frac{1}{k_u}$ and $Q_{uv} = \frac{1}{k_v}\sum_{b' \in \mathcal{B}(v)}(F[u,b']-\frac{1}{2}) = \frac{1}{2} - \frac{1}{2}\sum_{b' \in \mathcal{B}(v): u \in M(b')}\frac{1}{k_v}$, whose sum gives the claimed bound. If $v \in M(u)$ and $b \in \mathcal{B}(u) \cap \mathcal{B}(v)$, then $b \to v$ gives $+\frac{1}{2 k_u}$ in $Q_{vu}$ cancelling the at most $-\frac{1}{2 k_u}$ from $v \to b_1$, so $Q_{vu} \ge 0$, and symmetrically $Q_{uv} \ge 0$.
2. Since $w \ge 0$ and $H_{ij} \ge -N_{ij}$ for $i \neq j$ with $H_{ii} = 1$, $w^T H w \ge w^T (I - N) w \ge (1 - \lambda_{\max}(N)) \|w\|_2^2 \ge 0$. Hence $\max_{x \in S} \Phi(x) \ge 0$ for every $w \in \Delta(V)$, and by von Neumann minimax $\operatorname{val}_{V \times S_{\mathrm{ok}}}(D^*) \ge 1/2$.
3. For $k_u, k_v \in \{2, 3\}$, we have $\frac{1}{k_u} \ge \frac{2}{k_u^2}$ and $2 \min(\frac{1}{k_u}, \frac{1}{k_v}) \ge \frac{4}{k_u k_v}$ (and for digons $\frac{1}{k_u} + \frac{1}{k_v} \ge \frac{4}{k_u k_v}$), so each $b \in \mathcal{B}$ contributes at least $2 W_b^2$ to $w^T H w$. Each negative cross-term $W_b w_x$ satisfies $W_b w_x \le \frac{\alpha}{2} W_b^2 + \frac{1}{2\alpha} w_x^2$; summing over the at most $d_B$ vertices $x$ per $b$ and at most $d_S$ blockers $b$ per $x$ yields $w^T H w \ge \sum_b (2 - \frac{\alpha d_B}{2}) W_b^2 + \sum_x (1 - \frac{d_S}{2\alpha}) w_x^2 \ge 0$ by choosing $\alpha = d_S/2$ whenever $d_B d_S \le 8$. $\square$

### Finite SA Evidence (Not Proof) for Target 2
- **LP-minimizing SA seeded on all 3 multi-$|T|$ edge cases (`nonedge_T`, `Bu_T`, `Mb_T`):** 0 / 76,347 valid $B$-covered-irreducible $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$ failures (`min_LP = 0.5565` on `nonedge_T`, `0.5938` on `Bu_T`, `0.5857` on `Mb_T`).
- **Spectral negative-part SA:** 0 / 52,065 failures of $\lambda_{\max}(N) \le 1$ (`global_max_lmax(N) = 0.8798 < 1`).
- **Targeted SA forcing $B(u) \subseteq T$ (or $|B(u) \cap S_{\mathrm{ok}}| \le 1$):** 0 occurrences; `global_min |B(u) cap S_ok| = 2` throughout.
- **Open:** Proving $|B_{\mathrm{rep}}(u) \cap S_{\mathrm{ok}}| \ge 2$ unconditionally for all $u \in T$, and closing the $d_B d_S = 9$ (mixed $k_u = 2$) / arbitrary-shared-$M(b) \cap T \neq \emptyset$ regime unconditionally.
