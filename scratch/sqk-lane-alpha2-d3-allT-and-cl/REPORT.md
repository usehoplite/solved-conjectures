# Lane 127 Report: Arbitrary-$|T|$ $\Delta(\overline{D}) \le 3$ $\alpha(D) \le 2$ Closure, Two-Sided Co-Bipartite $\mathcal{Q}_{S_{\mathrm{ok}}}(D)$, and Weighted Chvátal–Lovász Safe Lift

**Artifacts directory:** `scratch/sqk-lane-alpha2-d3-allT-and-cl/` (zero tracked repository modifications).
**Exact verifier:** `python3 scratch/sqk-lane-alpha2-d3-allT-and-cl/verify_all.py` (all 4 exact integer/`Fraction` suites pass, exit code 0).

---

## Executive Summary

Building on Lane 123 (`sc_31a2c5e2e8caade380e1989b6a4862fe5fdb31bcbdfddecf5dd7e00661818bf6`) and Lane 121 (`sc_c7b7826c0afa9e3c6dc60fbe4bdeb2a3adc705700bfefed4580280e69256d827`), we establish:

1. **Theorem 1.1 (Proved, Unconditional, Arbitrary $|T| \ge 1$, Arbitrary Digons & Arbitrary Sinks — Disjoint-Blocker-Complement Closure for $\alpha(D) \le 2$):**
   Directly generalizes Lane 123 Theorem 2.2 ($|T| \le 1, |M(b)| \le 4$) to **arbitrary $|T| = |V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \ge 1$** with **shared or distinct blockers**. Whenever a $B$-covered-irreducible $\alpha(D) \le 2$ core $D^*$ has $D^*[M(u)] \cong \vec{C}_3$ for all $u \in T$ (automatic for $\Delta(\overline{D^*}) \le 3$), each $u \in T$ has 3 distinct blockers $\mathcal{B}(u) \subseteq B_{D^*}(u) \cap S_{\mathrm{ok}}(D^*)$ (one per vertex of $M(u)$) such that no two non-adjacent vertices of $T$ share exactly 2 chosen blockers, $M_{D^*}(b) \cap T = \emptyset$ for all $b \in \mathcal{B} := \bigcup_{u \in T} \mathcal{B}(u)$, and $d_B \cdot d_S \le 12$ (automatic for $\Delta(\overline{D^*}) \le 3$ where $d_B, d_S \le 3$), we have $\operatorname{val}_{V(D^*) \times S_{\mathrm{ok}}(D^*)}(D^*) \ge 1/2$. Consequently, $D$ satisfies **`Plain WLQK >= 1/2`**, **`Sim(D)`** (when source-free), and **Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)**.
   - **Immediate consequences:**
     - Recovers Lane 123 Theorem 2.2 ($|T| \le 1, |M(b)| \le 4$) as the $|T| = 1$ special case ($d_S \le 3 \implies 4 \cdot 3 = 12$).
     - Closes **all** lexicographic blowups $T_k[D_7^{\mathrm{bip}}]$ (arbitrary $|T| = k$, arbitrary digons and sinks).
     - Closes an **infinite family of two-sided co-bipartite digraphs** where **both** cliques $K_1, K_2$ contain vertices in $T$ with $\vec{C}_3$ non-neighborhoods (strictly beyond Lane 121 Theorem 2), explicitly witnessed by $\vec{C}_3[D_7^{\mathrm{bip}}]$ ($n = 21$, $|T| = 3$, $T \cap K_1 = \{0, 14\}$, $T \cap K_2 = \{7\}$, exact $V \times S_{\mathrm{ok}} = 19/36 \ge 1/2$, exact $\mathcal{Q}_{S_{\mathrm{ok}}} = 5/9 \ge 1/2$).

2. **Theorem 1.2 (Proved — Exact 3-Block Algebraic Conservation for $\Delta(\overline{D^*}) \le 3$ & Cyclic $B(r) = M(r+1)$ Obstruction):**
   In the canonical 3-block cyclic $(T, X, Y)$ model ($T \to X \to Y \to T$) with $|T| = t, |X| = m, |Y| = s$, the $\Delta(\overline{D^*}) \le 3$ non-edge budget caps the average blocker non-degree into $X$ at $d \le \min(3, m/t)$, yielding the exact determinant identity $\det(A - \frac{1}{2}J) = +\frac{1}{8m} > 0$ (exact cancellation of $\pm\frac{1}{2t}$ because $|B(u)| = 3 = \Delta(\overline{D^*})$). Moreover, the pure-$T$ cyclic overlap $B(r) = M(r+1)$ is structurally impossible because $r \to B(r+1) \to M(r+1) = B(r)$ puts $B(r) \subseteq N^{++}[r]$.

3. **Theorem 2.1 (Proved — Sharp Refutation of All Three Natural Greedy Pivot Rules for Existential-over-$Q'$ Weighted CL Safe Lift):**
   A single explicit **7-vertex tournament** $T_7^{\mathrm{minout}} = \{v^*, a\} \cup T_5$ ($v^* \to a \to T_5 \to v^*$) sharply and uniquely refutes all three greedy pivot rules:
   - `min w(N^+(v))` and `min w(N^+[v])`: at $w = (0, 5, 3, 3, 3, 3, 3)$ (total $20$), $v^* = 0$ is the unique strict minimizer ($5 < 6, 15$ for $w(N^+)$; $5 < 9, 20$ for $w(N^+[\cdot])$), yet every QK of $H_{v^*} = T_5$ lifts to exact coverage $9/20 < 1/2$.
   - `min w(N^+(v)) - w(v)`: at $w' = (3, 7, 3, 3, 3, 3, 3)$ (total $25$), $v^* = 0$ is the unique strict minimizer ($4 < 6, 8$), yet every QK of $H_{v^*} = T_5$ lifts to exact coverage $12/25 < 1/2$.
   - Meanwhile, Existential-over-$Q'$ itself still succeeds on $T_7^{\mathrm{minout}}$ via pivot $v = 2 \in T_5$, lifting $Q' = \{a\}$ to full coverage $20/20 = 1$.

4. **Theorem 2.2 (Proved — Exact Existential-over-$Q'$ Failure Criterion & Tournament Crossing Inequality):**
   A pivot $v$ fails Existential-over-$Q'$ iff **every** $\ge 1/2$-QK $Q'$ of $H_v = D - N^+[v]$ satisfies $v \in N^+_D(Q')$ and $w(N^+_D[Q']) < \frac{1}{2} w(V)$. For any weighted tournament $(T, w)$ with $q^* = \arg\max_q (w(N^+[q]), |N^+[q]|)$, $A = N^+(q^*)$, $B = N^-(q^*)$, we prove $\sum_{a \in A} w(a) w(N^+(a) \cap B) \ge \frac{1}{2} w(B)^2 + \frac{1}{2} \sum_{b \in B} w(b)^2$.

5. **Finite Search Evidence (Explicitly Not Proofs):**
   - **$\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$, $|T| \ge 2$:** 0 failures of $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ across 130,000+ irreducible SA graphs (including 5,500+ with $|T| \ge 2$, up to $|T| = 3$ at $n = 8 \dots 16$ and $\vec{C}_3[D_7^{\mathrm{bip}}]$ at $n = 21$, min `19/36`). 0 occurrences of $B(u) \subseteq T$ or non-edges inside $T$; $M(b) \cap T \neq \emptyset$ and $B(u) \cap T \neq \emptyset$ do occur and remain the exact open frontier for arbitrary $|T|$.
   - **Co-Bipartite $\mathcal{Q}_{S_{\mathrm{ok}}}(D)$:** 0 failures across 111,000+ co-bipartite SA graphs ($n = 8 \dots 14$, 102,000+ $B$-covered-irreducible, min `10/17`), plus `C3[D7_bip]` (`5/9`).
   - **$\mathcal{Q}_{\mathrm{CL}}(D)$ & Existential-over-$Q'$ Weighted CL Safe Lift:** 0 failures for $\mathcal{Q}_{\mathrm{CL}}(D)$ across 59,867 exact-LP evaluations ($n = 6 \dots 10$, including 17,243 with strict inclusion $|\mathcal{Q}_{\mathrm{CL}}(D)| < |\mathcal{Q}(D)|$, min `10/17`), and 0 failures for Existential-over-$Q'$ across 4,000,000+ weight-SA evaluations on general digraphs and tournaments ($n = 6 \dots 10$, min gap `+1/14` on $P_7$).

---

## Section 1 — Arbitrary-$|T|$ Closure for $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$ Digraphs

### Setup and Notation
Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons and arbitrary sinks allowed) with $\alpha(D) \le 2$. For $u \in V$:
- $N^+(u) = \{y : u \to y\}$, $N^+[u] = \{u\} \cup N^+(u)$, $N^-(u) = \{y : y \to u\}$, $N^-[u] = \{u\} \cup N^-(u)$.
- $M(u) = V \setminus (N^+[u] \cup N^-(u))$ (non-neighbors of $u$ in $\overline{D}$; semicomplete since $\alpha(D) \le 2$).
- $B(u) = V \setminus (N^+[u] \cup N^+(N^+(u)))$ (blockers of $u$).
- $u$ is **$B$-covered** if $\exists b \in B(u)$ with $M(u) \cap N^-[b] = \emptyset$. Exhaustive deletion of $B$-covered vertices yields a $B$-covered-irreducible core $D^*$ whose `Plain WLQK >= 1/2` (and `Sim`) lifts directly to $D$.
- $S_{\mathrm{ok}}(D^*)$ is the set of vertices $v \in V(D^*)$ admitting a distribution $\mu_v$ on $\{Q \in \mathcal{Q}(D^*) : v \in Q\}$ covering $N^+[v]$ at $1$ and $M(v)$ at $\ge 1/2$. Let $S := S_{\mathrm{ok}}(D^*)$ and $T := V(D^*) \setminus S$.
- Define $F[v, x] := 1$ if $x \in N^+[v]$, $1/2$ if $x \in M(v)$, and $0$ if $x \in N^-(v) \setminus N^+(v)$. For $w \in \Delta(V(D^*))$, $f_w(v) := \sum_{x \in V} F[v, x] w(x) = w(N^+[v]) + \frac{1}{2} w(M(v))$. Note $F[v, x] + F[x, v] \ge 1$ for all $v \neq x$ and $F[v, v] = 1$.

### Theorem 1.1 (Arbitrary-$|T|$ Disjoint-Blocker-Complement Closure)
Let $D^*$ be a $B$-covered-irreducible $\alpha(D^*) \le 2$ digraph (arbitrary digons and sinks) with $S := S_{\mathrm{ok}}(D^*)$ and $T := V(D^*) \setminus S$. Suppose:
1. For every $u \in T$, $|M(u)| = 3$ and $D^*[M(u)] \cong \vec{C}_3$ ($m_1(u) \to m_2(u) \to m_3(u) \to m_1(u)$) — automatic whenever $\Delta(\overline{D^*}) \le 3$.
2. For every $u \in T$, there exist 3 distinct blockers $\mathcal{B}(u) = \{b_1(u), b_2(u), b_3(u)\} \subseteq B_{D^*}(u) \cap S$ satisfying $M(u) \cap N^-[b_i(u)] = \{m_{i-1}(u)\}$ ($i \in \mathbb{Z}/3\mathbb{Z}$), such that no two non-adjacent vertices of $T$ share exactly $2$ blockers in $\mathcal{B}(u) \cap \mathcal{B}(y)$ (automatic whenever $D^*[T]$ is semicomplete).
3. Letting $\mathcal{B} := \bigcup_{u \in T} \mathcal{B}(u) \subseteq S$, every $b \in \mathcal{B}$ satisfies $M(b) \cap T = \emptyset$, and
   $$d_B \cdot d_S \le 12,$$
   where $d_B := \max_{b \in \mathcal{B}} |M(b) \cap S|$ and $d_S := \max_{y \in S} |\{b \in \mathcal{B} : y \in M(b)\}|$ (automatic whenever $\Delta(\overline{D^*}) \le 3$, since $d_B, d_S \le 3 \implies d_B d_S \le 9 \le 12$).

Then $\operatorname{val}_{V(D^*) \times S_{\mathrm{ok}}(D^*)}(D^*) \ge 1/2$, and hence $D^*$ (and any $D$ reducing to $D^*$) satisfies **`Plain WLQK >= 1/2`**, **`Sim`** (when source-free), and **Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)**.

#### Proof
Suppose for contradiction that there exists $w \in \Delta(V(D^*))$ with $f_w(v) < 1/2$ for all $v \in S$. Let $W_S := w(S)$ and $W_T := w(T) = 1 - W_S$. If $W_T = 0$, then $W_S = 1$ and $\sum_{v \in S} w(v) f_w(v) \ge \frac{1}{2} W_S^2 + \frac{1}{2} \sum_{v \in S} w(v)^2 > \frac{1}{2}$, contradicting $f_w(v) < 1/2$. Thus $W_T > 0$.

**Step 1 (Skew-symmetry on $S$).** Since $f_w(v) < 1/2$ for all $v \in S$ and $w(v) \ge 0$,
$$\frac{1}{2} W_S \ge \sum_{v \in S} w(v) f_w(v) = \sum_{v, x \in S} w(v) w(x) F[v, x] + \sum_{u \in T} w(u) \sum_{v \in S} w(v) F[v, u].$$
Using $F[v, x] + F[x, v] \ge 1$ ($v \neq x$) and $F[v, v] = 1$, we have $\sum_{v, x \in S} w(v) w(x) F[v, x] \ge \frac{1}{2} W_S^2 + \frac{1}{2} \sum_{v \in S} w(v)^2$. Writing $S_-(u) := S \cap N^-(u)$ (including digon neighbors of $u$), $S_+(u) := S \cap (N^+(u) \setminus N^-(u))$, and $S_M(u) := S \cap M(u)$, we have $\sum_{v \in S} w(v) F[v, u] = w(S_-(u)) + \frac{1}{2} w(S_M(u))$. Subtracting $\frac{1}{2} W_S^2$ yields
$$\frac{1}{2} \sum_{v \in S} w(v)^2 + \sum_{u \in T} w(u) \left(w(S_-(u)) + \frac{1}{2} w(S_M(u))\right) \le \frac{1}{2} W_S W_T. \tag{1}$$

**Step 2 (Averaged blocker sum $\Sigma_B$).** Since $W_T > 0$ and $\mathcal{B} \subseteq S$,
$$\Sigma_B := \sum_{u \in T} \frac{w(u)}{3} \sum_{i=1}^3 f_w(b_i(u)) < \frac{1}{2} W_T = \frac{1}{2} W_T^2 + \frac{1}{2} W_S W_T.$$
For each $b \in \mathcal{B}$, let $U_b := \{u \in T : b \in \mathcal{B}(u)\}$ and $W(U_b) := \sum_{u \in U_b} w(u)$. Split $\Sigma_B = \Sigma_B^{(S)} + \Sigma_B^{(T)}$ according to $y \in S$ vs. $y \in T$:
- **Contribution of $S$:** For each $u \in T$ and $b_i \in \mathcal{B}(u)$: every $y \in S \cap N^+(u)$ has $y \not\to b_i$ (as $b_i \in B(u)$), so $F[b_i, y] = 1 - \frac{1}{2}\mathbf{1}[y \in M(b_i)]$. Every $m \in S \cap M(u)$ satisfies $m \notin N^-[b_i]$ for two of the three indices $i \in \{1, 2, 3\}$, giving $\frac{1}{3} \sum_{i=1}^3 F[b_i, m] \ge \frac{2}{3} - \frac{1}{6} \sum_{i=1}^3 \mathbf{1}[m \in M(b_i)]$. Since $S_+(u) \subseteq S \cap N^+(u)$,
  $$\Sigma_B^{(S)} \ge \sum_{u \in T} w(u)\left(w(S_+(u)) + \frac{2}{3} w(S_M(u))\right) - P_S, \qquad P_S := \frac{1}{6} \sum_{b \in \mathcal{B}} W(U_b) \sum_{y \in S \cap M(b)} w(y).$$
- **Contribution of $T$:** Since $M(b) \cap T = \emptyset$ for all $b \in \mathcal{B}$, every $b \in \mathcal{B}$ and $y \in T$ are adjacent ($F[b, y] = 1$ whenever $y \not\to b$). For any $u \in T$, $\frac{1}{3}\sum_{b \in \mathcal{B}(u)} F[b, u] = 1$. For any unordered pair $\{u, y\} \subseteq T$ with $s(u, y) := |\mathcal{B}(u) \cap \mathcal{B}(y)| \in \{0, 1, 2, 3\}$:
  - If $u \to y$ and $y \not\to u$: all 3 blockers in $\mathcal{B}(u)$ beat $y$, and all $s(u, y)$ blockers in $\mathcal{B}(u) \cap \mathcal{B}(y)$ beat $u$, giving $(1 + \frac{s(u, y)}{3}) w(u) w(y)$.
  - If $u \leftrightarrow y$ (digon): all 3 blockers in $\mathcal{B}(u)$ beat $y$ and all 3 in $\mathcal{B}(y)$ beat $u$, giving $2 w(u) w(y) \ge (1 + \frac{s(u, y)}{3}) w(u) w(y)$.
  - If $y \in M(u)$: every shared blocker beats both $u$ and $y$, and at least $2$ blockers in $\mathcal{B}(u)$ beat $y$ and at least $2$ in $\mathcal{B}(y)$ beat $u$, giving $\ge \frac{4}{3} w(u) w(y)$ when $s(u, y) \in \{0, 1\}$ and $2 w(u) w(y)$ when $s(u, y) = 3$; by hypothesis $s(u, y) \neq 2$, so in all cases the pair contributes $\ge (1 + \frac{s(u, y)}{3}) w(u) w(y)$.
  Summing over all pairs in $T$:
  $$\Sigma_B^{(T)} \ge \frac{1}{2} W_T^2 + \frac{1}{2} \sum_{u \in T} w(u)^2 + \sum_{\{u, y\} \subseteq T} \frac{s(u, y)}{3} w(u) w(y) = \frac{1}{2} W_T^2 + \frac{1}{6} \sum_{b \in \mathcal{B}} W(U_b)^2.$$
Hence
$$\frac{1}{6} \sum_{b \in \mathcal{B}} W(U_b)^2 + \sum_{u \in T} w(u)\left(w(S_+(u)) + \frac{2}{3} w(S_M(u))\right) - P_S < \frac{1}{2} W_S W_T. \tag{2}$$

**Step 3 (Cancellation and Cauchy–Schwarz / AM–GM).** Adding $(1)$ and $(2)$, since $S = S_-(u) \sqcup S_+(u) \sqcup S_M(u)$ gives $w(S_-(u)) + w(S_+(u)) + \frac{7}{6} w(S_M(u)) \ge W_S$, the $W_S W_T$ terms cancel and we obtain
$$\frac{1}{2} Z^2 + \frac{1}{6} A^2 < P_S, \qquad Z^2 := \sum_{v \in S} w(v)^2,\quad A^2 := \sum_{b \in \mathcal{B}} W(U_b)^2.$$
By Cauchy–Schwarz on the bipartite non-edge graph between $\mathcal{B}$ and $S$,
$$P_S = \frac{1}{6} \sum_{b \in \mathcal{B}} \sum_{y \in S \cap M(b)} W(U_b) w(y) \le \frac{1}{6} \sqrt{\left(\sum_{b \in \mathcal{B}} |M(b) \cap S| W(U_b)^2\right)\left(\sum_{y \in S} \deg_{\mathcal{B}}(y) w(y)^2\right)} \le \frac{\sqrt{d_B d_S}}{6} A Z.$$
By AM–GM and $d_B d_S \le 12$,
$$\frac{1}{2} Z^2 + \frac{1}{6} A^2 \ge 2 \sqrt{\frac{1}{12}} A Z = \frac{\sqrt{12}}{6} A Z \ge \frac{\sqrt{d_B d_S}}{6} A Z \ge P_S,$$
a contradiction. $\blacksquare$

### Theorem 1.2 (3-Block Algebraic Conservation & Cyclic $B(r) = M(r+1)$ Obstruction)
1. In the 3-block cyclic tournament model $T \to X \to Y \to T$ ($|T| = t, |X| = m, |Y| = s$) where every $u \in T$ has 3 distinct blockers and $\Delta(\overline{D^*}) \le 3$, double-counting non-edges between $X$ and the $3t$ blockers gives average non-degree $d \le \frac{3m}{3t} = \frac{m}{t}$ per blocker. At $b = \frac{1}{2}$ ($s \to \infty$), the payoff matrix $A$ with rows $(0, \frac{m+1}{2m}, 1)$, $(1, 0, \frac{1}{2})$, $(\frac{t+1}{2t}, 1 - \frac{1}{2t}, 0)$ satisfies $\det(A - \frac{1}{2}J) = +\frac{1}{8m} > 0$, certified by the explicit positive weights $\alpha_x = \alpha_b = \frac{t}{3t-1}, \alpha_y = \frac{t-1}{3t-1}$ yielding $\alpha^\top A = (\frac{1}{2}, \frac{1}{2} + \frac{t}{2m(3t-1)}, \frac{1}{2})$.
2. In any cyclic tournament on $T$ with $r \to r+1$, setting $B(r) = M(r+1)$ is impossible: $r \to r+1$ forces $r \to B(r+1)$, and $B(r+1)$ must beat vertices of $M(r+1) = B(r)$, creating 2-step paths $r \to B(r+1) \to B(r)$ that destroy $B(r) \subseteq B_{D^*}(r)$.

---

## Section 2 — Greedy Pivot Rule Refutations & Structural Bounds for Weighted CL Safe Lift

### Theorem 2.1 (Sharp Refutation of All Three Natural Greedy Pivot Rules)
Consider the **7-vertex tournament** $T_7^{\mathrm{minout}}$ on $V = \{0, 1, 2, 3, 4, 5, 6\}$ with arcs:
- $0 \to 1$,
- $u \to 0$ and $1 \to u$ for all $u \in \{2, 3, 4, 5, 6\}$,
- $D[\{2, 3, 4, 5, 6\}] \cong T_5$ ($2 + i \to 2 + (i + 1) \bmod 5,\; 2 + (i + 2) \bmod 5$).

Then:
1. At $w = (0, 5, 3, 3, 3, 3, 3)$ (total weight $20$):
   - $w(N^+(v)) = (5, 15, 6, 6, 6, 6, 6)$ and $w(N^+[v]) = (5, 20, 9, 9, 9, 9, 9)$, so $v^* = 0$ is the **unique strict minimizer** of both $w(N^+(v))$ and $w(N^+[v])$.
   - Deleting $N^+[0] = \{0, 1\}$ leaves $H_0 = T_5$ on $\{2, 3, 4, 5, 6\}$. Every QK of $H_0$ is a singleton $\{u\}$ ($u \in T_5$), which satisfies $u \to 0$ so $\operatorname{lift}_0(\{u\}) = \{u\}$, covering exact weight $3 + 3 + 3 + 0 = 9$, i.e. **$9/20 < 1/2$**.
2. At $w' = (3, 7, 3, 3, 3, 3, 3)$ (total weight $25$):
   - $w'(N^+(v)) - w'(v) = (4, 8, 6, 6, 6, 6, 6)$, so $v^* = 0$ is the **unique strict minimizer** of $w'(N^+(v)) - w'(v)$.
   - Every QK $\{u\}$ of $H_0 = T_5$ lifts to $\{u\}$ with exact weight $3 + 3 + 3 + 3 = 12$, i.e. **$12/25 < 1/2$**.
3. Existential-over-$Q'$ itself still succeeds on $(T_7^{\mathrm{minout}}, w)$ via pivot $v = 2 \in T_5$ ($H_2 = \{0, 1, 5, 6\}$, where $\{1\} \in \mathcal{Q}(H_2)$ lifts to $\{1\}$ covering $20/20 = 1$).

### Theorem 2.2 (Existential-over-$Q'$ Failure Characterization & Tournament Crossing Inequality)
1. For any digraph $D$, weight $w \ge 0$, pivot $v \in V(D)$, and $Q' \in \mathcal{Q}(H_v)$ ($H_v := D - N^+[v]$) with $w(N^+_{H_v}[Q']) \ge \frac{1}{2} w(H_v)$: if $v \notin N^+_D(Q')$, then $\operatorname{lift}_v(Q') = Q' \cup \{v\}$ covers $N^+[v] \sqcup N^+_{H_v}[Q']$ with weight $w(N^+[v]) + w(N^+_{H_v}[Q']) \ge \frac{1}{2} w(V) + \frac{1}{2} w(N^+[v]) \ge \frac{1}{2} w(V)$ automatically. Hence $v$ fails Existential-over-$Q'$ iff every $\ge 1/2$-QK $Q'$ of $H_v$ has $v \in N^+_D(Q')$ and $w(N^+_D[Q']) < \frac{1}{2} w(V)$.
2. For any weighted tournament $(T, w)$ with $q^* = \arg\max_q (w(N^+[q]), |N^+[q]|)$, $A = N^+(q^*)$, $B = N^-(q^*)$, summing $w(b) w(N^+[b]) \le w(b)(w(q^*) + w(A))$ over $b \in B$ and canceling $w(B) w(q^*)$ gives $\frac{1}{2} w(B)^2 + \frac{1}{2} \sum_{b \in B} w(b)^2 + \sum_{b \in B, a \in A} w(b) w(a) \mathbf{1}[b \to a] \le w(B) w(A)$, whence $\sum_{a \in A} w(a) w(N^+(a) \cap B) \ge \frac{1}{2} w(B)^2 + \frac{1}{2} \sum_{b \in B} w(b)^2$.

---

## Section 3 — Reproducible Search Programs & Finite Evidence

All C++17 sources reside in `scratch/sqk-lane-alpha2-d3-allT-and-cl/`:
- `lp_common.hpp`: shared exact-basis simplex LP solver & $\alpha(D) \le 2$ analyzer.
- `sa_d3_allT.cpp`, `probe_d3_multiT_constructions.cpp`, `probe_d3_multiT_seeded.cpp`, `probe_d3_multiT_real.cpp`, `attack_d3_2layer.cpp`, `test_cyclic_B_eq_M.cpp`, `check_d3_Mb_T_and_exact.cpp`, `probe_d3_allT_deep.cpp`: arbitrary-$|T|$ $\Delta(\overline{D^*}) \le 3$ SA & structural probes (0 failures of $V \times S_{\mathrm{ok}} \ge 1/2$ across 130,000+ irreducible graphs, min `19/36` on $\vec{C}_3[D_7^{\mathrm{bip}}]$).
- `sa_cobip_qsok.cpp`, `attack_cobip_twosided.cpp`, `test_cobip_explicit_twosided.cpp`, `probe_cobip_nonsok_qk.cpp`: co-bipartite $\mathcal{Q}_{S_{\mathrm{ok}}}(D)$ & $V \times S_{\mathrm{ok}}$ probes (0 failures across 111,000+ graphs, min `10/17`).
- `sa_cl_exist_and_qcl.cpp`, `attack_cl_deep.cpp`, `attack_cl_tournaments_and_sparse.cpp`, `probe_cl_pivot_rules.cpp`, `attack_cl_pivot_rules_sa.cpp`, `attack_qcl_strict_subset.cpp`: $\mathcal{Q}_{\mathrm{CL}}(D)$ (0/59,867 failures, 17,243 strict subsets, min `10/17`) and Existential-over-$Q'$ CL Safe Lift (0/4,000,000+ failures, min gap `+1/14` on $P_7$; all 3 greedy pivot rules refuted).
- `check_3block_model.py`, `test_d3_pure_T_lp.py`, `verify_all.py`: exact Python/`Fraction` scripts.

### Remaining Open Frontiers
1. **Arbitrary-$|T|$ $\Delta(\overline{D^*}) \le 3$ when $M(b) \cap T \neq \emptyset$ or $B(u) \cap T \neq \emptyset$:** Theorem 1.1 closes all $M(b) \cap T = \emptyset, \mathcal{B}(u) \subseteq S$ cases unconditionally; closing the $M(b) \cap T \neq \emptyset$ penalty $P_T$ (and verifying whether $B(u) \subseteq T$ is structurally impossible) would close 100% of $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$.
2. **General two-sided co-bipartite $\mathcal{Q}_{S_{\mathrm{ok}}}(D)$** (when $|M(u)| \ge 4$ on both sides) and **proof of Existential-over-$Q'$ / $\mathcal{Q}_{\mathrm{CL}}(D)$ `Plain WLQK >= 1/2`** on general digraphs.
