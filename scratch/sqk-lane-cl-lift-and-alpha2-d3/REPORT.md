# Lane 123: Universal Weighted Chvátal–Lovász Safe Lift & $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$ / Co-Bipartite Closures

All artifacts live in `scratch/sqk-lane-cl-lift-and-alpha2-d3/` with zero tracked repository file modifications. Every theorem, sharp refutation, and exact witness below is verified with exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## Executive Summary

### Target 1 — Universal Weighted Chvátal–Lovász (CL) Safe Lift (`Plain WLQK` & `StrongSim`)
1. **Theorem 1.1 (Universal Distributional CL-Lift Criterion & Digon-Source Deletion — Arbitrary $\alpha$, Digons & Sinks):**
   For any digraph $D = (V, A)$, any pivot $v \in V$, $H = D - N^+[v]$, and any $\mu' \in \Delta(\mathcal{Q}(H))$ covering every $x \in H$ at $\ge 1/2$, let $p := \Pr_{\mu'}[v \in N^+_D(Q')]$.
   - If $p \le 1/2$, then the CL lift $\mu$ of $\mu'$ covers every $x \in V(D)$ at $\ge 1/2$ (`Plain WLQK >= 1/2`).
   - If $H$ is source-free, $\mu'$ certifies `Sim(H)`, and $p = 1/2$ exactly, then $\mu$ certifies `Sim(D)`.
   - **Corollary (Universal Digon-Source Deletion):** Whenever $N^-(v) \subseteq N^+(v)$ (every in-neighbor of $v$ is a digon-neighbor, strictly generalizing Lane 100 Source Deletion $N^-(v) = \emptyset$), $p = 0$ identically, so `Plain WLQK >= 1/2` lifts unconditionally from $D - N^+[v]$ to $D$.
2. **Theorem 1.2 (Sharp Refutation of Universal-over-$Q'$ Best-Pivot Weighted CL Safe Lift):**
   Refuted even for $\alpha(D) \le 2$, strongly connected digraphs:
   - $D_6^{\mathrm{CL}}$ ($n = 6$, $\alpha = 2$, digons, SC) with $w = (161, 0, 228, 270, 104, 237)$: all 6 pivots fail (max lifted coverage $249/500 < 1/2$).
   - $D_7^{\mathrm{CL}}$ ($n = 7$, **oriented**, $\alpha = 2$, SC, 0 digons) with $w = (110, 0, 86, 230, 180, 149, 245)$: all 7 pivots fail (max lifted coverage $62/125 < 1/2$).
3. **Theorem 1.3 (Sharp Refutation of Distributional CL Safe Lift — Even Existential over $v$ and $\mu'$):**
   On the 5-vertex regular tournament $T_5$ (oriented, SC, $\alpha = 1$), every pivot $v$ leaves $H = T_5 - N^+[v] \cong \vec{P}_2$ with unique QK $\{a\}$, whose CL lift $\delta_{\{a\}}$ covers $N^+(v)$ with probability $0 < 1/2$.
4. **Theorem 1.4 (Sharp Refutation of $(w, c)$-Dual Algebraic & Existential CL Safe Lift for `Sim(D)` / `StrongSim(D)`):**
   - The algebraic $(w, c)$-dual CL inequalities ($w(v) + c(N^+[v]) \ge w(N^+(v))$ and $w(N^+[v]) + c(N^+(v)) \ge c(v)$) fail at every vertex of $T_5$ for $w = \mathbf{1}, c = \mathbf{0}$ ($1 < 2$).
   - Even **Existential $(w, c)$-dual CL Safe Lift** fails at $n = 4$ on the strongly connected, source-free, sink-free tournament $T_4$ with $w = (0,0,0,0)$ and $c = (1,0,1,5)$: for every $v \in V(T_4)$, $H = T_4 - N^+[v]$ contains a source $s$ with $c(s) > \frac{1}{2} c(H)$, so no QK of $H$ satisfies the inductive $(w, c)$-dual inequality on $H$.
5. **Finite SA Evidence (Not Proof):** Across 36,124 exact-LP SA evaluations ($n = 6 \dots 10$), the CL-liftable QK family $\mathcal{Q}_{\mathrm{CL}}(D)$ had 0 failures for `Plain WLQK >= 1/2` (min $3/5$), and Existential-over-$Q'$ Plain WLQK CL Safe Lift had 0 failures in joint $(D, w)$ SA (min gap $+0.0867$).

### Target 2 — $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$ & General Co-Bipartite Digraphs
1. **Theorem 2.1 (Universal Blocker-Domination Inequality — Arbitrary $\alpha$, Digons & Sinks):**
   For any digraph $D = (V, A)$, any $z \in V$, any $b \in B(z) = V \setminus N^{++}(z)$, and any $Q \subseteq V$, if $b \in N^+[Q]$ and $z \notin N^+[Q]$, then $Q \cap M(z) \cap N^-[b] \neq \emptyset$. Hence for every $\mu \in \Delta(\mathcal{Q}(D))$,
   $$\Pr_{\mu}[z \in N^+[Q]] \;\ge\; \Pr_{\mu}[b \in N^+[Q]] - \Pr_{\mu}\big[Q \cap M(z) \cap N^-[b] \neq \emptyset\big].$$
   This gives a 3-line unification of Universal $B$-Covered Deletion (Lane 107) and Lane 121 Theorem 2's blocker-domination step.
2. **Theorem 2.2 (Unconditional Closure of $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \le 1$, Single-$\vec{C}_3$, $|M(b)| \le 4$ $\alpha(D) \le 2$ Digraphs — Arbitrary Digons & Arbitrary Sinks):**
   Let $D$ be any $\alpha(D) \le 2$ digraph (not necessarily co-bipartite, arbitrary digons & sinks) whose $B$-covered-irreducible core $D^*$ satisfies $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \le 1$, and if $V(D^*) \setminus S_{\mathrm{ok}}(D^*) = \{u\}$, then $D^*[M(u)] \cong \vec{C}_3$ and $|M_{D^*}(b)| \le 4$ for every $b \in B_{D^*}(u)$ (in particular, all $\alpha(D) \le 2$ digraphs with $\Delta(\overline{D}) \le 3$ and $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \le 1$). Then the rectangular $V(D^*) \times S_{\mathrm{ok}}(D^*)$ LP has value $\ge 1/2$, so $D$ satisfies **`Plain WLQK >= 1/2`**, and if source-free, **`Sim(D)`** and **Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)**.
   - **Sharpness (1 — Size of $M(u)$):** Tight against Lane 111's $G_{13}^{\mathrm{irred}}$ ($|V \setminus S_{\mathrm{ok}}| = 1$, $|M(0)| = 5$, $V \times S_{\mathrm{ok}}$ LP $= 84/169 < 1/2$).
   - **Sharpness (2 — Bipartisan Support Closure):** Strictly stronger than Lane 117 Theorem 3 ($\operatorname{supp}(p^*) \subseteq S_{\mathrm{ok}}$), witnessed by our explicit 7-vertex oriented, strongly connected, $B$-covered-irreducible $\Delta(\overline{D}) = 3$, $|V \setminus S_{\mathrm{ok}}| = 1$ digraph $D_7^{\mathrm{bip}}$ with exact `bip_S_ok` $= 17/36 < 1/2$ and exact $V \times S_{\mathrm{ok}}$ LP $= 30/53 > 1/2$.
3. **Finite SA Evidence (Not Proof):** Across 180,000+ new $B$-covered-irreducible $\Delta(\overline{D}) \le 3$ $\alpha(D) \le 2$ SA evaluations (general, hard-pinned $|T| \ge 1$, 3-regular co-bipartite, $D_7^{\mathrm{bip}}$-seeded, multi-$T$ $|T| \ge 2, 3$, plus 4,480 exhaustive $\mathbb{Z}_7 \times \{0,1\}$ circulants), $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ had **0 counterexamples** (min $10/19 = 0.526316$ at $n = 9$, and $19/36 = 0.527778$ at $n = 10$ with $|T| = 3$). On general co-bipartite digraphs, $\mathcal{Q}_{S_{\mathrm{ok}}}(D) = \{Q \in \mathcal{Q}(D) : Q \cap S_{\mathrm{ok}}(D) \neq \emptyset\}$ had 0/7,500 failures (min $3/5$).

---

## Complete Proofs

### Proof of Theorem 1.1 (Distributional CL-Lift Criterion & Digon-Source Deletion)
Let $v \in V(D)$, $H = D - N^+[v]$, and $\mu' \in \Delta(\mathcal{Q}(H))$ satisfy $\Pr_{\mu'}[x \in N^+_H[Q']] \ge 1/2$ for all $x \in H$. For each $Q' \in \mathcal{Q}(H)$, define the Chvátal–Lovász lift
$$Q(Q') := \begin{cases} Q' & \text{if } v \in N^+_D(Q'), \\ Q' \cup \{v\} & \text{if } v \notin N^+_D(Q'). \end{cases}$$
Standard Chvátal–Lovász verification: $Q(Q')$ is independent in $D$ (since $Q' \subseteq H$ has no arcs from $v$, and $v$ is added only when no arc enters $v$ from $Q'$), and $N^{++}_D(Q(Q')) = V(D)$ (every $x \in H$ is 2-reached in $H$ by $Q'$; if $v \in N^+_D(Q')$, then $v$ is 1-reached and every $y \in N^+(v)$ is 2-reached via $v$; if $v \notin N^+_D(Q')$, then $v \in Q(Q')$ 1-reaches $N^+[v]$). Let $\mu$ be the pushforward of $\mu'$ under $Q(\cdot)$ and $p := \Pr_{\mu'}[v \in N^+_D(Q')]$.
- For $x \in H$: $N^+_H[Q'] \subseteq N^+_D[Q(Q')]$, so $\Pr_\mu[x \in N^+_D[Q]] \ge \Pr_{\mu'}[x \in N^+_H[Q']] \ge 1/2$.
- For $v$: $v \in N^+_D[Q(Q')]$ always, so $\Pr_\mu[v \in N^+_D[Q]] = 1 \ge 1/2$.
- For $y \in N^+(v)$: whenever $v \notin N^+_D(Q')$ (probability $1 - p$), $v \in Q(Q')$, so $y \in N^+_D[Q(Q')]$. Hence $\Pr_\mu[y \in N^+_D[Q]] \ge 1 - p$.

Thus if $p \le 1/2$, every vertex of $D$ is covered with probability $\ge 1/2$, proving (a). For (b), if $\mu'$ certifies `Sim(H)` and $p = 1/2$, then additionally $\Pr_\mu[x \in Q] = \Pr_{\mu'}[x \in Q'] \le 1/2$ for $x \in H$, $\Pr_\mu[y \in Q] = 0 \le 1/2$ for $y \in N^+(v)$, and $\Pr_\mu[v \in Q] = 1 - p = 1/2 \le 1/2$. For (c), if $N^-(v) \subseteq N^+(v)$, then $H \cap N^-(v) = \emptyset$, so $v \notin N^+_D(Q')$ for every $Q' \subseteq H$, giving $p = 0 \le 1/2$. $\blacksquare$

---

### Proof of Theorems 1.2, 1.3, and 1.4 (CL Safe Lift Sharp Refutations)
- **Theorem 1.2:**
  - $D_6^{\mathrm{CL}}$ ($n = 6$, $\alpha = 2$, SC, digons): arcs `0->1,3,4,5; 1->2,3; 2->0,4; 3->4,5; 4->1,5; 5->0,2,3`, integer weights $w = (161, 0, 228, 270, 104, 237)$ (sum $1000$). Every pivot $v \in \{0,\dots,5\}$ has a $\ge \frac{1}{2} w(H)$-covering QK $Q'$ of $D - N^+[v]$ whose CL lift covers at most $498 < 500$ (exact ratio $249/500 < 1/2$).
  - $D_7^{\mathrm{CL}}$ ($n = 7$, **oriented**, $\alpha = 2$, SC, 0 digons): arcs `0->1,4; 1->4; 2->3,4; 3->0,5; 4->5,6; 5->1,2,6; 6->0,1,3`, integer weights $w = (110, 0, 86, 230, 180, 149, 245)$ (sum $1000$). Every pivot $v \in \{0,\dots,6\}$ has a $\ge \frac{1}{2} w(H)$-covering QK $Q'$ of $D - N^+[v]$ whose CL lift covers at most $496 < 500$ (exact ratio $62/125 < 1/2$).
- **Theorem 1.3:** In the regular 5-tournament $T_5$ ($i \to i+1, i+2 \pmod 5$), for every $v$, $H = T_5 - N^+[v] = \{v+3, v+4\}$ is a single arc $v+3 \to v+4$, so $\mathcal{Q}(H) = \{\{v+3\}\}$. Since $v+3 \to v$, the unique CL lift is $\delta_{\{v+3\}}$, which misses $v+1, v+2 \in N^+(v)$ completely (coverage $0 < 1/2$).
- **Theorem 1.4:**
  - Algebraic $(w, c)$-dual inequalities on $T_5$ with $w = (1,1,1,1,1), c = (0,0,0,0,0)$: inequality (1) is $w(v) + c(N^+[v]) = 1 \ge 2 = w(N^+(v))$, false for all $v$.
  - Existential $(w, c)$-dual CL Safe Lift on $T_4$ ($0 \to 1,2$; $1 \to 2$; $2 \to 3$; $3 \to 0,1$; oriented, SC, source-free, sink-free) with $w = (0,0,0,0)$ and $c = (1,0,1,5)$:
    - $v = 0$: $H = \{3\}$, unique QK $\{3\}$, $-c(\{3\}) = -5 < -5/2$.
    - $v = 1$: $H = \{0,3\}$ ($3 \to 0$), unique QK $\{3\}$, $-c(\{3\}) = -5 < -3$.
    - $v = 2$: $H = \{0,1\}$ ($0 \to 1$), unique QK $\{0\}$, $-c(\{0\}) = -1 < -1/2$.
    - $v = 3$: $H = \{2\}$, unique QK $\{2\}$, $-c(\{2\}) = -1 < -1/2$.
    Thus no pivot $v$ admits *any* QK of $H$ satisfying the inductive $(w, c)$-dual inequality on $H$. $\blacksquare$

---

### Proof of Theorem 2.1 (Universal Blocker-Domination Inequality)
Let $z \in V(D)$, $b \in B(z) = V \setminus N^{++}(z)$, and $Q \subseteq V$ satisfy $b \in N^+[Q]$ and $z \notin N^+[Q]$. Pick $q \in Q$ with $q \in N^-[b]$. Since $z \notin N^+[Q]$, we have $q \neq z$ and $q \not\to z$. If $z \to q$, then either $q = b$ (so $z \to b$) or $q \to b$ (so $z \to q \to b$), both contradicting $b \notin N^{++}(z)$. Hence $z \not\to q$ and $q \not\to z$, so $q \in M(z) \cap N^-[b]$. Taking expectations over $Q \sim \mu$ yields the probability inequality. $\blacksquare$

---

### Proof of Theorem 2.2 (Unconditional $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \le 1$, Single-$\vec{C}_3$, $|M(b)| \le 4$ Closure)
By Universal $B$-Covered Deletion (Lane 107), both `Plain WLQK >= 1/2` and `Sim(D)` lift from the $B$-covered-irreducible core $D^*$ to $D$, and for source-free $\alpha(D) \le 2$ digraphs `Plain WLQK >= 1/2` $\iff$ `Sim(D)` (Lane 117 Thm 4), which implies Arbitrary-Sink Integral SQK (Lane 111 Thm 2.2). Thus it suffices to prove that the rectangular $V(D^*) \times S_{\mathrm{ok}}(D^*)$ LP has value $\ge 1/2$.

If $V(D^*) = S_{\mathrm{ok}}(D^*)$, the symmetric bipartisan game on $V(D^*)$ gives value $\ge 1/2$. Otherwise, let $V(D^*) \setminus S_{\mathrm{ok}}(D^*) = \{u\}$, with $D^*[M(u)] \cong \vec{C}_3 = \{a_1, a_2, a_3\}$ ($a_1 \to a_2 \to a_3 \to a_1$) and $|M_{D^*}(b)| \le 4$ for every $b \in B_{D^*}(u)$.

Suppose for contradiction that the $V(D^*) \times S_{\mathrm{ok}}(D^*)$ LP has value $< 1/2$. By LP duality, there exists $w \in \Delta(V(D^*))$ such that
$$f_w(v) := w(N^+[v]) + \frac{1}{2} w(M(v)) \;<\; \frac{1}{2} \qquad \text{for all } v \in V(D^*) \setminus \{u\}.$$
Partition $V(D^*) \setminus \{u\}$ into $X = N^+(u)$, $A = M(u)$, and $Y = N^-(u) \setminus N^+(u)$, and write $W_u = w(u)$, $W_X = w(X)$, $W_A = w(A)$, $W_Y = w(Y)$ (so $W_u + W_X + W_A + W_Y = 1$).

1. **Case $W_u = 1$:** By Lane 111 Prop 1.2, since $u \notin S_{\mathrm{ok}}(D^*)$, there exists $b \in B(u) \setminus M(u)$; hence $b \to u$ and $f_w(b) \ge W_u = 1 > 1/2$, contradiction. Thus $W_u < 1$.
2. **Skew-symmetric sum on $V(D^*) \setminus \{u\}$:** For any distinct $x, y \in V(D^*) \setminus \{u\}$, $r_x(y) + r_y(x) \ge 1$ (with equality if oriented or non-adjacent, and $2$ for a digon), while $r_x(x) = 1$. Moreover, $r_v(u) = 1$ for $v \in Y$, $r_v(u) = 1/2$ for $v \in A$, and $r_v(u) \ge 0$ for $v \in X$. Since $1 - W_u > 0$ and $f_w(v) < 1/2$ for all $v \neq u$:
   $$\frac{1}{2}(1 - W_u) \;>\; \sum_{v \neq u} w(v) f_w(v) \;\ge\; \frac{1}{2}(1 - W_u)^2 + \frac{1}{2}\sum_{v \neq u} w(v)^2 + W_u\Big(W_Y + \frac{1}{2} W_A\Big).$$
   Using $\frac{1}{2}(1 - W_u) - \frac{1}{2}(1 - W_u)^2 = \frac{1}{2} W_u(1 - W_u) = \frac{1}{2} W_u(W_X + W_A + W_Y)$ and cancelling $\frac{1}{2} W_u W_A + \frac{1}{2} W_u W_Y$ from both sides yields
   $$\sum_{v \neq u} w(v)^2 \;<\; W_u(W_X - W_Y).$$
   In particular, $W_u > 0$ and $W_X - W_Y > 0$.
3. **$\vec{C}_3$ blocker pair:** Since $u \notin S_{\mathrm{ok}}(D^*)$, $|M_{\mathrm{QK}}(u)| \le 1$ (any two vertices of $\vec{C}_3$ cover $\vec{C}_3$ at $\ge 1/2$ via the uniform distribution). Up to cyclic relabeling, $a_1, a_2 \notin M_{\mathrm{QK}}(u)$, so there exist blockers $b_1, b_2 \in B(u)$ with $b_1 \notin N^{++}(a_1)$ and $b_2 \notin N^{++}(a_2)$. Because every vertex of $\vec{C}_3$ 2-reaches all of $\vec{C}_3$, we have $b_1, b_2 \notin M(u)$, hence $b_1 \to u$ and $b_2 \to u$.
   - For $b_1$: $b_1 \to u$; since $b_1 \in B(u)$, no vertex of $X = N^+(u)$ beats $b_1$, so $X \subseteq N^+(b_1) \cup M(b_1)$; since $b_1 \notin N^{++}(a_1)$ and $a_1 \to a_2$, neither $a_1$ nor $a_2$ beats $b_1$, so $\{a_1, a_2\} \subseteq N^+(b_1) \cup M(b_1)$.
   - Letting $Z_1 := M(b_1) \cap (X \cup \{a_1, a_2\})$ (so $Z_1 \subseteq V(D^*) \setminus \{u\}$ and $|Z_1| \le |M(b_1)| \le 4$), we have
     $$\frac{1}{2} \;>\; f_w(b_1) \;\ge\; W_u + W_X + w(a_1) + w(a_2) - \frac{1}{2} w(Z_1).$$
   - Analogously, for $Z_2 := M(b_2) \cap (X \cup \{a_2, a_3\})$ ($|Z_2| \le |M(b_2)| \le 4$),
     $$\frac{1}{2} \;>\; f_w(b_2) \;\ge\; W_u + W_X + w(a_2) + w(a_3) - \frac{1}{2} w(Z_2).$$
   Since $(w(a_1) + w(a_2)) + (w(a_2) + w(a_3)) = W_A + w(a_2) \ge W_A$, pick $j \in \{1, 2\}$ with $w(a_j) + w(a_{j+1}) \ge \frac{1}{2} W_A$. Then
   $$w(Z_j) \;>\; 2 W_u + 2 W_X + W_A - 1 =: S.$$
4. **Cauchy–Schwarz + AM–GM contradiction:** Note that $W_X - W_Y = 2 W_X + W_u + W_A - 1 = S - W_u$. Since $W_X - W_Y > 0$ and $W_u > 0$, we have $S > W_u > 0$. Since $|Z_j| \le 4$ and $Z_j \subseteq V(D^*) \setminus \{u\}$:
   $$\sum_{v \neq u} w(v)^2 \;\ge\; \sum_{v \in Z_j} w(v)^2 \;\ge\; \frac{w(Z_j)^2}{|Z_j|} \;>\; \frac{S^2}{4} \;\ge\; W_u(S - W_u) = W_u(W_X - W_Y) \;>\; \sum_{v \neq u} w(v)^2,$$
   a contradiction. $\blacksquare$

---

## Remaining Open Frontier
- **Target 1:** Existential-over-$Q'$ Plain WLQK CL Safe Lift (and `Plain WLQK >= 1/2` over $\mathcal{Q}_{\mathrm{CL}}(D)$) remains open with 0/36,124 SA failures.
- **Target 2:** For $\Delta(\overline{D}) \le 3$, $\alpha(D) \le 2$, Theorem 2.2 closes $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \le 1$ unconditionally (even up to $|M(b)| \le 4$); only $|V(D^*) \setminus S_{\mathrm{ok}}(D^*)| \ge 2$ remains open (0 SA failures across 180,000+ evals, min $19/36$ at $n = 10$ with $|T| = 3$). For general co-bipartite digraphs, the open core remains two-sided non-hereditarily-dominated $M(u)$ (where $\mathcal{Q}_{S_{\mathrm{ok}}}(D)$ has 0/7,500 failures).

---

## Artifacts
- `verify_all.py`: Exact integer / `Fraction` verification of Suites 1–3 (exit code 0).
- C++17 search sources: `probe_target1_cl.cpp`, `sa_target1_cl.cpp`, `sa_target1_joint.cpp`, `probe_exist_cl_deep.cpp`, `sa_target1_cl_lp.cpp`, `probe_target2_d3.cpp`, `sa_target2_d3_seeded.cpp`, `sa_target2_d3_hard.cpp`, `sa_d3_break_vsok.cpp`, `probe_target2_d3_struct.cpp`, `probe_bipartisan_d3_and_cobip.cpp`, `blowup_d3_test.cpp`, `attack_d3_blowup.cpp`, `probe_cobip_extensions.cpp`, `test_p7_d3_break.cpp`, `sa_d3_multi_T.cpp`.
