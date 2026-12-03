# Weighted LQK Closure & Generalizing Nguyen–Scott–Seymour Theorem 3.4

**Target:** Full, unconditionally valid proof of the Small Quasi-kernel Conjecture (SQK) via its exact-parameter equivalent, the Weighted Large Quasi-kernel Conjecture (Weighted LQK: for every finite loopless digraph $D$ and $f : V(D) \to \mathbb{Z}_{\ge 0}$, there exists a quasi-kernel $Q$ with $f(N_D^+[Q]) \ge f(V)/2$).

**Outcome:** Full Weighted LQK / SQK remains **UNPROVED**. We obtained:
1. Three clean, unconditional positive structural theorems extending the Nguyen–Scott–Seymour (arXiv:2409.05039) Theorem 3.4 toolkit to general loopless digraphs (including 2-cycles),
2. Exact small counterexamples refuting naive general-digraph extensions of both Theorem 3.4's arc-addition step and its special-2-kernel induction, and
3. A sharp identification of the exact remaining gap (and an empirically unbroken restricted family $\mathcal{F}_1(D)$).

No Lean files were edited (per lane instructions, no universal full-SQK theorem was reached).

---

## 1. Unconditionally Proved Results

### Theorem 1 (Generalized Break Digraphs with 2-Cycles)
Let $D$ be a finite loopless digraph (2-cycles allowed) admitting a partition $V(D) = S \cup T$ such that:
- $D[S]$ has **no directed cycle of length $\ge 3$** (equivalently, every SCC of $D[S]$ is symmetric/bidirected), and
- $D[T]$ is **semicomplete** (every pair of distinct vertices in $T$ has at least one arc between them).

Then for every $f : V(D) \to \mathbb{Z}_{\ge 0}$, there exists a *special* 2-kernel $K$ of $(D, S, T)$ — either $K \subseteq S$, or $K = \{v\} \cup A$ for some $v \in T$ and some 1-kernel $A$ of $D[M(v)]$ — such that $f(N_D^+[K]) \ge f(V(D))/2$.

**Proof sketch (inducting on $2|S| + |T|$):**
1. **1-Kernel Non-Neighborhood Reduction (valid in ALL loopless digraphs):** For any $v \in V(D)$ such that $D[M(v)]$ has a 1-kernel $A$, either $\{v\} \cup A$ is a quasi-kernel of $D$, or there exists $w \in V(D) \setminus \{v\}$ with $N_D^-[w] \subseteq N_D^-(v)$ (forcing $w \to v$ and $v \not\to w$). Deleting $v$ and setting $f'(w) = f(w) + f(v)$ strictly reduces $|V|$ and preserves Weighted LQK (and preserves special 2-kernels since $D[T]$ is semicomplete, so $v \notin M_D(u)$ for all $u \in T \setminus \{v\}$).
2. **Reversible-Sink Absorption:** Since $D[S]$ has no directed cycle of length $\ge 3$, every nonempty induced subdigraph of $D[S]$ is kernel-perfect and contains a *reversible sink* $s$ (in a sink-SCC of $D[S]$, satisfying $s \to x \text{ in } S \implies x \to s$). Adding all missing arcs $t \to s$ ($t \in T$ nonadjacent to $s$) forms $D'$ with $(S \setminus \{s\}, T \cup \{s\})$ in the same class and $2|S \setminus \{s\}| + |T \cup \{s\}| = 2|S| + |T| - 1$. In both lifting cases where $s$ is not 1-covered by $A(M'(v))$ or $K' \subseteq S$, $s$ has no in-arcs from the set, hence by reversibility no out-arcs to the set either; thus adding $s$ preserves independence and lifts the special 2-kernel to $D$. $\blacksquare$

*Verification:* Checked on 300 random `(no-cycle>=3, semicomplete)` digraphs with 2-cycles in `verify_all_claims.py` (300/300 passed with $\mathrm{val}(\text{special}) \ge 1/2$).

---

### Theorem 2 (Exact Equivalence & Sufficient Condition for Safe Arc Addition)
Let $D$ be a finite loopless digraph and $D' = D + (u \to v)$ for a missing arc $u \to v$ ($u \neq v$).

1. **Universal WLQK-domination $\iff$ Strong Safety:** The inequality
   $$\forall f : V(D) \to \mathbb{Z}_{\ge 0},\quad \max_{Q \in \mathcal{Q}(D)} f(N_D^+[Q]) \ge \max_{Q' \in \mathcal{Q}(D')} f(N_{D'}^+[Q'])$$
   holds **if and only if** adding $u \to v$ is *strongly safe*: for every $Q' \in \mathcal{Q}(D')$, there exists $Q \in \mathcal{Q}(D)$ with $N_D^+[Q] \supseteq N_{D'}^+[Q']$.
   *(Proof: By LP duality / Farkas' lemma, $\mathbf{1}_{N_{D'}^+[Q']} \le \sum_{Q \in \mathcal{Q}(D)} \mu_Q \mathbf{1}_{N_D^+[Q]}$ for a probability distribution $\mu$ on $\mathcal{Q}(D)$. Since all indicator entries lie in $\{0,1\}$ and $\sum \mu_Q = 1$, every $Q$ in the support of $\mu$ must contain $N_{D'}^+[Q']$.)*
2. **Sufficient Structural Condition (C1):** If $u$ and $v$ are **nonadjacent** in $D$, $N_D^+(v) \subseteq N_D^+(u)$, and $N_D^-(u) \subseteq N_D^{\le 2,-}(v)$ (every in-neighbor of $u$ reaches $v$ in $\le 2$ arcs in $D$), then adding $u \to v$ is **strongly safe**: every $Q' \in \mathcal{Q}(D')$ lifts to either $Q'$ or $Q' \cup \{v\}$ in $\mathcal{Q}(D)$ with $N_D^+[Q] \supseteq N_{D'}^+[Q']$.
3. **Corollary (Nonadjacent Domination Weight Transfer):** If $u, v$ are nonadjacent with $N_D^-(u) \subseteq N_D^-(v)$ and $N_D^+(v) \subseteq N_D^+(u)$, then deleting $v$ and setting $f'(u) = f(u) + f(v)$ preserves Weighted LQK (follows by applying C1 to add $u \to v$, then in-domination $(u, v)$).

*Verification:* Condition C1 verified on 1,197/1,197 random instances (`analyze_f1_and_arcs.py`). Both hypotheses of C1 are necessary: dropping $N_D^-(u) \subseteq N_D^{\le 2,-}(v)$ fails on 2/1,900 instances; dropping $N_D^+(v) \subseteq N_D^+(u)$ (even keeping $N_D^-(u) \subseteq N_D^-(v)$) fails on 85/1,968 instances.

---

### Theorem 3 (Minimum-Counterexample Constraints & Universal $M(v)$-Averaging Identity)
1. **Minimum Counterexample Constraints:** Any counterexample $(D, f)$ to Weighted LQK of minimum $|V(D)|$, and subject to that maximum $|E(D)|$, must satisfy:
   - **(M1)** $f(N_D^+(v)) > f(v)$ for every $v \in V(D)$ (in particular, $D$ is sink-free). *(Proof: Apply induction to $D - N_D^+[v]$ to get $Q_v$ with $f(N_{D-N^+[v]}^+[Q_v]) \ge \frac{1}{2} f(V \setminus N_D^+[v])$. If $Q_v \cap N_D^-(v) = \emptyset$, $\{v\} \cup Q_v$ is a QK of $D$ covering $\ge \frac{1}{2} f(V) + \frac{1}{2} f(N_D^+[v])$. Otherwise $Q_v$ is a QK of $D$ covering $v$, giving $\ge f(v) + \frac{1}{2}(f(V) - f(N_D^+[v])) = \frac{1}{2} f(V) + \frac{1}{2}(f(v) - f(N_D^+(v)))$.)*
   - **(M2)** In-domination-free: no $(w, v)$ with $N_D^-[w] \subseteq N_D^-(v)$.
   - **(M3)** C1-safe-arc-free and nonadjacent-domination-free.
   - **(M4)** For every $v \in V(D)$, every WLQK-good QK $Q_v$ of $D - N_D^+[v]$ intersects $N_D^-(v)$.
   - **(M5)** For every $v \in V(D)$, if $D[M(v)]$ has a 1-kernel $A$, then $\{v\} \cup A$ is already a QK of $D$.
   - **(M6)** $D$ is not a generalized break digraph (Theorem 1).
2. **Universal $M(v)$-Averaging Identity:** Assuming Weighted LQK holds for all orders $< |V(D)|$, for every $v \in V(D)$ pick $Q_v \in \mathcal{Q}(D[M(v)])$ with $f(N_{D[M(v)]}^+[Q_v]) \ge \frac{1}{2} f(M(v))$, and set $S_v := \{v\} \cup Q_v$. Then each $S_v$ is an independent set 2-covering $V(D) \setminus (N_D^-(v) \setminus N_D^+(v))$, and
   $$\sum_{v \in V(D)} f(v)\, f(N_D^+[S_v]) \ge \sum_{v \in V(D)} f(v)\left(f(N_D^+[v]) + \frac{1}{2} f(M(v))\right) \ge \frac{1}{2} f(V)^2 + \frac{1}{2} \sum_{v \in V(D)} f(v)^2 > \frac{1}{2} f(V)^2.$$
   Thus there always exists $v \in V(D)$ with $S_v = \{v\} \cup Q_v$ independent, 2-covering everything except possibly $N_D^-(v) \setminus N_D^+(v)$, and achieving $f(N_D^+[S_v]) > f(V)/2$.

---

## 2. Refuted Candidate Generalizations (Exact Small Counterexamples)

All counterexamples below are reproducibly verified by `scratch/sqk-lane-wlqk-closure/verify_all_claims.py`.

1. **Universal existence of a strongly-safe arc addition in reduced non-semicomplete digraphs is FALSE:**
   - **$n = 6$ (disconnected, $\alpha = 2$):** $D = C_3 \sqcup C_3$ (`[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]`). Sink-free, in-domination-free, non-semicomplete, yet **0 of 18** non-edge arcs (and **0 of 24** total missing arcs, even allowing 2-cycles) are strongly safe: adding $0 \to 3$ creates QK $\{0, 4\}$ with $|N_{D'}^+[\{0, 4\}]| = 5$, while every QK of $C_3 \sqcup C_3$ covers only 4 vertices.
   - **$n = 9$ (strongly connected, vertex-transitive):** Oriented circulant $C_9(1, 4)$ ($i \to i+1, i+4 \pmod 9$). Strongly connected, sink-free, in-domination-free, non-semicomplete, yet **0 of 36** non-edge arcs and **0 of 54** total missing arcs (even allowing 2-cycles) are strongly safe.
   - **$n = 12$ (strongly connected):** $C_4[C_3]$ has **0 of 36** strongly-safe non-edge arcs (though 36 reverse-arc additions creating 2-cycles are strongly safe).
   - *Consequence:* One cannot prove Weighted LQK by purely local, weight-independent arc addition down from tournaments, even after exhausting sink deletion and in-domination weight transfer.

2. **Generalized Break Special-2-Kernel Family $\mathcal{F}_2(D, S, T)$ ($D[S]$ acyclic, $D[T]$ general) is FALSE even when in-domination-free and $|S| = 1$:**
   - Define $\mathcal{F}_2(D, S, T) = \{K \in \mathcal{Q}(D) : K \subseteq S\} \cup \{K_T \cup A(M_S(K_T)) \in \mathcal{Q}(D) : K_T \in \mathcal{Q}(D[T])\}$.
   - **$n = 6$ exact counterexample:** $T = \{0,1,2,3,4\}$, $S = \{5\}$, arcs `[(0,1), (1,2), (1,5), (2,0), (2,5), (3,1), (3,2), (4,1), (5,3), (5,4)]`. Sink-free and in-domination-free (`indom = 0`), yet vertex $5$ is never in $N_D^+[Q]$ for any $Q \in \mathcal{F}_2(D, S, T)$, giving $\mathrm{val}(\mathcal{F}_2) = 0$ (witnessed by $f(5) = 1$, $f(T) = 0$), whereas $\mathrm{val}(\mathcal{Q}(D)) = 2/3$.

3. **Theorem 3.4 Step (1) fails for $\{v\} \cup Q(M(v))$ (2-kernels of $D[M(v)]$ instead of 1-kernels):**
   - **$n = 7$ exact blocker:** $u = 0$, $N^-(0) = \{1, 2, 3\}$, $M(0) = C_3 = \{4 \to 5 \to 6 \to 4\}$, cross-arcs $6 \to 1, 4 \to 2, 5 \to 3$. There is **no** in-domination pair $(w, 0)$, yet $\{0\} \cup Q'$ fails to be a QK of $D$ for **all 3** quasi-kernels $Q' \in \mathcal{Q}(D[M(0)])$ because each $Q'$ leaves one vertex of $M(0)$ at distance 2, placing the corresponding $w_i \in N^-(0)$ at distance 3.

---

## 3. Sharpest Remaining Gap & Open Phenomenon

- **Sharpest Remaining Gap:** By Theorem 3's averaging identity, for every $(D, f)$ (inductively) there exists $v \in V(D)$ and $Q_v \in \mathcal{Q}(D[M(v)])$ such that $S_v = \{v\} \cup Q_v$ is independent, satisfies $f(N_D^+[S_v]) > f(V)/2$, and only possibly fails to 2-cover $U_v \subseteq N_D^-(v) \setminus N_D^+(v)$. Unlike break digraphs (where $M(v)$ has a 1-kernel, forcing $N_D^-[w] \subseteq N_D^-(v)$ for any $w \in U_v$), in general digraphs $w \in U_v$ can have in-neighbors in $M(v) \setminus N_{D[M(v)]}^+[Q_v]$. Closing this gap requires either (i) a repair/exchange of $S_v$ when $U_v \neq \emptyset$ that retains $\ge f(V)/2$, or (ii) a weight-dependent arc addition / deletion that exploits the specific adversarial weight $f$ (not universal over all $f$).
- **Intriguing Open Phenomenon on $\mathcal{F}_1(D)$:** Define $\mathcal{F}_1(D) = \{\{v\} \cup Q' \in \mathcal{Q}(D) : v \in V(D),\; Q' \in \mathcal{Q}(D[M(v)])\}$. Although Step (1) fails for individual seeds (the 7-vertex blocker above) and $\mathrm{val}(\mathcal{F}_1(D))$ can be strictly smaller than $\mathrm{val}(\mathcal{Q}(D))$ (e.g., $2/3 < 3/4$ on a 9-vertex oriented graph found in `deep_probe.py`), across >15,000 tested digraphs (random oriented, 2-cycle digraphs, circulants up to $n = 18$, Cayley digraphs on $\mathbb{Z}_m \times \mathbb{Z}_3$, orientations of $\overline{Q_3}$, $\overline{\text{Petersen}}$, $\overline{\text{5-prism}}$, $\overline{\text{6-prism}}$, and hill-climbing) we found **0** digraphs with $\mathcal{F}_1(D) = \emptyset$ and **0** digraphs with $\mathrm{val}(\mathcal{F}_1(D)) < 1/2$. Even for $\alpha(D) \le 2$ (where $D[M(v)]$ is semicomplete and $\mathcal{F}_1(D)$ consists of kings + nonadjacent pairs $\{v, g_v\}$ with $g_v$ a king of $D[M(v)]$), proving Weighted LQK remains an open stepping stone.

---

## 4. Scripts in `scratch/sqk-lane-wlqk-closure/`
- `wlqk_lab.py`: Bitmask digraph engine, exact branch-and-bound QK enumerator, pure-Python simplex minimax LP solver for Weighted LQK.
- `stress_tests.py`: Structured adversarial families ($C_5, C_7, C_3 \sqcup C_3, C_3 \square C_3, C_4[C_3]$, circulants, Petersen orientations) and random tests for $\mathcal{F}_1$, $\mathcal{F}_2$, and strongly-safe arcs.
- `break_tests.py`, `deep_probe.py`, `test_f1_gadget.py`, `test_f1_empty.py`, `test_f1_truth.py`, `analyze_f1_and_arcs.py`, `test_min_ce_and_f1.py`: Targeted searches and hill-climbing for $\mathcal{F}_1(D)$, $\mathcal{F}_2(D, S, T)$, and safe-arc conditions.
- `verify_all_claims.py`: Reproducible verification script asserting all exact counterexamples and testing Theorem 1 on 300 random instances.
