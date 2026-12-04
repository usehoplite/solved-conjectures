# Clean-Source Domination Exclusion Audit & Universal Normalized Full-QK Theorem for $\alpha(D^*) \le 2$

All artifacts live under `scratch/sqk-lane-clean-dom-and-alpha2-fullqk/` with zero modifications to tracked repository files. Every theorem and finite certificate below is verified in exact integer and `fractions.Fraction` arithmetic by `verify_all.py` (5/5 suites, exit code 0).

---

## (A) PROVED THEOREMS & INDEPENDENT AUDITS

### Target 1 — Independent Audit of Lane 149 (`sc_4699f9b783b3dc528e2d145906a89269b1331f144ddb2d1cc46731d31bb5973b`) New Theorems 1–2 & Proposition 3

#### 1.1 Audit of Lane 149 New Theorem 1 (Universal Clean-Source Domination Exclusion) — **100% AIRTIGHT + Sharpening**
- **Statement:** In any minimum-order counterexample $D$ to Full Integral SQK (arbitrary digons & sinks, odd & even $n$), for every non-sink $v$ ($d^+_D(v) \ge 1$) and every greedy $S_v$-peeling $(Q_0, R_0, S_{\mathrm{iso}})$ of $H_0 = D - N^+_D[v]$,
  $$N^+_D(v) \not\subseteq N^+_D(S_{\mathrm{clean}}(v)), \qquad S_{\mathrm{clean}}(v) = \{s \in S_{\mathrm{iso}}(v) : N^+_D(s) \cap Q_0(v) = \emptyset\}.$$
- **Sharpening Lemma 1.1 ($S_{\mathrm{clean}}(v) = S_{\mathrm{iso}}(v)$ Identically):** Let $q_1, \dots, q_t$ be the vertices peeled into $Q_0$ from $H^{(0)} = H_0, H^{(1)}, \dots, H^{(t-1)}$. At step $i$, $q_i \in \mathrm{Src}(H^{(i-1)})$, so $N^-_D(q_i) \cap V(H^{(i-1)}) = \emptyset$. Since $S_{\mathrm{iso}} \subseteq V(H^{(t)}) \subseteq V(H^{(i-1)})$, no vertex of $S_{\mathrm{iso}}$ can have an arc to $q_i$. Hence $N^+_D(S_{\mathrm{iso}}) \cap Q_0 = \emptyset$ unconditionally for every greedy $S_v$-peeling, so $S_{\mathrm{clean}}(v) = S_{\mathrm{iso}}(v)$.
- **Complete 3-Case Verification (Odd & Even $n$, Arbitrary Digons & Sinks):** Suppose $N^+_D(v) \subseteq N^+_D(S_{\mathrm{iso}})$. Choose a minimal subset $A \subseteq S_{\mathrm{iso}}$ with $N^+_D(v) \subseteq N^+_D(A)$, so $1 \le |A| \le \min(d^+(v), |S_{\mathrm{iso}}|)$. Every $s \in S_{\mathrm{iso}} \setminus A$ has an in-neighbor in $N^+_D(v) \cup R_0$, hence is 2-reached by $A \cup Q_0$; $N^+_D(v)$ is 1-reached by $A$; $R_0$ is 1-reached by $Q_0$; and there are zero arcs in either direction among $A$, $Q_0$, and $V(H')$. Let $|V(H')| = n - 1 - d^+(v) - |Q_0| - |R_0| - |S_{\mathrm{iso}}|$.
  - **Case A ($v$ is 2-reached by $A \cup Q_0$):** Take a small QK $Q'$ of the source-free subdigraph $H'$ ($|V(H')| \le n - 2$). Then $Q = A \cup Q_0 \cup Q'$ is a QK of $D$ with
    $$2|Q| \le n - 1 + (|A| - d^+(v)) + (|A| - |S_{\mathrm{iso}}|) + (|Q_0| - |R_0|) \le n - 1 \implies |Q| \le \lfloor n/2 \rfloor.$$
  - **Case B (not Case A, and $N^-_D(v) \cap V(H') \neq \emptyset$):** Then $H'' = D[V(H') \cup \{v\}]$ is source-free of order $|V(H')| + 1 \le n - d^+(v) \le n - 1 < n$, and there are zero arcs in either direction between $v$ and $A \cup Q_0$ (not 1-reached by $A \cup Q_0$, and $A \cup Q_0 \cap N^+_D[v] = \emptyset$). Taking a small QK $Q''$ of $H''$, $Q = A \cup Q_0 \cup Q''$ is a QK of $D$ with $2|Q| \le n \implies |Q| \le \lfloor n/2 \rfloor$.
  - **Case C (not Case A and not Case B):** Since $D$ is source-free and $v$ is not 2-reached by $A \cup Q_0$ and has no in-neighbor in $V(H')$, we must have $N^-_D(v) \subseteq S_{\mathrm{iso}} \setminus A$. Pick $u \in N^-_D(v) \subseteq S_{\mathrm{iso}} \setminus A$ and set $A' = A \cup \{u\} \subseteq S_{\mathrm{iso}}$. Then $|A| \le |S_{\mathrm{iso}}| - 1$, $u \to v$ 1-reaches $v$, and $Q = A' \cup Q_0 \cup Q'$ is a QK of $D$ with
    $$2|Q| \le n + 1 + (|A| - d^+(v)) + (|A| - |S_{\mathrm{iso}}|) + (|Q_0| - |R_0|) \le n + 1 + 0 + (-1) + 0 = n \implies |Q| \le \lfloor n/2 \rfloor.$$
  All three cases hold in both odd and even $n$ with arbitrary digons and sinks. (100/100 constructive lifts verified in Suite 1.)
- **Proposition 1.2 (Private-Leaf Sufficient Condition & Sibling-Leaf Kill):**
  1. Any vertex $v$ with $\ell(v) = |N^+_D(v) \cap W_1| \ge 1$ automatically satisfies $N^+_D(v) \not\subseteq N^+_D(S_{\mathrm{iso}}(v))$ (its leaf $w^* \in W_1$ has unique in-neighbor $v \notin S_{\mathrm{iso}}(v)$).
  2. *(Clean-Source Sibling-Leaf Lemma)* If $v \in W_1$ (unique in-neighbor $h$) has $d^+(v) = 1$ ($N^+(v) = \{w\}$) and $h$ has another leaf $v' \in (N^+(h) \cap W_1) \setminus \{v\}$ with $N^+(v') = \{w\}$, then $h \notin R_0(v)$ in every greedy peeling of a min-CE (else $v' \in S_{\mathrm{iso}}(v)$ covers $N^+(v) = \{w\}$).

#### 1.2 Audit of Lane 149 New Theorem 2 & Proposition 3 — **100% AIRTIGHT**
- **New Theorem 2 (Even-$n$ Zero-Sink & Odd-$n$ Multi-Sink Uncovered-Count):**
  - For even $n$ and any sink $z \in Z(D)$, $D - \{z\}$ is source-free of order $n - 1$, so any small QK $Q'$ ($|Q'| \le \frac{n}{2} - 1$) lifts to $Q'$ or $Q' \cup \{z\}$ of size $\le \frac{n}{2}$.
  - For odd $n$ and $Z' \subseteq Z(D)$ with $|Z'| = r$, any small QK $Q'$ of $D - Z'$ leaves $U \subseteq Z'$ uncovered, and $Q = Q' \cup U$ is a QK of $D$, forcing $|U| \ge \frac{n+1}{2} - \lfloor \frac{n-r}{2} \rfloor = \lfloor r/2 \rfloor + 1$ for both parities of $r$. (60 + 60 lifts verified in Suite 2.)
- **Proposition 3 (Exact Oriented Leaf-Budget):** In any oriented source-free digraph, orientedness prevents $s = v$ (no digon $v \leftrightarrow w$) and $d^-(s) = 1$ prevents $s \in N^+(v)$ (else $v, w \to s$), so $N^+(w) \cap W_1$ ($w \in N^+(v)$) are pairwise disjoint subsets of $S_v \cap W_1$, giving $|S_v \cap W_1| = \sum_{w \in N^+(v)} \ell(w)$ and $2|S_v \setminus W_1| \le \sum_{w \in N^+(v)} (d^+(w) - \ell(w))$, hence $|S_v| \le \sum_{w \in N^+(v)} \frac{d^+(w) + \ell(w)}{2}$. (100/100 verified in Suite 2.)

---

### Target 2 — Universal Normalized Full-QK Theorem for $\alpha(D^*) \le 2$ (Zero Degree Bound, Arbitrary Digons & Sinks)

#### Theorem 2.1 (Universal Normalized Non-Edge $\lambda^*(w)$ Theorem)
Let $D^*$ be **any** digraph (arbitrary digons, arbitrary sinks, **no** bound on $\Delta(\overline{D^*})$) with $\alpha(D^*) \le 2$ (equivalently, $\overline{D^*}$ is triangle-free). Let $B(u) = V(D^*) \setminus (N^+[u] \cup N^{++}(u))$, $S_{\mathrm{ok}} = \{u : B(u) = \emptyset\}$, $T = V \setminus S_{\mathrm{ok}}$, $M(v) = \{u \neq v : u \not\to v \text{ and } v \not\to u\}$, and $M_{\mathrm{QK}}(u) = \{m \in M(u) : B(u) \cap B(m) = \emptyset\}$. Assume:
- **(H1)** Every non-edge $\{x, y\} \in E(\overline{D^*})$ satisfies $B(x) \cap B(y) = \emptyset$ (equivalently, every non-edge is a 2-vertex QK; holds automatically whenever $D^*[T]$ is semicomplete, hence for **100% of one-step $k_u \ge 1$ digraphs**, including all $k_u \in \{2, 3\}$ and `W26_noncop`, `W30_noncop`, `W55_non2vec`, `W96_LP_CE`, `SBS(d)`), and
- **(H2)** Every $u \in T$ has $M_{\mathrm{QK}}(u) \neq \emptyset$ (equivalently under (H1), $M(u) \neq \emptyset$ for all $u \in T$).

Then for **every** weight vector $w \in \mathbb{R}_{\ge 0}^n$ with $W = \sum_{v \in V} w_v > 0$, define the random quasi-kernel $Q_v \in \mathcal{Q}_{\mathrm{aug}}(D^*) = \{\{x\} : x \in S_{\mathrm{ok}}\} \cup \{\{x, y\} : \{x, y\} \in E(\overline{D^*}), B(x) \cap B(y) = \emptyset\}$ for each $v \in V$ as follows, where $M_v = \sum_{u \in M(v)} w_u$:
- If $M_v = 0$: set $Q_v = \{v\}$ if $v \in S_{\mathrm{ok}}$, and $Q_v = \{v, m(v)\}$ (for any $m(v) \in M_{\mathrm{QK}}(v)$) if $v \in T$.
- If $M_v > 0$: sample $U_v \in M(v)$ with probability $w_{U_v} / M_v$, and set $Q_v = \{v, U_v\}$.

Let $\frac{1}{W}\lambda^*(w)$ be the distribution obtained by sampling $v \in V$ with probability $w_v / W$ and outputting $Q_v$. Then:
$$\mathbb{E}_{Q \sim \frac{1}{W}\lambda^*(w)}\big[w(N^+[Q])\big] \;\ge\; \frac{W}{2} + \frac{\sum_{v \in V} w_v^2}{2 W} \;>\; \frac{W}{2}.$$

**Proof (10 lines).** By (H1)–(H2), every $Q$ in the support of $\lambda^*(w)$ is a valid 1- or 2-vertex QK in $\mathcal{Q}_{\mathrm{aug}}(D^*)$. Expand $W \cdot \mathbb{E}[w(N^+[Q])] = \sum_{v \in V} w_v \sum_{z \in V} w_z \Pr[z \in N^+[Q_v]]$:
1. **Diagonal ($z = v$):** $v \in Q_v$ always, so $\Pr[v \in N^+[Q_v]] = 1$, contributing $\sum_{v \in V} w_v^2$.
2. **Adjacent pairs ($\{v, z\} \notin E(\overline{D^*})$):** If $v \to z$, then $z \in N^+(v) \subseteq N^+[Q_v]$ always, so $\Pr[z \in N^+[Q_v]] = 1$. Hence for every adjacent unordered pair $\{v, z\}$, $\Pr[z \in N^+[Q_v]] + \Pr[v \in N^+[Q_z]] \ge 1$ (and $= 2$ for a digon), contributing $\ge w_v w_z$.
3. **Non-adjacent pairs ($z \in M(v)$ with $w_v, w_z > 0$):** Here $M_v \ge w_z > 0$, so $Q_v = \{v, U_v\}$. Because $\overline{D^*}$ is triangle-free, $M(v)$ induces a **semicomplete** subdigraph of $D^*$. Therefore
   $$\sum_{z \in M(v)} w_z \Pr[z \in N^+[Q_v]] \;\ge\; \frac{1}{M_v} \sum_{u \in M(v)} w_u \, w(N^+_{M(v)}[u]) \;\ge\; \frac{1}{M_v} \cdot \frac{M_v^2 + \sum_{u \in M(v)} w_u^2}{2} \;\ge\; \frac{M_v}{2}.$$
   Summing over all $v \in V$ gives $\sum_{v \in V} w_v \sum_{z \in M(v)} w_z \Pr[z \in N^+[Q_v]] \ge \frac{1}{2} \sum_{v \in V} w_v M_v = \sum_{\{v, z\} \in E(\overline{D^*})} w_v w_z$.

Combining (1)–(3), every unordered pair $\{v, z\} \in \binom{V}{2}$ contributes $\ge w_v w_z$, and every diagonal contributes $w_v^2$, so
$$W \cdot \mathbb{E}[w(N^+[Q])] \;\ge\; \sum_{v \in V} w_v^2 + \sum_{\{v, z\} \in \binom{V}{2}} w_v w_z \;=\; \frac{W^2 + \sum_{v \in V} w_v^2}{2}. \qquad \square$$

#### Corollary 2.2 (Unconditional Plain WLQK $\ge \frac{1}{2}$ & `Sim(D^*)` Closure for One-Step $\alpha(D^*) \le 2$)
For every digraph $D^*$ satisfying the hypotheses of Theorem 2.1 (including all one-step $k_u \in \{2, 3\}$ digraphs, all $k_u \ge 1$ with $D^*[T]$ semicomplete and $M(u) \neq \emptyset$, and arbitrary $\Delta(\overline{D^*})$):
1. **Plain WLQK $\ge \frac{1}{2}$** holds unconditionally with strict margin $\ge \frac{1}{2} + \frac{1}{2n}$ via $\mathcal{Q}_{\mathrm{aug}}(D^*)$ (beating `W96_LP_CE`, `W55_non2vec`, `W30_noncop`, `W26_noncop`).
2. **`Sim(D^*)`** holds unconditionally for all $n \ge 4$: by von Neumann minimax, there exists $\mu \in \Delta(\mathcal{Q}_{\mathrm{aug}}(D^*))$ with $\forall v \in V,\; \Pr[v \in N^+[Q]] \ge \frac{1}{2} + \frac{1}{2n} > \frac{1}{2}$ and $\mathbb{E}[|Q|] \le 2 \le \frac{n}{2}$.

---

## (B) EXACT FINITE CERTIFICATES

1. **`D12` (Theorem 2.3 — Exact Obstruction to Unnormalized 1-QK + 2-QK Cones; Suite 5):**
   - 12-vertex strictly oriented digraph with $X = \{0,1,2\}$ (3-cycle), $Y = \{3,4,5\}$ (3-cycle), non-edges $X \times Y$ ($K_{3,3}$, so $\Delta(\overline{D_{12}}) = 3, \alpha(D_{12}) = 2$), $Z = \{6,7,8\}$ (3-cycle) beating all of $X \cup Y$, and auxiliary 3-cycle $\{9, 10, 11\}$ ($9 \to 10 \to 11 \to 9$) with $X \to 9 \to Y \cup Z$, $Y \to 10 \to X \cup Z$, $X \cup Y \to 11 \to Z$ (making $S_{\mathrm{ok}} = V(D_{12})$, $T = \emptyset$).
   - At $w = (1^9, 0^3)$ ($W = 9$): unnormalized $\lambda_1 = \sum_x w_x \mathbf{1}_{\{x\}}$ gives exact coverage $\frac{4}{9} < \frac{1}{2}$, and unnormalized $\lambda_2 = \sum_{\{x, y\} \in E} w_x w_y \mathbf{1}_{\{x, y\}}$ ALSO gives exact coverage $\frac{4}{9} < \frac{1}{2}$, refuting the entire unnormalized cone $\{a \lambda_1 + b \lambda_2 : a, b \ge 0\}$.
   - By contrast, our normalized $\lambda^*(w)$ achieves exact coverage $\frac{16}{27} > \frac{5}{9} > \frac{1}{2}$, proving that $1/M_v$ normalization is the exact structural key.
2. **`G_guard_allH(3, 3, 4)` (Target 1 Separation Certificate; Suite 3):**
   - 81-vertex strictly oriented sink-free digraph ($\Delta^+ = 7, \Delta^- = 23$, 0 digons, 0 transitive-out arcs) with 3 layers of 3 hubs, 12 pure leaves, and 12 cyclic guards.
   - Simultaneously satisfies **Clean-Source Domination Exclusion** (`0/81` violations) AND **Weak Theorem 2.1 / Theorem U+** ($\min_v (|S_v| - d^+(v)) = +5 \ge 2$), yet fails full **Theorem 2.1+** at hubs (`margin = -9`) because private guards outside $H_{c+1}$ make pure leaves non-isolated in $H_0(h)$.
3. **`C5_2_hub_4leaves_prev` (Target 1 Odd $\Delta^- = 6$ Certificate; Suite 3):**
   - 25-vertex odd oriented sink-free digraph ($\Delta^- = \Delta^+ = 6$) achieving exact `0` on the $V_0/V_1$ discharging relaxation (reflecting the net `+1` per leaf shift at odd $\Delta^- = 6$ vs net `0` at $\Delta^- \le 5 + e$), yet killed at all 20/20 leaves by the Clean-Source Sibling-Leaf Lemma.

---

## (C) EMPIRICAL SEARCH EVIDENCE (NOT PROOF)

1. **Target 1 Key Question A (Simultaneous Theorem 2.1+ & Clean-Source Domination Exclusion on Oriented SF Digraphs) — OPEN:**
   - Unseeded C++17 SA (`probe_t1_sa.cpp`, $n \in \{25, 31, 37, 45, 51\}$, plus $\Delta^+ \le 6$ and $\Delta^- \le 6$): 0 witnesses (best `t21` deficit 58–181).
   - Seeded SA (`probe_t1_seeded_sa.cpp`) and exact greedy hill-climbing (`probe_t1_dom_fix.cpp`, `probe_t1_dom_fix2.cpp`) from `G(3,3,4)`, `G(3,4,4)`, `G(3,5,3)`, `G(3,3,6)`: inter-layer leaf-to-leaf arcs reduced `dom` from `48 -> 40` on `G(3,4,4)` and `45 -> 37` on `G(3,5,3)` while keeping `sf=0, tr=0, t21=0`, then stalled completely once hub Theorem 2.1+ slack was exhausted.
   - Parametric families `G_hop2`, `G_2ring`, `G_circ`, `G_guard_allH`: 0 simultaneous witnesses.
   - Full closure of odd oriented SF $\Delta^-(D) \le 6$ and general oriented SF $\Delta^+(D) \le 6$ remains **OPEN**.
2. **Target 2 Non-Semicomplete $D^*[T]$ Frontier — OPEN (0 Counterexamples Found):**
   - C++17 SA (`probe_t2_sa.cpp`, `probe_t2_deep.cpp`) over general $\alpha(D^*) \le 2$ digraphs ($n \in \{8, 10, 12, 16, 20, 26, 30\}$, both $\Delta(\overline{D^*}) \le 3$ and unbounded, including graphs where (H1) or (H2) fails): **0** counterexamples to Full Plain WLQK $\ge 1/2$ (`min_lp_Qaug = 0.6033` for $\Delta \le 3$, `0.5707` unbounded), whereas restricting to `Q_Tonly` (omitting $S_{\mathrm{ok}} \times S_{\mathrm{ok}}$ 2-QKs) drops below $1/2$ (`0.4579` at $n = 18$, `0.4762` at $n = 26$).
   - `probe_t2_max_or_edge.cpp` and `probe_t2_adv_m1_eavg.py` (C5-blowups, Petersen, Grötzsch, $K_{4,4}, K_{5,5}, 2 \times K_{3,3}, K_{3,3}+3$): 0 violations of $\max(M_1, E_{\mathrm{avg}}) \ge \frac{1}{2}$ (min `0.5625`).
