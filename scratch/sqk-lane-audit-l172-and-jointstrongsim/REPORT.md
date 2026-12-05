# SQK Lane 176: Independent Audit of Lane 172 & The $\mathrm{JointStrongSim}$ Universal Bridge

All work in this report lives strictly under `scratch/sqk-lane-audit-l172-and-jointstrongsim/` (zero tracked repository or Lean files modified). Every poset count, discharging check, LP/Farkas certificate, and constructive lift is verified with exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (all 3 suites pass, exit code 0).

---

## 1. Target 1 — Independent Audit of Lane 172 (`sc_e391f1e4003d65585a31565c9d0659e017ad8f5c8a34ad73e6ce1dbdaf78ba95`)

**Overall Verdict:** Lane 172's main theorems (**Repaired Lemmas B3, B4, B5**, **Repaired Theorem B** sealing 100% of even-order oriented $\Delta^- \le 8$ digraphs with zero sink-free assumption, and the sharp discharging walls for even $\Delta^- = 9$ and odd SF $\Delta^- \le 7$) are **100% mathematically airtight**, with **one minor harmless counting catch** in Lemma B5 (exact brute-force count of size-6 antichains at `max_u <= 1` in $\mathcal{P}_{\neq\{u\}}(3,0)$ is **`46`**, not `49`, which does not affect the repair since Hit-Cap forces `max_u == 0`).

### 1.1 Posets & Repaired Lemmas B2, B3, B4, B5 (Even-Order Oriented Min-CE)
For an even-order ($n = 2m$) oriented hereditary SQK min-CE $D$, deleting any sink yields an odd-order ($2m-1$) proper source-free subdigraph with QK of size $\le m - 1$, lifting to size $\le m$, so $Z(D) = \emptyset$ automatically. By Lemma B1 (Even-$n$ Dominated-Twin Exclusion), no $s_1 \neq s_2$ satisfy $N^-(s_1) \supseteq N^-(s_2)$ and $N^+(s_1) \subseteq N^+(s_2)$. Thus for any vertex $u$ with $d = d^+(u)$, $W = N^+(u)$, and $R = N^+_{H_0}(S_u)$ ($r = |R|$), the pairs $(N^-(s), N^+(s))$ for $s \in S_u$ form an **antichain** in $\mathcal{P}(d, r)$ ordered by $(A_1, B_1) \preceq (A_2, B_2) \iff A_1 \subseteq A_2 \land B_1 \supseteq B_2$, while $S_u$-peeling requires $|S_u| \ge d + r + 3$.

Exact Dilworth verification across all 11 $(d, r)$ pairs (plus $d=2, r=0$ without forbidding $B = \{u\}$):

| $(d, r)$ | Forbid $B = \{u\}$ | $\|\mathcal{P}\|$ | $\max\text{AC}$ | Req $d+r+3$ | Verdict |
|---:|:---:|---:|---:|---:|:---|
| $(1, 0)$ | No | 1 | 1 | 4 | Impossible (B2/B3) |
| $(1, 1)$ | No | 3 | 2 | 5 | Impossible (B3) |
| $(1, 2)$ | No | 7 | 3 | 6 | Impossible (B3) |
| $(1, 3)$ | No | 15 | 6 | 7 | Impossible (Sharpened B3: $\binom{4}{2} = 6 < 7$) |
| $(1, 4)$ | No | 31 | 10 | 8 | Possible ($\|S_u\| \ge 8, \Delta_\beta \ge 3$) |
| $(2, 0)$ | No | 7 | 4 | 5 | Impossible (B2: $4 < 5$) |
| $(2, 0)$ | Yes | 4 | 2 | 5 | Impossible |
| $(2, 1)$ | Yes | 14 | 6 | 6 | Tight (Repaired B4) |
| $(2, 2)$ | Yes | 34 | 13 | 7 | Possible ($\|S_u\| \ge 7, \Delta_\beta \ge 1$) |
| $(3, 0)$ | Yes | 24 | 9 | 6 | Tight on $W_1 \cap V_0$ (Repaired B5) |
| $(3, 1)$ | Yes | 62 | 21 | 7 | Possible |
| $(4, 0)$ | Yes | 100 | 30 | 7 | Possible |

- **Sharpened Lemma B3:** $\binom{4}{2} = 6 < 7$ eliminates $r = 3$, forcing $r \ge 4$, $|S_u| \ge 8$, and $\Delta_\beta(u) \ge 3$ for every $d^+(u) = 1$ vertex. Since $N^+(s) = \{u\} \implies S_s \subseteq N^+(u)$, Corollary B3 forbids any $d^+=1$ vertex from pointing to any $d^+ \le 7$ vertex, justifying $B \neq \{u\}$ in $\mathcal{P}_{\neq\{u\}}(d, r)$ for $d \le 7$. **Confirmed airtight.**
- **Repaired Lemma B4 ($d^+(u) = 2, d^-(u) \le 4$):** Exact brute-force over all $\binom{14}{6} = 3{,}003$ 6-subsets of $\mathcal{P}_{\neq\{u\}}(2, 1)$ confirms a **unique** size-6 antichain, which has `u_cnt = 4` (hence `0` size-6 antichains for $d^-(u) \le 3$). For $d^-(u) = 4$, selecting $q^* = (\{w_1\}, \{w_2, r_1\})$ into $Q_1$ covers $R = \{r_1\}$ while placing all 4 in-neighbors of $u$ in $S_{\mathrm{rem}}$, so $Q' \cup \{q^*, u\}$ is a QK of size $\le m - 3 < m$, violating 1-Seed Hit-Capability. Hence $r \ge 2$, $|S_u| \ge 7$, $\Delta_\beta(u) \ge 1$. **Confirmed airtight.**
- **Repaired Lemma B5 ($u \in W_1 \cap V_0, d^+(u) = 3$):** Exact brute-force over all $\binom{24}{6} = 134{,}596$ 6-subsets of $\mathcal{P}_{\neq\{u\}}(3, 0)$ finds **`46`** size-6 antichains with `max_u <= 1` (`1` with `u_cnt == 0` and `45` with `u_cnt == 1`) — a minor harmless catch vs. Lane 172's reported `49`. On $W_1 \cap V_0$, $d^-(u) = 1$ and 1-Seed Hit-Capability force `max_u == 0`, leaving the **unique** size-6 antichain $\{(\{w_i\}, \{w_j\}) : i \neq j\}$. For each $w_j$, any $x$ with $w_j \in S_x$ must point to both $s_{i_1 j}$ and $s_{i_2 j}$ whose unique in-neighbors are $w_{i_1} \neq w_{i_2}$, impossible; hence $\alpha(w_j) = 0$. Moreover, $w_j$ has $\ge 2$ non-sending $d^+=1$ in-neighbors $s_{ij}$, so on $\Delta^- \le 8$, sending $+4/3$ per out-arc from $u$ gives $c_1^*(w_j) \le -d^-(w_j) - 3 + \frac{4}{3}(d^-(w_j) - 2) = \frac{d^-(w_j) - 17}{3} \le -3 < 0$. **Confirmed airtight.**

### 1.2 Repaired Theorem B & Sharp Discharging Walls
- **Repaired Theorem B (Even-order oriented $\Delta^- \le 8$, zero SF assumption):** Starting from the zero-sum charge $c_0^*(v) = \alpha(v) - d^-(v) - (3 + \mathbf{1}_{v \in V_1}) - \Delta_\beta(v)$ (using $\forall u \in N^-(v),\, d^-(u) \ge \alpha(v)$), single-step discharging ($W_1 \cap V_0, d^+=3$ B5-senders $\to 4/3$; other $W_1, W_2$ with $d^+ \ge 2$ and $W_3$ with $d^+ \ge 3 \to 1$; $W_4 \cap V_0 \to 1/2$) yields **`0` positive states** across all 468 canonical local states, with `max_W12_active_recv = -1 < 0` and `max_W34_sender = -1/2 < 0`. Thus if $c_1^* \equiv 0$, no vertex sends or receives charge, leaving only non-sending zero states — every one of which satisfies $d^-(v) \le 5$ and $\alpha(v) = 8$, contradicting $d^-(u) \ge \alpha(v) = 8$ for $u \in N^-(v)$. **Confirmed 100% airtight.**
- **Even $\Delta^- = 9$ Sharp Discharging Wall:** At optimal receiver-safe rates $r = (11/9, 10/9, 1, 2/3, 1/3)$, exactly `6` residual sender states survive. A degree-balanced fractional charge model with $L_1$ ($3b$ vertices, $W_2 \cap V_0, d^-=2, d^+=3, \alpha=9, c_0=+4$) and $L_2$ ($b$ vertices, $W_9 \cap V_0, d^-=9, d^+=6, \alpha=2, c_0=-10$) achieves exact net charge $3b(+4) + b(-10) = \mathbf{+2b > 0}$. **Confirmed.**
- **Odd SF $\Delta^- \le 7$ Frontier:** With $W_1, W_2 \to 1$ and $W_3 \to 2/3$ (receiver-safe at $\alpha = 3, W_3 \cap V_0$: $-2 + 3(2/3) = 0$), baseline leaves `11` residual sender states. Adding unconditional $W_4 \cap V_0 \to 1/2$ plus $+1/2$ forwarding from $W_1(\alpha=3), W_2(\alpha=4), W_3(\alpha=4) \cap V_0$ cuts `11 -> 10` (killing $W_4 \cap V_0$); applying the generalized $\alpha \ge 2$ $L_1^*$ Kill Shot ($\Delta_\beta \ge 1$ on $W_2, W_3 \cap V_1, d^+=1$) cuts `10 -> 8`. The closed 3-layer degree-balanced fractional wall $L_1(7b, c_0=+3) \to L_2(b, c_0=-9) \to L_3(7b/5, c_0=-3) \to L_1$ achieves exact net charge $21b - 9b - \frac{21}{5}b = \mathbf{+\frac{39}{5}b > 0}$. **Confirmed.**

---

## 2. Target 2 — The $\mathrm{JointStrongSim}$ Universal Bridge

**Definition.** A finite loopless source-free digraph $D = (V, A)$ satisfies **$\mathrm{JointStrongSim}(D)$** if there exists a single distribution $\mu \in \Delta(\mathcal{QK}(D))$ such that simultaneously for every $v \in V$:
$$\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge \frac{1}{2}.$$
It satisfies **$\mathrm{JointSim}(D)$** if $\mathbb{E}_\mu[|Q|] \le |V|/2$ and $\Pr_\mu[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$. Clearly $\mathrm{Strong}\ P(D) \implies \mathrm{JointStrongSim}(D) \implies \mathrm{JointSim}(D) \implies \mathrm{Full\ Integral\ SQK}(D)$, and $\mathrm{JointStrongSim}(D)$ simultaneously implies $\mathrm{WSQK}(D)$ and $\mathrm{Plain\ WLQK}(D) \ge 1/2$.

### 2.1 Theorem 2.1 — Universal Sink-Deletion Preservation (Catch & Exact Randomized Repair)

**Catch on the Naive Deterministic Lift:** Given $\mu$ on $D - z$ and a sink $z$ of $D$, the deterministic lift $\Phi(Q) = Q$ if $z \in N^+_D(Q) \cup N^+_D(N^+_D(Q))$ else $Q \cup \{z\}$ preserves $\Pr[z \in Q'] \le 1/2$, **but fails** $\Pr[z \in N^+_D[Q']] \ge 1/2$ whenever $z$ is 2-reached without being 1-reached with probability $> 1/2$.
- **Exact 5-vertex counterexample (verified in `verify_all.py`):** Let $D - z$ be the 4-vertex oriented digraph on $\{0, 1, 2, 3\}$ with arcs $1 \to 0, 2 \to 0, 3 \to 0, 0 \to 1, 1 \to 2, 2 \to 3, 3 \to 1$, and $\mu = \frac{1}{3}(\delta_{\{1\}} + \delta_{\{2\}} + \delta_{\{3\}})$ (margin $1/6$). Attach sink $z = 4$ with the single arc $0 \to 4$. Every $Q \in \operatorname{supp}(\mu)$ 2-reaches $z$ via $q \to 0 \to z$ without 1-reaching $z$, so $\Phi(Q) = Q$ identically and $\Pr_{\Phi_*\mu}[z \in N^+_D[Q']] = 0 < 1/2$.

**Theorem 2.1 (Universal Sink-Deletion Preservation — Randomized $E_2$-Lift).** *Let $D$ be any finite loopless source-free digraph (arbitrary digons, other sinks, non-SC) and let $z$ be a sink of $D$. Then:*
$$\mathrm{JointStrongSim}(D - z) \implies \mathrm{JointStrongSim}(D), \qquad \mathrm{JointSim}(D - z) \implies \mathrm{JointSim}(D).$$

*Proof.* Since $d^+_D(z) = 0$, $D - z$ is source-free. Let $\mu \in \Delta(\mathcal{QK}(D - z))$ witness $\mathrm{JointStrongSim}(D - z)$. Partition $\mathcal{QK}(D - z)$ into three disjoint events:
- $E_1 = \{Q : z \in N^+_D(Q)\}$ (probability $q_1$),
- $E_2 = \{Q : z \in N^+_D(N^+_D(Q)) \setminus N^+_D(Q)\}$ (probability $q_2$),
- $E_3 = \mathcal{QK}(D - z) \setminus (E_1 \cup E_2)$ (probability $q_3 = 1 - q_1 - q_2$).

For every $Q \in E_2 \cup E_3$, $z \notin N^+_D(Q)$ and $d^+_D(z) = 0$, so $Q \cup \{z\}$ is independent and 2-reaches $D$; hence $Q \cup \{z\} \in \mathcal{QK}(D)$. On $E_2$, $Q$ itself also 2-reaches $z$, so **both** $Q$ and $Q \cup \{z\}$ lie in $\mathcal{QK}(D)$.

Since $D$ is source-free, $z$ has some in-neighbor $u \in V(D - z)$. Whenever $u \in N^+_{D-z}[Q]$, either $u \in Q$ ($Q \in E_1$) or $q \to u \to z$ ($Q \in E_1 \cup E_2$). Thus $q_1 + q_2 \ge \Pr_\mu[u \in N^+_{D-z}[Q]] \ge 1/2$, giving $q_3 \le 1/2$.

Define $\mu' \in \Delta(\mathcal{QK}(D))$ from $Q \sim \mu$ as follows:
- on $E_1$, output $Q' = Q$;
- on $E_3$, output $Q' = Q \cup \{z\}$;
- on $E_2$, output $Q' = Q \cup \{z\}$ with probability $\lambda = \min\!\left(1,\, \frac{1/2 - q_3}{q_2}\right)$ (or $0$ if $q_2 = 0$), and $Q' = Q$ with probability $1 - \lambda$.

Since $q_3 \le 1/2$, we have $\lambda \in [0, 1]$ and $q_3 + \lambda q_2 = \min(\frac{1}{2}, q_3 + q_2) = \min(\frac{1}{2}, 1 - q_1)$. Therefore:
1. For every $v \in V(D - z)$, since $N^+_D(z) = \emptyset$, $v \in Q' \iff v \in Q$ and $v \in N^+_D[Q'] \iff v \in N^+_{D-z}[Q]$, preserving both bounds identically.
2. For $z$:
   $$\Pr_{\mu'}[z \in Q'] = q_3 + \lambda q_2 = \min\!\left(\frac{1}{2},\, 1 - q_1\right) \le \frac{1}{2},$$
   $$\Pr_{\mu'}[z \in N^+_D[Q']] = q_1 + q_3 + \lambda q_2 = \min\!\left(q_1 + \frac{1}{2},\, 1\right) \ge \frac{1}{2}.$$
For $\mathrm{JointSim}$, the same construction gives $\mathbb{E}_{\mu'}[|Q'|] = \mathbb{E}_\mu[|Q|] + \Pr_{\mu'}[z \in Q'] \le \frac{|V|-1}{2} + \frac{1}{2} = \frac{|V|}{2}$. $\square$

**Corollary 2.2 (Iterative Sink-Free Core Reduction).** Iteratively deleting sinks from any finite loopless source-free digraph $D$ terminates at its unique nonempty sink-free source-free core $D^* = \mathrm{Core}(D)$. By induction on Theorem 2.1, $\mathrm{JointStrongSim}(D^*) \implies \mathrm{JointStrongSim}(D)$ (and $\mathrm{JointSim}(D^*) \implies \mathrm{JointSim}(D)$). Note that $\mathrm{JointStrongSim}$ is strictly weaker than Strong $P(D)$ (e.g., Paley $P_7$ has 0 Strong $P$ pairs yet satisfies $\mathrm{JointStrongSim}(P_7)$ with exact margin $1/14$).

### 2.2 Theorem 2.3 — Additional Exact Closure Properties & Theorem 2.4 — Minimax Dual
- **Disjoint Union:** $\mathrm{JointStrongSim}(D_1) \land \mathrm{JointStrongSim}(D_2) \implies \mathrm{JointStrongSim}(D_1 \sqcup D_2)$ via $\mu_1 \otimes \mu_2$.
- **Kernel-Bearing Lexicographic Products (including Independent-Set Blow-Ups):** If $H$ satisfies $\mathrm{JointStrongSim}(H)$ via $\mu_H$ and every $G_v$ ($v \in V(H)$) has an out-kernel $K_v$ ($N^+_{G_v}[K_v] = V(G_v)$ — e.g., empty/independent sets, acyclic digraphs, bipartite digraphs, even cycles), then $D = H[G_v]$ satisfies $\mathrm{JointStrongSim}(D)$ via $Q_H \mapsto \bigcup_{v \in Q_H} K_v$: for every $x \in V(G_v)$, $\Pr[x \in Q] \le \Pr[v \in Q_H] \le 1/2$ and $\Pr[x \in N^+_D[Q]] = \Pr[v \in N^+_H[Q_H]] \ge 1/2$.
- **Module Sink-SCC Composition:** If $C$ is a sink SCC of $D$ that is a module ($N^-_D(x) \setminus C = N^-_D(y) \setminus C =: S$ for all $x, y \in C$) and both $D - C$ and $D[C]$ satisfy $\mathrm{JointStrongSim}$, then $D$ satisfies $\mathrm{JointStrongSim}(D)$: given $Q_1 \sim \mu_{D-C}$, output $Q_1$ if $Q_1 \cap S \neq \emptyset$ (prob $q_1$) and $Q_1 \cup Q_2$ ($Q_2 \sim \mu_C$ independent) otherwise, giving $\Pr[x \in Q] = (1 - q_1)\Pr_{\mu_C}[x \in Q_2] \le 1/2$ and $\Pr[x \in N^+_D[Q]] \ge q_1 + \frac{1}{2}(1 - q_1) = \frac{1 + q_1}{2} \ge 1/2$.
- **Scope Caveat (General Non-Module SCCs / Non-Kernel Lex Products):** Naive product lifts do not automatically close non-module 2-SCCs (where $C - N^+(Q_1)$ can acquire sources) or non-kernel $H[G_v]$ when $r_v + \frac{1}{2} p_v < 1/2$; however, empirically `3,300/3,300` random non-module 2-SCCs and $C_3[C_3]$ all satisfy $\mathrm{JointStrongSim}$ via non-product distributions.
- **Theorem 2.4 (Exact Minimax / Farkas LP Dual):** By Farkas' Lemma / Von Neumann minimax, $\mathrm{JointStrongSim}(D)$ holds if and only if
  $$\forall a, b \in \mathbb{R}_{\ge 0}^V,\quad \exists Q \in \mathcal{QK}(D):\quad b(N^+_D[Q]) - a(Q) \ge \frac{1}{2}\big(b(V) - a(V)\big).$$
  Setting $b = 0$ recovers $\mathrm{WSQK}(D)$; setting $a = 0$ recovers $\mathrm{Plain\ WLQK}(D) \ge 1/2$. For $\mathrm{JointSim}(D)$, $a$ is restricted to $\lambda \mathbf{1}$ ($\lambda \ge 0$).

### 2.3 Theorem 2.5 — Unconditional $\mathrm{JointStrongSim}$ for ALL Source-Free Semicomplete Digraphs (Arbitrary Digons!)
**Theorem 2.5.** *Every finite loopless source-free semicomplete digraph $D = (V, A)$ (arbitrary digons) satisfies $\mathrm{JointStrongSim}(D)$.*

*Proof.*
- **Case 1:** There exists $u_0 \in V$ with $N^+_D[u_0] = V$. Since $D$ is source-free, pick $v_0 \in N^-_D(u_0)$. Then $\{u_0\}$ and $\{v_0\}$ are both QKs ($v_0 \to u_0$ 2-reaches $V$), and $\mu = \frac{1}{2}\delta_{\{u_0\}} + \frac{1}{2}\delta_{\{v_0\}}$ satisfies $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+[Q]] \ge \mu(\{u_0\}) = 1/2$ for all $v \in V$.
- **Case 2:** No vertex satisfies $N^+_D[u] = V$. For any weight $w \in \mathbb{R}_{\ge 0}^V$, the lex-max vertex $u^*$ maximizing $(w(N^+_D[u]), |N^+_D[u]|)$ is a king (if $v$ is not 2-reached by $u^*$, semicompleteness forces $v \to N^+_D[u^*]$, strictly increasing $|N^+_D|$) and satisfies $w(N^+_D[u^*]) \ge w(V)/2$ (since $\sum_u w(u) w(N^+_D[u]) \ge \frac{1}{2} w(V)^2$). By minimax, there exists $\mu \in \Delta(K)$ over the set $K$ of kings of $D$ with $\Pr_{u \sim \mu}[v \in N^+_D[u]] \ge 1/2$ for all $v \in V$. For any $u \in K$, pick $w \in V \setminus N^+_D[u]$ (nonempty by Case 2); since every QK is a singleton, $u \in Q \implies w \notin N^+_D[Q]$, hence $\frac{1}{2} \le \Pr_\mu[w \in N^+_D[Q]] \le 1 - \mu(\{u\})$, giving $\mu(\{u\}) \le 1/2$. $\square$

### 2.4 Empirical Stress Test Results (`0` Counterexamples Across >113,000 Digraphs!)
| Test Suite | Scope | Tested | Counterexamples | Exact Min Margin |
|:---|:---|---:|---:|---:|
| Exhaustive $n = 3$ | All labeled source-free (digons + sinks) | 27 | **0** | `0` (exact `Fraction`) |
| Exhaustive $n = 4$ | All labeled source-free (digons + sinks) | 2,401 | **0** | `0` |
| C++17 SA (`sa_joint_strong_sim`) | Oriented & digon sink-free $n = 5 \dots 12$ (54,063 Simplex solves) | 105,599 | **0** | `0` |
| Adversarial 2-SCCs | Non-module $C_1 \to C_2$ ($n_1, n_2 \in \{3..7\}$) | 3,300 | **0** | `0` |
| Dense / Tournaments / Low-$\alpha$ | $n = 7 \dots 14$ | 2,280 | **0** | `0` |
| Classic Extremals (exact `Fraction`) | $C_3, C_5, P_7, C_7(1,2), C_{11}(1,2,4), F_{21}, C_3[C_3], P_7 \to C_3$ | 8 | **0** | `1/18` ($C_3[C_3]$) |

---

## 3. Target 3 — New Unconditional Sink-Bearing Closures

Combining **Theorem 2.1 / Corollary 2.2** with **Theorem 2.5**, **Lane 171 Theorem 3.C**, and **Vertex-Transitive Averaging** yields unconditional **$\mathrm{JointStrongSim}(D)$** — hence **WSQK$(D)$**, **Plain WLQK$(D) \ge 1/2$**, and **Full Integral SQK$(D)$** — for EVERY finite loopless source-free digraph $D$ (arbitrary digons, arbitrary number of sinks, arbitrary multi-layer sink DAGs!) whose sink-free core $D^* = \mathrm{Core}(D)$ belongs to any of:
1. **All Semicomplete Digraphs (arbitrary digons)** — vastly generalizing Lane 167 Thm 3.3 (which only handled Semicomplete + 3 Sinks) to **Semicomplete + Arbitrary Multi-Layer Sink DAGs**.
2. **All 2-OKP, 2-Acyclic, $\Delta^- \le 2$, and $\Delta^+ \le 2$ Digraphs** (via Strong $P(D^*) \implies \mathrm{JointStrongSim}(D^*)$), including $D_{\mathrm{sink}}(F_{21}, L)$ for all $L \ge 1$ ($F_{21}$ certified with exact margin $3/14$).
3. **All Vertex-Transitive Digraphs admitting a QK $Q$ with $|Q| \le |V|/2$ and $|N^+[Q]| \ge |V|/2$** — including $C_{11}(1,2,4)$ (exact margin $19/66$, sealing $D_{\mathrm{sink}}(C_{11}(1,2,4), L)$ for all $L \ge 1$) and every 3-regular oriented circulant verified for $n = 7 \dots 13$.
4. **All $n \le 4$ Source-Free Cores** (exhaustive `27/27` and `2,401/2,401` + arbitrary sink DAGs).
5. **Arbitrary Disjoint Unions, Kernel-Bearing Lexicographic Products, and Module Sink-SCC Compositions** of any of the above.

---

## 4. Files Produced
- `scratch/sqk-lane-audit-l172-and-jointstrongsim/REPORT.md` (this report)
- `scratch/sqk-lane-audit-l172-and-jointstrongsim/verify_all.py` (3 exact integer/`Fraction` verification suites, exit code 0)
- `scratch/sqk-lane-audit-l172-and-jointstrongsim/sa_joint_strong_sim.cpp` (C++17 SA + Simplex search, 105,599 evals, 0 counterexamples)
- `scratch/sqk-lane-audit-l172-and-jointstrongsim/sa_joint_hard.cpp` (C++17 exhaustive $n=3,4$, 2-SCC, and dense/tournament search, 0 counterexamples)
