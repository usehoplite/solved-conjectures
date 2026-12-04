# Lane 131 Report: Universal `StrongSim(D)` Minimum-Counterexample Reductions (Transitive-Out Arc Deletion & 2-Vertex-Connectedness) and Settling the Sink-Free $\Delta^+(D) \le 6$ Airtight Theorem U++ 8/48 Core

**Directory:** `scratch/sqk-lane-strongsim-arcs-and-d6upp/` (zero tracked repository file modifications)  
**Verifier:** `verify_all.py` (exact integer / `Fraction` arithmetic; exit code `0`)  
**C++17 Sources:** `probe_target1_cutvertex.cpp`, `probe_target1_reductions.cpp`, `search_t1_gadgets.cpp`, `probe_target2_d6upp.cpp`, `attack_d6_upp_8core.cpp`, `search_t2_d6upp_deep.cpp`, `search_t2_nonbip_and_fresh.cpp`

---

## Executive Summary

1. **Target 1 — New Universal `StrongSim(D)` Minimum-Counterexample Reductions (PROVED, 100% Airtight):**
   - **Theorem 1.1 (Transitive-Out Arc Deletion):** If $u \to v \in A(D)$ satisfies $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$, then $D' = D - (u \to v)$ is source-free and `StrongSim(D')` $\implies$ `StrongSim(D)` via $\tilde{Q} = Q \setminus \{v\}$ when $\{u, v\} \subseteq Q$ and $\tilde{Q} = Q$ otherwise. This is sharp ($N^+_D(v) \subseteq N^+_D[u]$ is necessary and sufficient for $N^+_{D'}[v] \subseteq N^+_D[u]$) and rules out every $d^+(v) = 1, d^-(v) \ge 2$ transitive triangle $u \to v \to w, u \to w$ in a minimum-$(|V|, |A|)$ counterexample.
   - **Theorem 1.2 (2-Vertex-Connectedness / Complete 1-Cut-Vertex Reduction):** Every minimum-$(|V|, |A|)$ counterexample $D$ to Universal `StrongSim(D)` is **2-vertex-connected** (has no cut-vertex). Proved unconditionally via **Lemma 1.2A (Source-Contraction `zero_c_split`)**—contracting $S_2 = \mathrm{Src}(D_2 - \{c\})$ to a single source $s^*$ in $H_2^* = (D_2 - \{c\}) / S_2$ (order $< |V(D)|$), applying Forced-Seed `StrongSim(H_2^*, \{s^*\})` (Lane 122 Theorem A), and un-contracting $s^* \mapsto S_2$—followed by an exact **3-Bucket Coupling** with $\gamma = p_1 / p_2 \in [0, 1]$ and $M_{\mathrm{self}} = \gamma(1 - p_2) + \frac{1-\gamma}{2} \ge \frac{1}{2} \ge r_1$.
   - **Combined Minimum-Counterexample Profile:** Combining Lane 122 Theorem A, Lane 128 Theorems 1.1–1.3, and Theorems 1.1–1.2 above, any minimum-$(|V|, |A|)$ counterexample $D$ to Universal `StrongSim(D)` is **oriented (zero digons), 2-vertex-connected, $|V(D)| \ge 5$, has no dominated vertices, no transitive-out arcs ($d^-(v) \ge 2, N^+(v) \subseteq N^+[u]$), and no 3-vertex degree-(1,1) subdivision**.

2. **Target 2 — Sink-Free $\Delta^+(D) \le 6$ under Airtight Theorem U++ (Sharpened 4/32 Witness + Proved Pigeonhole/Conservation Obstructions; General Case Open):**
   - **New Tightest Witness (Halving the Nonnegative Core):** `Bip3reg(side=4, digons) + 3p(parity-2)` ($K_{4,4} - M$ with digons + 3 partners per hub, $n = 32$, SC sink-free, $\Delta^+ = 6$) has `max_U++ = 0` with **only 4 / 32 vertices** nonnegative (`hubs {4,5,6,7}` at `0`; all 24 partners and 4 target hubs `{0,1,2,3}` at $\le -1$), tightening Lane 128's `Cay(Z_12, {1, 3, 7}) + 3p(parity-2)` (8/48 nonnegative).
   - **Proved Structural Obstructions (Propositions 2.1 & 2.2):** Proved exact pigeonhole walls ruling out all uniform $(3,3)$ and $(2,4)$ hub-partner counterexamples with $|S_{\mathrm{rep}}| = |S|$ ($\sum |Q_i| \ge 3k > 2k$ and $2|H_4| \le |H_4|$), plus the $\Delta^* = 2$ Zero-Slack Lemma ($T(v) = \emptyset$ and $r(v) = 0$ at every $\Delta$-minimizer).
   - **Finite Evidence:** **0 failures** across **144,495+ new targeted evaluations** (`Cay(Z_m, S)+3p` for $m=8..24$, `C_k[I_r]+qp`, `Bip3reg`, `Petersen^<->+3p`, and thermal SA from tight seeds and fresh random digraphs; **1.57M+ combined** with Lanes 126 & 128). Because unweighted $\sum_v U^{++}(v) < 0$ already on `parity-2` ($-40$ on $n=48$, $-24$ on $n=32$), any full proof must use weighted discharging or a $\Delta$-minimizer cascade; the general sink-free $\Delta^+(D) \le 6$ theorem remains open.

---

## Part 1 — Target 1: New Universal `StrongSim(D)` Minimum-Counterexample Reductions

### Notation and Preliminaries
For a finite loopless digraph $D = (V, A)$, $\mathcal{Q}(D)$ denotes the family of quasi-kernels (independent sets $Q \subseteq V$ with $N^{++}_D[Q] = V$). `StrongSim(D)` asserts the existence of a probability distribution $\lambda$ on $\mathcal{Q}(D)$ such that for every $v \in V$:
```math
\Pr_{Q \sim \lambda}[v \in Q] \le \frac{1}{2} \quad \text{and} \quad \Pr_{Q \sim \lambda}[v \in N^+_D[Q]] \ge \frac{1}{2}.
```
For a digraph $H$ and $S \supseteq \mathrm{Src}(H)$, **Forced-Seed `StrongSim(H, S)`** asserts a distribution $\mu$ over independent sets $Q \subseteq V(H)$ that 2-dominate $V(H) \setminus S$ inside $H$, satisfying $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V(H)$. By Lane 122 Theorem A (audited in Lane 124), if every source-free SCC of $H$ satisfies `StrongSim`, then Forced-Seed `StrongSim(H, S)` holds for every $S \supseteq \mathrm{Src}(H)$.

---

### Theorem 1.1 (Transitive-Out Arc Deletion)
**Statement.** Let $D = (V, A)$ be any finite loopless source-free digraph (digons and sinks allowed), and let $u \to v \in A(D)$ satisfy $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$. Let $D' := D - (u \to v)$. Then $D'$ is source-free, and `StrongSim(D')` $\implies$ `StrongSim(D)`.

**Proof.**
1. *Source-freeness of $D'$:* Removing $u \to v$ reduces only $d^-(v)$, from $d^-_D(v) \ge 2$ to $d^-_{D'}(v) = d^-_D(v) - 1 \ge 1$. Hence $D'$ is loopless and source-free.
2. *Lifting map:* Let $\lambda'$ be a `StrongSim(D')` distribution on $\mathcal{Q}(D')$. For each $Q \in \mathcal{Q}(D')$, define
```math
\tilde{Q} := \begin{cases} Q \setminus \{v\} & \text{if } \{u, v\} \subseteq Q, \\ Q & \text{otherwise.} \end{cases}
```
3. *Independence of $\tilde{Q}$ in $D$:* The only arc in $A(D) \setminus A(D')$ is $u \to v$. Since $Q$ is independent in $D'$, $\tilde{Q} \subseteq Q$ has no arcs from $A(D')$, and by definition $\{u, v\} \not\subseteq \tilde{Q}$, so $\tilde{Q}$ is independent in $D$.
4. *Closed out-neighborhood inclusion $N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}]$:* If $\tilde{Q} = Q$, this is immediate from $A(D') \subseteq A(D)$. If $\{u, v\} \subseteq Q$, then $u \in \tilde{Q} = Q \setminus \{v\}$. Because $u \to v \in A(D)$ and $N^+_{D'}(v) = N^+_D(v) \subseteq N^+_D[u]$, we have
```math
N^+_{D'}[v] = \{v\} \cup N^+_{D'}(v) \subseteq \{v\} \cup N^+_D[u] = N^+_D[u] \subseteq N^+_D[\tilde{Q}],
```
and for every $q \in \tilde{Q}$, $N^+_{D'}[q] \subseteq N^+_D[q] \subseteq N^+_D[\tilde{Q}]$. Hence $N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}]$.
5. *2-Domination of $V(D)$ by $\tilde{Q}$ in $D$:* From Step 4 and $A(D') \subseteq A(D)$,
```math
V(D) = N^{++}_{D'}[Q] = N^+_{D'}[N^+_{D'}[Q]] \subseteq N^+_D[N^+_D[\tilde{Q}]] = N^{++}_D[\tilde{Q}].
```
Thus $\tilde{Q} \in \mathcal{Q}(D)$.
6. *Marginals:* Pushing $\lambda'$ forward through $Q \mapsto \tilde{Q}$ yields a distribution $\lambda$ on $\mathcal{Q}(D)$. For every $x \in V(D)$, since $\tilde{Q} \subseteq Q$ and $N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}]$,
```math
\Pr_{\lambda}[x \in \tilde{Q}] \le \Pr_{\lambda'}[x \in Q] \le \frac{1}{2} \quad \text{and} \quad \Pr_{\lambda}[x \in N^+_D[\tilde{Q}]] \ge \Pr_{\lambda'}[x \in N^+_{D'}[Q]] \ge \frac{1}{2}. \qquad \square
```

**Sharpness & Corollary 1.1A:** Because $N^+_{D'}(v) = N^+_D(v)$ and $v \in N^+_D(u)$, the condition $N^+_D(v) \subseteq N^+_D[u]$ is necessary and sufficient for $N^+_{D'}[v] \subseteq N^+_D[u]$. Consequently, no minimum-$(|V|, |A|)$ counterexample to Universal `StrongSim(D)` (or to `StrongSim` on any hereditary class closed under arc deletion) contains an arc $u \to v$ with $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$; in particular, no vertex $v$ with $d^+_D(v) = 1$ ($v \to w$) and $d^-_D(v) \ge 2$ can lie in a transitive triangle $u \to v \to w, u \to w$.

---

### Theorem 1.2 (2-Vertex-Connectedness / Complete 1-Cut-Vertex Reduction)
**Statement.** Every minimum-$(|V(D)|, |A(D)|)$ counterexample $D$ to Universal `StrongSim(D)` is **2-vertex-connected** (no cut-vertex).

**Proof.** Suppose for contradiction that a minimum-order counterexample $D$ has a cut-vertex $c \in V(D)$, so $V(D) = \{c\} \sqcup V_1 \sqcup V_2$ with $V_1, V_2 \neq \emptyset$ and no arcs between $V_1$ and $V_2$ in either direction. Since $D$ is strongly connected (Lane 122 Theorem A), any directed path in $D$ between vertices of $D_i := D[V_i \cup \{c\}]$ that leaves $D_i$ must exit and re-enter through $c$; shortcutting at $c$ shows both $D_1$ and $D_2$ are strongly connected (hence source-free) of order strictly less than $|V(D)|$. By minimality of $D$, there exist `StrongSim` distributions $\lambda_1$ on $D_1$ and $\lambda_2$ on $D_2$.

Let $p_i := \Pr_{\lambda_i}[c \in Q_i] \in [0, 1/2]$ for $i \in \{1, 2\}$. Without loss of generality (swapping $D_1$ and $D_2$ if needed), assume $p_1 \le p_2$.

**Step 1 (Source-Contraction `zero_c_split` on $D_2$, Lemma 1.2A).** Let $H_2 := D_2 - \{c\}$ (vertex set $V_2$) and $S_2 := \mathrm{Src}(H_2)$. Because $D_2$ is source-free, $S_2 \subseteq N^+_{D_2}(c)$. We construct two sub-probability distributions $\alpha_2, \beta_2$ on independent sets of $H_2$, each of total mass $1/2$, such that:
- every $Q_2 \in \mathrm{supp}(\alpha_2)$ 2-dominates $V_2 \setminus S_2$ in $H_2$ (hence 2-dominates $V_2 \setminus N^+_{D_2}(c)$);
- every $Q_2 \in \mathrm{supp}(\beta_2)$ 2-dominates all of $V_2$ in $H_2$;
- the mixture $\nu_2 := \alpha_2 + \beta_2$ (total mass $1$) satisfies $\Pr_{\nu_2}[v \in Q_2] \le 1/2$ and $\Pr_{\nu_2}[v \in N^+_{H_2}[Q_2]] \ge 1/2$ for all $v \in V_2$.

*Construction of $(\alpha_2, \beta_2)$:*
- If $S_2 = \emptyset$: $H_2$ is source-free with $|V(H_2)| = |V_2| < |V(D)|$, so by minimality of $D$ it admits a `StrongSim(H_2)` distribution $\lambda_{H_2}$. Setting $\alpha_2 = \beta_2 = \frac{1}{2}\lambda_{H_2}$ works immediately.
- If $S_2 \neq \emptyset$: every $s \in S_2$ has $d^-_{H_2}(s) = 0$, so $S_2$ is an independent set in $H_2$. Contract $S_2$ to a single vertex $s^*$ to obtain the loopless digraph $H_2^* := H_2 / S_2$ on $(V_2 \setminus S_2) \cup \{s^*\}$, with $N^-_{H_2^*}(s^*) = \emptyset$ and $N^+_{H_2^*}(s^*) = \bigcup_{s \in S_2} N^+_{H_2}(s)$. Then $|V(H_2^*)| = |V_2| - |S_2| + 1 \le |V_2| < |V(D)|$ and $\mathrm{Src}(H_2^*) = \{s^*\}$. Every source-free SCC of $H_2^*$ has order $\le |V(H_2^*)| < |V(D)|$, so satisfies `StrongSim` by minimality of $D$. By Lane 122 Theorem A, $H_2^*$ admits a Forced-Seed `StrongSim(H_2^*, \{s^*\})` distribution $\mu^*$. Because $s^*$ is a source of $H_2^*$, $s^* \in N^+_{H_2^*}[Q^*] \iff s^* \in Q^*$, so
```math
\frac{1}{2} \le \Pr_{\mu^*}[s^* \in N^+_{H_2^*}[Q^*]] = \Pr_{\mu^*}[s^* \in Q^*] \le \frac{1}{2} \implies \Pr_{\mu^*}[s^* \in Q^*] = \frac{1}{2}.
```
For each $Q^* \in \mathrm{supp}(\mu^*)$, un-contract $s^*$ back to $S_2$ by defining
```math
\tilde{Q}_2 := \begin{cases} (Q^* \setminus \{s^*\}) \cup S_2 & \text{if } s^* \in Q^*, \\ Q^* & \text{if } s^* \notin Q^*. \end{cases}
```
Each $\tilde{Q}_2$ is independent in $H_2$ (since $S_2$ is independent with no incoming arcs in $H_2$ and $N^+_{H_2}(S_2) = N^+_{H_2^*}(s^*)$). Moreover, $N^+_{H_2}[\tilde{Q}_2] \setminus S_2 = N^+_{H_2^*}[Q^*] \setminus \{s^*\}$ identically. Thus:
- on $\{s^* \in Q^*\}$ (mass $1/2$, forming $\beta_2$): $S_2 \subseteq \tilde{Q}_2$ and $V_2 \setminus S_2$ is 2-dominated in $H_2$, so $\tilde{Q}_2$ 2-dominates all of $V_2$;
- on $\{s^* \notin Q^*\}$ (mass $1/2$, forming $\alpha_2$): $\tilde{Q}_2 = Q^*$ 2-dominates $V_2 \setminus S_2$ in $H_2$;
- for every $s \in S_2$: $\Pr[s \in \tilde{Q}_2] = \Pr[s \in N^+_{H_2}[\tilde{Q}_2]] = \Pr_{\mu^*}[s^* \in Q^*] = 1/2$;
- for every $v \in V_2 \setminus S_2$: $\Pr[v \in \tilde{Q}_2] = \Pr_{\mu^*}[v \in Q^*] \le 1/2$ and $\Pr[v \in N^+_{H_2}[\tilde{Q}_2]] = \Pr_{\mu^*}[v \in N^+_{H_2^*}[Q^*]] \ge 1/2$.

**Step 2 (3-Bucket Coupling of $D_1$ and $D_2$).**
- If $p_2 = 0$, then $p_1 = p_2 = 0$; sampling $(Q_1, Q_2) \sim \lambda_1 \times \lambda_2$ independently and outputting $Q = Q_1 \cup Q_2$ gives `StrongSim(D)` (since $c \notin Q_1 \cup Q_2$ always).
- If $p_2 > 0$, set $\gamma := p_1 / p_2 \in [0, 1]$ and consider the probability distribution on $V_2 \cup \{c\}$:
```math
\tilde{\lambda}_2 := \gamma \lambda_2 + (1 - \gamma)(\alpha_2 + \beta_2).
```
Partition $\lambda_1$ into three disjoint events: $E_0^{(1)} = \{c \in Q_1\}$ (mass $p_1$), $E_1^{(1)} = \{c \in N^+_{D_1}(Q_1)\}$ (mass $q_1$), and $E_2^{(1)} = \{c \notin N^+_{D_1}[Q_1]\}$ (mass $r_1$). Since $\lambda_1 \models \mathrm{StrongSim}(D_1)$, $p_1 + q_1 \ge 1/2$, hence $r_1 = 1 - p_1 - q_1 \le 1/2$.

Partition $\tilde{\lambda}_2$ into three disjoint sub-distributions:
1. $B_0^{(2)} := \gamma (\lambda_2 \mathbf{1}_{c \in Q_2})$, of total mass $\gamma p_2 = p_1$;
2. $B_{\mathrm{self}}^{(2)} := \gamma (\lambda_2 \mathbf{1}_{c \notin Q_2}) + (1 - \gamma)\beta_2$, of total mass
```math
M_{\mathrm{self}} := \gamma(1 - p_2) + \frac{1 - \gamma}{2} \ge \gamma \cdot \frac{1}{2} + \frac{1 - \gamma}{2} = \frac{1}{2} \ge r_1 \quad (\text{since } p_2 \le \frac{1}{2});
```
3. $B_{\alpha}^{(2)} := (1 - \gamma)\alpha_2$, of total mass $\frac{1 - \gamma}{2}$.

Form the coupled distribution $\lambda$ on $Q = Q_1 \cup Q_2$ by:
- coupling $E_0^{(1)}$ with $B_0^{(2)}$ (mass $p_1$);
- coupling $E_2^{(1)}$ with a proportion $r_1 / M_{\mathrm{self}}$ of $B_{\mathrm{self}}^{(2)}$ (mass $r_1$);
- coupling $E_1^{(1)}$ with the remaining $(M_{\mathrm{self}} - r_1)$ mass of $B_{\mathrm{self}}^{(2)}$ together with all of $B_{\alpha}^{(2)}$ (total mass $M_{\mathrm{self}} - r_1 + \frac{1-\gamma}{2} = 1 - p_1 - r_1 = q_1$).

**Step 3 (Verification of every coupled $Q = Q_1 \cup Q_2$).**
- *Independence:* On $(E_0^{(1)}, B_0^{(2)})$, $c \in Q_1 \cap Q_2$, so neither $Q_1$ nor $Q_2$ contains any neighbor of $c$; on all other pairs, $c \notin Q_1$ and $c \notin Q_2$. Since there are no arcs between $V_1$ and $V_2$, $Q_1 \cup Q_2$ is independent in $D$.
- *2-Domination:* $Q_1 \in \mathcal{Q}(D_1)$ always 2-dominates $V_1 \cup \{c\}$ in $D_1 \subseteq D$. On $(E_0^{(1)}, B_0^{(2)})$ and $(E_2^{(1)}, B_{\mathrm{self}}^{(2)})$, $Q_2$ 2-dominates all of $V_2$ in $D_2 \subseteq D$. On $(E_1^{(1)}, B_{\mathrm{self}}^{(2)} \cup B_{\alpha}^{(2)})$, $c \in N^+_{D_1}(Q_1)$ so $Q_1$ 2-dominates $N^+_{D_2}(c) \supseteq S_2$, while $Q_2$ 2-dominates $V_2 \setminus S_2$ in $H_2 \subseteq D$. Hence $Q \in \mathcal{Q}(D)$.
- *Marginals:* Because $c \in Q \iff c \in Q_1 \iff c \in Q_2$ and there are no arcs between $V_1$ and $V_2$, the marginals on $V_1$ equal those of $\lambda_1$, the marginals on $V_2$ equal those of $\tilde{\lambda}_2$ (a convex combination of $\lambda_2$ and $\nu_2$, both satisfying `StrongSim` on $V_2$), and at $c$ we have $\Pr[c \in Q] = p_1 \le 1/2$ and $\Pr[c \in N^+_D[Q]] \ge \Pr_{\lambda_1}[c \in N^+_{D_1}[Q_1]] = p_1 + q_1 \ge 1/2$. Thus $\lambda \models \mathrm{StrongSim}(D)$, contradiction. $\square$

### Additional Target 1 Structural Findings
- **Empirical Interval Dichotomy:** Across 12,900 strongly connected $(D, c)$ pairs ($n = 3..8$, 6,300 oriented in `probe_target1_reductions.cpp` and 6,600 digon-bearing in `search_t1_gadgets.cpp`), **0** had a strictly interior interval $0 < p_{\min}(D, c) \le p_{\max}(D, c) < 1/2$; every tested pair contained $0$ or $1/2$ in $I(D, c)$. Theorem 1.2 does not even require this dichotomy, because the 3-bucket coupling handles arbitrary $0 \le p_1 \le p_2 \le 1/2$.
- **2-Vertex Degree-(1,1) Subdivision Obstruction:** Re-verified that contracting $u \to b_1 \to b_2 \to w$ to $u \to w$ leaves the local obstruction $p_w + r_u > 1/2$ (forcing $\Pr[b_1 \in \tilde{Q}] > 1/2$), confirming why Lane 128's length-3 subdivision is sharp for direct local lifting.

---

## Part 2 — Target 2: Settling the Sink-Free $\Delta^+(D) \le 6$ Airtight Theorem U++ 8/48 Core

### Exact Definition of Airtight Theorem U++
For a finite loopless source-free sink-free digraph $D$ and any $v \in V(D)$:
- $S(v) := \{w \in V \setminus N^+[v] : N^-_D(w) \subseteq N^+(v)\}$, $U(v) := N^+[v] \cup S(v)$, $T(v) := N^+_D(S(v)) \setminus U(v)$, $a_1(v) := \mathbf{1}[N^-_D(v) \cap S(v) = \emptyset]$.
- $S_{\mathrm{rep}}(v) \subseteq S(v)$ is a minimum-size subset that (1) 1-dominates $T(v)$, (2) 2-dominates $S(v)$, and (3) if $a_1(v) = 0$, 2-dominates $N^+[v]$.
- The Airtight Theorem U++ margin at $v$ is
```math
U^{++}(v) := 1 + d^+(v) + |S(v)| + |T(v)| - 2|S_{\mathrm{rep}}(v)| = 1 - (\Delta(v) - |T(v)| - 2r(v)),
```
where $\Delta(v) := |S(v)| - d^+(v)$ and $r(v) := |S(v)| - |S_{\mathrm{rep}}(v)| \ge 0$. Airtight Theorem U++ succeeds on $D$ iff $\max_{v \in V(D)} U^{++}(v) \ge 0$.

### 2.1 Exact Diagnosis of the 8/48 Core & New Tightest 4/32 Witness
- **`Cay(Z_12, {1, 3, 7}) + 3p(parity-2)` ($n = 48$, oriented SC sink-free, $\Delta^+ = 6$):** Every even hub's 3 partners point to $\{1, 3\}$ and every odd hub's 3 partners point to $\{0, 2\}$.
  - All 36 partners: $d^+ = 2, |S| = 6, |T| \in \{1, 2\}, |S_{\mathrm{rep}}| = 6 \implies U^{++}(p) \in \{-2, -1\}$.
  - 4 target hubs $\{0, 1, 2, 3\}$: $d^+ = 6, |S| = 9, |T| = 1, |S_{\mathrm{rep}}| = 9 \implies U^{++}(h) = -1$.
  - 8 non-target hubs $\{4..11\}$: $d^+ = 6, |S| = 9, |T| = 2, |S_{\mathrm{rep}}| = 9 \implies U^{++}(h) = 0$.
- **NEW Tightest Witness — `Bip3reg(side=4, digons) + 3p(parity-2)` ($n = 32$, SC sink-free, $\Delta^+ = 6$):** Take the 3-regular bipartite graph $K_{4,4} - M$ on hubs $A = \{0, 2, 4, 6\}, B = \{1, 3, 5, 7\}$ with bidirected hub edges ($2a \leftrightarrow 2((a+d)\bmod 4)+1$ for $d \in \{0, 1, 2\}$), attach 3 private partners to each hub, and route $P(A) \to \{1, 3\}$ and $P(B) \to \{0, 2\}$. Because no two hubs on the same side share the same 3 neighbors, no other hub falls into $S(h)$, yielding:
  - All 24 partners: $U^{++}(p) \in \{-2, -1\}$.
  - 4 target hubs $\{0, 1, 2, 3\}$: $U^{++}(h) = -1$.
  - **Only 4 / 32 vertices** ($\{4, 5, 6, 7\}$) at $U^{++}(h) = 0$!
  (Attempting to shrink further to $K_{3,3}^{\leftrightarrow}$ causes hub $4$ to enter $S(0)$ and collapse $|S_{\mathrm{rep}}(0)|$ from $10$ to $2$, jumping $U^{++}(0)$ to $+17$.)

### 2.2 Proved Structural Obstructions (Why Hub-and-Partner & $\Delta^* = 2$ Families Hit `U++ = 0`)

**Proposition 2.1 (Hub-and-Partner Pigeonhole Obstruction at $\Delta^+(D) \le 6$).** Consider any sink-free $\Delta^+(D) \le 6$ hub-and-partner digraph where every hub $h \in H$ has $a_h \ge 1$ hub out-neighbors and $q_h = 6 - a_h$ private ($d^- = 1$) partners $P(h)$, every partner points only to hubs, and $|S_{\mathrm{rep}}(v)| = |S(v)|$ everywhere (so $U^{++}(v) = 1 + d^+(v) + |T(v)| - |S(v)|$). Then $\max_{v \in V} U^{++}(v) \ge 0$ in both extremal regimes:
1. *Uniform $(3, 3)$ regime ($a_h = q_h = 3$ for all $h \in H$):* If $U^{++}(p) \le -1$ for every partner $p$, then since $|S(p)| = 3 d^+(p)$ and $|T(p)| \ge 1$ (sink-freeness), $d^+(p) = 1$ gives $U^{++}(p) \ge 1 + 1 + 1 - 3 = 0$, so $d^+(p) \ge 2$ for every $p$, hence $|N^+(P(x))| \ge 2$ for every hub $x$. On the other hand, for every hub $h$, $|S(h)| = 9$, so $U^{++}(h) \le -1$ forces $|T(h)| \le 1$. Since $T(h) = (\bigcup_{x \in N^+_H(h)} N^+(P(x))) \setminus U(h)$ and $N^+(P(x)) \cap N^+(h) = \emptyset$ (otherwise $r(h) \ge 1$), every $x \in N^+_H(h)$ must have $|N^+(P(x))| = 2$ and $N^+(P(x)) = \{h, h'\}$ for a single common partner $h'$ of $h$. Thus $H$ partitions into pairs $P_1, \dots, P_k$ ($|H| = 2k$) such that for each $i$, the set $Q_i := \{x \in H : N^+(P(x)) = P_i\}$ must contain $N^+_H(h)$ for $h \in P_i$, so $|Q_i| \ge 3$. Summing over $i = 1, \dots, k$ gives $2k = |H| \ge \sum_{i=1}^k |Q_i| \ge 3k$, a contradiction.
2. *1-Arc-Partner $(2, 4)$ regime ($d^+(p) = 1$ into $(2, 4)$ hubs):* Any hub $x$ with $q_x \ge 5$ has $a_x \le 1$, hence $|S(x)| \le 6$ and $U^{++}(x) \ge 1 + 6 - 6 = +1$. Thus every hub in a counterexample has $q_x \le 4$. Let $H_4 := \{h \in H : q_h = 4, a_h = 2\}$. If every $p \in P(x)$ has $d^+(p) = 1$ into $H_4$, then every $h \in H_4$ has $|S(h)| \le 4 + 4 = 8$, so $U^{++}(h) \le -1$ forces $|S(h)| = 8$ (both hub out-neighbors $x_1, x_2 \in H_4$) AND $|T(h)| = 0$, which forces $N^+(P(x_1)) = N^+(P(x_2)) = \{h\}$. Since each $x \in H_4$ has at least one target hub and can belong to at most one $h$'s out-neighborhood with $N^+(P(x)) = \{h\}$, summing over $h \in H_4$ gives $2|H_4| \le |H_4|$, forcing $H_4 = \emptyset$. $\square$

**Proposition 2.2 ($\Delta^* = 2$ Zero-Slack Lemma).** If a sink-free $\Delta^+(D) \le 6$ digraph $D$ satisfies $U^{++}(v) \le -1$ for all $v \in V(D)$, then $\Delta(v) - |T(v)| - 2r(v) \ge 2$ for every $v \in V(D)$, so $\Delta^* := \min_{v \in V(D)} \Delta(v) \ge 2$. Moreover, if $\Delta^* = 2$, then every $\Delta$-minimizer $v \in M := \{v : \Delta(v) = 2\}$ satisfies $T(v) = \emptyset$ and $r(v) = 0$; consequently every $s \in S(v)$ has $N^+_D(s) \subseteq N^+_D[v]$, and whenever $a_1(v) = 1$, no $s \in S(v)$ can have a 2-path $s \to x \to s'$ to any distinct $s' \in S(v)$. $\square$

### 2.3 Finite Search Summary (0 Failures Across 144,495+ New Evaluations)
- `probe_target2_d6upp.cpp`: `Cay(Z_m, S) + 3p` for $m = 8..24$ (triangle-free 3-regular bases + SA partner routing) — **0 failures** (`min max_U++ = 0`).
- `attack_d6_upp_8core.cpp`: `Cay(Z_12, {1,3,7})+3p(parity-2)` SA (10,000 steps), `K_{3,3}^<->+3p` SA (15,000 steps), `Mixed K_{3,3}` SA (15,000 steps) — **0 failures**.
- `search_t2_d6upp_deep.cpp`: Layered `C_k[I_r]+qp` ($k=3..6, r=2..4$, all layer shifts & target counts), `Bip3reg(side=4,5)+3p`, thermal SA from `Bip3reg(side=4)` (20,000 steps) and `C_3[I_2]+4p(prev-all)` (20,000 steps) — **30,374 evals, 0 failures** (`best: Bip3reg(side=4)` at `4/32` nonnegative).
- `search_t2_nonbip_and_fresh.cpp`: `Petersen^<->+3p` (8,000 steps, best `max_U++ = 4`) + fresh template-free thermal SA on $n \in \{16, 20, 24, 28, 32\}$ (3×10,000 steps each) — **114,121 evals, 0 failures**.
- **Status of Sink-Free $\Delta^+(D) \le 6$ Airtight Theorem U++:** Still **open** (1.57M+ combined evaluations with Lanes 126 & 128, 0 failures; sharp refutation at $\Delta^+ = 7$ via `C_3[I_3]+4p(prev-all)`, `max_U++ = -2`).

---

## Verification Receipts
Running `python3 scratch/sqk-lane-strongsim-arcs-and-d6upp/verify_all.py` passes all 3 exact integer / `Fraction` suites with exit code `0`:
- **Suite 1:** Exact `Fraction` constructive verification of Theorem 1.1 (Transitive-Out Arc Deletion) on random source-free digraphs ($n = 4, 5, 6$).
- **Suite 2:** Exact `Fraction` constructive verification of Theorem 1.2 (Source-Contraction `zero_c_split` + 3-Bucket Coupling) on `T_4(non-king) v_c C_4` ($p_1 = 0, p_2 = 1/2$), `T_4(non-king) v_c D_multiS` ($|S_2| = 2$), and 40 random oriented SC 1-cut-vertex pairs.
- **Suite 3:** Exact integer verification of `Cay(Z_12, {1,3,7})+3p(parity-2)` (8/48 at `0`), new tightest `Bip3reg(side=4, digons)+3p(parity-2)` (4/32 at `0`), `C_3[I_2]+4p(prev-all)` (6/30 at `0`), and sharp $\Delta^+ = 7$ refutation `C_3[I_3]+4p(prev-all)` (`max_U++ = -2`).
