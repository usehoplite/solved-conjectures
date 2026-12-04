# SQK Lane 167 Report: Independent Audit of Lane 163, $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ Closure Analysis, and 2-Disjoint-QKs for $\Delta^-, \Delta^+ \le 2$ & $\alpha \le 3$

**Workspace directory:** `scratch/sqk-lane-seal-alpha2-thm2A-and-d2-2okp/` (zero tracked repository or Lean files modified).  
**Exact verifier:** `python3 scratch/sqk-lane-seal-alpha2-thm2A-and-d2-2okp/verify_all.py` (exact `int` / `fractions.Fraction`, exit code `0`, 3/3 suites PASS).

---

## Executive Summary

| Target | Result | Status |
|---|---|---|
| **1. Audit of Lane 163 (`sc_f7b800f9d7815085c72fff41e385d0e7841e885c1f6383cb5289fa9dbd560c62`)** | Repaired Thm W3 (Locked-2-Reach Light-IS + $W_{6,\mathrm{W3}}$ catch), New Thm 2.A (Unconditional 2-IS $B(I^*)$-Closure), New Thm 3.A ($\Delta^- \le 1$ & $\Delta^+ \le 1$ 2-disjoint-QKs, sharpened to Strong $P(D)$), and Prop 3.B ($P_7^+$ Fano plane $\mathrm{PG}(2,2)$ & exact $\gamma = 3/7$) | **100% AIRTIGHT** (all 4 independently re-proved & verified) |
| **2. $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$** | Proved **New Thm 2.B** (generalizes Thm 2.A to every heavy IS $I$ + characterizes 1-QK-only $D[B(I)]$ with unique source SCC; shows $D[B(I^*)]$ *can* be non-semicomplete via $H_3, H_5$ & 68 3-red survivors) & **New Thm 2.C** (unguarded R3 collapse on winning QKs + 3-line source-SCC reduction). **Refuted** "no $S_{\mathrm{ok}}=\emptyset$ survives all 3 reductions" via exact witnesses `W11_SOK0_R123` ($n=11$) & `W12_SOK0_R123` ($n=12$). Empirical frontier: **0 breaks** of unconstrained $\max(\Phi_{\mathrm{QK}}, B\text{-QK}) \ge W/2$ across 41.2M SA evals + 1.15M exact Simplex LP solves ($n=6..11$; sharp boundary $1/2$ at `W8_tight_PB`, `W7_tight_PB`). | **Partial (structural closure + sharp witnesses); full SC 1-QK-$B(I^*)$ case OPEN** |
| **3. 2-Disjoint-QKs for $\Delta^-, \Delta^+ \le 2$ & $\alpha \le 3$** | Proved **New Thm 3.1** (Out-Neighborhood Avoidance), **New Thm 3.2** (Universal Sink-Deletion Preservation of Strong $P(D)$: $N^+[Q_1] \cup N^+[Q_2] = V$, plus equivalence $D_0^+$ 2-OKP $\iff P(D_0)$ preserving $\Delta^-$ and 2-acyclicity), and **New Thm 3.3** (all Semicomplete + 3 Sinks with $\alpha(D) \le 3$, arbitrary digons, have 2 disjoint QKs). Exhaustive $n=3,4$ $\Delta^- \le 2$ ($27+1296$ graphs) + bidirected odd cycles $\overleftrightarrow{C_{2k+1}}$ pass $P(D)$. Bounded SA: **0 failures** across 16.4M $\Delta^- \le 2$ ($n \le 26$ via $D_0^+$), 13.4M $\Delta^+ \le 2$, 29.4M 2-acyclic SF, and 10.7M $\alpha \le 3$ evals. | **Partial (reductions + subfamilies proved; general $\Delta^-, \Delta^+ \le 2$, 2-acyclic, $\alpha \le 3$ OPEN)** |

---

## Target 1: Independent Mathematical Audit of Lane 163 (`sc_f7b800f9d7815085c72fff41e385d0e7841e885c1f6383cb5289fa9dbd560c62`)

All four results of Lane 163 were independently re-proved from first principles and tested in `verify_all.py` Suite 1 with exact `int`/`Fraction` arithmetic across digons, sinks, zero weights, and empty residuals.

### 1.1 Repaired Theorem W3 (Locked-2-Reach Light-IS for WSQK) — **AIRTIGHT**

- **Lane 163's Catch ($W_{6,\mathrm{W3}}$) Confirmed:** On $n=6$ with arcs $(0,1),(1,2),(2,4),(3,4),(4,5),(5,3),(3,0)$ and weights $w = (1,0,10,1,1,1)$ ($W=14$), $S=\{0\}$, $C=\{2\} \subseteq N^+(N^+(0)) \setminus N^+[0]$, and $D'' = D - \{0,1,2\} = C_3$ satisfy Lane 161's stated W3 conditions ($w(S)=1 \le 0+10$), yet $Q'' = \{3\}$ ($w(Q'')=1 \le 3/2$) lifts to $Q_{\mathrm{lift}} = \{3\}$ (dropping $0$ because $3 \to 0$), which misses vertex $2$ at distance 3; patching with $\{2\}$ yields $\{2,3\}$ of weight $11 > 7 = W/2$.
- **Independent Proof of Repaired Theorem W3:** Let $D=(V,A)$ be a finite loopless source-free digraph with $w: V \to \mathbb{R}_{\ge 0}$, $S \subseteq V$ a nonempty independent set, and $C \subseteq V \setminus N^+[S]$ such that:
  1. $D'' := D - (N^+[S] \cup C)$ is empty or source-free;
  2. Defining $S_{\mathrm{locked}} := \{s \in S : N^-(s) \cap V(D'') = \emptyset\}$, we have $C \subseteq N^+(N^+(S_{\mathrm{locked}})) \setminus N^+[S]$;
  3. $w(S) \le w(N^+(S)) + w(C)$.
  If $D''$ is empty or satisfies WSQK, then $D$ satisfies WSQK.
  - *Empty residual ($V(D'') = \emptyset$):* $S_{\mathrm{locked}} = S$ and $V = N^+[S] \cup C \subseteq R_2(S)$, so $S$ itself is a QK of $D$. Since $S, N^+(S), C$ are pairwise disjoint, $2w(S) \le w(S) + w(N^+(S)) + w(C) = W$, hence $w(S) \le W/2$.
  - *Nonempty residual:* Let $Q''$ be a QK of $D''$ with $w(Q'') \le w(V(D''))/2$. Set $S_{\mathrm{rem}} := \{s \in S : N^-(s) \cap Q'' = \emptyset\}$ and $Q := Q'' \cup S_{\mathrm{rem}}$.
    - *Independence:* $Q''$ and $S_{\mathrm{rem}}$ are independent; no arc goes from $S$ to $V(D'')$ (as $N^+(S) \cap V(D'') = \emptyset$), and no arc goes from $Q''$ to $S_{\mathrm{rem}}$ by definition. Works with arbitrary digons and sinks.
    - *2-Reachability:* $V(D'')$ is 2-reached by $Q''$; $S$ is 1-reached by $Q$ (either in $S_{\mathrm{rem}}$ or in $N^+(Q'')$); $N^+(S)$ is 2-reached via $S$; and since $Q'' \subseteq V(D'')$, $S_{\mathrm{locked}} \subseteq S_{\mathrm{rem}} \subseteq Q$, so $C \subseteq N^+(N^+(S_{\mathrm{locked}})) \subseteq R_2(Q)$.
    - *Weight bound:* $w(S) \le \frac{1}{2}(w(S) + w(N^+(S)) + w(C)) = \frac{1}{2}(W - w(V(D'')))$, so $w(Q) \le w(Q'') + w(S) \le \frac{1}{2}w(V(D'')) + \frac{1}{2}(W - w(V(D''))) = W/2$. $\square$
- **Exact checks (`verify_all.py`):** $W_{6,\mathrm{W3}}$ confirmed + 954 empty-$D''$ and 249 nonempty-$D''$ exact `Fraction` tests (with digons, sinks, zero weights).

### 1.2 New Theorem 2.A (Unconditional 2-IS $B(I^*)$-Closure) — **AIRTIGHT**

- **Statement:** For any finite loopless digraph $D=(V,A)$ with $\alpha(D) \le 2$ and $w: V \to \mathbb{R}_{\ge 0}$ with $W = w(V) > 0$, let $v^* \in \arg\max_v \Phi(v)$ (where $\Phi(v) = w(N^+[v]) + \frac{1}{2}w(M(v))$), let $I^* = \{v^*\}$ if $M(v^*)=\emptyset$ else $\{v^*, u^*\}$ where $u^*$ maximizes $(w(N^+_{M(v^*)}[u]), |N^+_{M(v^*)}[u]|)$ lexicographically in semicomplete $D[M(v^*)]$, and let $B(I^*) := V \setminus R_2(I^*)$. Then for **any** 2-vertex QK $\{b_1, b_2\}$ of $D[B(I^*)]$:
  1. $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$;
  2. $\{b_1, b_2\}$ is a QK of $D$;
  3. $w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + \Phi(v^*) > W/2$ (even if $w(b_1) = w(b_2) = 0$).
- **Independent Proof:**
  1. Since $\sum_{v \in V} w(v)\Phi(v) = \frac{1}{2}W^2 + \frac{1}{2}\sum_v w(v)^2 + \sum_{\text{digon}} w(u)w(v) > \frac{1}{2}W^2$ (strictly $>$, because $W > 0 \implies \sum_v w(v)^2 > 0$), we have $\Phi(v^*) > W/2$. By Landau's 2-king theorem on semicomplete $D[M(v^*)]$ (with cardinality tie-breaker for zero weights), $w(N^+[I^*]) \ge \Phi(v^*) > W/2$.
  2. Take any $x \in N^+[I^*]$. Since $\{b_1, b_2\}$ is independent and $\alpha(D) \le 2$, $x$ cannot be non-adjacent to both $b_1$ and $b_2$; hence $x$ is adjacent to some $b_i \in \{b_1, b_2\}$. Since $b_i \in B(I^*) = V \setminus R_2(I^*)$, there is no arc $x \to b_i$ (else $b_i \in R_2(I^*)$). Therefore $b_i \to x$, proving $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$.
  3. Every $b \in B(I^*)$ is 2-reached by $\{b_1, b_2\}$ inside $D[B(I^*)]$; every $x \in N^+[I^*]$ is 1-reached by $\{b_1, b_2\}$; and every $y \in R_2(I^*) \setminus N^+[I^*]$ has an in-neighbor $x \in N^+(I^*) \subseteq N^+(\{b_1, b_2\})$, hence is 2-reached by $\{b_1, b_2\}$. Thus $\{b_1, b_2\}$ is a QK of $D$.
  4. Since $\{b_1, b_2\} \subseteq B(I^*)$ is disjoint from $N^+[I^*]$, $\{b_1, b_2\} \sqcup N^+[I^*] \subseteq N^+[\{b_1, b_2\}]$, giving $w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + w(N^+[I^*]) \ge w(b_1) + w(b_2) + \Phi(v^*) > W/2$ even when $w(b_1)=w(b_2)=0$. $\square$

### 1.3 New Theorem 3.A ($\Delta^-(D) \le 1$ and $\Delta^+(D) \le 1$ 2-Disjoint-QKs, Sharpened to Strong $P(D)$) — **AIRTIGHT**

- **Independent Proof (Sharpened to $N^+[Q_1] \cup N^+[Q_2] = V$):**
  - *Case $\Delta^-(D) \le 1$:* Source-freeness forces $d^-(v) = 1$ for every $v \in V$; let $p(v)$ be the unique in-neighbor of $v$. Each weakly connected component $C$ consists of a unique directed cycle $Z = (z_0 \to z_1 \to \dots \to z_{k-1} \to z_0)$ ($k \ge 2$) plus out-trees directed away from $Z$. On $Z$, take $Z_1 = \{z_0, z_2, \dots, z_{k-2}\}, Z_2 = \{z_1, z_3, \dots, z_{k-1}\}$ if $k$ is even, and $Z_1 = \{z_0, z_2, \dots, z_{k-3}\}, Z_2 = \{z_1, z_3, \dots, z_{k-2}\}$ if $k \ge 3$ is odd. Extend $Q_1, Q_2$ in increasing order of distance $\mathrm{depth}(v)$ from $Z$: put $v \in Q_i$ iff $p(v) \notin Q_i$ and $p(p(v)) \notin Q_i$. By induction on $\mathrm{depth}(v)$, the invariant (i) $v \notin Q_1 \cap Q_2$ and (ii) $\{v, p(v)\} \cap (Q_1 \cup Q_2) \ne \emptyset$ holds everywhere: on $Z$ at most one vertex ($z_{k-1}$ for odd $k$) lies outside $Z_1 \cup Z_2$, so no two consecutive vertices are missed; for $\mathrm{depth}(v) \ge 1$ with $u = p(v)$, by IH at least one of $u, p(u)$ is in $Q_1 \cup Q_2$, so $v$ cannot enter both $Q_1$ and $Q_2$; and if $u \notin Q_1 \cup Q_2$, then $p(u) \in Q_1 \cup Q_2$ (say $p(u) \in Q_1 \setminus Q_2$), forcing $v \in Q_2 \subseteq Q_1 \cup Q_2$. Condition (ii) is literally $N^+[Q_1] \cup N^+[Q_2] = V$ (Strong $P(D)$).
  - *Case $\Delta^+(D) \le 1$:* Source-freeness gives $|V| \le \sum_v d^-(v) = \sum_v d^+(v) \le |V|$, so $d^-(v) = d^+(v) = 1$ everywhere (a disjoint union of directed cycles of length $\ge 2$), reducing to $\Delta^-(D) \le 1$. $\square$

### 1.4 Proposition 3.B ($P_7^+$ Fano Plane $\mathrm{PG}(2,2)$) — **AIRTIGHT**

- In $P_7^+$ ($n=14$), every QK contains a unique vertex $x \in \mathbb{Z}_7$ of the Paley tournament $P_7$ (since $P_7$ is a tournament and sinks reach nothing in $P_7$), which 2-reaches $x'$ and $(x+r)'$ for $r \in \{1,2,4\}$, missing the 3 sinks $L_x = \{(x+3)', (x+5)', (x+6)'\}$. Thus $P_7^+$ has $7 \times 2^3 = 56$ QKs in total, and **exactly 7 inclusion-minimal QKs** $Q_x = \{x\} \cup L_x$, whose sink triples $L_x$ form the 7 lines of $\mathrm{PG}(2,2)$. Every two minimal QKs share a unique sink (0 disjoint pairs among all 56 QKs), and primal $w = \mathbf{1}_{\text{sinks}}$ vs. dual uniform distribution $p_{Q_x} = 1/7$ certifies $\gamma(P_7^+) = 3/7$ exactly.

---

## Target 2: Sealing $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ & $\mathrm{Sim}(D)$

### 2.1 Proved Structural Theorems (New Theorems 2.B & 2.C)

**Theorem 2.B (Generalized Heavy-IS $B(I)$-Closure & 1-QK Structure of $D[B(I)]$):**
Let $D=(V,A)$ be a finite loopless digraph with $\alpha(D) \le 2$ and $w: V \to \mathbb{R}_{\ge 0}$, $W > 0$.
1. For **any** independent set $I$ with $w(N^+[I]) \ge W/2$, if $B(I) := V \setminus R_2(I)$ is nonempty and $D[B(I)]$ has a 2-vertex QK $\{b_1, b_2\}$, then $N^+[I] \subseteq N^+(\{b_1, b_2\})$, $\{b_1, b_2\}$ is a QK of $D$, and $w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + w(N^+[I]) \ge W/2$.
2. Even if $D[B(I)]$ has **no** 2-vertex QK, **every** non-adjacent pair $\{b_1, b_2\} \subseteq B(I)$ still satisfies $N^+[I] \subseteq N^+(\{b_1, b_2\})$, so $\{b_1, b_2\}$ 2-reaches all of $R_2(I)$ and has $w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + w(N^+[I]) \ge W/2$; it fails to be a QK of $D$ solely by missing a nonempty subset $U = B(I) \setminus R_2^{D[B(I)]}(\{b_1, b_2\})$ whose induced subdigraph $D[U]$ also has no 2-QK.
3. Any nonempty digraph $H$ with $\alpha(H) \le 2$ and no 2-vertex QK has a **unique source SCC** $S(H)$, every QK of $H$ is a 1-QK lying in $S(H)$, and $D[S(H)]$ itself has no 2-QK.
4. **Non-semicompleteness is possible:** $H$ (and $D[B(I^*)]$) *need not* be semicomplete:
   - Acyclic minimal example $H_3$ ($n=3$): $0 \to 1, 0 \to 2$ ($1,2$ non-adjacent; unique QK $\{0\}$).
   - Strongly connected example $H_5$ ($n=5$): arcs $(0,1),(0,2),(0,3),(0,4),(1,3),(2,3),(3,4),(4,0),(4,1),(4,2)$ ($\alpha=2$, non-edge $\{1,2\}$, QKs are $\{0\}, \{3\}, \{4\}$ only).
   - Moreover, 68 strict 3-reduction-surviving SC $\alpha=2$ instances in `probe_a2_proper_r3.cpp` had non-semicomplete $D[B(I^*)]$ with no 2-QK.

*Proof of (3):* If $H$ had two distinct source SCCs $S_1, S_2$, picking $x \in S_1, y \in S_2$ gives a non-adjacent pair, and any QK of $H$ must intersect both $S_1$ and $S_2$, giving a 2-QK, contradiction. For any 2-QK $\{x, y\}$ of $S(H)$ and any $z \in V(H) \setminus S(H)$, there are no arcs $z \to x$ or $z \to y$ (as $S(H)$ is a source SCC), so $\alpha(H) \le 2$ forces $x \to z$ or $y \to z$, making $\{x, y\}$ a 2-QK of $H$, contradiction. $\square$

**Theorem 2.C (Exact R3 Collapse on Winning QKs & 3-Line Source-SCC Reduction):**
1. For any digraph $D$ and any QK $Q$ with $w(N^+[Q]) \ge W/2$, taking $S = S_0 = Q$ and $C = N^-(Q) \setminus N^+[Q] \subseteq N^+(N^+(Q)) \setminus N^+[Q]$ satisfies $w(N^+[Q]) \ge W/2 \ge w(C)$, triggering unguarded Locked-2-Reach (R3). Thus the non-trivial reduction is **proper non-QK R3** ($S$ not a QK, $V(D') \ne \emptyset$).
2. Every minimum-order counterexample $(D, w)$ to Plain WLQK $\ge 1/2$ (for **any** $\alpha(D)$) is strongly connected: if $H \subsetneq V$ is a source SCC, by minimality $H$ has a QK $Q_H$ with $w(N^+_H[Q_H]) \ge w(H)/2$; taking $S = S_0 = Q_H$ and $C = H \setminus N^+_H[Q_H]$ locks $Q_H$ in $D' = D - (H \cup N^+(Q_H))$ with $w(N^+_D[Q_H]) \ge \frac{1}{2}w(H \cup N^+(Q_H))$, reducing to $D'$. $\square$

### 2.2 Exact Refutation of "No $S_{\mathrm{ok}} = \emptyset$ Survives All 3 Reductions"

Lane 163 observed 0/7,263 3-reduction survivors with $S_{\mathrm{ok}} = \emptyset$. By separating topology search ($S_{\mathrm{ok}} = \emptyset$) from linear weight feasibility (`probe_sok0_lp.cpp`), we found **26** feasible SC oriented $\alpha(D) = 2$ topologies with $S_{\mathrm{ok}} = \emptyset$ out of 29,517 tested. Two exact witnesses verified in `verify_all.py`:

| Witness | $n$ | Class | $S_{\mathrm{ok}}$ | Exact R1 / R2 / Proper-R3 Margins | $\max \Phi_{\mathrm{QK}} / W$ | $\max \mathrm{QK} / W$ |
|---|---:|---|---:|---|---|---|
| `W11_SOK0_R123` | 11 | SC, oriented, $\alpha=2$ | $\emptyset$ | $+257$ / $+257$ / $+713$ (all $> 0$) | $29201 / 33333 \approx 0.876039$ | $1$ |
| `W12_SOK0_R123` | 12 | SC, oriented, $\alpha=2$ | $\emptyset$ | $+251$ / $+251$ / $+274$ (all $> 0$) | $133643 / 200002 \approx 0.668208$ | $99997 / 100001 \approx 0.999960$ |

### 2.3 Bounded Empirical Frontier on Unconstrained $\max(\Phi_{\mathrm{QK}}, B\text{-QK}) \ge W/2$ (Empirical, Not a Proof)

All C++17 searches were capped with `timeout 30s`:
- `probe_a2_proper_r3.cpp` (proper non-QK 3-reduction survivors, $n=7..13$): **11,449,334** survivors; $\min \Phi_{\mathrm{QK}}/W = 0.507738$, $\min \mathrm{QK}/W = 0.572837$, $\min \max(\Phi_{\mathrm{QK}}, B\text{-QK})/W = 0.576812$; 920,054 with $B \ne \emptyset$ and no 2-QK (68 non-semicomplete).
- `sa_break_max_pb.cpp` (**unconstrained** — no reductions, allowing non-SC, digons, sinks, zero weights, $n=6..11$): **41,246,755** evaluations; $\min \max(\Phi_{\mathrm{QK}}, B\text{-QK})/W = 0.500000$, **0 breaks $< 1/2$**.
- `lp_max_pb.cpp` + `sa_lp_max_pb.cpp` (**exact Simplex LP** over all $w \ge 0$ for every $(v^*, u^*)$, unconstrained): **50,000** random graphs ($n=6..10$, $\min = 0.529412$) + **1,099,659** Topology-SA + Exact-LP solves ($n=7..11$, $\min = 0.500000$), **0 breaks $< 1/2$**.
- **Exact tight boundary witnesses** (verified in `verify_all.py`):
  - `W8_tight_PB` ($n=8$, SC oriented $\alpha=2$, $w = [0,1,1,1,0,1,0,0]$): $\max \Phi_{\mathrm{QK}}/W = 1/2$, $B\text{-QK}/W = 0$ ($B=\{5\} \notin V_{\mathrm{QK}}$), $\max \mathrm{QK}/W = 3/4$.
  - `W7_tight_PB` ($n=7$, oriented $\alpha=2$, $w = [0,0,0,1,0,0,1]$): $\max \Phi_{\mathrm{QK}}/W = 1/2$, $B\text{-QK}(3,6)/W = 1/2$, $\max \mathrm{QK}/W = 1$.

**Open status:** Unconditional Plain WLQK $\ge 1/2$ (and $\mathrm{Sim}(D)$ for $n \ge 4$) for all $\alpha(D) \le 2$ digraphs remains **OPEN** in the single remaining case where $D$ is strongly connected and every QK of $D[B(I^*)]$ has size 1. The unconstrained inequality $\max(\Phi_{\mathrm{QK}}, B\text{-QK}) \ge W/2$ is a sharp, high-confidence target for closing it.

---

## Target 3: 2-Disjoint-QKs (and WSQK) for $\Delta^-(D) \le 2$, $\Delta^+(D) \le 2$, and $\alpha(D) \le 3$

### 3.1 Proved Structural Theorems (New Theorems 3.1, 3.2, 3.3)

**Theorem 3.1 (Out-Neighborhood Avoidance & Disjoint-QK Criterion):**
For every finite loopless digraph $D=(V,A)$ and every nonempty independent set $S \subseteq V$, there exists a QK $Q$ of $D$ with $Q \cap N^+(S) = \emptyset$. Consequently, if a QK $Q_1$ satisfies $Q_1 \subseteq N^+(S)$ for some independent set $S \subseteq V \setminus Q_1$, then $D$ has a QK $Q_2$ disjoint from $Q_1$.
*Proof:* Let $Q'$ be any QK of $D - N^+[S]$ (or $\emptyset$ if empty), $S_{\mathrm{rem}} = \{s \in S : N^-(s) \cap Q' = \emptyset\}$, and $Q = Q' \cup S_{\mathrm{rem}}$. Then $Q$ is a QK of $D$ contained in $(V \setminus N^+[S]) \cup S$, which is disjoint from $N^+(S)$ since $S$ is independent. $\square$

**Theorem 3.2 (Universal Sink-Deletion Preservation of Strong $P(D)$ & Pendant-Sink Equivalence):**
Say a digraph $D=(V,A)$ satisfies **Strong $P(D)$** if $D$ has two vertex-disjoint QKs $Q_1, Q_2$ such that $N^+[Q_1] \cup N^+[Q_2] = V$.
1. **Sink-Deletion Preservation (6 lines, arbitrary degrees & digons):** If $z \in V$ is a sink ($d^+(z)=0$) with $N^-(z) \ne \emptyset$ and $D - z$ satisfies $P(D - z)$, then $D$ satisfies $P(D)$.
   *Proof:* Let $Q_1', Q_2'$ witness $P(D - z)$ and pick $u \in N^-(z)$. WLOG $u \in N^+_{D-z}[Q_1']$. If $u \in Q_1'$, then $z \in N^+(Q_1')$; set $Q_1 = Q_1'$ and $Q_2 = Q_2'$ if $z \in R_2(Q_2')$, else $Q_2 = Q_2' \cup \{z\}$ (independent since $z \notin R_2(Q_2') \implies N^-(z) \cap Q_2' = \emptyset$ and $d^+(z)=0$). If $u \in N^+_{D-z}(Q_1')$, then $z \in R_2(Q_1')$; set $Q_1 = Q_1'$ and $Q_2 = Q_2'$ if $z \in N^+(Q_2')$, else $Q_2 = Q_2' \cup \{z\}$ (independent since $N^-(z) \cap Q_2' = \emptyset$ and $d^+(z)=0$). In all cases $Q_1, Q_2$ are disjoint QKs of $D$ with $z \in N^+[Q_1] \cup N^+[Q_2]$. $\square$
2. **Exact Pendant-Sink Equivalence:** By Lane 161 Thm W1, $D_0^+$ has 2 disjoint QKs $\iff D_0$ satisfies $P(D_0)$. Since $D_0 \mapsto D_0^+$ preserves both $\Delta^-(D_0^+) = \Delta^-(D_0)$ and 2-acyclicity ($\vec{\chi}(D_0^+) = \vec{\chi}(D_0)$), we obtain:
   - Every source-free $\Delta^- \le 2$ digraph has 2 disjoint QKs $\iff$ every source-free $\Delta^- \le 2$ digraph satisfies $P(D)$.
   - Every source-free 2-acyclic digraph has 2 disjoint QKs $\iff$ every source-free 2-acyclic digraph satisfies $P(D)$.
3. **Reduction via Dichromatic Brooks (Mohar 2010 / Harutyunyan–Mohar 2011):** Every finite loopless digraph with $\Delta^-(D) \le 2$ (resp. $\Delta^+(D) \le 2$) is 2-acyclic unless some source SCC (resp. sink SCC) is a bidirected odd cycle $\overleftrightarrow{C_{2k+1}}$ ($k \ge 1$), which itself satisfies $P(\overleftrightarrow{C_{2k+1}})$ via $Q_1 = \{0,2,\dots,2k-2\}$, $Q_2 = \{1,3,\dots,2k-1\}$.

**Theorem 3.3 (Semicomplete + 3 Sinks with $\alpha(D) \le 3$ Always Have 2 Disjoint QKs):**
Let $D=(V,A)$ be a finite loopless source-free digraph (arbitrary digons allowed) consisting of a semicomplete subdigraph $T$ and 3 sinks $S = \{s_1, s_2, s_3\}$, with $\alpha(D) \le 3$. Then $D$ has two vertex-disjoint QKs.
*Proof:* Since $\alpha(D) \le 3$ and $S$ is independent of size 3, every $x \in T$ has at least one out-arc into $S$, so the missed-sink set $M(x) := S \setminus R_2(x)$ has size $|M(x)| \le 2$. Every 2-king $x$ of $T$ yields a QK $Q_x = \{x\} \cup M(x)$ of $D$. Suppose for contradiction no two QKs are disjoint. Then no $x \in T$ has $M(x) = \emptyset$ (else $\{x\}$ is a 1-QK, contradicting Universal Single-Vertex Avoidance), and every two 2-kings $x, y$ have $M(x) \cap M(y) \ne \emptyset$. Moreover, no sink $s_i$ lies in $\bigcap_{x \in T} M(x)$ (else $s_i$ would lie in every QK, contradicting Universal Single-Vertex Avoidance). Since $\{M(x)\}$ is an intersecting family of $\le 2$-subsets of $\{s_1, s_2, s_3\}$ with empty total intersection, it must contain all three pairs: $\exists u, v, w \in T$ with $M(u) = \{s_1, s_2\}$ (so $u \to s_3$), $M(v) = \{s_2, s_3\}$ (so $v \to s_1$), and $M(w) = \{s_3, s_1\}$ (so $w \to s_2$). Because $T$ is semicomplete: $u \not\to v$ (else $u \to v \to s_1 \in M(u)$) $\implies v \to u$; $v \not\to w$ (else $v \to w \to s_2 \in M(v)$) $\implies w \to v$; $w \not\to u$ (else $w \to u \to s_3 \in M(w)$) $\implies u \to w$. Then $u \to w \to s_2$ contradicts $s_2 \in M(u)$. $\square$

### 3.2 Exhaustive Verification & Bounded Empirical Frontier (Strictly Distinguished)

- **Exhaustive (Exact):** `verify_all.py` exhaustively verifies Strong $P(D)$ (hence 2-disjoint-QKs) on **all** 27 labeled source-free $\Delta^- \le 2$ digraphs at $n=3$ and **all** 1,296 at $n=4$, plus $\overleftrightarrow{C_{2k+1}}$ ($k=1..10$).
- **Bounded Empirical SA Probes (capped `timeout 30s`, NOT proofs):**

| Class | Script | Scope | Evaluations | Failures of 2-Disj-QKs / $P(D)$ |
|---|---|---|---:|---:|
| $\Delta^-(D) \le 2$ (direct) | `probe_target3_2okp.cpp` + `sa_target3_2okp.cpp` | $n = 4..12$ | 5,881,232 | **0** (min pairs $= 1$) |
| $\Delta^-(D_0) \le 2$ via $D_0^+$ ($P(D_0)$) | `probe_d0plus_dminus2.cpp` | $n_0 = 5..13$ ($D_0^+$ $n \le 26$) | 10,717,194 | **0** (min $P$-pairs $= 1$) |
| $\Delta^+(D) \le 2$ (direct + $P(D)$) | `probe_target3_2okp.cpp` + `sa_target3_2okp.cpp` + `probe_P_and_2acyc.cpp` | $n = 4..12$ | 13,415,114 | **0** (min $P$-pairs $= 1$) |
| 2-Acyclic source-free ($P(D)$) | `probe_P_and_2acyc.cpp` + `sa_2acyc_and_a3.cpp` | $n = 6..12$ | 29,351,936 | **0** (min $P$-pairs $= 1$) |
| $\alpha(D) \le 3$ (direct) | `probe_target3_2okp.cpp` + `sa_target3_2okp.cpp` | $n = 5..11$ | 10,710,911 | **0** (min pairs $= 1$) |

- **Structural note (`probe_d2_structure.cpp`):** Universal QK-Avoidance ($\forall Q_1 \exists Q_2$ disjoint) **fails** on both $\Delta^- \le 2$ (108/20,000, smallest at $n=9$) and $\Delta^+ \le 2$ (9/20,000), proving that any proof of 2-disjoint-QKs for $\Delta^-, \Delta^+ \le 2$ must construct $(Q_1, Q_2)$ jointly (or select $Q_1$ canonically) rather than avoiding an arbitrary QK.

**Open status:** General proofs of 2-disjoint-QKs (and $P(D)$) for all source-free $\Delta^-(D) \le 2$, $\Delta^+(D) \le 2$, 2-acyclic, and $\alpha(D) \le 3$ digraphs remain **OPEN**, with 70M+ bounded evaluations showing 0 counterexamples and exact reduction to sink-free 2-acyclic cores via Theorem 3.2.
