# SQK Lane 168 Report: Independent Audit of Lane 165, Independent-Set Self-Triggering Impossibility, and Even-Order Oriented Sink-Free $\Delta^+ \le 7$ Minimum Out-Degree Closure

**Conjecture (Small Quasi-Kernel, SQK):** Every finite loopless source-free digraph $D = (V, A)$ has an independent set $Q \subseteq V$ reaching every vertex in $\le 2$ outward arcs with $2|Q| \le |V|$.

**Working directory:** `scratch/sqk-lane-hitcap-cleandom-and-sf-dout6/` (zero tracked repository or Lean files modified).  
**Exact verifier:** `python3 scratch/sqk-lane-hitcap-cleandom-and-sf-dout6/verify_all.py` (3/3 exact integer & `fractions.Fraction` suites, exit 0).

---

## Executive Summary

| Target | Status | Key Result |
| --- | --- | --- |
| **1. Audit of Lane 165 (`sc_589921b50a4a6f02eebe1851d1ed6b08dd606a51a92735b4ea1912f367dfcf46`)** | **Confirmed 100% Airtight** (+1 sharpness note) | Independently re-proved & verified 1-Seed Hit-Capability, Universal Multi-Seed CL Repair (C1/C2), True $S_{\mathrm{iso,all}}$-Clean-Dom (Cases A/B/C), and oriented SF Thms 3.1 & 3.2 across digons, sinks, odd & even $n$. Confirmed all 3 catches on `G_guard_cycle(3,3,7)` ($n=81$) & `(3,4,5)` ($n=84$); noted that including $N^+(Q_0)$ in $U(B)$ sharpens the $H_0$ margin from `-(3m+1+e)` (`-10`/`-14`) to `-40`/`-38` since $G_0 \subseteq Q_0$ already 2-reaches $S_{\mathrm{rem}} \subseteq L_1$. |
| **2. Reopened Big Question: Ori SF passing (Thm 2.1+ $\wedge$ Hit-Cap $\wedge$ True Clean-Dom)** | **Proved Unbounded Class Impossibility (Thm 2.A); General Case Still OPEN** | Proved **Theorem 2.A (Independent-Set Self-Triggering Exclusion)**: NO oriented source-free min-CE contains a nonempty independent set $\mathcal{L}$ with $\forall v \in \mathcal{L}, \exists u \in \mathcal{L}: N^-(u) \subseteq N^+(v)$ (simultaneously kills `G_guard_cycle`, `G_guard_tourn`, pair-leaf, and all closed independent hub-leaf families). Also proved exact regularity barrier $\Delta^+ / \delta^- \ge 1 + (2+e)/d^+(v) > 1$. 4-order C++17 SA ($n = 16 \dots 30$, `timeout 30s`) found `0` witnesses (heuristic evidence only). |
| **3. Even-$n$ Oriented Sink-Free $\Delta^+ \le 6$** | **NEW Unconditional Closure: $\ell(w) \ge 8$ & $\delta^+(D) \ge 2$ for $\Delta^+ \le 7$; Full $\Delta^+ \le 6$ Still OPEN** | Proved **Even-$n$ Dominated-Vertex Lemma**, **Theorem 3.B (Universal $S_v$-Union Bound)** $|U(v)| \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e$, and **Theorem 3.A**: in EVERY even-$n$ oriented SF min-CE (arbitrary $\Delta^+$), $d^+(v) = 1$ ($N^+(v)=\{w\}$) forces $\ell(w) \ge 8$ (shattering Lane 165's $\ell(w) \in \{5, 6\}$). **Corollary 3.A:** $\delta^+(D) \ge 2$ for ALL even-$n$ oriented SF min-CEs with $\Delta^+(D) \le 7$ (including $\Delta^+ \le 6$). **Corollary 3.B:** every $d^+(v)=2$ vertex in an even-$n$ oriented SF min-CE has $|S_{\mathrm{init}}(v)| \ge 6$ and $|U(v)| \ge 1$. |

---

## 1. Independent Mathematical Audit of Lane 165 (`sc_589921b50a4a6f02eebe1851d1ed6b08dd606a51a92735b4ea1912f367dfcf46`)

Let $D = (V, A)$ be a minimum-order source-free counterexample to SQK of order $n$ (allowing arbitrary digons and sinks; $e := \mathbf{1}[n \text{ even}]$). For any nonempty independent set $S \subseteq V$, form $H_0(S) = D - N^+[S]$, let $S_{\mathrm{init}}(S) = \{x \in H_0(S) : N^-_{H_0}(x) = \emptyset\}$, and run any greedy source-peeling on $H_0(S)$ (repeatedly picking a source $u$ of the current residual $R$ with $N^+_R(u) \ne \emptyset$ into $Q_0$, and deleting $\{u\} \cup N^+_R(u)$ with $N^+_R(u)$ added to $P_0$). At termination $R = S_{\mathrm{iso,all}} \sqcup R_{\mathrm{sf}}$, where $S_{\mathrm{iso,all}} = S_{\mathrm{rem}} \sqcup I_{\mathrm{cov}}$ with $S_{\mathrm{rem}} = S_{\mathrm{iso,all}} \cap S_{\mathrm{init}}$ and $I_{\mathrm{cov}} = S_{\mathrm{iso,all}} \setminus S_{\mathrm{init}}$, and $R_{\mathrm{sf}}$ is source-free.

### 1.1 Audit of 1-Seed Hit-Capability Exclusion — **AIRTIGHT**

**Theorem 1.1 (1-Seed Hit-Capability):** For every $v \in V$ and every greedy peeling order of $H_0(v)$,
$$N^-(v) \cap (Q_0(v) \cup R_{\mathrm{sf}}(v)) \ne \emptyset.$$

*Independent Proof:*
- **If $v$ is a sink ($d^+(v) = 0$):** Deleting $N^+[v] = \{v\}$ removes no out-arcs from $D - \{v\}$, so $H_0(v) = D - \{v\}$ is already source-free. Hence $Q_0 = P_0 = S_{\mathrm{iso,all}} = \emptyset$ and $R_{\mathrm{sf}} = V \setminus \{v\}$. Since $D$ is source-free, $N^-(v) \cap R_{\mathrm{sf}} = N^-(v) \ne \emptyset$ holds automatically.
- **If $d^+(v) \ge 1$ and $N^-(v) \cap (Q_0 \cup R_{\mathrm{sf}}) = \emptyset$:** By minimality of $D$, $R_{\mathrm{sf}}$ (source-free, $|R_{\mathrm{sf}}| < n$) has a small quasi-kernel $Q_R$ with $2|Q_R| \le |R_{\mathrm{sf}}|$. Set $Q = \{v\} \cup Q_0 \cup Q_R$.
  1. *Independence:* $Q_0$ and $Q_R$ are independent with no arcs in either direction between $Q_0$ and $R_{\mathrm{sf}}$ (peeling invariant). There are no arcs $v \to Q_0 \cup Q_R$ since $Q_0 \cup Q_R \subseteq H_0(v) = V \setminus N^+[v]$, and no arcs $Q_0 \cup Q_R \to v$ by hypothesis $N^-(v) \cap (Q_0 \cup R_{\mathrm{sf}}) = \emptyset$. (Holds with arbitrary digons and sinks.)
  2. *2-Reachability:* $v, Q_0, Q_R$ are 0-reached; $N^+(v), P_0$ are 1-reached; $R_{\mathrm{sf}}$ is 2-reached by $Q_R$; every $x \in S_{\mathrm{rem}} \subseteq S_{\mathrm{init}}$ has $N^-_D(x) \subseteq N^+(v)$ (since $v \not\to x$ for $x \in H_0(v)$), hence 2-reached from $v$; every $x \in I_{\mathrm{cov}}$ had an in-neighbor in $H_0(v)$ deleted into $P_0$ (not $Q_0$, else $x \in P_0$), hence 2-reached from $Q_0$.
  3. *Size:* Using $n = 1 + d^+(v) + |Q_0| + |P_0| + |S_{\mathrm{rem}}| + |I_{\mathrm{cov}}| + |R_{\mathrm{sf}}|$ and $|P_0| \ge |Q_0|$,
     $$2|Q| - n \le 1 - d^+(v) - (|P_0| - |Q_0|) - |S_{\mathrm{rem}}| - |I_{\mathrm{cov}}| \le 1 - 1 = 0 \implies 2|Q| \le n,$$
     contradiction. $\square$

### 1.2 Audit of Universal Multi-Seed CL Repair (C1/C2) — **AIRTIGHT**

**Theorem 1.2 (Universal Multi-Seed CL Repair):** For any nonempty independent set $S \subseteq V$ and any greedy peeling of $H_0(S)$, define $U(B) := \{x \in S_{\mathrm{rem}} : N^-_D(x) \cap (N^+(B) \cup N^+(Q_0)) = \emptyset\}$ for $B \subseteq S$. Then there exists $B^* \subseteq S$ satisfying:
- **(C1)** $N^+(U(B^*)) \cap B^* = \emptyset$,
- **(C2)** $B^* \cap N^+(Q_0) = \emptyset$ and $S \setminus B^* \subseteq N^+(Q_0 \cup R_{\mathrm{sf}} \cup U(B^*))$,
- **Size inequality:** $2(|B^*| + |U(B^*)|) - |S| - |N^+(S)| - (|P_0| - |Q_0|) - |S_{\mathrm{rem}}| - |I_{\mathrm{cov}}| \ge 1 + e$.

*Independent Proof:* Let $Q_R$ be a small QK of $R_{\mathrm{sf}}$. Initialize $B = S \setminus N^+(Q_0 \cup Q_R)$, $U = \emptyset$, and iterate: while $U(B) \not\subseteq U$, add $U_{\mathrm{new}} = U(B) \setminus U$ to $U$ and replace $B \leftarrow B \setminus N^+(U_{\mathrm{new}})$. Since $B$ only shrinks, $U(B)$ only grows, so the loop terminates at a fixed point $(B^*, U^*)$ with $U^* = U(B^*)$ satisfying C1 and C2. Set $Q = Q_0 \cup Q_R \cup B^* \cup U^*$. Every pair among $\{Q_0, Q_R, B^*, U^*\}$ has zero arcs in both directions (using C1 for $U^* \not\to B^*$, $Q_0 \cup Q_R \subseteq H_0(S)$ for $B^* \not\to Q_0 \cup Q_R$, isolation of $S_{\mathrm{rem}}$ in $R$ for $U^* \not\to Q_R$, and peeling sourcehood for $U^* \not\to Q_0$). Every vertex in $S \setminus B^*$ is 1-reached by $Q_0 \cup Q_R \cup U^*$, so every vertex in $N^+(S)$ is 2-reached; every $x \in S_{\mathrm{rem}} \setminus U^*$ has an in-neighbor in $N^+(B^*) \cup N^+(Q_0)$, hence is 2-reached. Finally $2|Q| - n \le 2(|B^*| + |U(B^*)|) - |S| - |N^+(S)| - (|P_0| - |Q_0|) - |S_{\mathrm{rem}}| - |I_{\mathrm{cov}}|$, so if this RHS were $\le 0$ (hence $\le e$ by parity), $2|Q| \le n$, contradiction. $\square$

*Audit sharpness note on `G_guard_cycle(k, m, L)` Catch #3:* Using the conservative $U_{\mathrm{cons}}(B) = \{x \in S_{\mathrm{rem}} : N^-(x) \cap N^+(B) = \emptyset\}$ on $S = H_0$ confirms Lane 165's exact margin $-(3m + 1 + e)$ (`-10` on `(3,3,7)` $n=81$, `-14` on `(3,4,5)` $n=84$). Using the sharp $N^+(Q_0)$-aware $U(B)$ above gives $U(B) = \emptyset$ for all $B \subseteq H_0$ (since $G_0 \subseteq Q_0$ and $G_0 \to H_1 \to L_1 \supseteq S_{\mathrm{rem}}$), tightening the margin to `-40` on $n=81$ and `-38` on $n=84$.

### 1.3 Audit of True $S_{\mathrm{iso,all}}$-Clean-Dom (Cases A/B/C) & Oriented SF Thms 3.1/3.2 — **AIRTIGHT**

- **True $S_{\mathrm{iso,all}}$-Clean-Dom:** If $d^+(v) \ge 1$ and $N^+(v) \subseteq N^+(S_{\mathrm{iso,all}}(v))$, pick inclusion-minimal $A \subseteq S_{\mathrm{iso,all}}$ with $N^+(v) \subseteq N^+(A)$ (so $|A| \le d^+(v)$ and $|A| \le |S_{\mathrm{iso,all}}|$). Then $A \cup Q_0$ is independent and 2-reaches $V \setminus (R_{\mathrm{sf}} \cup \{v\})$.
  - *Case A ($v$ is 2-reached by $A \cup Q_0$):* $Q = A \cup Q_0 \cup Q_R$ is a QK with $2|Q| - n \le (|A|-d^+(v)) + (|A|-|S_{\mathrm{iso,all}}|) - 1 - (|P_0|-|Q_0|) \le -1$.
  - *Case B ($v$ not 2-reached by $A \cup Q_0$ and $N^-(v) \cap R_{\mathrm{sf}} = \emptyset$):* Then $N^-(v) \cap (Q_0 \cup R_{\mathrm{sf}}) = \emptyset$, killed by Theorem 1.1.
  - *Case C ($v$ not 2-reached by $A \cup Q_0$ and $N^-(v) \cap R_{\mathrm{sf}} \ne \emptyset$):* $R' = R_{\mathrm{sf}} \cup \{v\}$ is source-free of order $< n$; taking a small QK $Q'$ of $R'$ gives $Q = A \cup Q_0 \cup Q'$ independent (since $A \cup Q_0 \not\to v$ as $v$ is not 2-reached) with $2|Q| - n \le (|A|-d^+(v)) + (|A|-|S_{\mathrm{iso,all}}|) - (|P_0|-|Q_0|) \le 0$.
- **Lane 165 Thms 3.1 & 3.2:** Both confirmed 100% airtight (and strengthened substantially in Section 3 below).
- **Computational verification (Suite 1):** 150/150 Hit-Cap lifts + 33 sinks + deterministic digon-leaf & sink edge cases; 200/200 Multi-Seed CL fixed-point lifts; 120/120 True Clean-Dom lifts (`A=111, B=6, C=3`, `I_cov-only=105`); exact confirmation of all 3 catches on `G_guard_cycle(3,3,7)` (`63/63` leaves killed by both True Clean-Dom and Hit-Cap with $2|Q| \le n - 21$) and `(3,4,5)` (`60/60` leaves killed, $2|Q| \le n - 20$).

---

## 2. Target 2: The Reopened Big Question — Oriented SF Passing (Full Thm 2.1+ $\wedge$ Hit-Cap $\wedge$ True Clean-Dom)

### 2.1 Proved Impossibility Theorem for All Closed Independent Leaf/Multi-Parent Families

**Theorem 2.A (Universal Independent-Set Self-Triggering Exclusion via 1-Seed Hit-Capability):**  
Let $D = (V, A)$ be any oriented source-free minimum-order counterexample to SQK (arbitrary $n, \Delta^+, \Delta^-$, arbitrary sinks). Then $D$ contains **no** nonempty independent set $\mathcal{L} \subseteq V$ such that
$$\forall v \in \mathcal{L},\ \exists u \in \mathcal{L} \text{ with } N^-(u) \subseteq N^+(v).$$
Equivalently, in every nonempty independent set $\mathcal{L}$ of $D$, at least one vertex $v \in \mathcal{L}$ satisfies $S_{\mathrm{init}}(v) \cap \mathcal{L} = \emptyset$.

*Proof:* Suppose such a nonempty independent set $\mathcal{L}$ exists. Define the trigger digraph $\Gamma$ on $\mathcal{L}$ with arc $v \to u$ iff $N^-(u) \subseteq N^+(v)$. Since $D$ is oriented and source-free, $N^-(v) \cap N^+(v) = \emptyset$ and $N^-(v) \ne \emptyset$, so $\Gamma$ is loopless. By hypothesis $\delta^+(\Gamma) \ge 1$, so $\Gamma$ contains a directed cycle $v_0 \to v_1 \to \dots \to v_{t-1} \to v_0$ with $t \ge 2$.

Seed at $v_0 \in \mathcal{L}$ and execute a greedy peeling of $H_0(v_0)$ that first processes $v_1, v_2, \dots, v_{t-1}$ in order: at stage $i \in \{1, \dots, t-1\}$, if $N^+_R(v_i) \ne \emptyset$ pick $v_i$ into $Q_0$ (deleting $v_i$ and adding $N^+_R(v_i)$ to $P_0$); otherwise skip $v_i$. We claim by induction on $i$ that at stage $i$:
1. $v_i \in R$ and $N^-_R(v_i) = \emptyset$ (so $v_i$ is a valid source in $R$), and
2. after stage $i$, $N^+(v_i) \subseteq N^+(v_0) \cup P_0$.

Since $\mathcal{L}$ is an independent set, no vertex of $\mathcal{L}$ lies in $N^+(v_0)$ or in $N^+(v_j)$ for any $j < i$; hence no $v_i$ ($i \ge 1$) is ever deleted into $N^+(v_0) \cup P_0$, and $v_0 \notin N^+(v_i)$. For $i = 1$, $v_0 \to v_1$ in $\Gamma$ gives $N^-(v_1) \subseteq N^+(v_0)$, so $v_1$ is a source in $H_0(v_0)$; whether $v_1$ is picked into $Q_0$ or skipped (because $N^+_R(v_1) = \emptyset$), after stage 1 every out-neighbor of $v_1$ lies in $N^+(v_0) \cup P_0$. For $i > 1$, induction gives $N^-(v_i) \subseteq N^+(v_{i-1}) \subseteq N^+(v_0) \cup P_0$, so $v_i$ is a source in $R$, and after stage $i$ we have $N^+(v_i) \subseteq N^+(v_0) \cup P_0$.

After stage $t - 1$, $v_{t-1} \to v_0$ in $\Gamma$ yields $N^-(v_0) \subseteq N^+(v_{t-1}) \subseteq N^+(v_0) \cup P_0$. Because $D$ is oriented, $N^-(v_0) \cap N^+(v_0) = \emptyset$, forcing $N^-(v_0) \subseteq P_0(v_0)$. Since $P_0$ only grows during the remainder of greedy peeling, $N^-(v_0) \cap (Q_0(v_0) \cup R_{\mathrm{sf}}(v_0)) = \emptyset$, contradicting 1-Seed Hit-Capability (Theorem 1.1). $\square$

**Consequences of Theorem 2.A:**
- Simultaneously rules out `G_guard_cycle(k,m,L)`, `G_guard_tourn(k,m,L)`, pair-leaf constructions (`pair_leaves`), asymmetric tournament-hub constructions (`asym_tourn`), and **every** multi-parent / block-design / hypergraph hub-leaf construction in which the leaves form an independent set $\mathcal{L}$ with every leaf triggering at least one other leaf in $\mathcal{L}$.
- Combined with the **Exact Regularity Barrier** from averaging arcs leaving $N^+(v)$:
  $$\Delta^+(D) \cdot d^+(v) \ge \sum_{w \in N^+(v)} d^+(w) \ge \sum_{x \in S_{\mathrm{init}}(v)} d^-(x) \ge \delta^-(D) \cdot (d^+(v) + 2 + e) \implies \frac{\Delta^+(D)}{\delta^-(D)} \ge 1 + \frac{2+e}{d^+(v)} > 1,$$
  every regular (hence every vertex-transitive / circulant) digraph fails Full Theorem 2.1+ directly.

### 2.2 Bounded 4-Order C++17 Simulated Annealing Results (Heuristic Scope Only)

Running `sa_target2_multi.cpp` under `timeout 30s` per configuration (checking 4 deterministic peeling orders `min`, `max`, `min_dout`, `max_dout` at every vertex):

| Config $(n, \delta^-_{\min}, \delta^+_{\min}, \Delta^+_{\max})$ | Restarts $\times$ Steps | Best Score | `thm21` | `hit` | `cd` | `sf` | `sink` | `extra` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `(16, 1, 1, 64)` | $4 \times 10{,}000$ | 63 | 63 | 0 | 0 | 0 | 0 | 0 |
| `(21, 1, 1, 64)` | $4 \times 10{,}000$ | 64 | 64 | 0 | 0 | 0 | 0 | 0 |
| `(24, 2, 1, 64)` | $4 \times 10{,}000$ | 115 | 115 | 0 | 0 | 0 | 0 | 0 |
| `(30, 1, 1, 64)` | $4 \times 10{,}000$ | 127 | 127 | 0 | 0 | 0 | 0 | 0 |
| `(18, 1, 2, 6)` | $4 \times 10{,}000$ | 89 | 89 | 0 | 0 | 0 | 0 | 0 |
| `(24, 1, 2, 6)` | $4 \times 10{,}000$ | 120 | 120 | 0 | 0 | 0 | 0 | 0 |
| `(30, 1, 2, 6)` | $4 \times 10{,}000$ | 155 | 155 | 0 | 0 | 0 | 0 | 0 |

**Honest scope:** These SA runs evaluate 4 deterministic peeling orders on bounded $n \le 30$; they are exploratory evidence only, not an exhaustive proof. Whether ANY oriented sink-free digraph (with non-independent leaf layers or mixed triggers) satisfies Full Thm 2.1+ $\wedge$ 1-Seed Hit-Cap $\wedge$ True $S_{\mathrm{iso,all}}$-Clean-Dom remains **OPEN**.

---

## 3. Target 3: Pushing Even-Order Oriented Sink-Free $\Delta^+ \le 6$ (and $\Delta^+ \le 7$)

We establish three new unconditional theorems that push the even-order oriented sink-free minimum-out-degree barrier all the way to $\Delta^+ \le 7$ (closing $\delta^+(D) \ge 2$ for even-$n$ oriented SF $\Delta^+ \le 6$ and $\Delta^+ \le 7$).

### 3.1 Lemma 3.1 (Even-$n$ Dominated-Vertex Exclusion)

**Lemma 3.1:** Let $D = (V, A)$ be an **even-order** ($n = 2k$) source-free minimum-order counterexample to SQK (arbitrary digons and sinks). Then $D$ contains no two distinct vertices $x, y \in V$ with
$$N^-_D(x) = N^-_D(y) \quad \text{and} \quad N^+_D(x) \subseteq N^+_D(y).$$

*Proof:* Since $D$ is loopless, $y \notin N^-(y) = N^-(x)$ and $y \notin N^+(y) \supseteq N^+(x)$, so $x$ and $y$ are non-adjacent in both directions. Let $D' = D - \{x\}$. Every $z \in N^+(x) \subseteq N^+(y)$ retains in-neighbor $y \in D'$, so $D'$ is source-free of odd order $n - 1 = 2k - 1$. By minimality of $D$, $D'$ has a quasi-kernel $Q'$ with $2|Q'| \le 2k - 1$; since $2|Q'|$ is even, $2|Q'| \le 2k - 2 = n - 2$.
- *Case 1 ($y \notin Q'$):* $y$ is 1- or 2-reached from $Q'$ in $D'$ via an in-neighbor $u \in N^-(y) = N^-(x)$, so $Q'$ also 1- or 2-reaches $x$. Thus $Q'$ is a QK of $D$ with $2|Q'| \le n - 2 < n$.
- *Case 2 ($y \in Q'$):* Since $N^-(x) = N^-(y)$ and $N^+(x) \subseteq N^+(y)$ and $Q'$ is independent with $y \in Q'$, $Q := Q' \cup \{x\}$ is independent, 2-reaches all of $V$, and satisfies $2|Q| = 2|Q'| + 2 \le n$.
Both cases contradict $D$ being a counterexample. $\square$

### 3.2 Theorem 3.B (Universal $S_v$-Union Bound)

**Theorem 3.B:** Let $D = (V, A)$ be any source-free minimum-order counterexample to SQK (arbitrary digons, sinks, parity $e = \mathbf{1}[n \text{ even}]$). For every $v \in V$, let $U(v) := \bigcup_{x \in S_{\mathrm{init}}(v)} N^+_{H_0(v)}(x)$. Then
$$|U(v)| \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e.$$

*Proof:* Every $y \in S_{\mathrm{init}}(v)$ has $N^-_{H_0(v)}(y) = \emptyset$, so $S_{\mathrm{init}}(v)$ is independent and disjoint from $U(v)$. Execute a greedy peeling of $H_0(v)$ that prioritizes vertices of $S_{\mathrm{init}}(v)$ while any $x \in S_{\mathrm{init}}(v)$ has $N^+_R(x) \ne \emptyset$, and then continues arbitrarily. Suppose this prefix picks $r$ vertices of $S_{\mathrm{init}}(v)$ into $Q_0$. Because $S_{\mathrm{init}}(v) \cap U(v) = \emptyset$, no vertex of $S_{\mathrm{init}}(v)$ is deleted as an out-neighbor, and when the prefix stops every vertex of $U(v)$ has been placed into $P_0$. Thus after step $r$, $|Q_0| = r$, $|P_0| = |U(v)|$, and all remaining $|S_{\mathrm{init}}(v)| - r$ vertices of $S_{\mathrm{init}}(v)$ are isolated in $R$ and stay in $S_{\mathrm{rem}}(v)$. Since every subsequent peeling step increases $|P_0| - |Q_0|$ by $\ge 0$, at termination $|S_{\mathrm{rem}}(v)| = |S_{\mathrm{init}}(v)| - r$ and $|P_0| - |Q_0| \ge |U(v)| - r$. Substituting into Full Theorem 2.1+ gives
$$|S_{\mathrm{init}}(v)| - r = |S_{\mathrm{rem}}(v)| \ge d^+(v) + 2 + e + (|P_0| - |Q_0|) \ge d^+(v) + 2 + e + |U(v)| - r.$$
The $-r$ terms cancel identically, yielding $|U(v)| \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e$. $\square$

### 3.3 Theorem 3.A & Corollaries 3.A–3.B (Even-$n$ Leaf-Count Barrier $\ell(w) \ge 8$ and $\delta^+(D) \ge 2$ for $\Delta^+ \le 7$)

**Theorem 3.A:** Let $D = (V, A)$ be any **even-order** oriented sink-free minimum-order counterexample to SQK (arbitrary $\Delta^+(D)$). If $d^+(v) = 1$ with $N^+(v) = \{w\}$, then
$$\ell(w) \ge 8 \quad (\text{and hence } d^+(w) \ge 8).$$

*Proof:* Since $D$ is oriented and $v \to w$, $w \not\to v$, so $S_{\mathrm{init}}(v) = L(w)$ (all $\ell(w)$ leaves of $w$ in $D$). Every $x \in L(w)$ has $N^+_D(x) \subseteq U(v) \cup \{v\}$ (as $w \to x \implies x \not\to w$), $N^+_D(x) \ne \emptyset$ (sink-free), and $N^+_D(x) \ne \{v\}$ (else $d^+(x) = 1$ with $N^+(x) = \{v\}$ forces $\ell(v) \ge 5$ by Lane 165 Thm 3.1, contradicting $d^+(v) = 1$).

By Lemma 3.1, since all $x \in L(w)$ share $N^-_D(x) = \{w\}$, the family $\{N^+_D(x) : x \in L(w)\}$ is an **antichain** of nonempty subsets of $U(v) \cup \{v\}$ excluding $\{v\}$. By Theorem 3.B (with $d^+(v) = 1, e = 1$), $|U(v)| \le \ell(w) - 4$. Comparing $\ell(w)$ with the exact maximum antichain size $\alpha(u)$ on a $(u+1)$-element ground set excluding $\emptyset, \{v\}$:

| $\ell(w)$ | Upper bound $u_{\max} = \ell(w) - 4$ | Max antichain $\alpha(u_{\max})$ | Feasible ($\alpha(u_{\max}) \ge \ell(w)$)? |
| --- | --- | --- | --- |
| $\le 4$ | $0$ | $0$ | **NO** (also killed by Thm 3.1) |
| $5$ | $1$ | $1$ | **NO** ($1 < 5$) |
| $6$ | $2$ | $3$ | **NO** ($3 < 6$) |
| $7$ | $3$ | $\binom{4}{2} = 6$ | **NO** ($6 < 7$) |
| $8$ | $4$ | $\binom{5}{2} = 10$ | First feasible value ($10 \ge 8$) |

Hence $\ell(w) \ge 8$. $\square$

**Corollary 3.A:** Every even-order oriented sink-free minimum-order counterexample $D$ to SQK with **$\Delta^+(D) \le 7$** (and in particular **$\Delta^+(D) \le 6$**) satisfies **$\delta^+(D) \ge 2$**.

**Corollary 3.B:** In any even-order oriented sink-free minimum-order counterexample $D$ (arbitrary $\Delta^+$), every vertex $v$ with $d^+(v) = 2$ satisfies $|S_{\mathrm{init}}(v)| \ge 6$ and $|U(v)| \ge 1$ (since $|S_{\mathrm{init}}(v)| \le 5$ forces $|U(v)| \le 0 \implies Q_0(v) = \emptyset$, contradicting Lane 165 Thm 3.2).

### 3.4 Remaining Open Frontier for Even-$n$ Oriented Sink-Free $\Delta^+ \le 6$

Full integral SQK for even-$n$ oriented sink-free $\Delta^+ \le 6$ is now reduced to oriented digraphs with **$2 \le d^+(v) \le 6$** for all $v$, satisfying Full Thm 2.1+, 1-Seed Hit-Capability, True $S_{\mathrm{iso,all}}$-Clean-Dom, Even-$n$ Dominated-Vertex Exclusion, Universal Multi-Seed CL Repair, Theorem 2.A, and $|S_{\mathrm{init}}(v)| \ge 6, |U(v)| \ge 1$ at every $d^+(v) = 2$ vertex. Closing $d^+(v) \ge 2$ for $\Delta^+ \le 6$ remains **OPEN**.
