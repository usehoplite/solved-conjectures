# SQK Lane 165 Report: Independent Audit of Lane 162, Universal Multi-Seed CL Repair & Hit-Capability, and Oriented Sink-Free $\Delta^+ \le 6$

**Scope:** All work is self-contained under `scratch/sqk-lane-multiseed-cl-and-l162-audit/` (zero tracked repository or Lean files modified). Every mathematical claim is verified in exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (4/4 suites, exit code 0).

---

## 1. Independent Audit of Lane 162 (`sc_a1238072a62257f630e2ccd1f1b9adabf0cdb9c7b84fdcb7ead26405abe1fac6`) — 3 Exact Catches Found

We independently reconstructed `G_guard_cycle(k, m, L)` ($k \ge 3, m \ge 3, L \ge 2$, order $n = km(L+2)$) and verified `(3,3,7)` ($n = 81$ odd), `(3,4,5)` ($n = 84$ even), `(3,4,6)` ($n = 96$ even), and `(3,5,5)` ($n = 105$ odd) across 4 deterministic (`min`, `max`, `max_out`, `min_out`) and 3 randomized greedy source-peeling orders.

### Confirmed Airtight from Lane 162
- **Graph structure:** Zero digons, zero sinks, zero sources, zero transitive-out arcs; exact degrees $\Delta^+ = m + L$ (`10` on `(3,3,7)`, `9` on `(3,4,5)`) and $\Delta^- = 2m + (m-1)L$ (`20` on `(3,3,7)`, `23` on `(3,4,5)`).
- **Full Theorem 2.1+ inequality:** $|S_{\mathrm{rem}}(v)| \ge d^+(v) + 2 + (|P_0(v)| - |Q_0(v)|) + |I_{\mathrm{cov}}(v)| + e$ ($e = \mathbf{1}[n \text{ even}]$) holds at every vertex across all peeling orders iff $(m-2)(L-1) \ge m + 3 + e$ (exact min margin `0` on `(3,3,7)` and `(3,4,5)`, `+2` on `(3,4,6)`, `+4` on `(3,5,5)`).
- **Weakened $S_{\mathrm{rem}}$-Clean-Dom:** $N^+(v) \not\subseteq N^+(S_{\mathrm{rem}}(v))$ holds at all vertices (`0` fails).
- **Exact guarded-hub-leaf `Fraction` barrier:** $\min_{m \ge 3}\left(m + 2 + \frac{5}{m-2}\right) = \frac{17}{2} > 8$ ($\Delta^+ \ge 9$, achieved at $m = 4$), raising the unguarded barrier $\min_{m \ge 3}\left(m + 1 + \frac{3}{m-2}\right) = \frac{13}{2} > 6$ ($\Delta^+ \ge 7$) by $+2$.

### Three Exact Audit Catches on Lane 162

| Catch | Lane 162 Claim | Exact Verified Reality | Impact |
|---|---|---|---|
| **Catch #1 (Clean-Dom)** | `G_guard_cycle` passes Universal Clean-Source Domination Exclusion (`0/81`, `0/84` fails) | **FALSE under true $S_{\mathrm{iso,all}}$-Clean-Dom** ($S_{\mathrm{iso,all}} = S_{\mathrm{rem}} \cup I_{\mathrm{cov}}$): fails at **all $kmL$ leaves** (`63/81` on `(3,3,7)`, `60/84` on `(3,4,5)`). At any leaf $v = \ell_{c,j,t}$, parent $h_{c,j} \in P_0(v)$ places all $L-1$ sibling leaves into $I_{\mathrm{cov}}(v) \subseteq S_{\mathrm{iso,all}}(v)$ with $N^+(v') = N^+(v)$. Case A lift $Q = \{v'\} \cup Q_0 \cup Q_R$ gives a valid QK with $2\|Q\| \le n - 2$. | Refutation of *"no oriented SF digraph passes both Thm 2.1+ and True Clean-Dom"* is **WITHDRAWN / REOPENED**; Lane 162 only checked the strictly weaker $S_{\mathrm{rem}}$-Clean-Dom. |
| **Catch #2 (1-Seed Hit-Cap)** | `G_guard_cycle` survives 1-Seed CL Repair | **FALSE:** Even without Clean-Dom, every leaf $v = \ell_{c,j,t}$ has $N^-(v) = \{h_{c,j}\} \subseteq P_0(v)$, so $N^-(v) \cap (Q_0(v) \cup R_{\mathrm{sf}}(v)) = \emptyset$. Thus $Q = Q_0(v) \cup Q_R \cup \{v\}$ is **always** independent and a valid QK with $2\|Q\| \le n - 21$ (`n=81`) / $n - 20$ (`n=84`). | Kills every `G_guard_cycle(k,m,L)` (and every `G(k,m,L)`) at all $kmL$ leaves using **1-Seed CL Repair alone** (no multi-seed needed!). |
| **Catch #3 ($m$-Seed Margin)** | $m$-Seed on $H_0$ gives margin $-(m+3+e)$ (`-6` on `n=81`, `-8` on `n=84`) | **EXACT MARGIN IS $-(3m + 1 + e)$** (`-10` on `n=81`, `-14` on `n=84`, achieved at $B = \emptyset$; any $B \neq \emptyset$ has $U(B) = \emptyset$ and margin $\le -2mL + m - 3 - e$). | Conclusion ($m$-Seed on $H_0$ kills `G_guard_cycle`) holds even more strongly; formula corrected. |

---

## 2. Target 2: Universal Multi-Seed CL Repair, 1-Seed Hit-Capability, and True $S_{\mathrm{iso,all}}$-Clean-Dom

### Theorem 2.1 (Universal Multi-Seed CL Repair Exclusion — Arbitrary Digons & Sinks, Odd & Even $n$)
Let $D = (V, A)$ be a minimum-order counterexample to Full Integral SQK of order $n$ ($e = \mathbf{1}[n \text{ even}]$). Let $S \subseteq V$ be any nonempty independent set, and run any greedy non-isolated source peeling on $H_0(S) = D - N^+[S]$ to obtain the partition
$$V = S \sqcup N^+(S) \sqcup Q_0 \sqcup P_0 \sqcup I_{\mathrm{cov}} \sqcup S_{\mathrm{rem}} \sqcup R_{\mathrm{sf}},$$
where $S_{\mathrm{iso,all}} = I_{\mathrm{cov}} \sqcup S_{\mathrm{rem}}$ is the set of all isolated vertices remaining after peeling, $I_{\mathrm{cov}} = \{w \in S_{\mathrm{iso,all}} : N^-(w) \cap P_0 \neq \emptyset\}$, $S_{\mathrm{rem}} = S_{\mathrm{iso,all}} \setminus I_{\mathrm{cov}}$, and $R_{\mathrm{sf}}$ is source-free.

Then there **must** exist a subset $B \subseteq S$ such that, setting $U(B) := \{w \in S_{\mathrm{rem}} : N^-(w) \cap N^+(B) = \emptyset\}$:
1. **(C1 — Independence):** $N^+(U(B)) \cap B = \emptyset$,
2. **(C2 — Hit-Realizability):** $B \cap N^+(Q_0) = \emptyset$ and $S \setminus B \subseteq N^+(Q_0 \cup R_{\mathrm{sf}} \cup U(B))$,
3. **(Exact Size Bound):**
   $$2|U(B)| - |S_{\mathrm{rem}}| \ge |N^+(S)| + |S| - 2|B| + (|P_0| - |Q_0|) + |I_{\mathrm{cov}}| + 1 + e.$$

**Proof.** By minimality of $D$, $R_{\mathrm{sf}}$ has a quasi-kernel $Q_R$ with $2|Q_R| \le |R_{\mathrm{sf}}|$. Let $Q_{\mathrm{base}} = Q_0 \cup Q_R$; by peeling invariants, $Q_0$ and $Q_R$ are independent with zero arcs in either direction between $Q_0$ and $S_{\mathrm{iso,all}} \cup R_{\mathrm{sf}}$, and zero arcs in either direction between $S_{\mathrm{iso,all}}$ and $R_{\mathrm{sf}}$. Initialize $B \leftarrow S \setminus N^+(Q_{\mathrm{base}})$ and $U \leftarrow \emptyset$. While there exists $w \in S_{\mathrm{rem}} \setminus U$ with $N^-(w) \cap N^+(B) = \emptyset$, set $U \leftarrow U \cup \{w\}$ and $B \leftarrow B \setminus N^+(w)$. This terminates with $U = U(B)$, satisfying (C1) and (C2).
- **Independence (both directions):** $Q_{\mathrm{base}}$ has no arcs to/from $U \subseteq S_{\mathrm{iso,all}}$ or $B \subseteq S \setminus N^+(Q_{\mathrm{base}})$ (and $S \not\to H_0(S)$); $B \subseteq S$ and $U \subseteq S_{\mathrm{iso,all}}$ are independent; $B \not\to U$ (since $U \subseteq H_0(S)$); and $U \not\to B$ by (C1). Thus $Q = Q_{\mathrm{base}} \cup B \cup U$ is independent.
- **2-Reachability:** $Q_0 \cup P_0 \cup I_{\mathrm{cov}}$ is $\le 2$-reached from $Q_0$; $R_{\mathrm{sf}}$ is $\le 2$-reached from $Q_R$; $S \setminus B$ is $1$-reached from $Q_{\mathrm{base}} \cup U$ (so $N^+(S \setminus B)$ is $2$-reached); $B$ is $0$-reached and $N^+(B)$ is $1$-reached; $U$ is $0$-reached; and every $w \in S_{\mathrm{rem}} \setminus U$ has $N^-(w) \cap N^+(B) \neq \emptyset$, so is $2$-reached from $B$.
- **Size:** Since $D$ is a counterexample, $2|Q| \ge n + 1 + e$. Substituting $|Q| = |Q_0| + |Q_R| + |B| + |U|$, $2|Q_R| \le |R_{\mathrm{sf}}|$, and $n = |S| + |N^+(S)| + |Q_0| + |P_0| + |I_{\mathrm{cov}}| + |S_{\mathrm{rem}}| + |R_{\mathrm{sf}}|$ yields the exact size bound. $\square$

### Corollary 2.2 (Universal 1-Seed Hit-Capability / No-Free-Seed Exclusion)
Taking $S = \{v\}$ (any non-sink $v$) in Theorem 2.1: if $B = \{v\}$, then $U(B) = \emptyset$ and the size bound reads $-|S_{\mathrm{rem}}| \ge d^+(v) - 1 + (|P_0| - |Q_0|) + |I_{\mathrm{cov}}| + 1 + e \ge 1$, impossible. Hence $B = \emptyset$ is forced, so (C2) forces
$$N^-(v) \cap \bigl(Q_0(v) \cup R_{\mathrm{sf}}(v)\bigr) \neq \emptyset.$$
In particular, for every leaf $v \in W_1$ (unique parent $h$), **$h \in Q_0(v) \cup R_{\mathrm{sf}}(v)$** ($h$ can never lie in $P_0(v)$, $S_{\mathrm{iso,all}}(v)$, or $N^+(v)$).

### Theorem 2.3 (True Universal $S_{\mathrm{iso,all}}$-Clean-Source Domination Exclusion — Arbitrary Digons & Sinks)
In any min-CE $D$, for every non-sink $v$ and every greedy peeling of $H_0(v)$, $N^+(v) \not\subseteq N^+(S_{\mathrm{iso,all}}(v))$ where $S_{\mathrm{iso,all}}(v) = S_{\mathrm{rem}}(v) \cup I_{\mathrm{cov}}(v)$.

**Proof (exact 3-case lift).** Suppose $N^+(v) \subseteq N^+(S_{\mathrm{iso,all}})$ and pick inclusion-minimal $A \subseteq S_{\mathrm{iso,all}}$ with $N^+(v) \subseteq N^+(A)$. Then $|A| \le \min(d^+(v), |S_{\mathrm{iso,all}}|)$, so $2|A| \le d^+(v) + |S_{\mathrm{iso,all}}|$, and $A \cup Q_0$ already $\le 2$-reaches $N^+(v) \cup Q_0 \cup P_0 \cup I_{\mathrm{cov}} \cup S_{\mathrm{rem}}$.
- **Case A ($v$ is $\le 2$-reached by $A \cup Q_0$):** $Q = A \cup Q_0 \cup Q_R$ is a QK with $2|Q| \le d^+(v) + |S_{\mathrm{iso,all}}| + 2|Q_0| + |R_{\mathrm{sf}}| = n - 1 - (|P_0|-|Q_0|) \le n - 1 < n$.
- **Case B ($v$ not $\le 2$-reached by $A \cup Q_0$, $N^-(v) \cap R_{\mathrm{sf}} \neq \emptyset$):** $H'' = D[R_{\mathrm{sf}} \cup \{v\}]$ is proper and source-free; take small QK $Q''$ ($2|Q''| \le |R_{\mathrm{sf}}| + 1$). Since $A \cup Q_0 \not\to v$ (not Case A) and $v \not\to H_0(v)$, $Q = A \cup Q_0 \cup Q''$ is a QK with $2|Q| \le n - (|P_0|-|Q_0|) \le n$.
- **Case C ($v$ not $\le 2$-reached by $A \cup Q_0$, $N^-(v) \cap R_{\mathrm{sf}} = \emptyset$):** Any $u \in N^-(v)$ must lie in $S_{\mathrm{iso,all}} \setminus A$. Setting $A' = A \cup \{u\}$, $|A'| \le \min(d^+(v)+1, |S_{\mathrm{iso,all}}|)$, so $Q = A' \cup Q_0 \cup Q_R$ is a QK with $2|Q| \le n - (|P_0|-|Q_0|) \le n$. $\square$

### Adversarial & Empirical Search for Simultaneous (Thm 2.1+ + Hit-Cap + True Clean-Dom + Multi-Seed)
- **Tournament-hub variant `G_guard_tourn(k, m, L)`:** Turning each hub layer $H_c$ into a regular tournament $T_m$ (eliminating $H_c$ as an independent set) still passes Thm 2.1+ (`(3,3,7)` $n=81$, min `0`; `(3,5,5)` $n=105$, min `+4`), YET still fails **True $S_{\mathrm{iso,all}}$-Clean-Dom** (`63/81`, `75/105`), **1-Seed Hit-Capability** (`63/81`, `75/105`), AND **2-Seed CL Repair on sibling leaf pairs** (`-20` on `n=81`, `-24` on `n=105`).
- **Bounded C++17 SA (`sa_hit_thm21_cleandom.cpp`, `sa_target2_and_d6.cpp`, `timeout 30s`):** Across unseeded runs ($n \in \{15, 21, 27, 33\}$ at $\Delta^+ \le 6$ and $n \in \{25, 35, 45, 55, 65\}$ unbounded) and seeded runs from `G_guard_cycle(3,3,7)` ($n=81$, 6,000 steps, stuck at `score=756, hit=63, cd_iso=63`), **0 oriented sink-free witnesses** passed (Thm 2.1+ $\wedge$ Hit-Cap $\wedge$ True $S_{\mathrm{iso,all}}$-Clean-Dom). This is heuristic evidence (not a proof); existence of such a witness remains **OPEN**.

---

## 3. Target 3: Oriented Sink-Free $\Delta^+(D) \le 6$ — New Unconditional Structural Theorems

### Theorem 3.1 (Universal $d^+(v) = 1$ Leaf-Count & Non-Empty Peeling Theorem — Arbitrary $\Delta^+$)
In any oriented sink-free minimum-order counterexample $D$, for every vertex $v$ with $d^+(v) = 1$ ($N^+(v) = \{w\}$) and every greedy peeling of $H_0(v)$:
1. $Q_0(v) \cap S_v \neq \emptyset$ (at least one leaf of $w$ is non-isolated in $H_0(v)$ and enters $Q_0(v)$),
2. $\ell(w) \ge |S_{\mathrm{rem}}(v)| + |Q_0(v) \cap S_v| \ge 4 + e + (|P_0(v)| - |Q_0(v)|) + |I_{\mathrm{cov}}(v)| \ge 4 + e$.

**Proof.** Since $N^+(v) = \{w\}$, every $s \in S_v$ has $N^-(s) = \{w\}$ (so $S_v \subseteq N^+(w) \cap W_1$, $|S_v| = \ell(w)$). By Thm 2.1+, $\ell(w) \ge |S_{\mathrm{rem}}(v)| \ge 3 + e$, hence every $d^+=1$ vertex points to a vertex of out-degree $\ge 3 + e$. Now every $s \in S_{\mathrm{rem}}(v)$ is isolated in $R$, oriented ($w \to s \implies s \not\to w$), and non-sink ($d^+(s) \ge 1$), so $N^+(s) \subseteq \{v\} \cup P_0(v)$. If $Q_0(v) = \emptyset$ then $P_0(v) = \emptyset$, forcing $N^+(s) = \{v\}$ ($d^+(s) = 1$) and hence $d^+(v) \ge 3 + e$, contradicting $d^+(v) = 1$. Thus $Q_0(v) \neq \emptyset$, so its first peeled vertex $q_1$ lies in $S_v$, disjoint from $S_{\mathrm{rem}}(v)$, giving $\ell(w) \ge |S_{\mathrm{rem}}(v)| + |Q_0(v) \cap S_v| \ge 4 + e + (|P_0| - |Q_0|) + |I_{\mathrm{cov}}|$. $\square$

- **Corollary 3.1a:** Any oriented sink-free min-CE with $\Delta^+(D) \le 3$ (all $n$) or even-$n$ $\Delta^+(D) \le 4$ has $\delta^+(D) \ge 2$.
- **Corollary 3.1b (Even-$n$ $\Delta^+ \le 6$ Sperner-Peeling Bound):** In any even-$n$ oriented sink-free min-CE with $\Delta^+(D) \le 6$, any $d^+(v) = 1$ vertex ($N^+(v) = \{w\}$) forces $\ell(w) \in \{5, 6\}$, $(|P_0|-|Q_0|) + |I_{\mathrm{cov}}| + (|Q_0 \cap S_v| - 1) \le 1$, and by Even-$n$ Dominated-In-Twin + Sperner's theorem on $\{v\} \cup P_0(v)$ (verified exact max antichains excluding $\emptyset, \{v\}$: `1` for $|P_0|=1$, `3` for $|P_0|=2$, `6` for $|P_0|=3$), $|P_0(v)| \ge 3$ and $|Q_0(v)| \ge 2$.

### Theorem 3.2 (Universal $d^+(v) = 2$ Zero-Peeling / Even-$n$ Exclusion — Arbitrary $\Delta^+$)
In any oriented sink-free min-CE $D$, if $d^+(v) = 2$ ($N^+(v) = \{w_1, w_2\}$) and $Q_0(v) = \emptyset$:
1. Every $s \in S_{\mathrm{rem}}(v)$ is a leaf ($s \in W_1$): if $N^-(s) = \{w_1, w_2\}$, orientedness forces $N^+(s) = \{v\}$, contradicting Theorem 3.1 ($d^+(v) = 2 < 4 + e$).
2. By Clean-Dom ($N^+(v) \not\subseteq N^+(S_{\mathrm{rem}}(v))$), WLOG $w_2 \notin N^+(S_{\mathrm{rem}}(v))$. Then no leaf of $w_1$ can lie in $S_{\mathrm{rem}}(v)$ (else $N^+(s) = \{v\}$, contradicting Theorem 3.1).
3. Hence all $|S_{\mathrm{rem}}(v)| \ge 4 + e$ vertices of $S_{\mathrm{rem}}(v)$ are leaves of $w_2$ ($\ell(w_2) \ge 4 + e$) with $N^+(s) \in \{\{w_1\}, \{v, w_1\}\}$.
4. **Even-$n$ closure:** Since $\{\{w_1\}, \{v, w_1\}\}$ is a chain, Even-$n$ Dominated-In-Twin forbids $|S_{\mathrm{rem}}(v)| \ge 5 > 1$. **Therefore, in ANY even-$n$ oriented sink-free min-CE (arbitrary $\Delta^+$), every vertex with $d^+(v) \le 2$ has $Q_0(v) \neq \emptyset$.**
5. **$\Delta^+ \le 3$ corollary:** For $\Delta^+(D) \le 3$ (odd or even $n$), $\ell(w_2) \le 3 < 4 + e$ is impossible, so every $d^+(v) = 2$ vertex also has $Q_0(v) \neq \emptyset$.

### Status of Oriented Sink-Free $\Delta^+(D) \le 6$
- **Sharp Weak-2.1 Obstruction:** `C5_2_hub_4leaves_prev` ($n = 25$ odd, $\Delta^+ = \Delta^- = 6$) achieves exact `0` on Weak Thm 2.1, yet is killed by Full Thm 2.1+ (`-12`), 1-Seed Hit-Capability (`20/20` leaves), and True $S_{\mathrm{iso,all}}$-Clean-Dom (`20/20` leaves), with explicit QK $\{0\} \cup L_4$ of size $5 \le 12$.
- **Pseudo-leaf ($d^- = 2$) Barrier:** Symmetric $d^-(\ell) = 2$ hub-leaf graphs require $rL \ge 2r + L + 2 \implies d^+(h) \ge 2r + 2 + \frac{4}{r-1} \ge 10 > 6$ (exact `Fraction` minimum `10` at $r \in \{2, 3\}$).
- **Open Frontier:** Unconditional closure of Full Integral SQK for general oriented sink-free $\Delta^+(D) \le 6$ remains **OPEN** (0 witnesses in bounded C++17 SA, `n = 15..33` + seeded from `C5_2_hub_4leaves_prev` min `thm21_pen = 22`).

---

## 4. Verification Summary (`verify_all.py`)
- **Suite 1:** Independent audit of Lane 162 (`G_guard_cycle(3,3,7)`, `(3,4,5)`, `(3,4,6)`, `(3,5,5)`), 3 exact catches + constructive lifts, exact `Fraction` barrier `17/2 > 8` — **PASS**.
- **Suite 2:** `180` Universal Multi-Seed CL Repair lifts (`174` forced $2|Q| \le n$, arbitrary digons & sinks), `100` 1-Seed Hit-Capability lifts, `72` True $S_{\mathrm{iso,all}}$-Clean-Dom lifts (`A=61, B=9, C=2`, including `37` $I_{\mathrm{cov}}$-only lifts) — **PASS**.
- **Suite 3:** Adversarial `G_guard_tourn(3,3,7)` ($n=81$) & `(3,5,5)` ($n=105$) — **PASS**.
- **Suite 4:** `C5_2_hub_4leaves_prev` ($n=25, \Delta^+ = 6$), exact Sperner antichain bounds `[1, 3, 6]`, exact `Fraction` $d^-=2$ pseudo-leaf barrier `10 > 6` — **PASS**.
