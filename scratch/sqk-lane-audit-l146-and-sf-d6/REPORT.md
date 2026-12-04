# Independent Audit of Lane 146 & Extensions to Sink-Free $\Delta^\pm \le 6$ and Universal Min-CE Reductions

**Scope & Repository Hygiene:** All artifacts live strictly under `scratch/sqk-lane-audit-l146-and-sf-d6/` (`verify_all.py`, `REPORT.md`, `probe_din6_and_kseed.cpp`, `probe_din6_and_dout.cpp`). Zero tracked repository files were modified. Every mathematical claim below is strictly labeled as **(A) PROVED Theorem / Audit**, **(B) Exact Finite Certificate**, or **(C) Empirical Search Evidence (Not Proof)**.

---

## (A) PROVED Theorems & Independent Audits

### A.1 Independent Audit of Lane 146 (`sc_66b2474b88b36bfcd6308808fa81c9f37eeb439f6f0346763d198d296093aa15`)

1. **Lane 146 Theorem 1.1 (Unconditional Closure of Oriented Sink-Free $\Delta^-(D) \le 5 + e$ on Theorem 2.1+) — VERDICT: CONCLUSION 100% AIRTIGHT; ONE LOCAL LEMMA REFINEMENT.**
   - **Statement:** No finite oriented, source-free, sink-free digraph $D = (V, A)$ with $\Delta^-(D) \le 5 + e$ ($e = \mathbf{1}[n \text{ even}]$) satisfies Theorem 2.1+ at every vertex $v \in V$.
   - **Audit Catch & Repair:** The intermediate claim "$d^+(v) \ge 2$ on all of $V_0$" is **false as stated** for oriented sink-free digraphs: if $v \in V_0$ ($Q_0(v) = \emptyset$) and $d^+(v) = 1$ (say $N^+(v) = \{w\}$), then every $s \in S_v$ satisfies $N^-(s) = \{w\}$ and (by oriented + sink-free + $Q_0(v) = \emptyset$) $N^+(s) = \{v\}$, so $S_v \subseteq N^-(v)$. This is realized by the 9-vertex oriented sink-free digraph `V0_Dout1_Witness_9` (Section B.1), where $v = 0 \in V_0$ has $d^+(0) = 1, d^-(0) = 3$, and $|S_{\mathrm{iso}}(0)| = 3 = d^+(0) + 2$.
   - **Repaired Lemma (100% Airtight):** Any $v \in V_0$ with $d^+(v) = 1$ satisfies $S_v \subseteq N^-(v)$, hence $d^-(v) \ge |S_v| \ge d^+(v) + 2 + e = 3 + e \ge 3$. Consequently, **$d^+(v) \ge 2$ holds on all of $(W_1 \cup W_2) \cap V_0$**, which is the exact set of $V_0$ vertices that ever send positive charge in the $\{1, \frac{1}{2}\}$-discharging!
   - **Exact Discharging Verification:** With initial charge $c(v) = \mu(v) - d^-(v) - 2 - e - \mathbf{1}_{v \in V_1}$ ($\sum c(v) \ge 0$, $\mu(v) = \min_{w \in N^-(v)} d^-(w) \le 5 + e$), every $v \in W_1$ sends $+1$ along each out-arc and every $v \in W_2 \cap V_0$ with $c(v) > 0$ sends $+\frac{1}{2}$ along each out-arc. Exhaustive exact `Fraction` verification across all `376` states $(e, d^-, \mu, \mathbf{1}_{v \in V_1}, a_1, a_2)$ confirms $c'(v) \le 0$ everywhere, $c'(v) \le -1$ if $a_1 \ge 1$, and $c'(v) \le -\frac{1}{2}$ if $a_1 = 0, a_2 \ge 1$. Since $\sum c'(v) \ge 0$, no charge can flow, so $c(v) = 0$ for all $v$; evaluating at $v^*$ maximizing $d^-(v^*)$ gives $\mu(v^*) \le d^-(v^*) \implies c(v^*) \le -2 - e < 0$, contradiction.

2. **Lane 146 Theorem 1.2 ($\Delta^+ \le 2$ Closure, $\delta^+ \ge 2$ for $\Delta^+ \le 3$, and Asymmetric $G$-Family $\frac{13}{2} > 6$ Barrier) — VERDICT: 100% AIRTIGHT.**
   - For $\Delta^+(D) \le 2$: $|S_v| \le \sum_{w \in N^+(v)} d^+(w) \le 2 d^+(v)$ forces $d^+(v) = 2$, $e = 0$, $Q_0(v) = \emptyset$, and $S_v \subseteq N^-(v)$ of size $4$ at every $v$, contradicting $|A| = 2n < 4n$.
   - For $\Delta^+(D) \le 3$: $d^+(v) = 1$ ($N^+(v) = \{w\}$) forces $e = 0$, $|S_{\mathrm{iso}}(v)| = 3$, $v \in V_0$, and every $s \in S_{\mathrm{iso}}(v)$ has $N^+(s) = \{v\}$ ($d^+(s) = 1$), giving $|S_{\mathrm{iso}}(s)| \le d^+(v) = 1 < 3$, contradiction.
   - For generalized asymmetric $G$-graphs: averaging the leaf inequality $\sum_{j'} L_{c, j'} \ge 2 L_{c, j} + m_c + 1 + e$ gives $\overline{L}_c \ge 1 + \frac{3 + e}{m_c - 2}$ ($m_c \ge 3$) and $\frac{1}{k}\sum_c \overline{d^+}(H_c) \ge \min_{m \ge 3}(m + 1 + \frac{3}{m - 2}) = \frac{13}{2} > 6$ (exact `Fraction` minimum attained at $m = 4$; even-$n$ minimum is $7$).

3. **Lane 146 Theorems 2.1 & 2.2 (Even-$n$ Dominated-In-Twin & All-$n$ Arc-Dominated Vertex Exclusion, Arbitrary Digons & Sinks) — VERDICT: 100% AIRTIGHT.**
   - **Digon & Source-Free Edge-Case Verification:** Suppose $u \ne v$ satisfy $N^-(u) \subseteq N^-(v)$ and $N^+(v) \subseteq N^+(u)$ in a loopless source-free digraph $D$. Because $u \notin N^+(u)$ (looplessness), $N^+(v) \subseteq N^+(u)$ **automatically forces $v \not\to u$** (so $(u, v)$ cannot be a digon). If $w \in V(D) \setminus \{v\}$ had $N^-_D(w) = \{v\}$, then $w \in N^+(v) \subseteq N^+(u)$ and $w \ne u$ (since $u \notin N^+(v)$), so $u \to w$ remains an arc of $D - \{v\}$. Thus **$D - \{v\}$ is automatically source-free** under arbitrary digons and sinks.
   - Minimality yields a QK $Q'$ of $D - \{v\}$ of size $\le \lfloor (n-1)/2 \rfloor$. If $u \notin Q'$, any length-$\le 2$ path from $Q'$ to $u$ transfers to $v$ via $N^-(u) \subseteq N^-(v)$. If $u \in Q'$ and $u \to v$ (Theorem 2.2), $Q'$ already 1-reaches $v$ (all $n$). If $u \in Q'$ and $u, v$ are non-adjacent (Theorem 2.1) and $Q'$ does not 2-reach $v$, then $N^+(v) \cap Q' \subseteq N^+(u) \cap Q' = \emptyset$, so $Q' \cup \{v\}$ is a QK of $D$ of size $\le \lfloor (n-1)/2 \rfloor + 1 = n/2$ for even $n$ (contradiction), and forces $|Q'| = (n-1)/2, u \in Q'$ for odd $n$.

4. **Lane 146 Theorem 2.3 (Universal $k$-Seed CL Repair Upper-Bound Obstruction) — VERDICT: 100% AIRTIGHT.**
   - Immediate 1-line corollary of Lane 141 Theorem 2.3 (with Lane 143's parity-corrected base condition $\Sigma(A) \ge k - e$, since $\lfloor (n + k - \Sigma(A))/2 \rfloor \le \lfloor n/2 \rfloor \iff \Sigma(A) \ge k - e$): for any independent set $A$ of size $k \ge 1$ with $\Sigma(A) \ge k - e$, the non-empty subset $B' \subseteq A$ ($|B'| \ge 1$) forces $|S_{\mathrm{iso}}(A)| \ge |N^+(A)| - k + 3 + e + (|R_0(A)| - 2|Q_0(A)|) + |I_{\mathrm{cov}}(A)|$. Applied to $A = H_0$ on $G(k, m, L)$, $|S_{\mathrm{iso}}(H_0)| = mL < mL + 3 + e$ (exact margin $-(3 + e)$).

---

### A.2 New Proved Universal Theorems (Direct Integral SQK Min-CEs, Arbitrary Digons & Sinks)

#### New Theorem 1 (Universal Clean-Source Domination Exclusion — Arbitrary Digons & Sinks, Odd & Even $n$)
Let $D$ be **any** minimum-order counterexample to Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$, arbitrary digons and sinks, order $n$, $e = \mathbf{1}[n \text{ even}]$). For **every** non-sink vertex $v \in V(D)$ and **every** greedy non-isolated source peeling $(Q_0(v), R_0(v), S_{\mathrm{iso}}(v), I_{\mathrm{cov}}(v), H'(v))$ of $J_v = D - N^+[v]$, define the **clean isolated sources**:
```math
S_{\mathrm{clean}}(v) := \{s \in S_{\mathrm{iso}}(v) : N^+(s) \cap Q_0(v) = \emptyset\}.
```
Then:
```math
N^+(v) \not\subseteq N^+(S_{\mathrm{clean}}(v)).
```
In particular, for every $v \in V_0(D)$ ($Q_0(v) = \emptyset$), we have $N^+(v) \not\subseteq N^+(S_v)$.

**Proof.** Suppose for contradiction that $N^+(v) \subseteq N^+(S_{\mathrm{clean}}(v))$. Choose a subset $A' \subseteq S_{\mathrm{clean}}(v)$ of size $|A'| \le |N^+(v)| = d^+(v)$ such that $N^+(v) \subseteq N^+(A')$ (pick one in-neighbor in $S_{\mathrm{clean}}(v)$ for each $w \in N^+(v)$). Since $H'(v)$ is source-free of order
```math
n' = n - 1 - d^+(v) - |R_0(v)| - |S_{\mathrm{iso}}(v)| - |I_{\mathrm{cov}}(v)| < n,
```
minimality of $D$ yields a QK $Q'$ of $H'(v)$ with $|Q'| \le \lfloor n'/2 \rfloor$. Set $B := A' \cup Q_0(v) \cup Q'$.
1. **Independence of $B$:** $Q_0(v) \cup Q'$ is independent by greedy peeling; $A' \subseteq S_{\mathrm{iso}}(v) \subseteq S_v$ is independent and receives no arcs from $J_v \supseteq Q_0(v) \cup Q'$; $A' \subseteq S_{\mathrm{clean}}(v)$ has no arcs to $Q_0(v)$ by definition and no arcs to $Q' \subseteq H'(v)$ because every $s \in S_{\mathrm{iso}}(v)$ is isolated in $J_{\mathrm{rem}} \supseteq H'(v)$.
2. **2-Reachability of $V(D) \setminus \{v\}$:** $Q'$ 2-reaches $V(H'(v))$; $Q_0(v)$ 1-reaches $R_0(v)$ and 2-reaches $I_{\mathrm{cov}}(v)$; $A'$ 1-reaches $N^+(v)$, and hence 2-reaches every $s \in S_{\mathrm{iso}}(v)$ (each $s \in S_{\mathrm{iso}}(v)$ has an in-neighbor $w \in N^-(s) \subseteq N^+(v)$ since $D$ is source-free and $v \notin N^-(s)$).
3. **Covering $v$ and Size Bound:** Let $Q := B$ if $B$ 2-reaches $v$, and $Q := B \cup \{v\}$ otherwise (in which case $B$ has no arc to $v$, and $v$ has no arc to $B \subseteq J_v$, so $Q$ is independent). Then $Q$ is a QK of $D$ of size:
```math
|Q| \le |A'| + 1 + |Q_0(v)| + \left\lfloor \frac{n'}{2} \right\rfloor \le d^+(v) + 1 + \left\lfloor \frac{n - 1 - d^+(v) - |S_{\mathrm{iso}}(v)| - (|R_0(v)| - 2|Q_0(v)|) - |I_{\mathrm{cov}}(v)|}{2} \right\rfloor.
```
By Theorem 2.1+, $|S_{\mathrm{iso}}(v)| \ge d^+(v) + 2 + e + (|R_0(v)| - 2|Q_0(v)|) + |I_{\mathrm{cov}}(v)|$, substituting which yields:
```math
|Q| \le d^+(v) + 1 + \left\lfloor \frac{n - 3 - e - 2 d^+(v)}{2} \right\rfloor = \left\lfloor \frac{n - 1 - e}{2} \right\rfloor = \left\lfloor \frac{n}{2} \right\rfloor - e \le \left\lfloor \frac{n}{2} \right\rfloor,
```
contradicting that $D$ is a counterexample. $\square$

- **Immediate Corollary (Single-Vertex Kill of Every $G(k, m, L)$):** On any $G(k, m, L)$ ($k \ge 3, m \ge 3, L \ge 2$, odd or even $n$) and any leaf $\ell \in L_{0,0}$, $S_{\mathrm{clean}}(\ell) = S_{\mathrm{iso}}(\ell)$ covers $N^+(\ell) = H_0 \setminus \{h_{0,0}\}$ (with $|A'| = 2 \le m - 1 = d^+(\ell)$), killing the entire family at a single vertex without multi-seed repair.

#### New Theorem 2 (Even-$n$ Zero-Sink & Odd-$n$ Multi-Sink Uncovered-Count Theorem — Arbitrary Digons & Sinks)
Let $D$ be any minimum-order counterexample to Full Integral SQK of order $n$ with sink set $Z = Z(D)$ ($s = |Z|$).
1. **Even $n$:** $Z(D) = \emptyset$ (also follows in 1 line from Theorem 2.3 on $A = \{z\}$: $\Sigma(\{z\}) = 0 \ge 1 - 1$, margin $-3$, immediately killing `P7_3sinks` at $n = 28$).
2. **Odd $n$:** For every non-empty subset $Z' \subseteq Z$ ($|Z'| = r$) and every QK $Q'$ of the source-free digraph $D - Z'$ with $|Q'| \le \lfloor (n - r)/2 \rfloor$, the set $U = Z' \setminus N^{\le 2}(Q')$ of sinks not 2-reached by $Q'$ satisfies $|U| \ge \lfloor r/2 \rfloor + 1$ (equivalently, $Q'$ 2-reaches at most $\lceil r/2 \rceil - 1$ sinks in $Z'$). Otherwise $Q' \cup U$ is a QK of $D$ of size $\le \lfloor (n-r)/2 \rfloor + \lfloor r/2 \rfloor \le (n-1)/2 = \lfloor n/2 \rfloor$. $\square$

#### New Proposition 3 (Exact Oriented Leaf-vs-Non-Leaf Out-Neighborhood Bound)
In any oriented source-free digraph $D$, let $W_1 = \{x \in V : d^-(x) = 1\}$ and $\ell(w) = |N^+(w) \cap W_1|$. For every vertex $v \in V$:
```math
|S_v \cap W_1| = \sum_{w \in N^+(v)} \ell(w) \qquad \text{and} \qquad |S_v| \le \sum_{w \in N^+(v)} \frac{d^+(w) + \ell(w)}{2}.
```
**Proof.** Every $s \in W_1$ has a unique in-neighbor $p(s)$; orientation forbids $v \to p(s)$ and $p(s) \to v$ simultaneously, so $s \in S_v \cap W_1 \iff p(s) \in N^+(v)$, proving the equality. Every arc entering $S_v$ originates in $N^+(v)$, so $|S_v \cap W_1| + 2|S_v \setminus W_1| \le \sum_{w \in N^+(v)} d^+(w)$, and substituting $|S_v \cap W_1|$ gives the inequality. $\square$

---

## (B) Exact Finite Certificates (`verify_all.py` — 6/6 Suites Exit 0)

All certificates below are verified in exact integer and `fractions.Fraction` arithmetic by `python3 scratch/sqk-lane-audit-l146-and-sf-d6/verify_all.py`:

1. **`V0_Dout1_Witness_9` ($n = 9$ odd, oriented, source-free, sink-free, $\Delta^- = 3$):** Vertex $0 \in V_0$ has $d^+(0) = 1$, $d^-(0) = 3$, $S_0 = \{2, 3, 4\} = N^-(0)$, Theorem 2.1+ margin `0` at $v = 0$. Refutes the unrefined lemma "$d^+(v) \ge 2$ on all of $V_0$" while confirming our repaired lemma $d^-(v) \ge 3 + e$.
2. **`C5_2_hub_4leaves_prev` ($n = 25$ odd, oriented, source-free, sink-free, $\Delta^- = 6, \Delta^+ = 6$):** Passes the **entire** $V_0/V_1$ relaxation of Lane 146 Theorem 1.1 with exact margin `0` at all 25 vertices (every $v \in V_0$ is a hub with $d^+(v) = 6 \ge 2$, $|S_v| = 8 = 6 + 2$; every $v \in V_1$ is a leaf with $d^+(v) = 1$, $|S_v| = 4 = 1 + 3$), yet fails full Theorem 2.1+ at `-12`. **Proves unconditionally that Lane 146 Theorem 1.1's threshold $\Delta^-(D) \le 5 + e$ is SHARP for pure $V_0/V_1$ discharging** — closing odd $\Delta^- \le 6$ requires the $|R_0| - 2|Q_0|$ or $|I_{\mathrm{cov}}|$ terms.
3. **`G(3,3,3)` vs `G(3,3,4)`:** Exact verification that `G(3,3,3)` ($n = 36, \Delta^+ = 6$) fails Theorem 2.1+ at `-2`, whereas `G(3,3,4)` ($n = 45, \Delta^+ = 7$) hits `0`.
4. **Theorem 2.3 & New Theorem 1 on `G(k,m,L)` and `P7_3sinks`:** All 6 tested `G(k,m,L)` (`(3,3,4)`, `(3,5,2)`, `(3,4,4)`, `(3,3,6)`, `(4,3,4)`, `(5,3,4)`) are killed both by Theorem 2.3 on $A = H_0$ (margin $-(3+e)$) and by New Theorem 1 at a single leaf $\ell$. `P7_3sinks` ($n = 28$ even) is killed by Theorem 2.3 on a single sink $A = \{7\}$ (margin `-3`).
5. **Constructive QK-Lift Suites:** `40/40` even-$n$ Dominated-In-Twin lifts (Thm 2.1), `40/40` all-$n$ Arc-Dominated lifts (Thm 2.2), `100/100` adversarial digon/sink Clean-Source Domination lifts (New Thm 1), `60/60` odd-$n$ multi-sink lifts (New Thm 2), and `100/100` random oriented SF leaf-budget checks (Prop 3).

---

## (C) Empirical Search Evidence (NOT PROOF — Open Frontiers)

1. **Odd-Order Oriented Sink-Free $\Delta^-(D) \le 6$ on Full Theorem 2.1+ (OPEN):**
   - `probe_din6_and_kseed.cpp`: C++17 simulated annealing over odd oriented sink-free $\Delta^-(D) \le 6$ digraphs at orders $n \in \{15, 19, 21, 25, 29, 33, 39\}$ found **0** witnesses satisfying Theorem 2.1+.
   - `probe_din6_and_dout.cpp`: Structured 2-orbit hub/leaf search (`14,219` valid odd $\Delta^- \le 6$ candidates) found `1,528` Weak-2.1 passes and `558` $V_0/V_1$ passes (best `weak = +1`, `v01 = 0`), but **0** Theorem 2.1+ passes (best `thm21+ = -4`). Unseeded $V_0/V_1$ SA at $n \in \{15, 19, 25, 31, 39\}$ also found 0 witnesses.
2. **General Oriented Sink-Free $\Delta^+(D) \le 6$ on Theorem 2.1+ (OPEN):**
   - Remains open unconditionally beyond $\Delta^+ \le 2$ (and asymmetric $G$-graphs, where $\Delta^+ \ge 7$ is proved). New Theorem 1 adds an additional local obstruction ($N^+(v) \not\subseteq N^+(S_{\mathrm{clean}}(v))$ at every vertex) that any hypothetical $\Delta^+ \le 6$ min-CE must also satisfy.
