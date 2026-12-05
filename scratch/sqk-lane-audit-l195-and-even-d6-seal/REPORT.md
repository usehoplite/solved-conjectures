# SQK Lane 198 — Independent Audit of Lane 195, Full Closure of Even-Order Minimal Counterexamples ($\Delta^+ \le 6$, Oriented), and Odd-Order $d^+(v) = 3$ Reduction

**Scope & Workspace:** All artifacts live exclusively under `scratch/sqk-lane-audit-l195-and-even-d6-seal/` (`REPORT.md`, `verify_all.py`). No tracked repository or Lean files were modified.

---

## 1. Executive Summary

1. **Target 1 — Independent Audit of Lane 195 (`sc_091850614e56782305814823a64797ba72033bc07172e77477403274c9bbbacf`):**
   - **Theorem 1.1++ ($B_2$-Peeling Lift, zero $M_{\mathrm{split}}$ penalty):** Core lift and bound are **CONFIRMED**, with **two concrete edge-case catches** identified, witnessed, and repaired:
     - **Catch #1 (Peeling-Order Trap):** Deleting a *covered non-isolated* source $y \in R'$ without adding $y$ to $Q_{\mathrm{peel}}$ can expose uncovered isolates $x \in I_{\mathrm{bad}} \setminus U(s_1)$. Exact 7-vertex oriented witness verified (`I_bad = [5, 6]`, `U(s1) & R = []`). **Repair:** *Non-Isolated-First Peeling* — peel every non-isolated source $y$ ($d^+_{R'}(y) \ge 1$) into $Q_{\mathrm{peel}}$ before checking coverage; only isolated sources ($d^+_{R'}(x) = 0$) are tested for coverage or placed in $I_{\mathrm{bad}}$. This guarantees $I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R)$ unconditionally.
     - **Catch #2 (Odd-$n$ Sink Hypothesis):** Theorem 1.1++ requires $d^+(s_1) + e \ge 1$ (automatic for all even-$n$ digraphs since $e = 1$, and for all sink-free odd-$n$ digraphs since $d^+(s_1) \ge 1$, but **false** if $n$ is odd and $s_1$ is a sink). Verified with a 3-vertex digon witness ($2|Q_2| = 4 > 3$) and a 7-vertex oriented source-free witness ($2|Q_2| = 8 > 7$).
     - **Independence of $C_0$:** Verified unconditionally: $S_{\mathrm{init}}(v)$ is *always* an independent set (even with digons), because $x \in S_{\mathrm{init}}(v) \implies N^-(x) \subseteq N^+(v)$ which is disjoint from $S_{\mathrm{init}}(v)$. Thus $C_0 = \{s_1\} \cup S_{\mathrm{peel}} \subseteq S_{\mathrm{init}}(v)$ is automatically independent.
     - **Unconditional `No-v-in-S_init(s_1)`:** Proved in 8 lines for all order-minimal counterexamples (arbitrary digons, sinks, and parities).
     - **Constructive Lift Verification:** 2,500/2,500 random digraphs (including 416 with digons, 2,500 with sinks, 113 with $M_{\mathrm{split}} > 0$, 803 with $I_{\mathrm{bad}} > 0$, 629 with $U_{\mathrm{new}} > 0$) lift constructively to an independent QK with $2|Q| \le n$.
   - **$U(v)$-Cap at $w_i$:** Confirmed on oriented digraphs, with an explicit 5-vertex oriented witness showing $v \in S_{\mathrm{init}}(w_i)$ *does* occur, and the exact $U(w_i)$-compensation proof ($|U(w_i)| \ge d - 1 - a_i$ when $v \in S_{\mathrm{init}}(w_i)$) verified across 2,000 random oriented digraphs (270 occurrences of $v \in S_{\mathrm{init}}(w_i)$, 0 failures).
   - **Lane 195 Theorems 2.B & 2.C:** Independently re-verified with exact integer arithmetic:
     - **Theorem 2.B** ($\delta^+(D) \ge 4$ for even-order minimal oriented $\Delta^+ \le 6$ counterexamples): **566 raw** (457 canonical after `cs[i] <= cs[i-1]` tie-breaking when `ls[i] == ls[i-1]`) configurations $\to$ **0 survivors**. This exactly reconciles the 566 vs. 457 count.
     - **Theorem 2.C** ($\delta^+(D) \ge 3$ for odd-order minimal oriented sink-free $\Delta^+ \le 6$ counterexamples): **34** configurations $\to$ 3 (base) $\to$ 1 (Recursive $v$-Starvation) $\to$ **0** (disjoint $Q_1, Q_2$).

2. **Target 2 — NEW Theorem 2.E (100% Closure of Even-Order Minimal Counterexamples for Oriented $\Delta^+ \le 6$):**
   - Combining Theorem 1.1++ with three new structural engines — **Super-$U(v)$-Cap**, **Multi-Parent Packing Overcount**, and **General $U_{\mathrm{new}}$ Explosion** — we eliminate $d^+(v) = 4, 5, 6$ in succession:
     - $d^+(v) = 4$ (given $\delta^+ \ge 4$): $10{,}908 \to 1 \text{ (single-vertex)} \to \mathbf{0}$ survivors.
     - $d^+(v) = 5$ (given $\delta^+ \ge 5$): $146{,}956 \to 5 \text{ (single-vertex)} \to \mathbf{0}$ survivors.
     - $d^+(v) = 6$ (given $\delta^+ \ge 6$): $1{,}360{,}917 \to 25 \text{ (single-vertex)} \to \mathbf{0}$ survivors.
   - **Exact Theorem Statement:** *No order-minimal counterexample to the Small Quasi-kernel Conjecture (either globally or within oriented digraphs with $\Delta^+ \le 6$) can be an even-order oriented digraph with $\Delta^+(D) \le 6$. Equivalently, every order-minimal oriented $\Delta^+ \le 6$ counterexample must have odd order.*
   - *(Precision caveat: Because an even-order oriented $\Delta^+ \le 6$ digraph contains odd-order induced subdigraphs, this eliminates all even-order minimal counterexamples; eliminating all even-order oriented $\Delta^+ \le 6$ digraphs unconditionally follows once odd-order oriented $\Delta^+ \le 6$ is closed.)*

3. **Target 3 — Odd-Order Oriented Sink-Free $\Delta^+ \le 6$ at $d^+(v) = 3$:**
   - Exact enumeration of all $1{,}056$ canonical tuples $(S, \ell, m_2, c)$ yields $18$ base survivors, all with $\min_i (\ell_i + c_i) \ge 3$.
   - Applying **Recursive $v$-Starvation** ($c_{sv} = 1, d^+(s_1) = 3 \implies |W_{\mathrm{in}}| \ge 3$) cuts this to **6 rigid surviving tuples**, in all 6 of which **every** $s_1 \in S_{\mathrm{init}}(v)$ is forced to satisfy $d^+(s_1) = 3$, $s_1 \not\to v$, and $W_{\mathrm{hit}} = \emptyset$.

---

## 2. Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n = |V|$, with parity indicator $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd. For any vertex $u \in V$:
- $N^+(u) = \{x \in V : u \to x\}$, $N^+[u] = N^+(u) \cup \{u\}$, $d^+(u) = |N^+(u)|$.
- $S_{\mathrm{init}}(u) = \{x \in V \setminus N^+[u] : N^-(x) \subseteq N^+[u]\}$.
- $A_u = N^+[u] \cup S_{\mathrm{init}}(u)$, and $U(u) = N^+(S_{\mathrm{init}}(u)) \setminus A_u$.

**Lemma 2.1 (Unconditional Independence of $S_{\mathrm{init}}(u)$).** *For every finite loopless source-free digraph $D$ (even with digons and sinks) and every $u \in V$, $S_{\mathrm{init}}(u)$ is an independent set, and $N^-(x) \subseteq N^+(u)$ for all $x \in S_{\mathrm{init}}(u)$.*

*Proof.* If $x \in S_{\mathrm{init}}(u)$, then $x \notin N^+[u]$, so $u \not\to x$ and $x \ne u$. Since $N^-(x) \subseteq N^+[u]$ and $u \notin N^-(x)$, we have $N^-(x) \subseteq N^+(u)$. Because $N^+(u) \cap S_{\mathrm{init}}(u) = \emptyset$, no vertex of $S_{\mathrm{init}}(u)$ can have an in-neighbor in $S_{\mathrm{init}}(u)$. $\square$

**Lemma 2.2 (Theorem 3.B — Standard $A_u \cup U(u)$-Peeling Bound).** *If $D$ is an order-minimal counterexample to SQK (within a hereditary class closed under induced subdigraphs), then for every $u \in V$ with $d^+(u) + e \ge 1$:*
```math
|S_{\mathrm{init}}(u)| - |U(u)| \ge d^+(u) + 2 + e.
```
*Proof.* Delete $A_u \cup U(u)$ from $D$, leaving $R = D - (A_u \cup U(u))$. Every source $x$ of $R$ satisfies $N^-(x) \subseteq A_u \cup U(u)$; since $x \notin S_{\mathrm{init}}(u)$ we have $N^-(x) \not\subseteq N^+[u]$, and since $x \notin U(u)$ we have $N^-(x) \cap S_{\mathrm{init}}(u) = \emptyset$. Hence $N^-(x) \cap U(u) \ne \emptyset$, so $x$ is at distance $\le 2$ from $S_{\mathrm{init}}(u)$ (and also from any inclusion-minimal subset $S_{\mathrm{peel}} \subseteq S_{\mathrm{init}}(u)$ covering $U(u)$). Apply Non-Isolated-First peeling on $R$ with seed $S_{\mathrm{peel}}$: every source of $R'$ is covered at distance $\le 2$ by $S_{\mathrm{peel}} \cup Q_{\mathrm{peel}}$, so $I_{\mathrm{bad}} = \emptyset$. Taking a small QK $Q_{\mathrm{sf}}$ of the residual source-free $R_{\mathrm{sf}}$ and setting $Q_R = Q_{\mathrm{peel}} \cup Q_{\mathrm{sf}}$, we have $2|Q_R| \le |V(R)| = n - 1 - d^+(u) - |S_{\mathrm{init}}(u)| - |U(u)|$, and $S_{\mathrm{init}}(u)$ has no arcs to or from $R$.
- **Case A:** $(S_{\mathrm{init}}(u) \cup Q_R) \cap N^-(u) \ne \emptyset$. Then $Q = S_{\mathrm{init}}(u) \cup Q_R$ is an independent QK of $D$ (covering $u$ at dist 1, $N^+(u)$ at dist 2, $S_{\mathrm{init}}(u) \cup U(u)$ at dist $\le 1$, and $R$ at dist $\le 2$). By minimality of $D$, $n + 1 + e \le 2|Q| \le n + |S_{\mathrm{init}}(u)| - d^+(u) - 1 - |U(u)|$, which gives $|S_{\mathrm{init}}(u)| - |U(u)| \ge d^+(u) + 2 + e$.
- **Case B:** $(S_{\mathrm{init}}(u) \cup Q_R) \cap N^-(u) = \emptyset$. Then $Q = \{u\} \cup S_{\mathrm{peel}} \cup Q_R$ is an independent QK of $D$. Since $2|S_{\mathrm{peel}}| \le |S_{\mathrm{init}}(u)| + |U(u)|$, we get $2|Q| \le n + 1 - d^+(u) \le n$ whenever $d^+(u) + e \ge 1$ (since $2|Q|$ is even, $n + 1 \implies n$ when $e = 1$), contradicting minimality of $D$. $\square$

**Lemma 2.3 (Unconditional `No-v-in-S_init(s_1)`).** *In any order-minimal counterexample $D$ to SQK (arbitrary digons, sinks, parities), for every $v \in V$ and every $s_1 \in S_{\mathrm{init}}(v)$, we have $v \notin S_{\mathrm{init}}(s_1)$.*

*Proof.* Suppose for contradiction that $s_1 \in S_{\mathrm{init}}(v)$ and $v \in S_{\mathrm{init}}(s_1)$. Then $\{v, s_1\}$ is independent, $N^-(s_1) \subseteq N^+(v)$, and $N^-(v) \subseteq N^+(s_1)$. Let $B = N^+[v] \cup N^+[s_1]$. Since $D$ is source-free, $N^-(v)$ and $N^-(s_1)$ are nonempty, so $|B| \ge 3$.
- If $|B| = 3$, then $N^+(v) = N^+(s_1) = \{w\}$ with $w \to v, w \to s_1$ (hence $N^+[w] = \{w, v, s_1\}$). Deleting $N^+[w]$ and applying Non-Isolated-First peeling with seed $\{w\}$ yields $I_{\mathrm{bad}} = \emptyset$ and an independent QK $Q = \{w\} \cup Q_R$ with $2|Q| \le 2 + (n - 3) = n - 1 \le n$, contradiction.
- If $|B| \ge 4$, delete $B$ and apply Non-Isolated-First peeling on $R = D - B$ with seed $C_0 = \{v, s_1\}$. Every source $x$ of $R'$ has $N^-(x) \subseteq B \cup N^+[Q_{\mathrm{peel}}]$, hence is at distance $\le 2$ from $\{v, s_1\} \cup Q_{\mathrm{peel}}$, so $I_{\mathrm{bad}} = \emptyset$. Since $N^-(v) \cup N^-(s_1) \subseteq B$, no vertex of $R$ has an arc into $\{v, s_1\}$. Thus $Q = \{v, s_1\} \cup Q_{\mathrm{peel}} \cup Q_{\mathrm{sf}}$ is an independent QK of $D$ with $2|Q| \le 4 + (n - |B|) \le n$, contradiction. $\square$

---

## 3. Target 1 — Independent Audit of Lane 195 (`sc_091850614e56782305814823a64797ba72033bc07172e77477403274c9bbbacf`)

### 3.1 Audited & Repaired Theorem 1.1++ ($B_2$-Peeling Lift)

**Theorem 1.1++ (Audited & Repaired).** *Let $D$ be an order-minimal counterexample to SQK (arbitrary digons, sinks, parity $e \in \{0, 1\}$), let $v \in V(D)$, and let $s_1 \in S_{\mathrm{init}}(v)$ satisfy **$d^+(s_1) + e \ge 1$**. Define $A_v = N^+[v] \cup S_{\mathrm{init}}(v)$, $A_{s_1} = N^+[s_1] \cup S_{\mathrm{init}}(s_1)$, $S' = S_{\mathrm{init}}(v) \setminus S_{\mathrm{init}}(s_1)$, $U_{\mathrm{new}} = N^+(S') \setminus (A_v \cup A_{s_1})$, $B_2 = A_v \cup A_{s_1} \cup U_{\mathrm{new}}$, and $\Delta_{\mathrm{free}}(v, s_1) = |N^+[v] \setminus A_{s_1}|$. Then:*
```math
|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| + |U_{\mathrm{new}}| + |U(s_1) \cap B_2|.
```

*Proof.* Note that $s_1 \in S'$ and $v \notin S_{\mathrm{init}}(s_1)$ (Lemma 2.3).
1. **Exact size of $B_2$:** Every $x \in S' \setminus \{s_1\}$ is disjoint from $N^+[s_1]$ (by Lemma 2.1) and from $S_{\mathrm{init}}(s_1)$ (by definition of $S'$), while $s_1 \in A_{s_1}$. Thus $|S_{\mathrm{init}}(v) \setminus A_{s_1}| = |S'| - 1$, giving:
   ```math
   |B_2| = |A_{s_1}| + \Delta_{\mathrm{free}} + (|S'| - 1) + |U_{\mathrm{new}}| = d^+(s_1) + |S_{\mathrm{init}}(s_1)| + \Delta_{\mathrm{free}} + |S'| + |U_{\mathrm{new}}|.
   ```
2. **Seed $C_0$:** Since $N^+(s_1) \subseteq A_{s_1}$ is disjoint from $U_{\mathrm{new}}$, we have $U_{\mathrm{new}} \subseteq N^+(S' \setminus \{s_1\})$. Let $S_{\mathrm{peel}} \subseteq S' \setminus \{s_1\}$ be an inclusion-minimal cover of $U_{\mathrm{new}}$, and set $C_0 = \{s_1\} \cup S_{\mathrm{peel}}$. By Lemma 2.1, $C_0$ is independent. By inclusion-minimality, $|S_{\mathrm{peel}}| \le |U_{\mathrm{new}}|$ and $|S_{\mathrm{peel}}| \le |S'| - 1$, so:
   ```math
   2|S_{\mathrm{peel}}| \le |S'| - 1 + |U_{\mathrm{new}}|.
   ```
3. **Non-Isolated-First Covered-Source Peeling on $R = D - B_2$:** Initialize $R' = R$, $Q_{\mathrm{peel}} = \emptyset$, $I_{\mathrm{bad}} = \emptyset$. While $R'$ has a source $x$:
   - **(b') Non-isolated first:** If $d^+_{R'}(x) \ge 1$, add $x$ to $Q_{\mathrm{peel}}$ and delete $N^+_{R'}[x]$ from $R'$.
   - **(a') Covered isolate:** Else if $x$ is at distance $\le 2$ from $C_0 \cup Q_{\mathrm{peel}}$, delete $x$ from $R'$.
   - **(c') Uncovered isolate:** Else add $x$ to $I_{\mathrm{bad}}$ and delete $x$ from $R'$.

   **Key Invariant ($I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R)$):** Take $x \in I_{\mathrm{bad}}$. Because non-isolated sources are always placed in $Q_{\mathrm{peel}}$ before deletion, no deleted isolate has an out-arc into $x$, and $x \notin N^+_{R'}[Q_{\mathrm{peel}}]$. Thus every $y \in N^-(x)$ lies in $B_2 \cup N^+_{R'}(Q_{\mathrm{peel}})$. Since $x$ is not at distance $\le 2$ from $C_0 \cup Q_{\mathrm{peel}}$, $N^-(x)$ cannot intersect $N^+_{R'}(Q_{\mathrm{peel}}) \cup N^+[s_1] \cup U_{\mathrm{new}}$. Since $x \notin B_2$, $N^-(x)$ cannot intersect $S'$ (else $x \in U_{\mathrm{new}}$) and cannot satisfy $N^-(x) \subseteq N^+[v]$ (else $x \in S_{\mathrm{init}}(v)$). Since $N^-(x) \ne \emptyset$, we must have $N^-(x) \cap S_{\mathrm{init}}(s_1) \ne \emptyset$, hence $x \in U(s_1) \cap V(R)$.

   Taking a small QK $Q_{\mathrm{sf}}$ of $R_{\mathrm{sf}}$ and setting $Q_R = Q_{\mathrm{peel}} \cup Q_{\mathrm{sf}} \cup I_{\mathrm{bad}}$, we get:
   ```math
   2|Q_R| \le |V(R)| + |I_{\mathrm{bad}}| \le n - |B_2| + |U(s_1) \cap V(R)|,
   ```
   and there are no arcs in either direction between $S'$ and $Q_R$.

4. **Case 1: $(C_0 \cup Q_R) \cap N^-(v) \ne \emptyset$.** Set $Q_1 = S' \cup Q_R$. Then $Q_1$ is an independent QK of $D$, so $2|Q_1| \ge n + 1 + e$. Substituting $|B_2|$, $|U(s_1) \cap V(R)| = |U(s_1)| - |U(s_1) \cap B_2|$, Lemma 2.2 at $s_1$ (valid since $d^+(s_1) + e \ge 1$), and $|S'| = |S_{\mathrm{init}}(v)| - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|$ gives the claimed inequality.

5. **Case 2: $(C_0 \cup Q_R) \cap N^-(v) = \emptyset$.** Set $Q_2 = \{v\} \cup C_0 \cup Q_R$. Then $Q_2$ is an independent QK of $D$. Using $2|S_{\mathrm{peel}}| \le |S'| - 1 + |U_{\mathrm{new}}|$, $|B_2|$, Lemma 2.2 at $s_1$, and $\Delta_{\mathrm{free}} \ge 1$ (since $v \notin A_{s_1}$):
   ```math
   2|Q_2| \le n + 1 - 2d^+(s_1) - e - \Delta_{\mathrm{free}} \le n - 2d^+(s_1) - e \le n,
   ```
   contradicting minimality of $D$ whenever $d^+(s_1) + e \ge 1$. $\square$

### 3.2 Audit Witnesses (Suite 1)
- **Catch #1 (Peeling-Order Trap, $n = 7$ oriented):** Arcs `(0,1), (1,2), (2,3), (1,4), (3,4), (4,5), (4,6), (5,0), (6,0)` with $v = 0, s_1 = 2$. Vertex $4$ is a covered non-isolated source of $R = \{4, 5, 6\}$ at distance 2 from $s_1 = 2$. Buggy covered-first peeling deletes $4$ without putting it in $Q_{\mathrm{peel}}$, leaving $I_{\mathrm{bad}} = \{5, 6\} \not\subseteq U(s_1) \cap R = \emptyset$. Non-Isolated-First peeling puts $4 \in Q_{\mathrm{peel}}$, giving $I_{\mathrm{bad}} = \emptyset$.
- **Catch #2 (Odd-$n$ Sink Hypothesis $d^+(s_1) + e \ge 1$):**
  - 3-vertex digon witness: `(0,1), (1,0), (1,2)` ($v = 0, s_1 = 2$ sink, $e = 0$): $Q_2 = \{0, 2\}$ has $2|Q_2| = 4 > 3$.
  - 7-vertex oriented source-free witness: `(0,1), (1,3), (2,0), (2,4), (4,5), (5,6), (6,2)` ($v = 0, s_1 = 3$ sink, $e = 0$): $R = \{2, 4, 5, 6\}$ (4-cycle), $Q_R = \{4, 6\}$ avoids $N^-(0) = \{2\}$, and $Q_2 = \{0, 3, 4, 6\}$ has $2|Q_2| = 8 > 7$.

### 3.3 Audit of $U(v)$-Cap and Lane 195 Theorems 2.B & 2.C (Suites 2 & 3)
- **Explicit 5-vertex oriented witness for $v \in S_{\mathrm{init}}(w_1)$:** Arcs `(0,1), (0,2), (1,3), (3,0), (2,4), (4,1)` with $v = 0, w_1 = 1$. Here $v = 0 \in S_{\mathrm{init}}(w_1)$ and $w_2 = 2 \in U(w_1)$, confirming $|U(w_1)| \ge d - 1 - a_1$.
- **Reconciliation of 566 vs. 457 (Theorem 2.B):** Enumerating ordered $(\ell_1 \ge \ell_2 \ge \ell_3, m_2, c_1, c_2, c_3)$ tuples with $S = \sum \ell_i + m_2 \ge 11$, $2m_2 \le \sum c_i \le 3m_2$, $c_i \le \min(m_2, 6 - \ell_i)$ yields **566** raw tuples. Adding canonical tie-breaking $c_i \le c_{i-1}$ whenever $\ell_i = \ell_{i-1}$ reduces this to **457** isomorphism classes. Both sets yield **0 survivors**.
- **Theorem 2.C (Odd-$n$ oriented SF $\Delta^+ \le 6$, $d^+(v) = 2$, $\delta^+ \ge 2$):** All **34** configurations reduce to 3 (base) $\to$ 1 (`S=10, ls=(5,5), m2=0, cs=(0,0), U<=2`, via Recursive $v$-Starvation since $\min(\ell_i+c_i) = 4 > 2$) $\to$ **0** (since $Q_1, Q_2 \subseteq U(v) \cup \{v\}$ are disjoint with $|Q_i| \ge 2$, forcing $|U(v)| \ge 2 + 2 - 1 = 3 > 2$).

---

## 4. Target 2 — NEW Theorem 2.E: 100% Closure of Even-Order Minimal Counterexamples for Oriented $\Delta^+ \le 6$

Let $D$ be an order-minimal oriented counterexample with $\Delta^+(D) \le \Delta$ ($\Delta = 6$), minimum out-degree $\delta^+(D) \ge \delta_{\min}$, and parity $e \in \{0, 1\}$. Fix $v \in V$ with $N^+(v) = \{w_1, \dots, w_d\}$, $d = d^+(v) \ge 2$. Partition $S_{\mathrm{init}}(v)$ into private leaves $L(w_i) = \{x \in S_{\mathrm{init}}(v) : N^-(x) = \{w_i\}\}$ of size $\ell_i$ and multi-parent vertices $M_{\ge 2}$ of size $m_2$, with $M(w_i) = M_{\ge 2} \cap N^+(w_i)$ of size $c_i$. Let $Z_i = N^+(w_i) \setminus S_{\mathrm{init}}(v)$ (so $|Z_i| \le \Delta - (\ell_i + c_i) =: z_{\max}(i)$) and define:
```math
Q_i := S_{\mathrm{init}}(w_i) \setminus N^+(Z_i).
```

### 4.1 Three New Structural Engines

**Lemma 4.1 (Super-$U(v)$-Cap at $w_i$).** *For every $i \in \{1, \dots, d\}$, $Q_i \subseteq U(v) \cup \{v\}$, and:*
1. $|Q_i \cap U(v)| \ge \max\bigl(0,\; (2\delta_{\min} + 2 + 2e) - \Delta \cdot (\Delta - \ell_i - c_i)\bigr)$.
2. If $\ell_i + c_i = \Delta$, then $|Q_i \cap U(v)| \ge \Delta + 2 + e$.
3. If $\ell_i + c_i = \Delta - 1$, then $|Q_i \cap U(v)| \ge 2 + e$ when $d \ge 3$, and $\ge 1 + e$ when $d = 2$.

*Proof.* Every $x \in Q_i$ has $\emptyset \ne N^-(x) \subseteq N^+(w_i) \setminus Z_i = L(w_i) \cup M(w_i) \subseteq S_{\mathrm{init}}(v)$, so $x \in N^+(S_{\mathrm{init}}(v))$. By Lemma 2.1, $x \notin S_{\mathrm{init}}(v)$. If $x = w_j \in N^+(v)$, then $j \ne i$ and $v \in N^-(w_j) \subseteq N^+(w_i)$, contradicting orientedness ($v \to w_i$). Hence $Q_i \subseteq U(v) \cup \{v\}$.
1. By Lemma 2.2 at $w_i$, $S_{\mathrm{init}}(w_i) \ne \emptyset$; pick $t \in S_{\mathrm{init}}(w_i)$. Since $d^+(t) \ge \delta_{\min} \ge 2$, Theorem 1.1++ at $(w_i, t)$ gives $|S_{\mathrm{init}}(w_i)| \ge 2\delta_{\min} + 3 + 2e$. Subtracting $|N^+(Z_i)| \le \Delta z_{\max}(i)$ and at most $1$ for $v$ yields (1).
2. If $\ell_i + c_i = \Delta$, then $Z_i = \emptyset$, $d^+(w_i) = \Delta$, and $Q_i = S_{\mathrm{init}}(w_i)$. By Lemma 2.2 at $w_i$, $|S_{\mathrm{init}}(w_i)| \ge \Delta + 2 + e + |U(w_i)|$. If $v \notin S_{\mathrm{init}}(w_i)$, $|Q_i \cap U(v)| = |S_{\mathrm{init}}(w_i)| \ge \Delta + 2 + e$. If $v \in S_{\mathrm{init}}(w_i)$, then every $w_j$ ($j \ne i$) satisfies $w_j \in N^+(v) \setminus A_{w_i} \subseteq U(w_i)$, so $|U(w_i)| \ge d - 1$ and $|Q_i \cap U(v)| = |S_{\mathrm{init}}(w_i)| - 1 \ge \Delta + 2 + e + (d - 2) \ge \Delta + 2 + e$.
3. If $\ell_i + c_i = \Delta - 1$, then $|Z_i| \le 1$. If $Z_i = \emptyset$, the same argument gives $|Q_i \cap U(v)| \ge \Delta + 1 + e \ge 2 + e$. If $Z_i = \{z_i\}$, then $d^+(w_i) = \Delta$ and $|N^+(z_i)| \le \Delta$. If $v \notin S_{\mathrm{init}}(w_i)$, $|Q_i \cap U(v)| \ge (\Delta + 2 + e) - \Delta = 2 + e$. If $v \in S_{\mathrm{init}}(w_i)$, every $w_j \in N^+(v) \setminus \{w_i, z_i\}$ lies in $U(w_i)$, so $|U(w_i)| \ge d - 2$ and $|Q_i \cap U(v)| \ge (\Delta + 2 + e + d - 2) - \Delta - 1 = d - 1 + e$. $\square$

**Lemma 4.2 (Multi-Parent Packing Overcount Bound).** *For any subset $J \subseteq \{1, \dots, d\}$, let $S_c = \sum_{i \in J} c_i$, $\mathrm{rem}_c = \sum_{i \notin J} c_i$, and let $n_+(J) = |\{y \in M_{\ge 2} : y \in \bigcup_{i \in J} M(w_i)\}|$. Then:*
```math
\sum_{i \in J} |Q_i \cap U(v)| - \Bigl|\bigcup_{i \in J} (Q_i \cap U(v))\Bigr| \le \Delta \cdot \bigl(S_c - n_+(J)\bigr),
```
*where $S_c = 0 \implies S_c - n_+(J) = 0$, and for $S_c \ge 1$:*
```math
n_+(J) \ge \max\Bigl(\lceil S_c / |J| \rceil,\; \max_{i \in J} c_i,\; m_2 - \lfloor \mathrm{rem}_c / 2 \rfloor,\; \mathbf{1}_{\{\sum c_i = 2m_2\}} \lceil S_c / 2 \rceil\Bigr).
```
*Moreover, if $\sum_{i=1}^d c_i = 2m_2$, $m_2 \ge 2$, and $i_0, i_1, i_2 \in J$ are three distinct indices with $c_{i_0} = c_{i_1} = c_{i_2} = 1$ ordered by $q_{\mathrm{lb}}(i_0) \ge q_{\mathrm{lb}}(i_1) \ge q_{\mathrm{lb}}(i_2)$, then $|\bigcup_{i \in J} (Q_i \cap U(v))| \ge q_{\mathrm{lb}}(i_0) + q_{\mathrm{lb}}(i_2)$.*

*Proof.* Let $r(x) = |\{i \in J : x \in Q_i \cap U(v)\}|$. If $r(x) \ge 2$, pick any $y(x) \in N^-(x)$ (nonempty since $D$ is source-free). Then $y(x) \in \bigcap_{i \in J: x \in Q_i} (L(w_i) \cup M(w_i)) \subseteq M_{\ge 2}$, so $r(x) \le m_J(y(x)) := |\{i \in J : y(x) \in M(w_i)\}|$. Each $y \in M_{\ge 2}$ has at most $d^+(y) \le \Delta$ out-neighbors $x$, so:
```math
\sum_{x \in U(v)} \max(0, r(x) - 1) \le \sum_{y \in M_{\ge 2}: m_J(y) \ge 1} \Delta (m_J(y) - 1) = \Delta (S_c - n_+(J)).
```
The four lower bounds on $n_+(J)$ follow respectively from $m_J(y) \le |J|$, $M(w_i) \subseteq \bigcup_{j \in J} M(w_j)$, the fact that each of the $m_2 - n_+(J)$ vertices outside $\bigcup_{i \in J} M(w_i)$ has $\ge 2$ parents outside $J$, and the fact that $\sum c_i = 2m_2$ forces every $y \in M_{\ge 2}$ to have exactly 2 parents in $N^+(v)$ (so $m_J(y) \le 2$). For the 3-singleton bound, the unique $y_0 \in M(w_{i_0})$ has exactly 2 parents in $N^+(v)$, so it can appear in at most one of $M(w_{i_1}), M(w_{i_2})$; hence $Q_{i_0} \cap U(v)$ is disjoint from at least one of $Q_{i_1} \cap U(v), Q_{i_2} \cap U(v)$. $\square$

**Lemma 4.3 (General $U_{\mathrm{new}}$ Explosion).** *For every $s_1 \in S_{\mathrm{init}}(v)$, $U(v) \cap S_{\mathrm{init}}(s_1) = \emptyset$. Writing $c_{sv} = \mathbf{1}_{\{s_1 \to v\}}$ and $W_{\mathrm{hit}} = \{i : w_i \in N^+(s_1)\}$, we have:*
```math
|U_{\mathrm{new}}| \ge \Bigl|\bigcup_{i \notin W_{\mathrm{hit}}} (Q_i \cap U(v))\Bigr| - \bigl(d^+(s_1) - c_{sv} - |W_{\mathrm{hit}}|\bigr).
```
*Substituting into Theorem 1.1++ cancels $c_{sv}$ identically and yields:*
```math
|S_{\mathrm{init}}(v)| \ge d^+(s_1) + 4 + 2e + |W_{\mathrm{free}}| + |W_{\mathrm{hit}}| + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| + |U(s_1) \cap B_2| + \Bigl|\bigcup_{i \notin W_{\mathrm{hit}}} (Q_i \cap U(v))\Bigr|.
```
*Moreover, when $W_{\mathrm{hit}} = \emptyset$, $S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v) = \emptyset$, so $U_{\mathrm{new}} = U(v) \setminus N^+(s_1)$ and $|U(v)| \le |S_{\mathrm{init}}(v)| - (d^+(s_1) + 4 + 2e + |W_{\mathrm{free}}| + |U(s_1) \cap B_2|)$.*

*Proof.* If $x \in U(v) \cap S_{\mathrm{init}}(s_1)$, pick $y \in N^-(x) \cap S_{\mathrm{init}}(v)$. Then $y \in N^-(x) \subseteq N^+[s_1]$: $y \notin N^+(s_1)$ by Lemma 2.1, and $y = s_1$ implies $x \in N^+(s_1)$, contradicting $x \in S_{\mathrm{init}}(s_1)$. Now let $x \in Q_i \cap U(v)$ with $i \notin W_{\mathrm{hit}}$ and pick $y \in N^-(x) \subseteq L(w_i) \cup M(w_i)$. Since $w_i \notin N^+[s_1]$, $y \notin S_{\mathrm{init}}(s_1)$, so $y \in S'$ and $x \in N^+(S') \setminus A_v$. Since $x \notin S_{\mathrm{init}}(s_1)$ and $x \ne s_1$, $x \notin U_{\mathrm{new}} \iff x \in N^+(s_1) \setminus (\{v\} \cup N^+(v))$, which has size $d^+(s_1) - c_{sv} - |W_{\mathrm{hit}}|$. When $W_{\mathrm{hit}} = \emptyset$, every $y \in S_{\mathrm{init}}(v)$ has an in-neighbor $w_i \notin N^+[s_1]$, so $S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v) = \emptyset$ and $S' = S_{\mathrm{init}}(v)$. $\square$

### 4.2 Exact Induction Proof of Theorem 2.E (Suite 4)

By Theorem 2.B (Suite 3), any even-order minimal oriented $\Delta^+ \le 6$ counterexample satisfies $\delta^+(D) \ge 4$. Applying `enumerate_level` (Lemmas 4.1–4.3 + Theorem 1.1++ + Lemma 2.2) inductively at $d = \delta_{\min} = 4, 5, 6$:

| Step | Hypothesis | Canonical $(S, \ell, m_2, c)$ Configs | Single-Vertex Super-$U$-Cap Survivors | Full Packing + $U_{\mathrm{new}}$ Explosion Survivors | Conclusion |
| :--- | :--- | ---: | ---: | ---: | :--- |
| $d^+(v) = 4$ | $e = 1, \delta^+ \ge 4$ | 10,908 | 1 | **0** | $\delta^+(D) \ge 5$ |
| $d^+(v) = 5$ | $e = 1, \delta^+ \ge 5$ | 146,956 | 5 | **0** | $\delta^+(D) \ge 6$ |
| $d^+(v) = 6$ | $e = 1, \delta^+ \ge 6$ | 1,360,917 | 25 | **0** | $\delta^+(D) \ge 7 > \Delta^+(D)$ (**Contradiction!**) |

Thus no even-order minimal counterexample exists among oriented digraphs with $\Delta^+ \le 6$. $\square$

---

## 5. Target 3 — Odd-Order Oriented Sink-Free $\Delta^+ \le 6$ at $d^+(v) = 3$ (Suite 5)

By Theorem 2.C (Suite 3), every odd-order minimal oriented sink-free $\Delta^+ \le 6$ counterexample satisfies $\delta^+(D) \ge 3$. Running `enumerate_level(d=3, e=0, delta_min=3, Delta=6)`:
1. **Base pass** (Super-$U(v)$-Cap + Packing + $U_{\mathrm{new}}$ Explosion): $1{,}056$ canonical configurations $\to$ **18 survivors**, all satisfying $\min_{i \in \{1,2,3\}} (\ell_i + c_i) \ge 3$.
2. **Recursive $v$-Starvation:** Since every vertex $u$ of out-degree $3$ has $|N^+(w) \cap S_{\mathrm{init}}(u)| \ge 3$ for every $w \in N^+(u)$, applying this to $u = s_1$ when $d^+(s_1) = 3$ and $s_1 \to v$ ($c_{sv} = 1$) forces $|W_{\mathrm{in}}| = |N^+(v) \cap S_{\mathrm{init}}(s_1)| \ge 3$. This eliminates 12 of the 18 survivors, leaving exactly **6 rigid surviving tuples**:

| # | $S = \lvert S_{\mathrm{init}}(v)\rvert$ | $(\ell_1, \ell_2, \ell_3)$ | $m_2$ | $(c_1, c_2, c_3)$ | $\lvert U(v)\rvert$ range | Forced for every $s_1 \in S_{\mathrm{init}}(v)$ |
| :- | :-: | :-: | :-: | :-: | :-: | :--- |
| 1 | 13 | $(4, 4, 3)$ | 2 | $(1, 1, 2)$ | $[2, 3]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |
| 2 | 13 | $(4, 4, 4)$ | 1 | $(1, 1, 0)$ | $[2, 3]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |
| 3 | 13 | $(4, 4, 4)$ | 1 | $(1, 1, 1)$ | $[2, 3]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |
| 4 | 13 | $(5, 4, 4)$ | 0 | $(0, 0, 0)$ | $[2, 3]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |
| 5 | 14 | $(5, 4, 4)$ | 1 | $(0, 1, 1)$ | $[4, 4]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |
| 6 | 14 | $(5, 5, 4)$ | 0 | $(0, 0, 0)$ | $[4, 4]$ | $d^+(s_1) = 3,\; s_1 \not\to v,\; W_{\mathrm{hit}} = \emptyset$ |

**Remark for follow-up lanes:** In all 6 surviving tuples, every $s_1 \in S_{\mathrm{init}}(v)$ has $d^+(s_1) = 3$ and $N^+(s_1) \subseteq U(v)$ (since $c_{sv} = 0$ and $W_{\mathrm{hit}} = \emptyset$). Thus $13$ (or $14$) independent vertices in $S_{\mathrm{init}}(v)$ send all $3$ of their out-arcs into $U(v)$ of size $\le 3$ (tuples 1–4, forcing $d^-(u) \ge 13$ for every $u \in U(v)$) or $4$ (tuples 5–6, forcing $\sum_{u \in U(v)} d^-(u) \ge 42$).

---

## 6. Reproducible Verification

Run:
```bash
python3 scratch/sqk-lane-audit-l195-and-even-d6-seal/verify_all.py && git status --short
```
All 5 suites (`suite1_audit_thm11pp`, `suite2_audit_structural_lemmas`, `suite3_reverify_l195_theorems`, `suite4_even_d6_full_closure`, `suite5_odd_sf_d3`) pass with exit code `0`, using exact integer arithmetic for all bounds and tuple enumerations, with `git status --short` showing only `?? scratch/`.
