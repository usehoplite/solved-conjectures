# SQK Lane 175 — Independent Audit of Lane 173, Resurrected $Z^*$-Cascade ($I_{\mathrm{bad}} \subseteq U(s_1)$), Master Fractional Disjoint-Expansion, and Odd-$n$ $\Delta^+ \le 6$ $\delta^+ \ge 2$ Closure

**Scope & Repository Hygiene:** All files created strictly under `scratch/sqk-lane-audit-l173-and-seal-even-dout6/` (`REPORT.md`, `verify_all.py`, `probe_mixed_d6.cpp`). Zero tracked repository or Lean files modified. Every finite check and witness is verified with exact integer/`Fraction` arithmetic in `verify_all.py` (4/4 suites pass, exit 0).

**Source Reconciliation Note:** `scratch/sqk-lane-audit-l170-zcascade-and-dout6/REPORT.md` and `verify_all.py` were not present on this thread's local branch (`hoplite/himera-df5c8076`). Lane 173's complete published finding (`sc_4c372e1365372bbbd3ac833c004db0af844ae1df9cb81b67e85b38a895d4a4cc`) and thread report (`thr_d803d3f7e15a4aa4b4b6c45fc3aae148` / `msg_run_293ddcbb03cb42e8b1311877560330fa_final_s18`) were retrieved via `swarm_context_control` and `other_thread_control`, and every theorem (New Thms A–E) was independently re-proved and audited from first principles.

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 173 (`sc_4c372e1365372bbbd3ac833c004db0af844ae1df9cb81b67e85b38a895d4a4cc`):**
   - **New Theorem A (Repaired $Z^*$-Cascade) — PRECISION CATCH + MAJOR UPGRADE:**
     - **Confirmed** Lane 173's catch on Lane 170's unpatched intermediate lifting bound ($2|Q| \le 2|S_{\mathrm{init}}(v)| + |R^{(1)}| - |Z^*|$ fails when deleting $Z^*$ creates uncovered isolated sources $I_{\mathrm{bad}}$ in $R^{(2)}$; verified by 4 explicit oriented SF sink-free counterexamples of orders $n \in \{16, 17, 22, 26\}$).
     - **Confirmed** the core inequality $|S_{\mathrm{init}}(v)| + c_1 + |I_{\mathrm{bad}}| \ge 2 d^+(s_1) + 3 + 2e$.
     - **GENUINE CATCH on $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}|$:** If $Z^*_{\mathrm{deg}=1}$ means initial out-degree $1$ in $R^{(1)}$, the bound $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}|$ is **FALSE**. We construct an infinite oriented SF sink-free counterexample family $G_k$ ($n = 7 + 2k$, $k \ge 2$) in which every $z \in Z^*$ has initial out-degree $2$ in $R^{(1)}$ ($|Z^*_{\mathrm{deg}=1}(R^{(1)})| = 0$), yet greedy peeling of one $z_1$ deletes a shared out-neighbor $x$, dropping the remaining $k-1$ vertices of $Z^*$ to residual out-degree $1$ and creating $|I_{\mathrm{bad}}| = k - 1$. The exact airtight bound is $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{rem,deg}=1}|$.
     - **NEW THEOREM 1 (Universal $I_{\mathrm{bad}} \subseteq U(s_1)$ Absorption & Resurrected $Z^*$-Cascade):** Every $y \in I_{\mathrm{bad}}$ is an out-neighbor of $Z^*_{\mathrm{rem}} \subseteq S_{\mathrm{init}}(s_1)$ inside $R^{(1)}(v) \subseteq H_0(s_1)$, so **$I_{\mathrm{bad}} \subseteq U(s_1)$ ALWAYS** (all digraphs, arbitrary $\Delta^+$, both parities, digons & sinks; verified on 1,546 random pairs + CE family). Retaining $|U(s_1)|$ in Theorem 3.B at $s_1$ cancels $|I_{\mathrm{bad}}|$ completely, **resurrecting** the unpatched $Z^*$-Cascade inequality with a 100% airtight proof:
       ```math
       |S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e + \bigl(|U(s_1)| - |I_{\mathrm{bad}}|\bigr) \ge 2 d^+(s_1) + 3 + 2e
       ```
       and for $d^+(v) = 1$ (oriented, $N^+(v) = \{w\}$): $\ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e$.
     - **NEW LEMMA 1 ($r(w) \ge 1$):** In every oriented min-CE (both parities, arbitrary $\Delta^+$), every $d^+(v) = 1$ ($N^+(v) = \{w\}$) satisfies $r(w) = d^+(w) - \ell(w) \ge 1$. Combining with Resurrected $Z^*$-Cascade + Lemma B1 gives $\ell(w) \ge 10$ and $d^+(w) \ge 11$ on even $n$, proving **$\delta^+(D) \ge 2$ for 100% of even-$n$ oriented $\Delta^+(D) \le 10$** (zero sink-free assumption; strictly improving Lane 170's $\Delta^+ \le 9$).
   - **New Theorem B ($Z^*$-Free $d^+(v)=2$):** **100% AIRTIGHT** (5-line proof + 35 tuples at $\Delta^+ \le 6$). Resurrected $Z^*$-Cascade additionally collapses all 15 mixed ($c \ge 1$) tuples down to the unique triple $(a, b, c) = (4, 4, 1)$ ($u \in \{2, 3, 4\}$).
   - **New Theorem C (Disjoint-Leaf Expansion & Core Penalty):** **100% AIRTIGHT** (with minor digon clarification: $\mathrm{Core}(x)$ sums over $L(x) \cap S_{\mathrm{init}}(y) = L(x) \setminus \{y\}$ when a digon $y \leftrightarrow x$ has $N^-(y) = \{x\}$).
   - **New Theorem D (Arbitrary-Depth Leaf-Driven Even-$n$ Oriented $\Delta^+ \le 6$ Impossibility):** **100% AIRTIGHT** (independently re-proved with clean 3-line kills of $(2,4,1)$, $(4,2,1)$, and $(3,3,1)$).
   - **New Theorem E (Odd-$n$ Oriented SF $d^+=1,2$):** **100% AIRTIGHT** (and now strictly superseded at $d^+=1$ by Target 3).

2. **Target 2 — Even-$n$ Oriented $\Delta^+(D) \le 6$ (Mixed $W_1 / W_{\ge 2}$, Zero Sink-Free Assumption):**
   - **NEW THEOREM 2 (Master Fractional Disjoint-Expansion Theorem):** Strictly generalizes New Theorem C to arbitrary weights $\alpha : V \to [0, 1]$ (verified on 7,287 exact `Fraction` instances with digons & sinks):
     ```math
     \sum_{s \in S_{\mathrm{init}}(y)} (1 - g_\alpha(s)) + \sum_{u \in N^+[y]} \alpha(u) \frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)} \ge d^+(y) + 2 + e,
     \qquad g_\alpha(x) := \sum_{u \in N^+(x)} \frac{\alpha(u)}{d^-(u)}.
     ```
     At $\alpha \equiv 1$, this yields the degree-free identity $\sum_{s \in S_{\mathrm{init}}(y)} (1 - g(s)) \ge g(y) + 1 + e$ (with exact global mean $\frac{1}{n} \sum_{x} g(x) = 1$). At $\alpha = \mathbf{1}_{W_{\le 6}}$, it kills the 3-class mixed $H \to L \to W_2 \to H$ configuration ($-\frac{1}{2} < 9$).
   - **NEW THEOREM 3 ($W_1 = \emptyset \implies \delta^+(D) \ge 4$ for Even-$n$ Oriented $\Delta^+(D) \le 7$):** Using Resurrected $Z^*$-Cascade ($c_1 = 0$ at $d^+ = 3$) and the arc budget ($2|S_{\mathrm{init}}(v)| \le 3\Delta^+ \le 21 < 22$), every $W_1 = \emptyset$ even-$n$ oriented $\Delta^+ \le 7$ min-CE has $\delta^+(D) \ge 4$ (improving Lane 170's $\delta^+ \ge 3$), and at $\Delta^+ \le 6$ any $d^+(v) = 4$ vertex is forced into $|S_{\mathrm{init}}(v)| = 10, |U(v)| = 3, r(w_i) = 1$.
   - **Honest Status:** Full 100% general mixed $W_1/W_{\ge 2}$ even-$n$ oriented $\Delta^+ \le 6$ remains **OPEN**. The exact surviving obstruction is characterized (low-in-degree vertices in $W_{2..6}$ with $g_L \ge 1$ absorbing arcs from $S_{\mathrm{init}}(v)$ back into $N^+(v)$), and a bounded 25s C++17 SA probe (`probe_mixed_d6.cpp`) found 0 witnesses across $n \in \{16, 20, 24, 30, 36\}$.

3. **Target 3 — SEALED $\delta^+(D) \ge 2$ for 100% of Odd-$n$ Oriented SF $\Delta^+(D) \le 6$:**
   - **NEW THEOREM 4 (Odd-$n$ Oriented SF $\Delta^+ \le 6$ Closure):** By Resurrected $Z^*$-Cascade ($e = 0$), $d^+(v) = 1 \implies \ell(w) \ge 6$; by Lemma 1 ($r(w) \ge 1$), $d^+(w) \ge \ell(w) + 1 \ge 7 > 6$. Hence **$\delta^+(D) \ge 2$ for 100% of odd-$n$ oriented SF $\Delta^+(D) \le 6$**.
   - **Corollary:** Every $d^+(v) = 2$ vertex in an odd-$n$ oriented SF $\Delta^+ \le 6$ min-CE satisfies $|S_{\mathrm{init}}(v)| + c_1 \ge 7$ (and $c \ge 1 \implies |S_{\mathrm{init}}(v)| \ge 7$).

---

## 1. Target 1 — Independent Audit of Lane 173 (`sc_4c372e1365372bbbd3ac833c004db0af844ae1df9cb81b67e85b38a895d4a4cc`)

### 1.1 Notation & Foundation (Theorem 3.B)
Let $D = (V, A)$ be a finite loopless source-free digraph of order $n = |V|$, with parity indicator $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd. In a hereditary SQK minimum counterexample $D$, every QK $Q$ satisfies $2|Q| \ge n + 1 + e$, while every proper source-free induced subdigraph $R_{\mathrm{sf}}$ has a QK $Q_R$ with $2|Q_R| \le |R_{\mathrm{sf}}|$. For any non-sink vertex $v \in V$:
- $N^+[v] = \{v\} \cup N^+(v)$, $H_0(v) = V \setminus N^+[v]$,
- $S_{\mathrm{init}}(v) = \{u \in H_0(v) : N^-(u) \subseteq N^+[v]\}$ (independent set, every $u \in S_{\mathrm{init}}(v)$ has $\emptyset \neq N^-(u) \subseteq N^+(v)$),
- $U(v) = N^+(S_{\mathrm{init}}(v)) \cap H_0(v)$, $R^{(1)}(v) = H_0(v) \setminus (S_{\mathrm{init}}(v) \cup U(v))$,
- $L(x) = \{u \in V : N^-(u) = \{x\}\}$, $\ell(x) = |L(x)|$, $W_1 = \{u \in V : d^-(u) = 1\}$, $W_{\ge 2} = V \setminus W_1$.

**Theorem 3.B (Universal $S_v$-Union Bound, airtight incl. digons/sinks):** For every non-sink $v \in V$,
```math
|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e.
```
*Proof sketch:* Iteratively peel sources of $R^{(1)}(v)$ (every appearing source is already 2-covered by $S_{\mathrm{init}}(v) \cup Q_0^{(2)}$; isolated ones drop to $I_{\mathrm{cov}}$ at net $-1$, degree-$\ge 1$ ones enter $Q_0^{(2)}$ with $|P_0^{(2)}| \ge |Q_0^{(2)}|$) down to a source-free core $R_{\mathrm{sf}}$ with QK $Q_R$. Set $Q_1 = Q_0^{(2)} \cup Q_R$ and $Q_{\mathrm{base}} = S_{\mathrm{init}}(v) \cup Q_1$. If $Q_{\mathrm{base}}$ has an arc to $v$, it is a QK of $D$ with $2|Q_{\mathrm{base}}| \le n - d^+(v) - 1 + |S_{\mathrm{init}}(v)| - |U(v)|$, forcing $|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e$. Otherwise, choose a minimal $S_{\mathrm{rem}} \subseteq S_{\mathrm{init}}(v)$ covering $U(v)$ ($|S_{\mathrm{rem}}| \le \min(|S_{\mathrm{init}}(v)|, |U(v)|)$); then $Q = \{v\} \cup S_{\mathrm{rem}} \cup Q_1$ is a QK of $D$ with $2|Q| \le n + 1 - d^+(v) \le n$, contradiction. $\square$

### 1.2 Audit of New Theorem A — Precision Catch & Universal $I_{\mathrm{bad}} \subseteq U(s_1)$ Resurrection

**Confirmed Catch on Lane 170:** In `verify_all.py` (Suite 1A), we verify 4 explicit oriented SF sink-free digraphs ($n \in \{16, 17, 22, 26\}$) where deleting $Z^*$ creates $|I_{\mathrm{bad}}| = m$ uncovered isolated sources in $R^{(2)}$, violating Lane 170's intermediate lifting bound $2|Q| \le 2|S_{\mathrm{init}}(v)| + |R^{(1)}| - |Z^*|$ by $+m$ (and confirmed by exact brute-force QK search for $n \in \{16, 17\}$).

**Precision Catch on Lane 173's $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}|$:**
For every $k \ge 2$, define the oriented SF sink-free digraph $G_k$ on $n = 7 + 2k$ vertices $\{v, w, s_1, s_2, s_3, a_1, z_1, \dots, z_k, x, y_1, \dots, y_k\}$ with arcs:
$v \to w$, $w \to \{s_1, s_2, s_3\}$, $s_1 \to a_1$, $s_2, s_3 \to v$, $a_1 \to \{z_1, \dots, z_k\}$, $z_i \to \{x, y_i\}$ for $1 \le i \le k$, and $x, y_1, \dots, y_k \to v$.
Then $Z^* = \{z_1, \dots, z_k\}$, and **every** $z_i \in Z^*$ has initial out-degree $2$ in $R^{(1)}(v)$, so $|Z^*_{\mathrm{deg}=1}(R^{(1)})| = 0$. Yet after greedily peeling $z_1$ into $Q_0^{(2)}$ (deleting $\{z_1, x, y_1\}$), every remaining $z_2, \dots, z_k$ drops to residual out-degree $1$ in $R$, producing $|I_{\mathrm{bad}}| = k - 1$ uncovered isolated sources $\{y_2, \dots, y_k\}$ in $R^{(2)}$. Thus $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}(R^{(1)})|$ fails by $+(k-1)$. The exact airtight bound is $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{rem,deg}=1}|$ (residual out-degree $1$ in $R$ after greedy peeling of $Q_0^{(2)}$).

**Theorem 1 (Universal $I_{\mathrm{bad}} \subseteq U(s_1)$ Absorption & Resurrected $Z^*$-Cascade):**
*In every hereditary SQK min-CE $D$ (arbitrary $\Delta^+, \Delta^-$, parity $e \in \{0, 1\}$, allowing digons and sinks), for every non-sink $v \in V$ with $U(v) \neq \emptyset$ and every $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 := N^+(s_1) \cap U(v) \neq \emptyset$:*
1. *$I_{\mathrm{bad}} \subseteq U(s_1)$, hence $|I_{\mathrm{bad}}| \le |U(s_1)|$.*
2. *Let $c_1 := |\{z \in S_{\mathrm{init}}(v) : N^-(z) \subseteq N^+(s_1) \cap N^+(v)\}|$. Then*
   ```math
   |S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e + \bigl(|U(s_1)| - |I_{\mathrm{bad}}|\bigr) \ge 2 d^+(s_1) + 3 + 2e.
   ```
3. *If $D$ is oriented and $d^+(v) = 1$ with $N^+(v) = \{w\}$, then $c_1 = 0$ and*
   ```math
   \ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e.
   ```

*Proof:*
1. Every $y \in I_{\mathrm{bad}}$ became an uncovered isolated source in $R^{(2)} = R \setminus Z^*_{\mathrm{rem}}$ only upon deleting $Z^*_{\mathrm{rem}}$ (sources of $R^{(1)}$ are 2-covered by $S_{\mathrm{init}}(v)$; sources created by peeling $Q_0^{(2)}$ are 2-covered by $Q_0^{(2)}$). Hence $y \in N^+(Z^*_{\mathrm{rem}}) \subseteq N^+(S_{\mathrm{init}}(s_1))$. Moreover, $N^+[s_1] = \{s_1\} \cup N^+(s_1) \subseteq S_{\mathrm{init}}(v) \cup N^+[v] \cup U(v)$, which is disjoint from $R^{(1)}(v)$; thus $R^{(1)}(v) \subseteq H_0(s_1)$. Since $y \in V(R^{(2)}) \subseteq R^{(1)}(v)$, we get $y \in N^+(S_{\mathrm{init}}(s_1)) \cap H_0(s_1) = U(s_1)$.
2. Repaired peeling of $R^{(1)}(v)$ (greedily peeling $Q_0^{(2)} \subseteq Z^*$ with residual out-degree $\ge 2$, then deleting $Z^*_{\mathrm{rem}}$ which is 2-covered by $s_1$, then peeling $R^{(2)}$ while tracking $I_{\mathrm{bad}}$) gives $|S_{\mathrm{init}}(v)| - |U(v)| - |Z^*| + |I_{\mathrm{bad}}| \ge d^+(v) + 2 + e$ (in Case 2 where $Q_{\mathrm{base}}$ misses $v$, choose $S_{\mathrm{rem}} \ni s_1$ covering $U(v)$ with $|S_{\mathrm{rem}}| \le 1 + |U(v)| - |A_1| \le |U(v)|$, giving $2|Q| \le n + 1 - d^+(v) \le n$).
   Partition $S_{\mathrm{init}}(s_1)$ across $V = N^+[v] \sqcup S_{\mathrm{init}}(v) \sqcup U(v) \sqcup R^{(1)}(v)$:
   - $S_{\mathrm{init}}(s_1) \cap U(v) = \emptyset$: any $u \in U(v)$ has an in-neighbor $s \in S_{\mathrm{init}}(v)$; if $s = s_1$ then $u \in N^+(s_1) \implies u \notin S_{\mathrm{init}}(s_1)$, and if $s \neq s_1$ then $s \notin N^+(s_1)$ (as $S_{\mathrm{init}}(v)$ is an IS) so $u \notin S_{\mathrm{init}}(s_1)$.
   - $|S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| = c_1$, $|S_{\mathrm{init}}(s_1) \cap N^+[v]| =: c_0$, and $|S_{\mathrm{init}}(s_1) \cap R^{(1)}(v)| = |Z^*|$.
   Thus $|Z^*| = |S_{\mathrm{init}}(s_1)| - c_0 - c_1$. Applying Theorem 3.B to $s_1$ gives $|S_{\mathrm{init}}(s_1)| \ge d^+(s_1) + 2 + e + |U(s_1)|$. Substituting both into the peeling bound yields
   ```math
   |S_{\mathrm{init}}(v)| + c_1 \ge d^+(s_1) + |U(v)| + (d^+(v) - c_0) + 4 + 2e + \bigl(|U(s_1)| - |I_{\mathrm{bad}}|\bigr).
   ```
   Since $B_1 := N^+(s_1) \cap N^+[v]$ is disjoint from $S_{\mathrm{init}}(s_1) \cap N^+[v]$, we have $|B_1| + c_0 \le |N^+[v]| = d^+(v) + 1$, so $d^+(v) - c_0 \ge |B_1| - 1$. Using $|U(v)| \ge |A_1|$ and $|A_1| + |B_1| = d^+(s_1)$ gives $|U(v)| + (d^+(v) - c_0) \ge d^+(s_1) - 1$, proving (2).
3. For oriented $d^+(v) = 1$ ($N^+(v) = \{w\}$), $w \to s_1 \implies s_1 \not\to w$, so $N^+(s_1) \cap N^+(v) = \emptyset \implies c_1 = 0$, and $c_0 \le 1 = d^+(v)$ (if $s_1 \to v$ then $v \notin S_{\mathrm{init}}(s_1)$; if $s_1 \not\to v$ then $w \notin S_{\mathrm{init}}(s_1)$), so $d^+(v) - c_0 \ge 0$, yielding $\ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e$. $\square$

**Lemma 1 (Non-Empty Residual $r(w) \ge 1$):**
*In every oriented hereditary SQK min-CE $D$ (both parities, arbitrary $\Delta^+$), every $v \in V$ with $d^+(v) = 1$ ($N^+(v) = \{w\}$) satisfies $r(w) := d^+(w) - \ell(w) \ge 1$.*
*Proof:* If $r(w) = 0$, then $N^+(w) = L(w) = S_{\mathrm{init}}(v)$, so $S_{\mathrm{init}}(w) \subseteq N^+(L(w)) \subseteq \{v\} \cup U(v)$ (as $w \notin S_{\mathrm{init}}(w)$). By Theorem 3.B at $w$ and $v$, $\ell(w) + 2 + e \le |S_{\mathrm{init}}(w)| \le 1 + |U(v)| \le 1 + (\ell(w) - 3 - e) = \ell(w) - 2 - e$, contradiction ($4 + 2e \le 0$). $\square$

**Corollary 1 (Even-$n$ Oriented $\delta^+ \ge 2$ up to $\Delta^+ \le 10$, Zero SF Assumption):**
*In every even-$n$ ($e = 1$) oriented min-CE, $d^+(v) = 1 \implies \ell(w) \ge 10$ and $d^+(w) \ge 11$. Hence $\delta^+(D) \ge 2$ for 100% of even-$n$ oriented digraphs with $\Delta^+(D) \le 10$.*
*Proof:* By Theorem 1(3), $\ell(w) \ge d^+(s_1) + |A_1| + 6 \ge 8$. If $\ell(w) = 8$, then $|U(v)| \le 4$ and every $s \in L(w)$ has $d^+(s) + |A_1(s)| \le 2$, forcing $N^+(s) = \{u\}$ for some $u \in U(v)$ ($N^+(s) = \{v\}$ fails Thm 3.B since $|S_{\mathrm{init}}(s)| \le 1 < 4$); by Lemma B1 (Even-$n$ Dominated-Twin), $|L(w)| \le |U(v)| \le 4 < 8$. If $\ell(w) = 9$, then $|U(v)| \le 5$ and every $s \in L(w)$ has $N^+(s) \in \{\{u\}, \{v, u\}\}$ for some $u \in U(v)$; Lemma B1 allows at most one $s \in L(w)$ per $u \in U(v)$, giving $9 \le 5$. Thus $\ell(w) \ge 10$, and Lemma 1 gives $d^+(w) \ge 11$. $\square$

### 1.3 Audit of New Theorems B, C, D, E
- **New Theorem B (100% AIRTIGHT):** On even-$n$ oriented $\Delta^+ \le 7$ min-CEs, $\delta^+ \ge 2$ holds. For $d^+(v) = 2$ ($N^+(v) = \{w_1, w_2\}$): $|U(v)| = 0$ forces exact twins in $L_1$ or $L_2$, giving $|S_{\mathrm{init}}(v)| \le 2 < 5$; $|U(v)| = 1$ gives $c \le 1$ and $a, b \le 3$ by Lemma B1, so $a+b+c \ge 6$ forces $a = 3$ (wlog), giving $s_1 \in L_1$ with $N^+(s_1) = \{v, w_2\}$ and $|S_{\mathrm{init}}(s_1)| \le 1 + b \le 4 < 5$. Thus $|U(v)| \ge 2, |S_{\mathrm{init}}(v)| \ge 7$. At $\Delta^+ \le 6$, $r_1 = 0$ forces $S_{\mathrm{init}}(w_1) \subseteq \{v\} \cup U(v)$, so $a+c+3 \le 1 + (a+b+c-5) \implies b \ge 7$, contradiction; hence $r_1, r_2 \ge 1$, yielding exactly 35 tuples $(a,b,c,u)$ (`verify_all.py` Suite 2A).
  - **Resurrected $Z^*$-Cascade Sharpening:** For any $d^+(v) = 2$ vertex with $c \ge 1$, any $s_1 \in C$ has $c_1(s_1) = 0$ (by orientation) and $A_1(s_1) \neq \emptyset$ (since $d^+(s_1) \ge 2$), so Theorem 1(2) forces $|S_{\mathrm{init}}(v)| \ge 2(2) + 5 = 9$. Since $a+b+c \le 10-c$, this collapses all 15 tuples with $c \ge 1$ down to the **unique** $(a, b, c) = (4, 4, 1)$ ($u \in \{2, 3, 4\}$).
- **New Theorem C (100% AIRTIGHT, minor digon clarification):** For any non-sink $y$, $\{L(s) \setminus \{y\} : s \in S_{\mathrm{init}}(y)\}$ are pairwise disjoint subsets of $U(y)$, so $|U(y)| \ge \sum_{s \in S_{\mathrm{init}}(y)} \ell(s) - \mathbf{1}_y$, yielding $\sum_{s \in S_{\mathrm{init}}(y)} (1 - \ell(s)) + \mathbf{1}_y \ge d^+(y) + 2 + e$. For Core Penalty, $|U(y)| \ge \sum_{x \in N^+(y)} |\mathrm{Core}(x)| - 1$ holds with $\mathrm{Core}(x) := \bigsqcup_{s \in L(x) \cap S_{\mathrm{init}}(y)} L(s)$ (for oriented digraphs $L(x) \subseteq S_{\mathrm{init}}(y)$ automatically; with a digon $y \leftrightarrow x$ and $N^-(y) = \{x\}$, $y \in L(x) \setminus S_{\mathrm{init}}(y)$ must be excluded, verified in Suite 2B).
- **New Theorem D (100% AIRTIGHT):** Assume $S_{\mathrm{init}}(v) \subseteq W_1$ for all $v$ on an even-$n$ oriented $\Delta^+ \le 6$ min-CE. Setting $f(x) = \sum_{s \in L(x)} (1 - \ell(s)) = a_0(x) - E(x)$ and $M_0 = \max_x f(x) = f(w^*)$: using $\sum_{s \in L_+(w^*)} f(s) \le \sum_{s \in L_+(w^*)} \ell(s) = a_+(w^*) + E(w^*)$, the $a_+ + E$ terms cancel in New Theorem C at $w^*$, giving $(r - 1)(M_0 - 1) \ge 4 - \mathbf{1}_{w^*}$ with $M_0 + r \le 6$. The 4 integer solutions are $(2,4,1), (4,2,1), (3,3,0), (3,3,1)$ (Suite 2C). In $(2,4,1)$ and $(4,2,1)$, equality forces every $x \in R(w^*)$ to achieve $f(x) = M_0$, yet $\mathbf{1}_{w^*} = 1$ gives some $x_0 \in R(w^*)$ with $a_+(x_0) \ge 1 \implies r(x_0) \le 5 - M_0$, violating $(r(x_0)-1)(M_0-1) \ge 3$. In $(3,3,1)$, $\mathbf{1}_{w^*} = 1$ means $N^-(w^*) = \{s_0\}$ for $s_0 \in L_+(h_1)$, forcing $f(h_1) = 2, f(h_2) = f(h_3) = 3$ and equality in New Thm C at $w^*$; hence every $s \in L(h_2)$ has $N^+(s) \subseteq \{h_1, h_3\} \cup L(w^*)$ (since $s \not\to w^*$ as $N^-(w^*) = \{s_0\}$!), forcing $N^+(s) = \{h_1, h_3\}$ for all 3 vertices of $L(h_2)$, contradicting Lemma B1. In $(3,3,0)$, $|U(w^*)| = 0$ forces every $s \in L(h_i)$ to have $(r_H, r_L) = (3, 1)$, so $L(h_2)$ sends arcs into $L(w^*) \setminus N^+(s) \subseteq S_{\mathrm{init}}(s)$, contradicting independence of $S_{\mathrm{init}}(s)$.
- **New Theorem E (100% AIRTIGHT):** Verified cleanly in Suite 2D (and strictly strengthened at $d^+=1$ by Theorem 4 below).

---

## 2. Target 2 — Even-$n$ Oriented $\Delta^+(D) \le 6$ (Mixed $W_1 / W_{\ge 2}$)

### 2.1 Master Fractional Disjoint-Expansion Theorem
**Theorem 2 (Master Fractional Disjoint-Expansion, arbitrary $\Delta^+$, both parities, digons & sinks):**
*Let $D = (V, A)$ be a hereditary SQK min-CE of order $n$ (parity $e \in \{0, 1\}$), and let $\alpha : V \to [0, 1]$ be any vertex weight function. Define $g_\alpha(x) := \sum_{u \in N^+(x)} \frac{\alpha(u)}{d^-(u)}$. Then $\sum_{x \in V} g_\alpha(x) = \sum_{u \in V} \alpha(u)$, and for every non-sink $y \in V$:*
```math
\sum_{s \in S_{\mathrm{init}}(y)} (1 - g_\alpha(s)) + \sum_{u \in N^+[y]} \alpha(u) \frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)} \ge d^+(y) + 2 + e.
```
*In particular, using $|N^-(w) \cap S_{\mathrm{init}}(y)| \le d^-(w) - 1$ for every $w \in N^+(y)$ (since $y \in N^-(w) \setminus S_{\mathrm{init}}(y)$):*
```math
\sum_{s \in S_{\mathrm{init}}(y)} (1 - g_\alpha(s)) \ge \sum_{w \in N^+(y)} (1 - \alpha(w)) + g_\alpha(y) - \alpha(y) + 2 + e.
```
*Proof:* $|U(y)| \ge \sum_{u \in U(y)} \alpha(u) \frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)} = \sum_{s \in S_{\mathrm{init}}(y)} \bigl(g_\alpha(s) - \sum_{u \in N^+(s) \cap N^+[y]} \frac{\alpha(u)}{d^-(u)}\bigr)$. Swapping the second sum and substituting into Theorem 3.B ($|S_{\mathrm{init}}(y)| - |U(y)| \ge d^+(y) + 2 + e$) yields both inequalities. $\square$

- **Specializations:** $\alpha = \mathbf{1}_{W_1}$ recovers New Theorem C; $\alpha \equiv 1$ gives the degree-free identity $\sum_{s \in S_{\mathrm{init}}(y)} (1 - g(s)) \ge g(y) + 1 + e$ (with exact average $\frac{1}{n}\sum_x g(x) = 1$); $\alpha = \mathbf{1}_{W_{\le 6}}$ kills the 3-class mixed $H \to L \to W_2 \to H$ configuration ($r=k=3$) with $-\frac{1}{2} < 9$ (Suite 3B). Verified on 7,287 exact `Fraction` instances (Suite 3A).

### 2.2 New Closure for $W_1 = \emptyset$ Even-$n$ Oriented $\Delta^+ \le 7$
**Theorem 3 ($W_1 = \emptyset \implies \delta^+(D) \ge 4$ for Even-$n$ Oriented $\Delta^+(D) \le 7$):**
*Every even-$n$ oriented $\Delta^+(D) \le 7$ hereditary SQK min-CE with $W_1 = \emptyset$ ($\delta^-(D) \ge 2$) satisfies $\delta^+(D) \ge 4$. Moreover, at $\Delta^+(D) \le 6$, any $d^+(v) = 4$ vertex must satisfy $|S_{\mathrm{init}}(v)| = 10$, $|U(v)| = 3$, and $r(w_i) = 1$ for all $w_i \in N^+(v)$.*
*Proof:* By Lane 170 Cor 2.A2(2) (airtight), $\delta^+(D) \ge 3$. Suppose $d^+(v) = 3$. If $|U(v)| = 0$, every $s \in S_{\mathrm{init}}(v)$ has $|N^+(s)| \le 4 - 2 = 2 < 3$, impossible. If $|U(v)| = 1$, $N^+(s)$ is uniquely determined by the 2-subset $N^-(s) \subseteq N^+(v)$, so Lemma B1 gives $|S_{\mathrm{init}}(v)| \le \binom{3}{2} = 3 < 7$, impossible. Thus $|U(v)| \ge 2$. Pick $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 \neq \emptyset$. Since $d^-(s_1) \ge 2$ and $D$ is oriented, $|N^+(s_1) \cap N^+(v)| \le 3 - 2 = 1 < 2 \le d^-(z)$ for all $z$, so $c_1(s_1) = 0$. By Theorem 1(2) ($d^+(s_1) \ge 3, e = 1$), $|S_{\mathrm{init}}(v)| \ge 2(3) + 5 = 11$. Yet the arc budget out of $N^+(v)$ gives $2|S_{\mathrm{init}}(v)| \le 3 \Delta^+ \le 21 \implies |S_{\mathrm{init}}(v)| \le 10 < 11$, contradiction.
For $d^+(v) = 4$ at $\Delta^+ \le 6$: any $w \in N^+(v)$ with $r(w) = 0$ would force $S_{\mathrm{init}}(w) \subseteq \{v\} \cup U(v)$, giving $d^+(w) + 3 \le 1 + |U(v)| \le 1 + (12 - 7) = 6 \implies d^+(w) \le 3 < 4$, impossible. Hence $r(w) \ge 1$ for all $w \in N^+(v)$, so $2|S_{\mathrm{init}}(v)| \le 4 \cdot 5 = 20 \implies |S_{\mathrm{init}}(v)| \le 10$. Every $s \in S_{\mathrm{init}}(v)$ has $A_1(s) \neq \emptyset$, so Theorem 1(2) forces $m(\bar{Q}) \ge 13 - |S_{\mathrm{init}}(v)|$ for complementary 2-subsets $Q, \bar{Q} \subseteq N^+(v)$. For $|S_{\mathrm{init}}(v)| = 8$ ($|U| \le 1$), $m(Q) \le 1 < 5$; for $|S_{\mathrm{init}}(v)| = 9$ ($|U| \le 2$), Lemma B1 gives $m(Q) \le \binom{3}{2} = 3 < 4$. Thus $|S_{\mathrm{init}}(v)| = 10$, $|U(v)| = 3$, and $r(w_i) = 1$. $\square$

### 2.3 Status of Full General Mixed $W_1/W_{\ge 2}$ Even-$n$ Oriented $\Delta^+(D) \le 6$
Full 100% general mixed $W_1/W_{\ge 2}$ even-$n$ oriented $\Delta^+ \le 6$ remains **OPEN**:
- In Hub-Source Cycle templates, pure $W_1$ requires $\Delta^+ \ge 8$ and pure $W_2$ requires $\Delta^+ \ge 14$ (Suite 3E), and mixing $W_2$ strictly worsens the arc budget.
- In Theorem 2 ($\alpha = \mathbf{1}_{W_{\le 6}}$), the remaining analytical gap is that $W_{2..6}$ vertices in $N^+(v)$ with $g_L \ge 1$ can absorb arcs from $S_{\mathrm{init}}(v)$ back into $N^+(v)$, making the relaxed lower bound on $|U(v)|$ negative when $|U(v)|$ is small.
- Bounded 25s C++17 SA (`probe_mixed_d6.cpp`, exploratory only) found 0 witnesses for Theorem 3.B across $n \in \{16, 20, 24, 30, 36\}$ (`W1=0` best deficit $96..216$; mixed best deficit $65..178$).

---

## 3. Target 3 — Sealing $\delta^+(D) \ge 2$ for 100% of Odd-$n$ Oriented SF $\Delta^+(D) \le 6$

**Theorem 4 (Odd-$n$ Oriented SF $\Delta^+(D) \le 6 \implies \delta^+(D) \ge 2$):**
*Every odd-$n$ ($e = 0$) oriented sink-free hereditary SQK minimum counterexample $D$ with $\Delta^+(D) \le 6$ satisfies $\delta^+(D) \ge 2$.*
*Proof:* Suppose for contradiction that $d^+(v) = 1$ with $N^+(v) = \{w\}$. By New Theorem E (airtight), $|U(v)| \ge 1$, so there exists $s_1 \in S_{\mathrm{init}}(v) = L(w)$ with $A_1 = N^+(s_1) \cap U(v) \neq \emptyset$. By Theorem 1(3) (Resurrected $Z^*$-Cascade, $e = 0$), $\ell(w) \ge d^+(s_1) + |A_1| + 4 \ge 1 + 1 + 4 = 6$. By Lemma 1, $r(w) = d^+(w) - \ell(w) \ge 1$, so $d^+(w) \ge \ell(w) + 1 \ge 7 > 6 = \Delta^+(D)$, contradiction. $\square$

*(Remark: Even without $Z^*$-Cascade, Suite 4B also verifies an independent elementary elimination of $\ell(w) \in \{5, 6\}$ and $(\ell(w) = 4, d^+(w) = 5)$.)*

**Corollary 2 (Odd-$n$ Oriented SF $\Delta^+ \le 6$ $d^+(v) = 2$ Sharpening):**
*In every odd-$n$ oriented SF $\Delta^+(D) \le 6$ min-CE, every $d^+(v) = 2$ vertex satisfies $|S_{\mathrm{init}}(v)| + c_1(s_1) \ge 7$ for every $s_1 \in S_{\mathrm{init}}(v)$ with $A_1(s_1) \neq \emptyset$. In particular, if $c = |S_{\mathrm{init}}(v) \cap W_2| \ge 1$, then $|S_{\mathrm{init}}(v)| \ge 7$.*
*Proof:* By Theorem 4, $d^+(s_1) \ge 2$. Theorem 1(2) ($e = 0$) gives $|S_{\mathrm{init}}(v)| + c_1(s_1) \ge 2(2) + 3 = 7$. Any $s_1 \in C$ has $c_1(s_1) = 0$ and $A_1(s_1) \neq \emptyset$ (since $d^+(s_1) \ge 2$ and $s_1 \not\to w_1, w_2$). $\square$
