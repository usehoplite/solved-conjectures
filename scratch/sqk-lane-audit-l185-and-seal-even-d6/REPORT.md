# SQK Lane 187: Independent Audit of Lane 185, Nuclear Leaf-Cascade, Private-Leaf Expansion, and Mixed Even-$n$ / Odd-$n$ $\Delta^+ \le 6$ Sharpenings

**Directory:** `scratch/sqk-lane-audit-l185-and-seal-even-d6/`
**Files:** `REPORT.md`, `verify_all.py` (4/4 exact integer/`Fraction` suites, exit 0), `sa_even_d6_check.cpp`

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 185 (`sc_9fc9c7f8d4df63c00190e9c8c174b1e793ee0fb3eaf58fd208160dea08c9c4a2`):**
   - **Super-Sharpened Theorem 1.1+:** **100% AIRTIGHT** across arbitrary digons and sinks ($d^+(s_1) \ge 1$ on odd $n$, unconditional on even $n$). Re-derived from first principles directly on $R^{(2)} = D - (N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1))$ with zero double-counting of $N^+[v] \cap S_{\mathrm{init}}(s_1)$ or $S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)$ and full $I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R^{(2)})$ absorption. Verified constructively on **2,487** random and adversarial lifts (`verify_all.py` Suite 1: 0 failures).
   - **New Theorem 2.A (Unconditional $\delta^+(D) \ge 3$ for 100% of general mixed $W_1 / W_{\ge 2}$ even-$n$ oriented $\Delta^+ \le 6$, zero SF assumption):** **MAIN THEOREM CONFIRMED TRUE**, with **1 genuine audit catch & repair** in Lemma 2.A:
     - **Catch #1:** Lane 185's Lemma 2.A claimed $e_{\mathrm{ext}}(w_i) \ge 1$ for both $w_1, w_2 \in N^+(v)$ via $|S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le 8 < 9$. That inequality **fails when $w_1 \to w_2$**, because then $L(w_2) \subseteq S_{\mathrm{init}}(w_1)$ allows $|S_{\mathrm{init}}(w_1)| \le |U(v)| + 1 + \ell(w_2)$ (explicit oriented witness in `verify_all.py` Suite 2 has $|S_{\mathrm{init}}(v)| = 10, |U(v)| = 5, e_{\mathrm{ext}}(w_1) = 0$, yet $|S_{\mathrm{init}}(w_1)| = 10 > 6$).
     - **Repair (Lemma 2.A-Fixed):** $a_{i, 3-i} + e_{\mathrm{ext}}(w_i) \ge 1$ for both $i = 1, 2$ (if $a_{i, 3-i} = 0$, then $N^+(w_i) \subseteq S_{\mathrm{init}}(v)$ forces $S_{\mathrm{init}}(w_i) \subseteq U(v) \cup \{v\}$, giving $9 \le |S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le |S_{\mathrm{init}}(v)| - 4 \le 8$, contradiction). This still forces $|S_{\mathrm{init}}(v)| \in \{9, 10\}$, $M = 2$, $\ell(w_1), \ell(w_2) \ge 4$, $d^+(w_1), d^+(w_2) \ge 5$, and $w_1, w_2 \notin S_{\mathrm{init}}(s)$ (since Theorem 1.1+ at $(s, w_i)$ would force $12 \ge |S_{\mathrm{init}}(s)| \ge 2(5) + 5 = 15$). Moreover, our new **Nuclear Leaf-Cascade Lemma** finishes Theorem 2.A in 3 lines without even needing Lemma B1!
   - **New Theorem 2.B ($d^+(v) = 3$ Tight Reduction):** **1 genuine audit catch (circularity + $w_i \to w_j$ gap):**
     - **Catch #2:** Claiming $e_{\mathrm{ext}}(w_i) \ge 1$ for all $i = 1, 2, 3$ to deduce $|S_{\mathrm{init}}(v)| \le 15$ fails both when $a_i \ge 1$ ($L(w_j) \subseteq S_{\mathrm{init}}(w_i)$) and when $a_i = e_i = 0$ (since $11 \le |S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le |S_{\mathrm{init}}(v)| - 5$ only forces $|S_{\mathrm{init}}(v)| \ge 16$, which does not contradict $|S_{\mathrm{init}}(v)| \le 18$; explicit witness in `verify_all.py` Suite 2 has $|S_{\mathrm{init}}(v)| = 18, |U(v)| = 12, |S_{\mathrm{init}}(w_1)| = 12 \ge 11$). Exact uncircular enumeration yields **51** tuples (42 with $S \in \{11 \dots 15\}$ under $a_i + e_i \ge 1$, plus 9 with $S \in \{16, 17, 18\}$).
   - **`BCA_k` Refutation of `P4_ex`:** **100% AIRTIGHT.** Independently reconstructed and proved for all $k \ge 2$ ($n = 6 + 3k$, oriented SC, 0 digons): $R \cap C = \emptyset$, exact in-QK count $3 \cdot 2^k + 1$ ($k = 2, 3, 4 \implies 13, 25, 49$), max excess $1 - k < 0$, max ratio $\max(\frac{2}{k+1}, \frac{3}{k+2}) \to 0$.

2. **Target 2 — New Universal Tools & Uncircular $d^+(v) = 3$ Sharpening for Even-$n$ Oriented $\Delta^+ \le 6$:**
   - **New Lemma 2.1 (Nuclear Leaf-Cascade Lemma — Universal, arbitrary $\Delta^+$ & parity):** For $v \in V(D)$, $w_j \in N^+(v)$, and $s \in S_{\mathrm{init}}(v) \setminus L(w_j)$ with $d^+(s) \ge 1$: if $s \to w_j$, then $L(w_j) \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$, so $|S_{\mathrm{init}}(v)| \ge 2d^+(s) + 3 + 2e + \Delta_{\mathrm{free}}(v, s) + \sum_{w_j \in N^+(v) \cap N^+(s)} |L(w_j) \setminus \{s\}|$.
   - **New Theorem 2.2 (Private-Leaf Expansion Bound — Universal, arbitrary $\Delta^+$ & parity):** For every $v \in V(D)$ with $d^+(v) \ge 1$ (unconditional on even $n$), $\sum_{s \in S_{\mathrm{init}}(v)} \ell(s) \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e + \mathbf{1}[v \in \bigcup_{s \in S_{\mathrm{init}}(v)} L(s)]$. In particular, on even $n$, at least $d^+(v) + 2$ vertices of $S_{\mathrm{init}}(v)$ have $\ell(s) = 0$.
   - **New Theorem 2.3 (Uncircular $d^+(v) = 3$ Sharpening):** Every $d^+(v) = 3$ vertex in an even-$n$ oriented $\Delta^+ \le 6$ min-CE satisfies **$|S_{\mathrm{init}}(v)| \ge 13$** (killing all **33/51** tuples with $S \in \{11, 12\}$ via Nuclear Leaf-Cascade + $s \to v$ Reciprocal Killer), leaving only **18** surviving tuples ($S \in \{13 \dots 18\}$, ALL satisfying $|S_1(v)| \ge 11$, $|S_{\ge 2}(v)| \le 2$, $\min_i \ell(w_i) \ge 3$, and at most one $d^+ = 3$ out-neighbor). Bounded C++17 SA (`sa_even_d6_check.cpp`, $n \in \{24, 30, 36, 48\}$) finds 0 witnesses (`best_pen = 627..1293`). Full closure of even-$n$ oriented $\Delta^+ \le 6$ ($d^+ \in \{3..6\}$) remains OPEN.

3. **Target 3 — Odd-$n$ Oriented SF $\Delta^+(D) \le 6$ Sharpening:**
   - **New Theorem 3.A:** Every $d^+(v) = 2$ vertex in an odd-$n$ oriented SF $\Delta^+ \le 6$ min-CE satisfies **$|S_{\mathrm{init}}(v)| \ge 9$** (killing all **10/19** tuples with $S \in \{7, 8\}$), leaving **9** surviving tuples ($2$ at $S = 9$: `(4,4,1)` and `(5,4,0)`, plus $7$ at $S \in \{10, 11, 12\}$).
   - **Corollary 3.A (No $2 \to 2$ Arcs):** The set of $d^+(v) = 2$ vertices in any odd-$n$ oriented SF $\Delta^+ \le 6$ min-CE is an **independent set**.

---

## Part 1: Independent Audit of Lane 185 (`sc_9fc9c7f8d4df63c00190e9c8c174b1e793ee0fb3eaf58fd208160dea08c9c4a2`)

### 1.1 Super-Sharpened Theorem 1.1+ — Confirmed 100% Airtight

**Theorem 1.1+ (Super-Sharpened $Z^*$-Cascade).** *Let $D = (V, A)$ be a hereditary SQK minimum counterexample of order $n$ ($e = 1$ if $n$ is even, $e = 0$ if $n$ is odd; arbitrary digons and sinks). For every $v \in V(D)$ and every $s_1 \in S_{\mathrm{init}}(v)$ with $d^+(s_1) \ge 1$ (automatic on even $n$),*

```math
|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|,
```

*where $\Delta_{\mathrm{free}}(v, s_1) = |N^+[v] \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))| \ge 0$.*

**Proof (from first principles).**
First note that on even $n$, $D$ is automatically sink-free: if $d^+(x) = 0$, then $D - \{x\}$ is source-free of odd order $n - 1$, so it has an independent QK $Q'$ with $2|Q'| \le n - 2$; either $Q'$ already 2-reaches $x$, or $Q' \cup \{x\}$ is an independent QK of $D$ with $2(|Q'| + 1) \le n$, contradiction.

Let $B = N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1)$ and $R^{(2)} = D - B$. Since $N^+[s_1] \cap S_{\mathrm{init}}(s_1) = \emptyset$, writing $B = (N^+[s_1] \cup S_{\mathrm{init}}(s_1)) \sqcup (N^+[v] \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1)))$ gives the exact identity

```math
|B| = d^+(s_1) + 1 + |S_{\mathrm{init}}(s_1)| + \Delta_{\mathrm{free}}(v, s_1),
```

with zero double-counting of $N^+[v] \cap S_{\mathrm{init}}(s_1)$ or $S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)$.

Run greedy source-peeling on $H = R^{(2)}$: while $H$ has a source $x$ ($d^-_H(x) = 0$), if $d^+_H(x) \ge 1$ place $x \in Q_0$, add $N^+_H(x)$ to $P_0$, and delete $N^+_H[x]$ from $H$; if $d^+_H(x) = 0$, delete $x$ from $H$ and classify it by its in-neighbors $N^-_D(x) \subseteq B \cup P_0$:
- $x \in I_{\mathrm{cov}}$ if $N^-_D(x) \cap P_0 \neq \emptyset$ (distance 2 from $Q_0$);
- else $x \in I_{\mathrm{cov}}^{(s_1)}$ if $N^-_D(x) \cap N^+(s_1) \neq \emptyset$ (distance 2 from $s_1$);
- else $x \in I_{\mathrm{bad}}$ if $N^-_D(x) \cap S_{\mathrm{init}}(s_1) \neq \emptyset$ (then $x \in N^+(S_{\mathrm{init}}(s_1)) \setminus N^+[s_1] = U(s_1)$);
- else $\emptyset \neq N^-_D(x) \subseteq N^+(v)$ (since $x \notin N^+[v] \cup N^+[s_1]$), so $x \in S_{\mathrm{init}}(v) \setminus (\{s_1\} \cup (S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)))$, and we place $x \in S_{\mathrm{rem}}$.

Let $R_{\mathrm{sf}} \subsetneq D$ be the resulting source-free induced subdigraph, and let $Q_R$ be an independent QK of $R_{\mathrm{sf}}$ with $2|Q_R| \le |V(R_{\mathrm{sf}})|$. Then:
1. $|P_0| \ge |Q_0|$, $|I_{\mathrm{bad}}| \le |U(s_1)|$, and $|S_{\mathrm{rem}}| \le |S_{\mathrm{init}}(v)| - 1 - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|$.
2. The set $\{s_1\} \cup Q_0 \cup Q_R \cup I_{\mathrm{bad}} \cup S_{\mathrm{rem}}$ is independent in $D$: $N^-(s_1) \subseteq N^+(v) \subseteq B$ and $N^+[s_1] \subseteq B$ are disjoint from $V(R^{(2)})$, and every vertex in $I_{\mathrm{bad}} \cup S_{\mathrm{rem}}$ was isolated in $H$ when deleted.
3. By Theorem 3.B at $s_1$ ($d^+(s_1) \ge 1$), $|U(s_1)| \le |S_{\mathrm{init}}(s_1)| - d^+(s_1) - 2 - e$, so $|I_{\mathrm{bad}}| - |S_{\mathrm{init}}(s_1)| \le -d^+(s_1) - 2 - e$.

Let $Q_{\mathrm{base}} = \{s_1\} \cup Q_0 \cup Q_R \cup I_{\mathrm{bad}}$.
- **Case 1 ($\exists q \in Q_{\mathrm{base}}$ with $q \to v$):** Set $Q = Q_{\mathrm{base}} \cup S_{\mathrm{rem}}$. Then $Q$ is an independent out-QK of $D$ ($q \to v$ 2-reaches $N^+[v]$; $s_1$ 2-reaches $N^+[s_1] \cup S_{\mathrm{init}}(s_1) \cup I_{\mathrm{cov}}^{(s_1)}$; $Q_0$ 2-reaches $Q_0 \cup P_0 \cup I_{\mathrm{cov}}$; $Q_R$ 2-reaches $R_{\mathrm{sf}}$; $I_{\mathrm{bad}} \cup S_{\mathrm{rem}} \subseteq Q$). Its size satisfies

```math
2|Q| \le 2 + |V(R^{(2)})| + |I_{\mathrm{bad}}| + |S_{\mathrm{rem}}| \le n - 2 - e - 2d^+(s_1) - \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(v)| - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|.
```

Since $D$ is a min-CE, $2|Q| \ge n + 1 + e$, yielding the claimed inequality.
- **Case 2 (no $q \in Q_{\mathrm{base}}$ has $q \to v$):** Set $Q = \{v\} \cup Q_{\mathrm{base}}$. Since $Q_{\mathrm{base}} \subseteq \{s_1\} \cup V(R^{(2)})$ is disjoint from $N^+[v]$, $Q$ is an independent out-QK of $D$ ($v$ 2-reaches $N^+[v] \cup S_{\mathrm{rem}}$), with

```math
2|Q| \le 4 + |V(R^{(2)})| + |I_{\mathrm{bad}}| \le n + 1 - e - 2d^+(s_1) - \Delta_{\mathrm{free}}(v, s_1) \le n - 1 - e < n,
```

contradiction. $\blacksquare$

### 1.2 Audit of New Theorem 2.A ($\delta^+(D) \ge 3$ for Even-$n$ Oriented $\Delta^+ \le 6$) — Confirmed True with Lemma 2.A Catch & Repair

**Catch #1 (Lemma 2.A):** Lane 185 claimed $e_{\mathrm{ext}}(w_i) \ge 1$ for both $w_1, w_2 \in N^+(v)$ by asserting $S_{\mathrm{init}}(w_i) \subseteq U(v) \cup \{v\}$. When $w_1 \to w_2$, every leaf $t \in L(w_2)$ satisfies $N^-(t) = \{w_2\} \subseteq N^+(w_1)$ and $t \notin N^+[w_1]$, so $L(w_2) \subseteq S_{\mathrm{init}}(w_1)$. `verify_all.py` Suite 2 gives an explicit 19-vertex oriented digraph with $d^+(v) = 2, w_1 \to w_2, e_{\mathrm{ext}}(w_1) = 0, |S_{\mathrm{init}}(v)| = 10, |U(v)| = 5$, and $|S_{\mathrm{init}}(w_1)| = 10 > 6 = |U(v)| + 1$.

**Repair (Lemma 2.A-Fixed) & 3-Line Finish of Theorem 2.A:**
For $v$ with $d^+(v) = 2$, $N^+(v) = \{w_1, w_2\}$, let $a_{ij} = \mathbf{1}[w_i \to w_j]$. If $a_{i, 3-i} = e_{\mathrm{ext}}(w_i) = 0$, then $N^+(w_i) \subseteq S_{\mathrm{init}}(v)$ (since $D$ is oriented, $w_i \not\to v$), so $S_{\mathrm{init}}(w_i) \subseteq U(v) \cup \{v\}$ (as $v \to w_{3-i} \implies w_{3-i} \notin S_{\mathrm{init}}(w_i)$). By Theorem 1.1+ ($\delta^+ \ge 2, e = 1$) and Theorem 3.B at $v$,

```math
9 \le |S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le |S_{\mathrm{init}}(v)| - 4 \le 12 - 4 = 8,
```

contradiction. Thus $a_{i, 3-i} + e_{\mathrm{ext}}(w_i) \ge 1$ for both $i = 1, 2$, forcing $\ell_i + b \le 5$, $|S_{\mathrm{init}}(v)| \in \{9, 10\}$, $M = 2$, $\ell_1, \ell_2 \ge 9 - 5 = 4$, and $d^+(w_1), d^+(w_2) \ge 5$.

For any $s \in L(w_1)$ ($d^+(s) = 2$):
- $w_1 \notin N^+[s]$ (oriented).
- Neither $w_1$ nor $w_2$ lies in $S_{\mathrm{init}}(s)$: if $w_i \in S_{\mathrm{init}}(s)$, Theorem 1.1+ at $(s, w_i)$ gives $12 \ge |S_{\mathrm{init}}(s)| \ge 2 d^+(w_i) + 5 \ge 15$, contradiction.
- Thus $w_1 \in N^+[v] \setminus (N^+[s] \cup S_{\mathrm{init}}(s))$ already gives $\Delta_{\mathrm{free}}(v, s) \ge 1$. Since $\Delta_{\mathrm{free}}(v, s) + |S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)| \le |S_{\mathrm{init}}(v)| - 9 \le 1$, we must have $w_2 \in N^+(s)$ (i.e. $s \to w_2$).
- By our **Nuclear Leaf-Cascade Lemma** (Lemma 2.1 below), $s \to w_2 \implies L(w_2) \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$, giving $10 \ge |S_{\mathrm{init}}(v)| \ge 9 + 1 + \ell_2 \ge 14$, instant contradiction (not even needing Lemma B1). $\blacksquare$

### 1.3 Audit of New Theorem 2.B ($d^+(v) = 3$) — Catch #2 (Circularity + $w_i \to w_j$ Gap)

At $d^+(v) = 3$ ($\delta^+ \ge 3, e = 1$), Theorem 1.1+ gives $|S_{\mathrm{init}}(w_i)| \ge 11$ and Theorem 3.B gives $|U(v)| \le |S_{\mathrm{init}}(v)| - 6$. If $a_i = e_{\mathrm{ext}}(w_i) = 0$, then $11 \le |S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le |S_{\mathrm{init}}(v)| - 5$ only forces $|S_{\mathrm{init}}(v)| \ge 16$, which does **not** contradict $|S_{\mathrm{init}}(v)| \le 18$. `verify_all.py` Suite 2 constructs an explicit 34-vertex oriented digraph with $d^+(v) = 3, a_i = e_i = 0, |S_{\mathrm{init}}(v)| = 18, |U(v)| = 12$, and $|S_{\mathrm{init}}(w_1)| = 12 \ge 11$. Hence $a_i + e_{\mathrm{ext}}(w_i) \ge 1$ is only forced when $|S_{\mathrm{init}}(v)| \le 15$; the 9 tuples with $|S_{\mathrm{init}}(v)| \in \{16, 17, 18\}$ must also be included (51 uncircular tuples total: 42 with $S \in \{11 \dots 15\}$ and 9 with $S \in \{16, 17, 18\}$).

### 1.4 Audit of `BCA_k` Refutation of `P4_ex` — Confirmed 100% Airtight

For $k \ge 2$, $\mathrm{BCA}_k$ has $n = 6 + 3k$ vertices $B = \{b_0, b_1, b_2\}$, $C = \{c_0, c_1, c_2\}$, $A_0, A_1, A_2$ ($|A_i| = k$) and oriented arcs (indices mod 3): $b_i \to b_{i+1}$, $c_i \to c_{i+1}$, $b_i \to c_i$, $c_i \to b_{i-1}$, $c_i \to A_{i-1}$, $A_i \to b_i$.
- Oriented (0 digons) and strongly connected ($b_i \to c_i \to A_{i-1} \to b_{i-1}$).
- **No $c_i \in R$:** If $c_0 \in R$, then $A_2$ and all vertices reachable from $A_2$ in $\le 2$ steps ($\{b_2, b_0, c_2\}$) are adjacent to $c_0$, so $A_2$ cannot reach $R$ in $\le 2$ steps.
- **Exact in-QK classification:** Either $R = \{b_i\} \cup A_{i+1} \cup S_{i-1}$ for any $S_{i-1} \subseteq A_{i-1}$ ($3 \cdot 2^k$ in-QKs; if $S_{i-1} = \emptyset$, $|R| = k + 1, |N^+(R)| = 2$; if $S_{i-1} \neq \emptyset$, $|R| \ge k + 2, |N^+(R)| = 3$), or $R = A_0 \cup A_1 \cup A_2$ ($1$ in-QK; $|R| = 3k, |N^+(R)| = 3$).
- Total: $3 \cdot 2^k + 1$ in-QKs, $\max_R (|N^+(R)| - |R|) = 1 - k < 0$, $\max_R (|N^+(R)| / |R|) = \max(\frac{2}{k+1}, \frac{3}{k+2}) \to 0$. Verified exhaustively for $k = 2, 3, 4$ ($n = 12, 15, 18$; $13, 25, 49$ in-QKs) in `verify_all.py` Suite 2.

---

## Part 2: New Universal Tools & Target 2 (Even-$n$ Oriented $\Delta^+ \le 6$)

### 2.1 Lemma 2.1 (Nuclear Leaf-Cascade Lemma)

**Lemma 2.1.** *In any hereditary SQK min-CE $D$ (arbitrary digons and sinks), for any $v \in V(D)$, $w_j \in N^+(v)$, and $s \in S_{\mathrm{init}}(v)$ with $d^+(s) \ge 1$ and $s \to w_j$,*

```math
L(w_j) \setminus \{s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v).
```

*In particular, for an oriented digraph $D$ and any $s \in S_{\mathrm{init}}(v)$,*

```math
|S_{\mathrm{init}}(v)| \ge 2 d^+(s) + 3 + 2e + \Delta_{\mathrm{free}}(v, s) + \sum_{w_j \in N^+(v) \cap N^+(s)} \ell(w_j).
```

**Proof.** Let $t \in L(w_j) \setminus \{s\}$. Then $N^-(t) = \{w_j\} \subseteq N^+(s)$, $t \neq s$, and $s \not\to t$ (since $s \notin N^+[v] \implies s \neq w_j$, while $N^-(t) = \{w_j\}$). Hence $t \in S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$. In an oriented digraph, $s \to w_j \implies w_j \not\to s \implies s \notin L(w_j)$, and the sets $L(w_j)$ are pairwise disjoint. Substituting into Theorem 1.1+ yields the bound. $\blacksquare$

### 2.2 Theorem 2.2 (Private-Leaf Expansion Bound)

**Theorem 2.2.** *In any hereditary SQK min-CE $D$ of order $n$ (arbitrary digons and sinks), for every $v \in V(D)$ with $d^+(v) \ge 1$ (unconditional on even $n$),*

```math
\sum_{s \in S_{\mathrm{init}}(v)} \ell(s) \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e + \mathbf{1}\!\left[v \in \bigcup_{s \in S_{\mathrm{init}}(v)} L(s)\right].
```

**Proof.** The leaf sets $\{L(s) : s \in S_{\mathrm{init}}(v)\}$ are pairwise disjoint. No $w \in N^+(v)$ can belong to $L(s)$ (since $v \to w$ and $s \neq v$ would force $d^-(w) \ge 2$). Thus $(\bigsqcup_{s \in S_{\mathrm{init}}(v)} L(s)) \setminus \{v\} \subseteq U(v)$. Combining with Theorem 3.B ($|U(v)| \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e$) yields the result. $\blacksquare$

### 2.3 Lemma 2.2 ($s \to v$ Reciprocal Killer) & Theorem 2.3 (Uncircular $d^+(v) = 3$ Sharpening)

**Lemma 2.2 ($s \to v$ Reciprocal Killer).** *Let $D$ be an oriented hereditary SQK min-CE with $\Delta^+(D) \le 6$, $v \in V(D)$, $w_i, w_j \in N^+(v)$ ($i \neq j$), and $s \in L(w_i)$ with $w_j \in S_{\mathrm{init}}(s)$. Then $s \to v$, $\Delta_{\mathrm{free}}(s, w_j) \ge 1$, and*

```math
2 d^+(w_j) + 4 + 2e \le |S_{\mathrm{init}}(s)| \le d^+(v) + 6\bigl(d^+(s) - 1\bigr).
```

**Proof.** Since $v \to w_j$ and $w_j \in S_{\mathrm{init}}(s)$, we have $v \in N^-(w_j) \subseteq N^+(s)$, so $s \to v$ and $|S_{\mathrm{init}}(s)| \le d^+(v) + 6(d^+(s) - 1)$. Moreover, $v \to w_j$ (oriented) gives $v \notin N^+[w_j]$, and $s \in N^-(v)$ with $w_j \not\to s$ (since $s \in L(w_i)$ and $i \neq j$) gives $v \notin S_{\mathrm{init}}(w_j)$. Thus $v \in N^+[s] \setminus (N^+[w_j] \cup S_{\mathrm{init}}(w_j))$, so $\Delta_{\mathrm{free}}(s, w_j) \ge 1$. Applying Theorem 1.1+ at $(s, w_j)$ finishes the proof. $\blacksquare$

**Theorem 2.3 (Uncircular $d^+(v) = 3$ Sharpening for Even-$n$ Oriented $\Delta^+ \le 6$).** *In every even-$n$ oriented hereditary SQK min-CE with $\Delta^+(D) \le 6$ (zero SF assumption), every $d^+(v) = 3$ vertex satisfies:*
1. $|S_{\mathrm{init}}(v)| \in \{13, 14, 15, 16, 17, 18\}$ (eliminating all **33/51** tuples with $|S_{\mathrm{init}}(v)| \in \{11, 12\}$);
2. $|S_1(v)| \ge 11$, $|S_{\ge 2}(v)| \le 2$, and $\min_{i \in \{1,2,3\}} \ell(w_i) \ge 3$;
3. $v$ has at most one out-neighbor of out-degree $3$ (only **18** tuples survive: 6+2+1 at $S \in \{13, 14, 15\}$ and 6+2+1 at $S \in \{16, 17, 18\}$).

**Proof.** Suppose for contradiction that $|S_{\mathrm{init}}(v)| = S \in \{11, 12\}$. Since $S \le 15$, Lemma 2.A-Fixed gives $a_i + e_{\mathrm{ext}}(w_i) \ge 1$, so $\ell_i + b_i \le 5$ for all $i \in \{1, 2, 3\}$. Hence $\ell_i \ge S - 10 \ge 1$ (and $\ge 2$ when $S = 12$) for all $i$. Every $s \in S_{\mathrm{init}}(v)$ has $2 d^+(s) + 5 \le S \le 12 \implies d^+(s) = 3$, with slack $\sigma := S - 11 \in \{0, 1\}$.

For any $i \in \{1, 2, 3\}$ and any $s \in L(w_i)$, since $\ell_j \ge S - 10 > \sigma$ for every $j \neq i$, Lemma 2.1 (Nuclear Leaf-Cascade) forbids $s \to w_j$; and $s \not\to w_i$ by orientation. Thus at least $3 - \sigma$ of $\{w_1, w_2, w_3\}$ lie in $S_{\mathrm{init}}(s)$, so at least $2 - \sigma \ge 1$ vertices $w_j$ ($j \neq i$) lie in $S_{\mathrm{init}}(s)$. By Lemma 2.2 ($d^+(v) = d^+(s) = 3, e = 1$), any such $w_j$ satisfies $2 d^+(w_j) + 6 \le 15 \implies d^+(w_j) \le 4 \implies \ell_j + b_j \le 3$.
- If $S = 11$ ($\sigma = 0$): for each $i$, both $w_j$ ($j \neq i$) have $\ell_j + b_j \le 3$, so all three have $\ell_j + b_j \le 3$, giving $S \le 9 < 11$, contradiction.
- If $S = 12$ ($\sigma = 1$): at least two of $\{w_1, w_2, w_3\}$ must have $\ell_j + b_j \le 3$ (otherwise pick $i$ to be the unique vertex with $\ell_i + b_i \le 3$, forcing a second one), giving $S \le 5 + 3 + 3 = 11 < 12$, contradiction.

Thus $S \ge 13$. If $S \in \{13, 14, 15\}$, $a_i + e_{\mathrm{ext}}(w_i) \ge 1$ gives $|S_1| + 2|S_{\ge 2}| \le 15 \implies |S_{\ge 2}| \le 15 - S \le 2$, $|S_1| \ge 2S - 15 \ge 11$, and $\ell_i \ge S - 10 \ge 3$. If $S \in \{16, 17, 18\}$, $|S_1| + 2|S_{\ge 2}| \le 18 \implies |S_{\ge 2}| \le 18 - S \le 2$, $|S_1| \ge 2S - 18 \ge 14$, and $\ell_i \ge S - 12 \ge 4$. Finally, two $d^+ = 3$ out-neighbors would give $|S_{\mathrm{init}}(v)| \le 3 + 3 + 6 = 12 < 13$. $\blacksquare$

| $|S_{\mathrm{init}}(v)|$ | Total uncircular tuples | Killed by Thm 2.3 | Surviving tuples |
| --- | --- | --- | --- |
| 11 | 21 | 21 | 0 |
| 12 | 12 | 12 | 0 |
| 13 | 6 | 0 | 6 |
| 14 | 2 | 0 | 2 |
| 15 | 1 | 0 | 1 |
| 16 | 6 | 0 | 6 |
| 17 | 2 | 0 | 2 |
| 18 | 1 | 0 | 1 |
| **Total** | **51** | **33** | **18** |

Bounded C++17 SA (`sa_even_d6_check.cpp`, 15,000 steps per order on $n \in \{24, 30, 36, 48\}$) enforcing Theorem 1.1+ + Theorem 3.B + Lemma B1 found **0 witnesses** (`best_pen = 627, 800, 972, 1293`). Full sealing of general mixed even-$n$ oriented $\Delta^+ \le 6$ ($d^+ \in \{3, 4, 5, 6\}$) remains OPEN.

---

## Part 3: Target 3 — Odd-$n$ Oriented SF $\Delta^+(D) \le 6$ Sharpening

**Theorem 3.A.** *In every odd-$n$ oriented sink-free hereditary SQK min-CE with $\Delta^+(D) \le 6$ (where $\delta^+(D) \ge 2$), every $d^+(v) = 2$ vertex satisfies $|S_{\mathrm{init}}(v)| \ge 9$ (eliminating all 10/19 tuples with $S \in \{7, 8\}$). Consequently, no two $d^+ = 2$ vertices are adjacent (the $d^+ = 2$ vertices form an independent set), and at $S = 9$ only `(4, 4, 1)` and `(5, 4, 0)` survive, with every $s \in L(w_1) \cup L(w_2)$ satisfying $d^+(s) = 2$, $s \not\to v$, and $v \in S_{\mathrm{init}}(s)$ ($d^-(v) \le 2$).*

**Proof.** Let $d^+(v) = 2$, $N^+(v) = \{w_1, w_2\}$, and suppose $S = |S_{\mathrm{init}}(v)| \in \{7, 8\}$. Since $e = 0$ and $\delta^+ \ge 2$, Theorem 1.1+ gives $|S_{\mathrm{init}}(w_i)| \ge 7$ and Theorem 3.B gives $|U(v)| \le S - 4$. If $a_{i, 3-i} = e_{\mathrm{ext}}(w_i) = 0$, then $7 \le |S_{\mathrm{init}}(w_i)| \le |U(v)| + 1 \le S - 3 \implies S \ge 10$, contradiction. Thus $a_{i, 3-i} + e_{\mathrm{ext}}(w_i) \ge 1$, so $\ell_i + b \le 5$ and $\ell_i \ge S - 5 \ge 2$ for both $i = 1, 2$.

Every $s \in S_{\mathrm{init}}(v)$ has $2 d^+(s) + 3 \le S \le 8 \implies d^+(s) = 2$, with slack $\sigma = S - 7 \in \{0, 1\}$. For $s \in L(w_1)$, $\ell_2 \ge 2 > \sigma$ forbids $s \to w_2$ by Lemma 2.1, and $s \not\to w_1$ by orientation.
- At $S = 7$ ($\sigma = 0$): both $w_1, w_2 \in S_{\mathrm{init}}(s)$, so Lemma 2.2 ($d^+(v) = d^+(s) = 2, e = 0$) gives $2 d^+(w_2) + 4 \le 8 \implies d^+(w_2) \le 2$, contradicting $d^+(w_2) \ge \ell_2 + b + 1 \ge 3$.
- At $S = 8$ ($\sigma = 1$): at least one $w_i \in S_{\mathrm{init}}(s)$, so $s \to v \implies |S_{\mathrm{init}}(s)| \le 2 + 6 = 8$, and Theorem 1.1+ at $(s, w_i)$ gives $2 d^+(w_i) + 3 \le 8 \implies d^+(w_i) \le 2$, contradicting $d^+(w_i) \ge \ell_i + b + 1 \ge 4$.

Thus $|S_{\mathrm{init}}(v)| \ge 9$. If $v \to u$ with $d^+(v) = d^+(u) = 2$, then $|S_{\mathrm{init}}(v)| \le 2 + 6 = 8 < 9$, contradiction. Finally, at $S = 9$, $\ell_i + b \le 5 \implies \ell_1, \ell_2 \ge 4$ and $d^+(w_i) \ge 5$: if $d^+(s) = 3$ for $s \in L(w_1)$, then $\sigma = 0$ forces $w_1, w_2 \in S_{\mathrm{init}}(s)$, $s \to v$, $|S_{\mathrm{init}}(s)| \le 14$, and both $v, s \notin N^+[w_2] \cup S_{\mathrm{init}}(w_2)$ (since $s \in S_{\mathrm{init}}(w_2)$ would force $w_2 \to w_1$, making $d^-(w_1) \ge 2$ and contradicting $w_1 \in S_{\mathrm{init}}(s)$ with $s \not\to w_2$), giving $\Delta_{\mathrm{free}}(s, w_2) \ge 2$ and $14 \ge 2(5) + 3 + 2 = 15$, contradiction. Hence $d^+(s) = 2$, $w_1, w_2 \notin N^+[s] \cup S_{\mathrm{init}}(s)$ ($\Delta_{\mathrm{free}} = 2$), forcing $v \in N^+[s] \cup S_{\mathrm{init}}(s)$; since $s \to v$ is forbidden (no $2 \to 2$ arcs), $v \in S_{\mathrm{init}}(s)$ and $d^-(v) \le 2$. $\blacksquare$
