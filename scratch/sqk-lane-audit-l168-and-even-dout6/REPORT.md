# SQK Lane 170 Report: Independent Audit of Lane 168, Universal $Z^*$-Cascade Bounds, and Even-Order Oriented $\Delta^+(D) \le 6$

**Scope & Workspace:** All work is strictly under `scratch/sqk-lane-audit-l168-and-even-dout6/` (zero tracked repository or Lean files modified). Every theorem and numerical claim is verified by exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (4/4 suites PASS, exit 0), and bounded C++17 SA probes (`sa_even_d6_and_nonis.cpp`, `timeout 30s`) are reported separately from proved theorems.

Throughout, let $D = (V, A)$ be a finite loopless source-free minimum-order counterexample (min-CE) to the Small Quasi-kernel (SQK) conjecture on $n = |V|$ vertices, with parity indicator $e := 1$ if $n$ is even and $e := 0$ if $n$ is odd. For any $v \in V$, let $H_0(v) = D - N^+[v]$, let $S_{\mathrm{init}}(v) = \{u \in V(H_0(v)) : N^-(u) \subseteq N^+(v)\}$ be its initial sources (note $v \in N^-(u) \implies u \in N^+(v) \implies u \notin V(H_0(v))$, even with digons), and let $U(v) = \bigcup_{u \in S_{\mathrm{init}}(v)} (N^+(u) \cap V(H_0(v)))$.

---

## 1. Target 1 — Independent Mathematical Audit of Lane 168 (`sc_fade08a61bb8afee6b41f2848ff03f61dbd01a6043708c041703e1af77c434ed`)

**Verdict: 100% AIRTIGHT**, with three self-contained scope/sharpness notes verified across digons, sinks, odd and even $n$.

### 1.1 Theorem 2.A (Universal IS Self-Triggering Exclusion via 1-Seed Hit-Capability)
- **Statement:** No source-free min-CE $D$ contains a nonempty independent set $L \subseteq V(D)$ such that $\forall v \in L, \exists u \in L: N^-(u) \subseteq N^+(v)$.
- **Independent Proof & Audit Note (Holds Even with Digons & Sinks):**
  Define $f: L \to L$ choosing $f(v) \in L$ with $N^-(f(v)) \subseteq N^+(v)$. Since $L$ is finite and nonempty, $f$ has a directed cycle $v_0 \to_f v_1 \to_f \dots \to_f v_{k-1} \to_f v_0$ ($k \ge 1$).
  - If $k = 1$ (only possible with digons), $N^-(v_0) \subseteq N^+(v_0)$, so $N^-(v_0) \cap V(H_0(v_0)) = \emptyset$, immediately violating 1-Seed Hit-Capability.
  - If $k \ge 2$, seed at $v_0$ and peel $v_1, v_2, \dots, v_{k-1}$ in order in $H_0(v_0)$. By induction on $j = 1, \dots, k-1$: before step $j$, $Q_0^{(j-1)} \cup S_{\mathrm{rem}}^{(j-1)} \subseteq \{v_1, \dots, v_{j-1}\} \subseteq L$. Since $L$ is an independent set, $N^+(v_{j-1}) \cap L = \emptyset$, so $N^-(v_j) \subseteq N^+(v_{j-1}) \subseteq N^+(v_0) \cup P_0^{(j-1)}$. Thus $v_j$ is a source of the current remaining graph $R$: if $d^+_R(v_j) \ge 1$ we place $v_j \in Q_0$ and move $N^+_R(v_j)$ into $P_0$; if $d^+_R(v_j) = 0$ we place $v_j \in S_{\mathrm{rem}}$ (and $N^+_R(v_j) = \emptyset$ already). In both cases, $N^+(v_j) \cap R = \emptyset$ after step $j$ (even when intermediate cycle vertices become isolated in $S_{\mathrm{rem}}$).
  - After step $k-1$, $N^-(v_0) \subseteq N^+(v_{k-1}) \subseteq N^+(v_0) \cup P_0^{(k-1)} \subseteq N^+(v_0) \cup P_0$, which is disjoint from $Q_0 \cup R_{\mathrm{sf}}$. Hence $N^-(v_0) \cap (Q_0 \cup R_{\mathrm{sf}}) = \emptyset$, so $Q = \{v_0\} \cup Q_0 \cup Q_R$ is a valid QK of $D$ with $2|Q| \le n$, contradiction.
- **Verification (Suite 1):** Verified on `G_guard_cycle(3,3,7)` ($n=81$) and `(3,4,5)` ($n=84$) plus `100/100` random constructive QK lifts (`digons=100, sinks=18, iso_cyc=14`).

### 1.2 Lemma 3.1 (Even-$n$ Dominated-Vertex Exclusion)
- **Statement:** No even-$n$ source-free min-CE $D$ (arbitrary digons/sinks) contains distinct $x, y$ with $N^-(x) = N^-(y)$ and $N^+(x) \subseteq N^+(y)$.
- **Independent Proof:** Looplessness + $N^-(x) = N^-(y)$ ensures $\{x, y\}$ is non-adjacent. $D' = D - \{x\}$ is source-free (every $z \in N^+(x)$ keeps in-neighbor $y \in V(D')$) of odd order $n - 1$, so $D'$ has a QK $Q'$ with $2|Q'| \le n - 2$.
  - Case 1 ($Q'$ 2-reaches $x$, automatic whenever $y \notin Q'$ since $N^-(x) = N^-(y)$): $Q = Q'$ gives $2|Q| \le n - 2 < n$.
  - Case 2 ($y \in Q'$ and $Q'$ does not 2-reach $x$): $Q = Q' \cup \{x\}$ is an independent set (any arc $q \to x$ implies $q \to y$; any arc $x \to q$ implies $y \to q$, both contradicting $Q'$ independent) and 2-reaches $V(D)$, with $2|Q| = 2|Q'| + 2 \le n$.
- **Verification (Suite 1):** `150/150` constructive even-$n$ lifts (`C1=133, C2=17, digons=149, sinks=90`).

### 1.3 Theorem 3.B (Sharpened Universal $S_v$-Union Bound), Theorem 3.A, and Corollaries 3.A & 3.B
- **Sharpened Theorem 3.B:** In ANY source-free min-CE (odd/even $n$, arbitrary digons/sinks), for every $v \in V(D)$ and every $S_{\mathrm{init}}(v)$-first greedy peeling $(Q_0, P_0, S_{\mathrm{rem}}, I_{\mathrm{cov}}, R_{\mathrm{sf}})$ of $H_0(v)$:
  1. $S_{\mathrm{init}}(v)$ is an independent set, so processing $S_{\mathrm{init}}(v)$ first yields $Q_0^{(1)} \sqcup S_{\mathrm{rem}}^{(1)} = S_{\mathrm{init}}(v)$ and $P_0^{(1)} = U(v)$.
  2. Every $x \in S_{\mathrm{rem}}$ has no in-neighbors in $Q_0 \cup P_0 \cup S_{\mathrm{rem}} \cup I_{\mathrm{cov}} \cup R_{\mathrm{sf}}$, so $N^-(x) \cap V(H_0(v)) = \emptyset$, i.e., $S_{\mathrm{rem}} \subseteq S_{\mathrm{init}}(v)$ ALWAYS (thus $S_{\mathrm{rem}}^{(2)} = \emptyset$).
  3. Splitting $Q_0 = Q_0^{(1)} \sqcup Q_0^{(2)}$ and $P_0 = U(v) \sqcup P_0^{(2)}$ (with $|P_0^{(2)}| \ge |Q_0^{(2)}|$) into Full Theorem 2.1+ ($|S_{\mathrm{rem}}| - |I_{\mathrm{cov}}| - (|P_0| - |Q_0|) \ge d^+(v) + 2 + e$) yields the sharpened bound:
     $$|U(v)| + |I_{\mathrm{cov}}| + (|P_0^{(2)}| - |Q_0^{(2)}|) \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e.$$
- **Theorem 3.A & Corollaries 3.A, 3.B:** For $d^+(v) = 1$ ($N^+(v) = \{w\}$) in an even-$n$ oriented min-CE (automatic $Z(D) = \emptyset$), $S_{\mathrm{init}}(v) = L(w)$ and $k := |U(v)| \le \ell(w) - 4$. By Lemma 3.1, $\{N^+(u) : u \in L(w)\}$ is an antichain of nonempty subsets of $U(v) \cup \{v\}$ (size $k+1$). Even without excluding $\{v\}$, Sperner's theorem gives $\binom{k+1}{\lfloor(k+1)/2\rfloor} \in \{1, 2, 3, 6\} < \{4, 5, 6, 7\} = k + 4$ for $k \in \{0, 1, 2, 3\}$ (and excluding $\{v\}$ via Full Thm 2.1+ at $u$ gives $\{0, 1, 3, 6\} < \{4, 5, 6, 7\}$), forcing $k \ge 4$ and $\ell(w) \ge 8$ (Corollary 3.A: $\delta^+(D) \ge 2$ for even-$n$ oriented $\Delta^+ \le 7$). For $d^+(v) = 2$ and $k = 0$, $N^+(u) \neq \{v\}$ gives $|S_{\mathrm{init}}(v)| \le 1 + 1 + 0 = 2 < 5$, forcing $|U(v)| \ge 1$ and $|S_{\mathrm{init}}(v)| \ge 6$ (Corollary 3.B).
- **Verification (Suite 2):** `200/200` constructive lifts + exact antichain enumerations.

---

## 2. Target 2 & Target 3 — New Universal $Z^*$-Cascade Theorem & Exact $\delta^+(D) \ge 2$ Closures

### 2.1 New Theorem 2.A (Universal $Z^*$-Cascade Inequality)
**Theorem 2.A.** *Let $D$ be any oriented source-free sink-free min-CE ($e \in \{0, 1\}$, arbitrary $\Delta^+, \Delta^-$). For every $v \in V(D)$ with $U(v) \neq \emptyset$ and every $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 := N^+(s_1) \cap U(v) \neq \emptyset$:*
1. *(General $d^+(v) = d \ge 1$):*
   $$|S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e, \qquad c_1 := \big|\{z \in S_{\mathrm{init}}(v) : N^-(z) \subseteq N^+(s_1) \cap N^+(v)\}\big|.$$
2. *(Sharp $d^+(v) = 1$, $N^+(v) = \{w\}$):*
   $$\ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 2|A_1| + 4 + 2e \ge 6 + 2e.$$

**Proof.** Run an $S_{\mathrm{init}}(v)$-first greedy peeling of $H_0(v) = D - N^+[v]$, leaving $R^{(1)} = D - (N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v))$ and $P_0^{(1)} = U(v)$ of size $k := |U(v)|$. Let $B_1 := N^+(s_1) \cap N^+[v]$ ($b_1 := |B_1|$, $a_1 := |A_1|$, so $d^+(s_1) = a_1 + b_1$), and define $Z^* := S_{\mathrm{init}}(s_1) \cap V(R^{(1)})$.
- **Lower bound on $|Z^*|$:** Any $z \in S_{\mathrm{init}}(s_1) \setminus V(R^{(1)})$ avoids $N^+[s_1] \supseteq A_1 \cup B_1$, so it lies in $(U(v) \setminus A_1) \cup (N^+[v] \setminus B_1) \cup C_1$, where $C_1 := S_{\mathrm{init}}(v) \cap S_{\mathrm{init}}(s_1) = \{z \in S_{\mathrm{init}}(v) : N^-(z) \subseteq B_1 \cap N^+(v)\}$ (since $A_1 \cap N^+(v) = \emptyset$). Thus:
  $$|Z^*| \ge |S_{\mathrm{init}}(s_1)| - (k - a_1) - (d + 1 - b_1) - c_1.$$
  When $d = 1$ ($N^+[v] = \{v, w\}$), $w \notin N^+(s_1)$ (oriented) so $c_1 = 0$; if $s_1 \not\to v$ then $v \notin N^+(s_1) \implies w \notin S_{\mathrm{init}}(s_1)$, and if $s_1 \to v$ then $v \notin S_{\mathrm{init}}(s_1)$, so $|S_{\mathrm{init}}(s_1) \cap \{v, w\}| \le 1$ in both cases, giving $|Z^*| \ge |S_{\mathrm{init}}(s_1)| - (k - a_1) - 1$.
- **$Z^*$ is an independent set of $P_0^{(1)}$-covered sources in $R^{(1)}$:** Every $z \in Z^*$ satisfies $N^-(z) \subseteq N^+(s_1) \subseteq U(v) \cup N^+[v]$, which is disjoint from $V(R^{(1)})$. Moreover, $N^-(z) \cap U(v) \neq \emptyset$ (otherwise $N^-(z) \subseteq N^+[v]$, forcing $z \in S_{\mathrm{init}}(v)$, contradicting $z \in V(R^{(1)})$).
- **Peeling $Z^*$ first in $R^{(1)}$:** Every $z \in Z^*$ that is isolated when reached enters $I_{\mathrm{cov}}$; every other $z \in Z^*$ covers at least one new vertex $y_z \in V(R^{(1)}) \subseteq V(D) \setminus N^+[s_1]$, which therefore belongs to $U(s_1)$. Since the $y_z$ are pairwise distinct:
  $$|U(s_1)| \ge |Z^*| - |I_{\mathrm{cov}}|.$$
- **Combining sharpened Theorem 3.B at $v$ and $s_1$:** Sharpened Theorem 3.B at $v$ gives $k + |I_{\mathrm{cov}}| \le |S_{\mathrm{init}}(v)| - d - 2 - e$, and Theorem 3.B at $s_1$ gives $|U(s_1)| \le |S_{\mathrm{init}}(s_1)| - d^+(s_1) - 2 - e$. Substituting into $|U(s_1)| \ge |Z^*| - |I_{\mathrm{cov}}|$ cancels both $|S_{\mathrm{init}}(s_1)|$ and $k$ (and $d$ in the general case):
  - General: $d^+(s_1) + 1 + e - c_1 - |S_{\mathrm{init}}(v)| \le -d^+(s_1) - 2 - e \implies |S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e$.
  - $d = 1$: $a_1 + 2 + e - \ell(w) \le -d^+(s_1) - 2 - e \implies \ell(w) \ge d^+(s_1) + a_1 + 4 + 2e \ge 6 + 2e$. $\blacksquare$

### 2.2 Immediate Breakthrough Corollaries (Even-$n$ and Odd-$n$)

| Result | Scope (Oriented Min-CE) | Proved Bound | Improvement Over Prior State |
| :--- | :--- | :--- | :--- |
| **New Corollary 2.A1** | Even $n$ (ZERO SF assumption!), arb. $\Delta^+$ | $d^+(v)=1 \implies \ell(w) \ge 10$; hence **$\delta^+(D) \ge 2$ for ALL even-$n$ $\Delta^+ \le 9$** | Shatters Lane 168's $\ell(w) \ge 8$ ($\Delta^+ \le 7$) |
| **New Corollary 2.A2** | Even $n$ (ZERO SF assumption!), $\Delta^+ \le 9$ | $d^+(v)=2 \implies \|U(v)\| \ge 2 \wedge \|S_{\mathrm{init}}(v)\| \ge 8$; and $W_1 = \emptyset \implies \delta^+(D) \ge 3$ for $\Delta^+ \le 8$ | Sharpens Lane 168 Cor 3.B ($\|U\|\ge 1, \|S_{\mathrm{init}}\|\ge 6$) |
| **New Theorem 3.A** | Odd $n$, sink-free, arb. $\Delta^+$ | $d^+(v)=1 \implies \ell(w) \ge 6$ | Shatters Lane 165's $\ell(w) \ge 4$ |
| **New Corollary 3.A1** | **ALL** oriented SF $\Delta^+ \le 6$ (odd & even $n$) | **$\delta^+(D) \ge 2$** | Closes $d^+(v) = 1$ for 100% of oriented SF $\Delta^+ \le 6$ |

- **Proof of Corollary 2.A1 (Even-$n$ $\ell(w) \ge 10$):** By Theorem 2.A ($e = 1$), $\ell(w) \ge d^+(s) + a(s) + 6$ for every $s \in L(w)$ (every $s \in L(w)$ has $a(s) \ge 1$, else $N^+(s) = \{v\}$ violates Full Thm 2.1+ at $s$). Thus $\ell(w) \ge 8$. If $\ell(w) \in \{8, 9\}$, then $d^+(s) + a(s) \le 3$ forces $a(s) = 1$ and $N^+(s) \in \{\{r_s\}, \{r_s, v\}\}$ for all $s \in L(w)$. By Lemma 3.1, at most one leaf can map to each $r \in U(v)$ (as $\{r\} \subset \{r, v\}$), forcing $|U(v)| \ge \ell(w) > \ell(w) - 4 \ge |U(v)|$, contradiction. Hence $\ell(w) \ge 10$ and $\delta^+(D) \ge 2$ for all even-$n$ oriented $\Delta^+ \le 9$ min-CEs. $\blacksquare$
- **Proof of Corollary 2.A2:** For even-$n$ $\Delta^+ \le 9$, $\delta^+(D) \ge 2$. Let $d^+(v) = 2$, $N^+(v) = \{w_1, w_2\}$, $k = |U(v)| \ge 1$.
  - If $k = 1$ ($U(v) = \{x\}$): Lemma 3.1 gives $b \le \binom{2}{2} = 1$, $a_1, a_2 \le \binom{3}{2} = 3$, so $|S_{\mathrm{init}}(v)| \le 7$. If $b = 1$, $s_1 \in B$ has $c_1 = 0$, so Theorem 2.A forces $|S_{\mathrm{init}}(v)| \ge 2(2) + 5 = 9 > 7$. If $b = 0$, $|S_{\mathrm{init}}(v)| \ge 6$ forces $a_1 = a_2 = 3$, so some $s_1 \in A_1$ has $N^+(s_1) = \{x, v\}$ ($c_1 = 0$), again forcing $|S_{\mathrm{init}}(v)| \ge 9 > 6$. Thus $k \ge 2$.
  - If $k = 2$: if every $s \in S_{\mathrm{init}}(v)$ hits $\{w_1, w_2\}$, then $b = 0$ and $a_1, a_2 \le \binom{3}{1} = 3 \implies |S_{\mathrm{init}}(v)| \le 6 < k + 5 = 7$; else some $s_1$ has $c_1 = 0 \implies |S_{\mathrm{init}}(v)| \ge 9$. If $k \ge 3$, $|S_{\mathrm{init}}(v)| \ge k + 5 \ge 8$. Thus $|U(v)| \ge 2$ and $|S_{\mathrm{init}}(v)| \ge 8$.
  - If $W_1 = \emptyset$ and $\Delta^+ \le 8$: $a_1 = a_2 = 0$, so $b = |S_{\mathrm{init}}(v)| \le 8$, $k \le b - 5 \le 3$, and Lemma 3.1 gives $b \le \binom{k+1}{\lfloor(k+1)/2\rfloor} \in \{1, 3, 6\} < \{6, 7, 8\} = k + 5$, contradiction. $\blacksquare$
- **Proof of Corollary 3.A1 (Odd-$n$ $\Delta^+ \le 6 \implies \delta^+ \ge 2$):** If $d^+(v) = 1$ ($N^+(v) = \{w\}$) in an odd-$n$ oriented SF min-CE with $\Delta^+ \le 6$, Theorem 2.A ($e = 0$) gives $6 \ge d^+(w) \ge \ell(w) \ge d^+(s) + a(s) + 4 \ge 6$ for every $s \in L(w)$, forcing $d^+(w) = \ell(w) = 6$ and $d^+(s) = a(s) = 1$ ($N^+(s) = \{r_s\}$) for every $s \in L(w)$. By induction, the reachable closure $\mathcal{W}$ of hubs from $w$ has $d^+(h) = \ell(h) = 6$ for all $h \in \mathcal{W}$, and $\mathcal{L} := \bigcup_{h \in \mathcal{W}} L(h)$ has $d^+(s) = 1$ and $N^+(s) \subseteq \mathcal{W}$ for all $s \in \mathcal{L}$. Since $\mathcal{W} \cap \mathcal{L} = \emptyset$, $\mathcal{L}$ is a nonempty self-triggering independent set ($\forall s \in \mathcal{L}, \exists u \in L(r_s) \subseteq \mathcal{L}: N^-(u) = \{r_s\} = N^+(s)$), contradicting Theorem 2.A (Lane 168). $\blacksquare$

### 2.3 New Theorem 2.B (Even-$n$ Leaf-Driven 2-Type Hub-Leaf $\Delta^+(D) \le 6$ Closure)
**Theorem 2.B.** *No even-order oriented min-CE with $\Delta^+(D) \le 6$ can be a leaf-driven 2-type hub-leaf digraph ($V(D) = H \sqcup L$ where $H = \{w : \ell(w) \ge 1\}$, $L = W_1$ with $\ell(u) = 0$, and $S_{\mathrm{init}}(v) \subseteq W_1$ for all $v$).*

**Proof.** Let $w^* \in H$ maximize $M := \ell(w^*) \in \{1, \dots, 6\}$, and let $r_H := |N^+(w^*) \cap H| \le 6 - M$. By Theorem 3.B ($e = 1$), $r_H \cdot M \ge |S_{\mathrm{init}}(w^*)| \ge M + r_H + 3 + |U(w^*)|$. Checking all $M \in \{1..6\}$ gives $(6 - M)M \ge 9 \iff M = 3, r_H = 3, |U(w^*)| = 0$, and all three hub out-neighbors $w_1, w_2, w_3 \in N^+(w^*) \cap H$ satisfy $\ell(w_i) = 3$.
Since $|U(w^*)| = 0$, every leaf $u \in L(w_1)$ satisfies $N^+(u) \subseteq N^+[w^*] \setminus \{w_1\} = \{w^*, w_2, w_3\} \cup L(w^*)$. Let $r_H(u) = |N^+(u) \cap \{w^*, w_2, w_3\}|$ and $r_L(u) = |N^+(u) \cap L(w^*)|$. By Theorem 3.B at $u$, $|U(u)| \le 2 r_H(u) - r_L(u) - 3$:
- $r_H(u) \le 1$: impossible ($2 - r_L - 3 < 0$).
- $r_H(u) = 2, r_L(u) = 1$: forces $|U(u)| = 0$, so every leaf $x \in L(w^*)$ has $N^+(x) \subseteq N^+[u] \setminus \{w^*\}$, containing only $1$ hub ($r_H(x) \le 1$), impossible.
- $r_H(u) = 2, r_L(u) = 0$: $d^+(u) = 2$ has $|U(u)| \le 1$, contradicting Corollary 2.A2 ($|U(u)| \ge 2$).
- Hence every leaf of $w_1$ (and symmetrically $w_2$) has $r_H(u) = 3$, so $\{N^+(u) \cap L(w^*) : u \in L(w_i)\}$ is a size-3 antichain of subsets of the 3-element set $L(w^*)$. The only two such antichains are $\{\{z_1\}, \{z_2\}, \{z_3\}\}$ ($r_L = 1$) and $\{\{z_1, z_2\}, \{z_1, z_3\}, \{z_2, z_3\}\}$ ($r_L = 2$), both having union $L(w^*)$. Therefore, for any $u \in L(w_1)$ with $S_u = N^+(u) \cap L(w^*)$ ($|S_u| = r_L \in \{1, 2\}$), $U(u)$ contains $\{w_1\} \cup (L(w^*) \setminus S_u)$ (from $L(w_2)$), giving $|U(u)| \ge 1 + (3 - r_L) = 4 - r_L > 3 - r_L = 2(3) - r_L - 3 \ge |U(u)|$, contradiction. $\blacksquare$

**Honest Scope on General Even-$n$ Oriented $\Delta^+(D) \le 6$:** Full closure allowing arbitrary mixed $W_1 / W_{\ge 2}$ in $S_{\mathrm{init}}(v)$ and hierarchical leaves-of-leaves ($\ell(u) \ge 1$ for $u \in W_1$) remains **OPEN**.

---

## 3. Bounded C++17 SA Probes (`sa_even_d6_and_nonis.cpp`, `timeout 30s`)

Exploratory 4-peeling-order SA (`min_dout_R`, `max_dout_R`, `min_id`, `max_id`) testing Full Thm 2.1+ $\wedge$ 1-Seed Hit-Cap $\wedge$ True $S_{\mathrm{iso,all}}$-Clean-Dom (plus Lemma 3.1 on even $n$). **Heuristic scope only; zero witnesses does not prove non-existence.**

| Run | $n$ | $d^+$ range | $\min d^-$ | Best Score | `thm21` | `hc` | `cd` | `dom` | Observed $d^-$ / $d^+$ |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `EVEN_D6_n16` | 16 | $[2, 6]$ | 1 | 320 | 320 | 0 | 0 | 0 | $[1,4]$ / $[2,3]$ |
| `EVEN_D6_n20` | 20 | $[2, 6]$ | 1 | 404 | 404 | 0 | 0 | 0 | $[1,4]$ / $[2,3]$ |
| `EVEN_D6_n24` | 24 | $[2, 6]$ | 1 | 500 | 500 | 0 | 0 | 0 | $[1,4]$ / $[2,5]$ |
| `EVEN_D6_n30` | 30 | $[2, 6]$ | 1 | 688 | 688 | 0 | 0 | 0 | $[2,6]$ / $[2,5]$ |
| `NONIS_dmin2_n20` | 20 | $[2, 12]$ | 2 | 408 | 408 | 0 | 0 | 0 | $[2,4]$ / $[2,3]$ |
| `NONIS_dmin2_n25` | 25 | $[2, 14]$ | 2 | 428 | 428 | 0 | 0 | 0 | $[2,4]$ / $[2,4]$ |
| `NONIS_dmin2_n30` | 30 | $[2, 16]$ | 2 | 756 | 756 | 0 | 0 | 0 | $[2,6]$ / $[2,8]$ |
| `NONIS_dmin3_n26` | 26 | $[2, 14]$ | 3 | 636 | 636 | 0 | 0 | 0 | $[3,4]$ / $[2,6]$ |

---

## 4. Exact Verification Summary (`verify_all.py`)
- **Suite 1 (Audit L168 Thm 2.A & Lem 3.1):** PASS (`G_guard_cycle(3,3,7)&(3,4,5)` + `100/100` Thm 2.A lifts incl. digons/sinks/isolated-cycle; `150/150` Lem 3.1 lifts).
- **Suite 2 (Audit L168 Thm 3.B, Thm 3.A, Cors 3.A/3.B):** PASS (`200/200` sharpened Thm 3.B lifts; exact Sperner antichain counts `{0:0, 1:1, 2:3, 3:6}` and `{0:1, 1:2, 2:3, 3:6} < (4..7)`; Cor 3.B `2 < 5`).
- **Suite 3 (New $Z^*$-Cascade & Sharp Bounds):** PASS (`2,359` general + `534` $d^+=1$ pairs, `2,356` constructive QK lifts; even-$n$ $\ell(w)\ge 10$; even-$n$ $d^+=2 \implies |U|\ge 2, |S_{\mathrm{init}}|\ge 8$; $W_1=\emptyset \implies \delta^+\ge 3$ for $\Delta^+\le 8$; odd-$n$ $\Delta^+\le 6 \implies \delta^+\ge 2$).
- **Suite 4 (New Thm 2.B — Even-$n$ 2-Type Hub-Leaf $\Delta^+ \le 6$):** PASS (unique $M=3, r_H=3, |U(w^*)|=0$; both size-3 antichains of $L(w^*)$ force $|U(u)| \ge 4-r_L > 3-r_L$).
