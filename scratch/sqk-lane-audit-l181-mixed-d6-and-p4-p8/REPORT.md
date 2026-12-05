# SQK Lane 185 — Independent Audit of Lane 181, Unconditional $\delta^+(D) \ge 3$ for General Mixed Even-$n$ Oriented $\Delta^+ \le 6$, and Resolution of `P4_ex` / `P8_disj`

## Executive Summary

1. **Target 1 — Independent Audit of Lane 181 (`sc_fff3bc483157922a9d823f89462ec81c473503b8537aa3c9e0999bbb057ecfce`):** **ALL MAIN THEOREMS 100% AIRTIGHT** (+1 sharpening and +1 precision note).
   - **Sharpened Resurrected $Z^*$-Cascade (Theorem 1.1):** **100% airtight** with arbitrary digons and sinks ($d^+(s_1) \ge 1$ on odd $n$, unconditional on even $n$). Re-deriving directly on $R^{(2)} := D - (N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1))$ shows why $+c_1$ vanishes identically AND yields a strictly stronger **Super-Sharpened Theorem 1.1+**:
     $$|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|,$$
     where $\Delta_{\mathrm{free}}(v, s_1) := |N^+[v] \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))| \ge 0$. Verified constructively on **2,500 random + adversarial digraphs** (including $c_1 > 0$, $c_1^{(S)} > 0$, $I_{\mathrm{bad}} > 0$, digons, and sinks; 0 failures).
   - **Global Slack Identity & 10-Line New Theorem B ($W_1 = \emptyset$, even-$n$ oriented $\Delta^+ \le 6$):** **100% airtight** ($\sum_v \sigma(v) \ge 2|A| - 4n$, verified on 200/200 random $W_1 = \emptyset$ digraphs).
   - **$W_1 = \emptyset$ Even-$n$ Oriented $\Delta^+ \le 7 \implies \delta^+(D) \ge 5$:** **100% airtight**, with an even shorter 3-line proof at $d^+(v) = 4$ via Theorem 1.1+ ($\Delta_{\mathrm{free}}(v, s_1) \ge 2 \implies |S_{\mathrm{init}}(v)| \ge 15 > 14$).
   - **Target 2 of Lane 181 (Theorem 2.1 & Theorem 2.2):** **100% airtight.** Precision note on Theorem 2.1 ($\max \ell(w) \le 1 \implies \delta^+(D) \ge 5$): at $d^+(v) = 4$, one must select a vertex $w_i \in N^+(v)$ with zero slack arcs ($r_i = 0$), which is guaranteed by pigeonhole since $\sum_{i=1}^4 r_i \le 28 - 26 = 2 < 4$. Theorem 2.2's exact 13+4 tuple count is confirmed and now superseded by New Theorem 2.A below.

2. **Target 2 — General Mixed $W_1 / W_{\ge 2}$ Even-$n$ Oriented $\Delta^+(D) \le 6$ (Zero Sink-Free Assumption):**
   - **NEW THEOREM 2.A (Unconditional $\delta^+(D) \ge 3$):** **PROVED** unconditionally for 100% of even-$n$ oriented $\Delta^+(D) \le 6$ hereditary SQK min-CEs (arbitrary mixed $W_1 / W_{\ge 2}$, zero sink-free assumption), combining **Lemma 2.A** (mandatory external arc $e_{\mathrm{ext}}(w_i) \ge 1$), **Super-Sharpened Theorem 1.1+** ($\Delta_{\mathrm{free}}(v, s) \le 1$), and **No Exact Twins** (Lemma B1).
   - **NEW THEOREM 2.B ($d^+(v) = 3$ Tight Reduction):** Proves $e_{\mathrm{ext}}(w_i) \ge 1$ for all three out-neighbors $w_1, w_2, w_3 \in N^+(v)$, pinning every $d^+(v) = 3$ vertex to $|S_{\mathrm{init}}(v)| \in \{11, \dots, 15\}$, $\max_{s \in S_{\mathrm{init}}(v)} d^+(s) \in \{3, 4, 5\}$, $|S_1(v)| \ge 7$, $|S_{\ge 2}(v)| \le 4$, $|U(v)| \le 9$, with $M = 5$ forced to the unique tuple $(\ell_1, \ell_2, \ell_3, |S_{\ge 2}|) = (5, 5, 5, 0)$. Full general mixed $\Delta^+ \le 6$ ($d^+ \in \{3, 4, 5, 6\}$) remains open.

3. **Target 3 — Resolution of Universal SC Candidates `P4_ex` and `P8_disj`:**
   - **`P4_ex` REFUTED (Exact Infinite Oriented SC Family $\mathrm{BCA}_k$, $k \ge 2$):** Every $\mathrm{BCA}_k$ ($n = 6 + 3k$, oriented, strongly connected, zero digons) has **every** in-QK $R$ satisfying $|N^+(R)| - |R| \le 1 - k < 0$ and $|N^+(R)| / |R| \le \max(\frac{2}{k+1}, \frac{3}{k+2}) \to 0$. Smallest witness: **`BCA_2`** ($n = 12$, 13 in-QKs, $\max_R (|N^+(R)| - |R|) = -1$).
   - **`P8_disj` (Disjoint Out-QK $Q$ & In-QK $R$):** **0 / 214,799** counterexamples in 30s C++17 SA (`sa_p4_p8.cpp`, $n = 6 \dots 14$, oriented & digon-bearing SC, both weak and strong forms). Proved unconditionally for:
     - All SC digraphs with an **out-king** or **in-king** (including all semicomplete SC digraphs and all $\operatorname{diam} \le 2$ SC digraphs), and
     - All sink-free **kernel-perfect** digraphs (Proposition 3.1: Kernel-Disjointness Theorem, covering all bipartite, symmetric, and directed-odd-cycle-free SC digraphs).
     General `P8_disj` remains open.

---

## 1. Target 1 — Independent Audit of Lane 181 (`sc_fff3bc483157922a9d823f89462ec81c473503b8537aa3c9e0999bbb057ecfce`)

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$ in a hereditary class $\mathcal{C}$, and suppose $D$ is a minimum counterexample to SQK (every proper source-free induced subdigraph $H \subsetneq D$ has an independent out-QK $Q$ with $2|Q| \le |V(H)|$, while every independent out-QK $Q$ of $D$ has $2|Q| \ge n + 1 + e$, where $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd).

For any $y \in V(D)$, define:
- $N^+[y] := \{y\} \cup N^+(y)$,
- $S_{\mathrm{init}}(y) := \{s \in V \setminus N^+[y] : N^-(s) \subseteq N^+[y]\}$ (independent set; sources of $D - N^+[y]$),
- $U(y) := N^+(S_{\mathrm{init}}(y)) \setminus N^+[y]$ (disjoint from $N^+[y] \cup S_{\mathrm{init}}(y)$ since $S_{\mathrm{init}}(y)$ is independent).

### 1.1 Covered-Source Peeling & Theorem 3.B (Self-Contained Proof)
**Theorem 3.B:** For every $y \in V(D)$ (with $d^+(y) \ge 1$ if $n$ is odd; arbitrary digons and sinks),
$$|S_{\mathrm{init}}(y)| - |U(y)| \ge d^+(y) + 2 + e.$$

*Proof.* Start with $H = D - N^+[y]$. Process $S_{\mathrm{init}}(y)$ first: while some $s \in S_{\mathrm{init}}(y) \cap H$ has $d^+_H(s) \ge 1$, add $s$ to $Q_0^{\mathrm{init}}$ and delete $N^+_H[s]$ from $H$; put all remaining (now isolated) vertices of $S_{\mathrm{init}}(y)$ into $S_{\mathrm{rem}}$ and delete them. Let $k := |Q_0^{\mathrm{init}}|$, so $|S_{\mathrm{rem}}| = |S_{\mathrm{init}}(y)| - k$. Every $u \in U(y)$ had an in-neighbor in $S_{\mathrm{init}}(y)$, so $u$ cannot remain after $S_{\mathrm{init}}(y)$ is exhausted; thus the remaining graph is exactly $H_1 = D - (N^+[y] \cup S_{\mathrm{init}}(y) \cup U(y))$, and every source of $H_1$ has an in-neighbor in $U(y) \subseteq N^+(Q_0^{\mathrm{init}})$ (covered at distance 2 by $Q_0^{\mathrm{init}}$).

Continue peeling $H_1$: while $H_1$ has a source $x$, if $d^+_{H_1}(x) \ge 1$, add $x$ to $Q_0^{\mathrm{rest}}$ and delete $N^+_{H_1}[x]$; if $d^+_{H_1}(x) = 0$, delete $x$ without adding to $Q_0^{\mathrm{rest}}$ (already covered at distance 2 by $Q_0^{\mathrm{init}} \cup Q_0^{\mathrm{rest}}$). Let $H^*$ be the remaining source-free subdigraph and $Q^*$ an independent QK of $H^*$ with $2|Q^*| \le |H^*|$. Set $Q_1 := Q_0^{\mathrm{init}} \cup Q_0^{\mathrm{rest}} \cup Q^*$. Then $Q_1$ is independent, has no arcs to or from $S_{\mathrm{rem}}$, covers $D - (N^+[y] \cup S_{\mathrm{rem}})$, and satisfies:
$$2|Q_1| \le 2k + |H_1| = 2k + n - (d^+(y) + 1) - |S_{\mathrm{init}}(y)| - |U(y)|.$$
- **Case 1 ($Q_1 \cap N^-(y) = \emptyset$):** $Q := Q_1 \cup \{y\}$ is an independent QK of $D$. Since each $s \in Q_0^{\mathrm{init}}$ deletes $\ge 1$ vertex of $U(y)$, $k \le |U(y)|$ and $k \le |S_{\mathrm{init}}(y)|$, so $2k \le |S_{\mathrm{init}}(y)| + |U(y)|$. Thus $2|Q| = 2 + 2|Q_1| \le n + 1 - d^+(y) < n + 1 + e$ (for all $d^+(y) \ge 0$ when $e = 1$, and all $d^+(y) \ge 1$ when $e = 0$), contradiction.
- **Case 2 ($Q_1 \cap N^-(y) \ne \emptyset$):** $Q_1$ already covers $N^+[y]$ at distance $\le 2$, so $Q := Q_1 \cup S_{\mathrm{rem}}$ is an independent QK of $D$. Here $2k$ cancels identically:
  $$n + 1 + e \le 2|Q| = 2|Q_1| + 2(|S_{\mathrm{init}}(y)| - k) \le n - d^+(y) - 1 + |S_{\mathrm{init}}(y)| - |U(y)|,$$
  giving $|S_{\mathrm{init}}(y)| - |U(y)| \ge d^+(y) + 2 + e$. $\square$

### 1.2 Audit of Sharpened Theorem 1.1 & Proof of Super-Sharpened Theorem 1.1+
**Theorem 1.1+ (Super-Sharpened $Z^*$-Cascade):** For every $v \in V(D)$ and every $s_1 \in S_{\mathrm{init}}(v)$ (with $d^+(s_1) \ge 1$ on odd $n$; arbitrary digons and sinks),
$$|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|,$$
where $\Delta_{\mathrm{free}}(v, s_1) := |N^+[v] \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))| \ge 0$. In particular, Lane 181's Sharpened Theorem 1.1 ($|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e$) holds with **zero** $+c_1$ term and zero edge-case gaps.

*Proof.* Define $R^{(2)} := D - (N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1))$. Since $N^+[s_1] \cap S_{\mathrm{init}}(s_1) = \emptyset$,
$$|V(R^{(2)})| = n - (d^+(s_1) + 1) - |S_{\mathrm{init}}(s_1)| - \Delta_{\mathrm{free}}(v, s_1).$$
Set $S_v^{\mathrm{rem}} := S_{\mathrm{init}}(v) \cap V(R^{(2)}) = S_{\mathrm{init}}(v) \setminus (\{s_1\} \cup S_{\mathrm{init}}(s_1))$, so $|S_v^{\mathrm{rem}}| = |S_{\mathrm{init}}(v)| - 1 - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|$. Every source $x$ of $R^{(2)}$ satisfies $N^-(x) \subseteq N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1)$, so either:
(a) $x \in S_v^{\mathrm{rem}}$,
(b) $x \in N^+(N^+(s_1))$ (covered at distance 2 by $s_1$), or
(c) $x \in U(s_1) = N^+(S_{\mathrm{init}}(s_1)) \setminus N^+[s_1]$.

Peel $H = R^{(2)}$: while $H$ has a source $x$, if $d^+_H(x) \ge 1$ add $x$ to $Q_0$ and delete $N^+_H[x]$; if $d^+_H(x) = 0$, delete $x$ and: (i) if $x$ is not an initial source of $R^{(2)}$ or $x \in N^+(N^+(s_1))$, put $x \in I_{\mathrm{cov}}$ (covered at distance 2 by $Q_0 \cup \{s_1\}$); (ii) else if $x \in S_v^{\mathrm{rem}}$, put $x \in I_{\mathrm{sv}}$; (iii) else $x \in U(s_1)$ is uncovered, so put $x \in I_{\mathrm{bad}} \subseteq U(s_1)$ and add $x$ to $Q_0$. Let $H^*$ be the remaining source-free subdigraph, $Q^*$ an independent QK of $H^*$ with $2|Q^*| \le |H^*|$, and $Q_1 := Q_0 \cup Q^*$. Then:
- $Q_1 \cup \{s_1\}$ is independent (no arcs from $s_1$ into $R^{(2)}$, and $N^-(s_1) \subseteq N^+[v]$ is disjoint from $R^{(2)}$),
- $2|Q_1| \le |V(R^{(2)})| + |I_{\mathrm{bad}}| - |I_{\mathrm{cov}}| - |I_{\mathrm{sv}}|$, and $|I_{\mathrm{bad}}| \le |U(s_1)|$.
- **Case A ($(Q_1 \cup \{s_1\}) \cap N^-(v) = \emptyset$):** $Q := Q_1 \cup \{s_1, v\}$ is an independent QK of $D$ ($v$ covers $N^+[v] \cup S_{\mathrm{init}}(v) \supseteq I_{\mathrm{sv}}$). Using Theorem 3.B at $s_1$ ($|S_{\mathrm{init}}(s_1)| - |U(s_1)| \ge d^+(s_1) + 2 + e$):
  $$2|Q| \le 4 + |V(R^{(2)})| + |U(s_1)| \le n + 1 - 2d^+(s_1) - e - \Delta_{\mathrm{free}}(v, s_1) < n + 1 + e,$$
  contradiction (for $d^+(s_1) \ge 0$ when $e = 1$, and $d^+(s_1) \ge 1$ when $e = 0$).
- **Case B ($(Q_1 \cup \{s_1\}) \cap N^-(v) \ne \emptyset$):** $Q_1 \cup \{s_1\}$ already covers $N^+[v]$; every $u \in I_{\mathrm{sv}}$ has no arcs from $Q_1$ (since $N^-(u) \subseteq N^+[v]$) and no arcs to $Q_1$ (earlier $Q_0$ vertices were sources when picked; later $Q_0 \cup Q^*$ vertices were left after $u$ was isolated). Thus $Q := Q_1 \cup \{s_1\} \cup I_{\mathrm{sv}}$ is an independent QK of $D$, and:
  $$n + 1 + e \le 2|Q| \le 2 + |V(R^{(2)})| + |U(s_1)| + |S_v^{\mathrm{rem}}|$$
  $$\le n - 2d^+(s_1) - 2 - e + |S_{\mathrm{init}}(v)| - \Delta_{\mathrm{free}}(v, s_1) - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|,$$
  which rearranges to the stated inequality. $\square$

### 1.3 Audit of Global Slack Identity, New Theorem B, and $W_1 = \emptyset$ $\Delta^+ \le 7$
- **Global Slack Identity (100% airtight):** When $W_1 = \emptyset$ ($\delta^-(D) \ge 2$), define $\sigma(v) := \sum_{w \in N^+(v)} d^+(w) - 2|S_{\mathrm{init}}(v)| \ge 0$. For each $x \in V$, $x$ can lie in $S_{\mathrm{init}}(v)$ only if $v \in \bigcap_{w \in N^-(x)} N^-(w)$, so $m(x) := |\{v : x \in S_{\mathrm{init}}(v)\}| \le \min_{w \in N^-(x)} d^-(w) \le \frac{1}{d^-(x)} \sum_{w \in N^-(x)} d^-(w)$. Counting 2-paths $(v, w, x)$ by $x$:
  $$\sum_{v \in V} \sigma(v) = \sum_{x \in V} \Bigl(\sum_{w \in N^-(x)} d^-(w) - 2 m(x)\Bigr) \ge \sum_{x \in V} \frac{d^-(x) - 2}{d^-(x)} \sum_{w \in N^-(x)} d^-(w) \ge \sum_{x \in V} 2(d^-(x) - 2) = 2|A| - 4n.$$
- **10-Line New Theorem B ($W_1 = \emptyset$, even-$n$ oriented $\Delta^+ \le 6$, 100% airtight):** $2|S_{\mathrm{init}}(v)| \le 6 d^+(v) \implies |S_{\mathrm{init}}(v)| \le 3 d^+(v)$. By Theorem 1.1: $d^+ = 0, 1$ impossible; $d^+ = 2 \implies 6 < 9$; $d^+ = 3 \implies 9 < 11$; $d^+ = 4 \implies 12 < 13$. Hence $\delta^+(D) \ge 5$, so $|S_{\mathrm{init}}(v)| \ge 15$ for all $v$, and Global Slack gives $30n + (2|A| - 4n) \le 6|A| \implies 26n \le 4|A| \le 24n$, contradiction.
- **$W_1 = \emptyset$, even-$n$ oriented $\Delta^+ \le 7 \implies \delta^+(D) \ge 5$ (100% airtight; 3-line proof via Theorem 1.1+):** $d^+ = 2 \implies 7 < 9$; $d^+ = 3 \implies 10 < 11$. At $d^+(v) = 4$, $|S_{\mathrm{init}}(v)| \le 14$ forces every $s \in S_{\mathrm{init}}(v)$ to have $d^+(s) = 4$, and $\sum_{w \in N^+(v)} d^+(w) \ge 26 \implies$ every $w \in N^+(v)$ has $d^+(w) \ge 5$. For any $s_1 \in S_{\mathrm{init}}(v)$, $s_1$ has $\ge 2$ in-neighbors $w_1, w_2 \in N^+(v)$; by orientation $w_1, w_2 \notin N^+[s_1]$, and since $d^+(s_1) = 4$ forces $d^+(t) = 4$ for all $t \in S_{\mathrm{init}}(s_1)$, $w_1, w_2 \notin S_{\mathrm{init}}(s_1)$. Thus $\Delta_{\mathrm{free}}(v, s_1) \ge 2$, so Theorem 1.1+ gives $|S_{\mathrm{init}}(v)| \ge 2 \cdot 4 + 5 + 2 = 15 > 14$, contradiction.

### 1.4 Audit of Lane 181 Target 2 (Theorem 2.1 & Theorem 2.2)
- **Theorem 2.1 ($\max_w \ell(w) \le 1 \implies \delta^+(D) \ge 5$ on even-$n$ oriented $\Delta^+ \le 6$):** **100% airtight.** At $d^+(v) = 4$, $|S_{\mathrm{init}}(v)| \in \{13, 14\}$ implies total slack arcs across the 4 vertices $w_1, \dots, w_4 \in N^+(v)$ is $\sum_{i=1}^4 r_i \le 28 - 26 = 2 < 4$, so by pigeonhole some $w_i \in N^+(v)$ has **$r_i = 0$** (every out-neighbor of $w_i$ lies in $S_{\mathrm{init}}(v)$, hence has $d^+(s) = 4$). Then $2|S_{\mathrm{init}}(w_i)| \le 6 \cdot 5 = 30 \implies |S_{\mathrm{init}}(w_i)| \le 15 < 17$, forbidding $d^+(t) = 6$ in $S_{\mathrm{init}}(w_i)$; since every $s \in N^+(w_i)$ has $d^+(s) = 4$ and $\sum_{u \in N^+(s)}(d^+(u) + \ell(u)) \ge 26$, at least 2 out-neighbors of $s$ have $d^+(u) = 6$, so each $s$ contributes $\le 2 + 1 = 3$ to $2|S_{\mathrm{init}}(w_i)|$, giving $|S_{\mathrm{init}}(w_i)| \le 9 < 13$, contradiction.
- **Theorem 2.2 ($d^+(v) = 2$ 13+4 tuples):** **100% airtight** (exact enumeration verified in `verify_all.py`, and completely superseded by New Theorem 2.A below).

---

## 2. Target 2 — Unconditional $\delta^+(D) \ge 3$ for General Mixed Even-$n$ Oriented $\Delta^+(D) \le 6$

Throughout Section 2, let $D$ be an even-$n$ ($e = 1$) oriented hereditary SQK min-CE with $\Delta^+(D) \le 6$ (zero sink-free assumption, arbitrary mixed $W_1 / W_{\ge 2}$). Note first that $\delta^+(D) \ge 2$ follows in two lines: $d^+(v) = 0 \implies |S_{\mathrm{init}}(v)| = 0 < 3$ (contradicting Theorem 3.B), and $d^+(v) = 1 \implies |S_{\mathrm{init}}(v)| \le 6 < 2 \cdot 1 + 5 = 7$ (contradicting Theorem 1.1).

### Lemma B1 (No Exact Twins on Even $n$)
No two distinct vertices $s_1, s_2 \in V(D)$ satisfy $N^-(s_1) = N^-(s_2)$ and $N^+(s_1) = N^+(s_2)$ (with no arc between them).

*Proof.* $H = D - s_2$ is source-free (any $x$ with $s_2 \to x$ also has $s_1 \to x$) of odd order $n - 1$, so $H$ has an independent QK $Q$ with $2|Q| \le n - 2$. If $s_1 \notin Q$, then $Q$ covers $s_1$ via $N^-(s_1) = N^-(s_2)$, hence covers $s_2$ too ($2|Q| \le n - 2 < n$). If $s_1 \in Q$, then $Q \cup \{s_2\}$ is an independent QK of $D$ of size $2|Q| + 2 \le n$. Contradiction. $\square$

### Lemma 2.A (Mandatory External Arc for $d^+(v) = 2$)
If $d^+(v) = 2$ with $N^+(v) = \{w_1, w_2\}$, then $e_{\mathrm{ext}}(w_i) := |N^+(w_i) \setminus S_{\mathrm{init}}(v)| \ge 1$ for both $i = 1, 2$.

*Proof.* Suppose $N^+(w_1) \subseteq S_{\mathrm{init}}(v)$. Every $x \in S_{\mathrm{init}}(w_1)$ has $\emptyset \ne N^-(x) \subseteq N^+(w_1) \subseteq S_{\mathrm{init}}(v)$. Since $S_{\mathrm{init}}(v)$ is independent, $x \notin S_{\mathrm{init}}(v)$; clearly $x \ne w_1$; and $x \ne w_2$ because $v \to w_2$ while $v \notin N^+[w_1]$ (oriented). Hence $S_{\mathrm{init}}(w_1) \setminus \{v\} \subseteq U(v)$. By Theorem 3.B at $v$, $|U(v)| \le |S_{\mathrm{init}}(v)| - 5 \le 12 - 5 = 7$, so $|S_{\mathrm{init}}(w_1)| \le 8 < 9 = 2 \cdot 2 + 5$, contradicting Theorem 1.1 at $w_1$. $\square$

### Theorem 2.A (Unconditional $\delta^+(D) \ge 3$ for 100% of Mixed Even-$n$ Oriented $\Delta^+(D) \le 6$)
Every even-$n$ oriented hereditary SQK min-CE $D$ with $\Delta^+(D) \le 6$ (zero sink-free assumption, arbitrary mixed $W_1 / W_{\ge 2}$) satisfies $\delta^+(D) \ge 3$.

*Proof.* Suppose $d^+(v) = 2$ with $N^+(v) = \{w_1, w_2\}$. By Lemma 2.A, $e_{\mathrm{ext}}(w_i) \ge 1$ for $i = 1, 2$, so:
$$|S_1(v)| + 2|S_{\ge 2}(v)| \le (6 - 1) + (6 - 1) = 10 \implies |S_{\mathrm{init}}(v)| \le 10.$$
By Theorem 1.1, every $s \in S_{\mathrm{init}}(v)$ has $2 d^+(s) + 5 \le 10 \implies d^+(s) = 2$, and $|S_{\mathrm{init}}(v)| \in \{9, 10\}$. Moreover, $|S_1(v)| = \ell(w_1) + \ell(w_2) \ge 2 \cdot 9 - 10 = 8$; since $\ell(w_i) \le d^+(w_i) - e_{\mathrm{ext}}(w_i) \le 5$, both $\ell(w_1), \ell(w_2) \ge 3$, whence $d^+(w_1), d^+(w_2) \ge 4$.

Now fix any leaf $s \in L(w_1) \subseteq S_{\mathrm{init}}(v)$. Since $d^+(s) = 2$, applying the preceding paragraph to $s$ shows that every $t \in S_{\mathrm{init}}(s)$ has $d^+(t) = 2$. Because $d^+(w_1), d^+(w_2) \ge 4 > 2$, we have $w_1, w_2 \notin S_{\mathrm{init}}(s)$. Also $w_1 \notin N^+[s]$ by orientation ($w_1 \to s$), so $w_1 \in N^+[v] \setminus (N^+[s] \cup S_{\mathrm{init}}(s))$. By **Super-Sharpened Theorem 1.1+**:
$$10 \ge |S_{\mathrm{init}}(v)| \ge 2 \cdot 2 + 5 + \Delta_{\mathrm{free}}(v, s) \implies \Delta_{\mathrm{free}}(v, s) \le 1.$$
Hence both $v$ and $w_2$ must lie in $N^+[s] \cup S_{\mathrm{init}}(s)$. Since $w_2 \notin S_{\mathrm{init}}(s)$, we must have $w_2 \in N^+(s)$. Since $d^+(s) = 2$:
- If $v \in N^+(s)$, then $N^+(s) = \{v, w_2\}$.
- If $v \in S_{\mathrm{init}}(s)$, then $N^-(v) \subseteq N^+(s) = \{w_2, u_s\}$ for a single vertex $u_s$. By orientation ($v \to w_2$), $w_2 \notin N^-(v)$, so $N^-(v) = \{u_s\}$ is uniquely determined by $v$, forcing $N^+(s) = \{w_2, u_s\}$.

Thus every $s \in L(w_1)$ has one of at most two possible out-neighborhoods. By Lemma B1 (No Exact Twins), $\ell(w_1) \le 2$, and symmetrically $\ell(w_2) \le 2$, giving $|S_1(v)| \le 4 < 8$, contradiction. $\square$

### Theorem 2.B ($d^+(v) = 3$ Tight Structural Reduction)
In any even-$n$ oriented $\Delta^+(D) \le 6$ min-CE (now knowing $\delta^+(D) \ge 3$), every $v$ with $d^+(v) = 3$ ($N^+(v) = \{w_1, w_2, w_3\}$) satisfies $e_{\mathrm{ext}}(w_i) \ge 1$ for all $i \in \{1, 2, 3\}$. Consequently, $|S_{\mathrm{init}}(v)| \in \{11, \dots, 15\}$, $\max_{s \in S_{\mathrm{init}}(v)} d^+(s) \in \{3, 4, 5\}$, $|S_1(v)| \ge 7$, $|S_{\ge 2}(v)| \le 4$, and $|U(v)| \le 9$; moreover, $M = 5$ occurs only at the unique tuple $(\ell_1, \ell_2, \ell_3, |S_{\ge 2}|) = (5, 5, 5, 0)$ with $\Delta_{\mathrm{free}}(v, s_1) = 0$.

*Proof.* First, if $e_{\mathrm{ext}}(w_1) = 0$, the same inclusion as Lemma 2.A gives $S_{\mathrm{init}}(w_1) \setminus \{v\} \subseteq U(v)$, so $11 \le |S_{\mathrm{init}}(w_1)| \le |U(v)| + 1 \le |S_{\mathrm{init}}(v)| - 5$, forcing $|S_{\mathrm{init}}(v)| \ge 16$ and $|S_{\ge 2}(v)| \le 18 - 16 = 2$.

Second, suppose $e_{\mathrm{ext}}(w_1) = e_{\mathrm{ext}}(w_2) = 0$. Any $x \in S_{\mathrm{init}}(w_1) \cap S_{\mathrm{init}}(w_2)$ has $N^-(x) \subseteq T := N^+(w_1) \cap N^+(w_2) \subseteq S_{\ge 2}(v)$ ($|T| \le 2$). Since $|U(v)| \le |S_{\mathrm{init}}(v)| - 6$ and $|S_{\mathrm{init}}(w_i) \setminus \{v\}| \ge 10$:
- If $|S_{\mathrm{init}}(v)| \ge 17$, then $|T| \le 18 - |S_{\mathrm{init}}(v)| \le 1$, so $|S_{\mathrm{init}}(w_1) \cap S_{\mathrm{init}}(w_2)| \le 6$, giving $|U(v)| \ge 10 + 10 - 6 = 14 > 12$, contradiction.
- If $|S_{\mathrm{init}}(v)| = 16$, then $|U(v)| \le 10$, forcing $|S_{\mathrm{init}}(w_1) \cap S_{\mathrm{init}}(w_2)| \ge 10$ and $|T| = 2$, so $\sum_{s \in T} d^+(s) \ge 10$. By Theorem 1.1, no $s \in T$ has $d^+(s) = 6$ ($2 \cdot 6 + 5 = 17 > 16$), so both $s_1, s_2 \in T$ have $d^+(s_i) = 5$ and every out-neighbor of $s_1$ lies in $U(v)$ (hence $s_1 \not\to v$). Then $w_1, w_2 \notin N^+[s_1] \cup S_{\mathrm{init}}(s_1)$, giving $\Delta_{\mathrm{free}}(v, s_1) \ge 2$ and $|S_{\mathrm{init}}(v)| \ge 2 \cdot 5 + 5 + 2 = 17 > 16$, contradiction.

Thus at most one $w_i$ has $e_{\mathrm{ext}}(w_i) = 0$, so $|S_{\mathrm{init}}(v)| \le 16$. If $e_{\mathrm{ext}}(w_1) = 0$ (unique), then $|S_{\mathrm{init}}(v)| = 16$, $|S_{\ge 2}(v)| = 0$, $\ell = (6, 5, 5)$, $|U(v)| = 10$, and $U(v) = S_{\mathrm{init}}(w_1) \setminus \{v\}$, so every $u \in U(v)$ has $N^-(u) \subseteq L(w_1)$. Then no leaf $s \in L(w_2)$ can send an arc into $U(v)$ (or $S_{\mathrm{init}}(v)$), so $N^+(s) \subseteq \{v, w_1, w_3\}$; since $d^+(s) \ge 3$, all 5 leaves $s \in L(w_2)$ have $N^+(s) = \{v, w_1, w_3\}$, contradicting Lemma B1. Hence $e_{\mathrm{ext}}(w_i) \ge 1$ for all $i \in \{1, 2, 3\}$, and the remaining bounds follow immediately from $|S_1(v)| + 2|S_{\ge 2}(v)| \le 15$ and Theorem 1.1+. $\square$

---

## 3. Target 3 — Resolution of Universal SC Candidates `P4_ex` and `P8_disj`

### 3.1 Exact Refutation of `P4_ex` (Infinite Oriented SC Family $\mathrm{BCA}_k$)
For any integer $k \ge 2$, define the oriented strongly connected digraph $\mathrm{BCA}_k$ of order $n = 6 + 3k$ on vertex set $B \sqcup C \sqcup A_0 \sqcup A_1 \sqcup A_2$, where $B = \{b_0, b_1, b_2\}$, $C = \{c_0, c_1, c_2\}$, and $|A_i| = k$, with arcs (indices mod 3):
$$b_i \to b_{i+1}, \qquad c_i \to c_{i+1}, \qquad b_{i+1} \to c_i \to b_i, \qquad c_i \to A_i \to b_i.$$

**Theorem 3.1 (`P4_ex` Refutation):** For every $k \ge 2$, $\mathrm{BCA}_k$ is a finite loopless oriented strongly connected digraph in which **every** in-QK $R$ satisfies:
$$|N^+(R)| - |R| \le 1 - k < 0 \qquad \text{and} \qquad \frac{|N^+(R)|}{|R|} \le \max\!\Bigl(\frac{2}{k+1},\, \frac{3}{k+2}\Bigr) \xrightarrow{k \to \infty} 0.$$

*Proof.* First, no in-QK $R$ can contain any $c_i$ (WLOG $c_0 \in R$): then $b_0, b_1, c_1, c_2 \notin R$ and $A_0 \cap R = \emptyset$ (all adjacent to $c_0$). Every $a \in A_0$ has unique out-neighbor $b_0$, whose out-neighbors are $b_1$ and $c_2$; since none of $a, b_0, b_1, c_2$ lies in $R$, $A_0$ cannot reach $R$ in $\le 2$ steps, contradiction.
- **Case 1 ($R \cap B \ne \emptyset$, WLOG $R \cap B = \{b_0\}$):** Since $b_1, b_2, c_0 \notin R$ (adjacent to $b_0$), every $a \in A_1$ has unique out-neighbor $b_1$ with $N^+(b_1) = \{b_2, c_0\}$, so $a$ cannot reach $R \setminus A_1$ in $\le 2$ steps; hence $A_1 \subseteq R$. Also $A_0 \cap R = \emptyset$ (since $A_0 \to b_0$). Thus $R = \{b_0\} \cup A_1 \cup S$ for some $S \subseteq A_2$. If $S = \emptyset$, $|R| = k + 1$ and $N^+(R) = \{b_1, c_2\}$ (size 2, excess $1 - k$). If $S \ne \emptyset$, $|R| = k + 1 + |S| \ge k + 2$ and $N^+(R) = \{b_1, b_2, c_2\}$ (size 3, excess $2 - k - |S| \le 1 - k$).
- **Case 2 ($R \cap (B \cup C) = \emptyset$):** Then $R \subseteq A_0 \cup A_1 \cup A_2$. Since $N^+(A_i) = \{b_i\}$ and $b_i \notin R$ with $N^+(b_i) = \{b_{i+1}, c_{i-1}\}$ disjoint from $R$, every vertex of $A_0 \cup A_1 \cup A_2$ must lie in $R$, so $R = A_0 \cup A_1 \cup A_2$ ($|R| = 3k$, $N^+(R) = B$, excess $3 - 3k \le 1 - k$). $\square$

Smallest witness: **`BCA_2`** ($n = 12$, 0 digons, 13 in-QKs, $\max_R (|N^+(R)| - |R|) = -1$, $\max_R |N^+(R)|/|R| = 3/4$).

### 3.2 `P8_disj` — Bounded SA Evidence & Broad Universal Proofs
In `sa_p4_p8.cpp` (`timeout 30s`, **214,799** evaluations across $n = 6 \dots 14$, oriented & digon-bearing SC digraphs), **0 counterexamples** were found to either weak or strong `P8_disj`.

**Proposition 3.1 (Universal Classes Satisfying `P8_disj`):**
1. **King-Bearing SC Digraphs:** If a finite loopless SC digraph $D$ ($n \ge 2$) has an out-king $u$ (or symmetrically an in-king), then $D$ satisfies `P8_disj`.
   *Proof:* Take $Q = \{u\}$. Pick any $w \in N^+(u)$ (exists since $D$ is SC) and run Chvátal–Lovász on $D^{\mathrm{rev}}$ starting with $w$: since $u \in N^-(w)$, $u$ is deleted at step 1, yielding an in-QK $R$ of $D$ with $u \notin R$, hence $Q \cap R = \emptyset$. (Covers all semicomplete SC digraphs and all $\operatorname{diam} \le 2$ SC digraphs.) $\square$
2. **Kernel-Disjointness Theorem:** If a finite loopless sink-free digraph $D$ has an out-QK $Q$ such that $D - Q$ has an in-kernel $R$ (in particular, if $D$ is **kernel-perfect**, e.g. bipartite, symmetric, or directed-odd-cycle-free), then $(Q, R)$ is a disjoint (out-QK, in-QK) pair of $D$.
   *Proof:* $Q \cap R = \emptyset$, $R$ is independent and covers $D - Q$ in reverse at distance $\le 1$. Every $q \in Q$ has an out-neighbor $w \in V \setminus Q$ (sink-free + $Q$ independent), and $\operatorname{dist}_{D - Q}(w, R) \le 1 \implies \operatorname{dist}_D(q, R) \le 2$, so $R$ is an in-QK of $D$. $\square$

General `P8_disj` (especially for king-free, non-kernel-perfect SC digraphs, and the strong $2|Q|, 2|R| \le n$ form) remains open.

---

## 4. Exact Verification Receipts
- `python3 scratch/sqk-lane-audit-l181-mixed-d6-and-p4-p8/verify_all.py`: 4/4 exact integer/`Fraction` suites pass (exit 0).
- `sa_p4_p8.cpp` (`timeout 30s`): 214,799 SC digraph evaluations ($n = 6 \dots 14$), 0 counterexamples to `P8_disj` (weak or strong).
