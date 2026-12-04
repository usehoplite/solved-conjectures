# Direct Integral SQK: Oriented Sink-Free $\Delta^- \le 5$ / $\Delta^+ \le 6$ on Theorem 2.1+ & Universal Twin / $k$-Seed Min-CE Reductions

All artifacts live strictly under `scratch/sqk-lane-d6-thm21plus-and-twin-mince/` with zero tracked repository modifications. Every theorem's algebraic identities, discharging inequalities, finite certificates, and constructive QK lifts are verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (all 4 suites exit 0).

---

## (A) PROVED UNCONDITIONAL THEOREMS

Let $D = (V, A)$ be a finite source-free digraph of order $n$ and $e := \mathbf{1}[n \text{ is even}]$. For any non-sink $v \in V$, let $J(v) = D - N^+[v]$, let $S_v$ be the sources of $J(v)$, and let greedy non-isolated source peeling on $J(v)$ produce $(Q_0(v), P_0(v), R_0(v) = Q_0(v) \sqcup P_0(v), S_{\mathrm{iso}}(v), I_{\mathrm{cov}}(v))$ and source-free $H'(v)$. Lane 141 Theorem 2.1+ states that in any global minimum-order counterexample to Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$, arbitrary digons and sinks), every non-sink $v$ satisfies
$$M(v) := |S_{\mathrm{iso}}(v)| - d^+(v) - (|R_0(v)| - 2|Q_0(v)|) - |I_{\mathrm{cov}}(v)| \ge 2 + e.$$

### Theorem 1.1 — Unconditional Closure of ALL Oriented Sink-Free $\Delta^-(D) \le 5$ (Odd & Even $n$) and Even Oriented Sink-Free $\Delta^-(D) \le 6$ on Theorem 2.1+
> **Statement.** No finite **oriented, source-free, sink-free** digraph $D$ with $\Delta^-(D) \le 5 + e$ (i.e., $\Delta^-(D) \le 5$ for odd $n$ and $\Delta^-(D) \le 6$ for even $n$) satisfies Theorem 2.1+ at every vertex.
>
> **Consequence.** Combined with Lane 138 Theorem 2.2 (zero digons in any global min-CE) and Lane 141 Theorem 2.1+, **no** global minimum-order counterexample to Full Integral SQK can be sink-free with $\Delta^-(D) \le 5$ (odd or even $n$) or even-order sink-free with $\Delta^-(D) \le 6$.

**Proof (10 lines, zero casework).** Suppose for contradiction that $D$ is oriented, source-free, sink-free, $\Delta^-(D) \le 5 + e$, and $M(v) \ge 2 + e$ for all $v \in V$. Partition $V = V_0 \sqcup V_1$ by $V_0 := \{v : Q_0(v) = \emptyset\}$ and $V_1 := \{v : Q_0(v) \ne \emptyset\}$.

1. **On $V_1$, $|S_v| \ge d^+(v) + 3 + e$:** Since $Q_0(v) \ne \emptyset$, the first peeled vertex $q_1 \in Q_0(v)$ is a non-isolated source of $J(v)$, so $q_1 \in S_v \setminus S_{\mathrm{iso}}(v)$. Because $|R_0(v)| - 2|Q_0(v)| = |P_0(v)| - |Q_0(v)| \ge 0$ and $|I_{\mathrm{cov}}(v)| \ge 0$, we get $|S_v| \ge |S_{\mathrm{iso}}(v)| + 1 \ge d^+(v) + 3 + e$.
2. **On $V_0$, $d^+(v) \ge 2$:** Suppose $v \in V_0$ had $d^+(v) = 1$, say $N^+(v) = \{u\}$. Then $S_{\mathrm{iso}}(v) = S_v$ has size $\ge 3 + e \ge 3$. Any $s \in S_v$ satisfies $N^-(s) = \{u\}$ (since $D$ is source-free) and $N^+(s) \subseteq \{v, u\}$ (since $s$ is isolated in $J(v)$). Because $D$ is oriented and $u \to s$, $u \notin N^+(s)$; because $D$ is sink-free, $N^+(s) = \{v\}$. Applying Theorem 2.1+ at $s$ gives $S_s \subseteq N^+(v) = \{u\}$, so $|S_{\mathrm{iso}}(s)| \le |S_s| \le 1 < 3 + e$, contradiction.
3. **Pair-counting:** For each $s \in V$, let $\mu(s) := \min_{w \in N^-(s)} d^-(w) \le 5 + e$. Since $s \in S_v \implies v \in \bigcap_{w \in N^-(s)} N^-(w)$, we have $\#\{v : s \in S_v\} \le \mu(s)$. Summing over $v \in V_0 \sqcup V_1$:
   $$|A| + (2 + e)n + |V_1| \le \sum_{v \in V} |S_v| \le \sum_{s \in V} \mu(s) \implies \sum_{v \in V} c(v) \ge 0,$$
   where $c(v) := \mu(v) - d^-(v) - (2 + e) - \mathbf{1}[v \in V_1]$.
4. **Discharging:** Let $W_i := \{v \in V : d^-(v) = i\}$. Apply:
   - Every $v \in W_1 \cap V_1$ sends $+1$ along one out-arc (exists since $d^+(v) \ge 1$).
   - Every $v \in W_1 \cap V_0$ sends $+1$ along each of its out-arcs ($\ge 2$ arcs by Step 2).
   - Every $v \in W_2 \cap V_0$ sends $+\frac{1}{2}$ along each of its out-arcs ($\ge 2$ arcs by Step 2).

   Let $c'(v)$ be the final charge, and let $a_1(v) = |N^-(v) \cap W_1|$, $a_2(v) = |N^-(v) \cap W_2 \cap V_0|$ (so $a_1(v) + a_2(v) \le d^-(v)$).
   - If $a_1(v) \ge 1$: $\mu(v) = 1$ and $v$ receives $\le a_1(v) + \frac{1}{2}a_2(v) \le d^-(v)$, so $c'(v) \le (1 - d^-(v) - 2 - e) + d^-(v) = -1 - e \le -1 < 0$.
   - If $a_1(v) = 0$ and $a_2(v) \ge 1$: $\mu(v) = 2$ and $v$ receives $\le \frac{1}{2}a_2(v) \le \frac{1}{2}d^-(v)$, so $c'(v) \le (2 - d^-(v) - 2 - e) + \frac{1}{2}d^-(v) = -e - \frac{1}{2}d^-(v) \le -\frac{1}{2} < 0$.
   - If $a_1(v) = a_2(v) = 0$: $v$ receives $0$. Using $\mu(v) \le 5 + e$:
     - $v \in W_1 \cap V_1$: $c'(v) \le (5+e) - 1 - (2+e) - 1 - 1 = 0$.
     - $v \in W_1 \cap V_0$: $c'(v) \le (5+e) - 1 - (2+e) - 0 - 2 = 0$.
     - $v \in W_2 \cap V_1$: $c'(v) \le (5+e) - 2 - (2+e) - 1 = 0$.
     - $v \in W_2 \cap V_0$: $c'(v) \le (5+e) - 2 - (2+e) - 0 - 1 = 0$.
     - $d^-(v) = 3$: $c'(v) \le (5+e) - 3 - (2+e) = 0$.
     - $d^-(v) \ge 4$: $c'(v) \le (5+e) - 4 - (2+e) = -1 < 0$.

   Hence $c'(v) \le 0$ for every $v \in V$. Since $\sum c'(v) = \sum c(v) \ge 0$, we must have $c'(v) = 0$ everywhere, which forces $d^-(v) \le 3$ for every $v \in V$ (no vertex has $d^-(v) \ge 4$), so $\mu(v) \le 3$ everywhere and $c(v) \le 3 - 1 - 2 = 0$ with $W_1 = W_2 \cap V_0 = \emptyset$ (otherwise some out-neighbor has $c' < 0$), leaving $d^-(v) \ge 2$ and $c(v) \le 3 - 2 - 2 = -1 < 0$, contradiction. $\square$

---

### Theorem 1.2 — Oriented Sink-Free $\Delta^+(D) \le 2$ Closure, $\delta^+(D) \ge 2$ for $\Delta^+(D) \le 3$, and Exact $\Delta^+ \ge 7$ Barrier for ALL Asymmetric/Multi-Layer $G$-Graphs
1. **$\Delta^+(D) \le 2$ Closure:** No oriented, source-free, sink-free digraph with $\Delta^+(D) \le 2$ satisfies Theorem 2.1+.
   *Proof:* $|S_v| \le \sum_{u \in N^+(v)} d^+(u) \le 2d^+(v)$. For $d^+(v) = 1$, $|S_v| \le 2 < 3$; for $d^+(v) = 2$, $|S_{\mathrm{iso}}(v)| \ge 4$ forces $Q_0(v) = \emptyset$ and $|S_v| = 4$ for every $v$, so every $s \in S_v$ has $d^-(s) = 1$, $d^+(s) = 2$, and $N^+(s) \subseteq \{v\} \cup (N^+(v) \setminus N^-(s))$ (size $2$), forcing $s \to v$ for all $4$ vertices of $S_v$. Thus $d^-(v) \ge 4$ everywhere, giving $|A| \ge 4n > 2n = |A|$, contradiction. $\square$
2. **$\Delta^+(D) \le 3 \implies \delta^+(D) \ge 2$:** By Theorem 1.1 Steps 1–2, any $v$ with $d^+(v) = 1$, $N^+(v) = \{u\}$, lies in $V_1$ and satisfies $4 \le |S_v| \le d^+(u)$, impossible if $\Delta^+(D) \le 3$.
3. **Generalized Asymmetric $G$-Family Barrier ($\Delta^+ \ge 7$):** Consider any cyclic $k$-layer ($k \ge 3$) generalized $G$-graph where layer $c$ has $m_c \ge 1$ hubs $H_c$ ($H_c \to H_{c+1}$ complete) and hub $(c,j)$ has $L_{c,j} \ge 1$ private leaves $L_{c,j}$ pointing to $H_c \setminus \{h_{c,j}\}$. If every leaf satisfies $M(l) \ge 2$, then for every layer $c$, $m_c \ge 3$ and summing $M(l_{c,j}) = \sum_{j' \ne j} L_{c,j'} - L_{c,j} - m_c + 1 \ge 2$ over $j = 1, \dots, m_c$ yields
   $$(m_c - 2)\sum_{j=1}^{m_c} L_{c,j} \ge m_c(m_c + 1) \implies \overline{L}_c \ge 1 + \frac{3}{m_c - 2}.$$
   Averaging hub out-degrees $d^+(h_{c,j}) = m_{c+1} + L_{c,j}$ over all $k$ layers gives
   $$\frac{1}{k}\sum_{c=0}^{k-1} \overline{d^+}(H_c) = \frac{1}{k}\sum_{c=0}^{k-1}(m_c + \overline{L}_c) \ge \min_{m \ge 3}\left(m + 1 + \frac{3}{m - 2}\right) = \frac{13}{2} > 6,$$
   forcing $\Delta^+(D) \ge 7$ unconditionally (generalizing Lane 143's uniform $(m-2)(L-1) \ge 3$ bound to arbitrary asymmetric layer and leaf counts). $\square$

---

### Theorem 2.1 — Universal Even-$n$ Dominated-In-Twin Exclusion & Odd-$n$ Forced-Root Lemma (Arbitrary Digons & Sinks)
> **Statement.** Let $D = (V, A)$ be a minimum-order counterexample to Full Integral SQK (arbitrary digons & sinks).
> 1. If $n$ is **even**, $D$ contains **no** pair of distinct non-adjacent vertices $(u, v)$ with $N^-(u) \subseteq N^-(v)$ and $N^+(v) \subseteq N^+(u)$ (in particular, **no exact twins**).
> 2. If $n$ is **odd** and $(u, v)$ is such a pair, then every quasi-kernel $Q'$ of $D - \{v\}$ of size $\le (n-1)/2$ satisfies $|Q'| = (n-1)/2$, $u \in Q'$, and $Q'$ does not 2-reach $v$ in $D$.

**Proof.** $D' = D - \{v\}$ is source-free because any $w$ with $N^-_D(w) = \{v\}$ has $w \in N^+(v) \subseteq N^+(u)$, so $u \to w$ remains in $D'$. Take a QK $Q'$ of $D'$ with $|Q'| \le \lfloor (n-1)/2 \rfloor$.
- If $u \notin Q'$, $Q'$ 2-reaches $u$ in $D'$; since $N^-(u) \subseteq N^-(v)$, the same 1- or 2-path 2-reaches $v$ in $D$, so $Q'$ is a QK of $D$ of size $\le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$, contradiction.
- If $u \in Q'$ and $Q'$ already 2-reaches $v$ in $D$ (e.g., $Q' \cap N^-(v) \ne \emptyset$), $Q'$ is already a QK of $D$, contradiction.
- Otherwise $u \in Q'$ and $Q' \cap N^-(v) = \emptyset$. Since $N^+(v) \subseteq N^+(u)$ and $u \in Q'$ has no out-arcs to $Q'$, $Q = Q' \cup \{v\}$ is an independent QK of $D$ of size $|Q'| + 1 \le \lfloor (n-1)/2 \rfloor + 1$. For even $n$, $\lfloor (n-1)/2 \rfloor + 1 = n/2 = \lfloor n/2 \rfloor$, contradiction; for odd $n$, this forces $|Q'| = (n-1)/2$. $\square$

*Immediate kill:* `G(3,4,4)` ($n = 60$ even) and every even-order $G(k,m,L)$ ($L \ge 2$) have exact leaf twins and are killed in 4 lines.

---

### Theorem 2.2 — Universal All-$n$ Arc-Dominated Vertex Exclusion (Odd & Even $n$, Arbitrary Digons & Sinks)
> **Statement.** No minimum-order counterexample $D$ to Full Integral SQK (odd or even $n$, arbitrary digons & sinks) contains an arc $u \to v$ with $N^-(u) \subseteq N^-(v)$ and $N^+(v) \subseteq N^+(u)$ (or $N^+(v) \subseteq N^+(u) \cup \{u\}$ when $d^-(u) \ge 2$).

**Proof.** $D' = D - \{v\}$ is source-free. Any small QK $Q'$ of $D'$ ($|Q'| \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$) is already a QK of $D$: if $u \in Q'$ then $u \to v$ 1-reaches $v$; if $u \notin Q'$ then $Q'$ 2-reaches $u$ in $D'$, hence 2-reaches $v$ in $D$ via $N^-(u) \subseteq N^-(v)$. $\square$

---

### Theorem 2.3 — Universal $k$-Seed CL Repair Upper-Bound Obstruction (Kills EVERY $G(k, m, L)$, Odd & Even $n$)
> **Statement.** Let $D$ be any minimum-order counterexample to Full Integral SQK (arbitrary digons & sinks, odd or even $n$). For every independent set $A \subseteq V(D)$ of size $k = |A| \ge 1$ satisfying the corrected base condition $\Sigma(A) := |N^+(A)| + |S_{\mathrm{iso}}(A)| + |I_{\mathrm{cov}}(A)| + (|R_0(A)| - 2|Q_0(A)|) \ge k - e$, we must have
> $$|S_{\mathrm{iso}}(A)| \ge |N^+(A)| - k + 3 + e + (|R_0(A)| - 2|Q_0(A)|) + |I_{\mathrm{cov}}(A)|.$$
>
> **Corollary.** **Every** $G(k, m, L)$ ($k \ge 3, m \ge 2, L \ge 1$, odd or even $n$) is killed by applying Theorem 2.3 to the hub layer $A = H_0$ ($|A| = m$), which has margin $-(3 + e) \le -3$:
> - `G(3,3,4)` ($n = 45$ odd): 3-Seed on $H_0$ gives $|S_{\mathrm{iso}}| = 12 < 15$ (margin `-3`).
> - `G(3,3,6)` ($n = 63$ odd): 3-Seed on $H_0$ gives $|S_{\mathrm{iso}}| = 18 < 21$ (margin `-3`).
> - `G(3,4,4)` ($n = 60$ even): 4-Seed on $H_0$ gives $|S_{\mathrm{iso}}| = 16 < 20$ (margin `-4`), in addition to Theorem 2.1.

**Proof.** By Lane 141 Theorem 2.3 (with Lane 143's audited base condition $\Sigma(A) \ge k - e$), there exists a non-empty $B' \subseteq A$ ($|B'| \ge 1$) with
$$|S_{\mathrm{iso}}(A)| \ge |S_{\mathrm{iso}}(A; B')| - |S_{\mathrm{iso}}(A) \setminus S_{\mathrm{iso}}(A; B')| \ge |N^+(A)| + 2|B'| - k + 1 + e + (|R_0(A)| - 2|Q_0(A)|) + |I_{\mathrm{cov}}(A)|.$$
Since $|B'| \ge 1$, $2|B'| + 1 \ge 3$. For $A = H_0$ in $G(k, m, L)$, $N^+(H_0) = H_1 \cup L_0$ (size $m + mL$), $S_{\mathrm{iso}}(H_0) = L_1$ (size $mL$), $R_0 = I_{\mathrm{cov}} = \emptyset$, $\Sigma = m + 2mL \ge m - e$, and $|S_{\mathrm{iso}}| - \mathrm{RHS} = mL - ((m+mL) - m + 3 + e) = -(3 + e) < 0$. $\square$

---

## (B) EXACT FINITE CERTIFICATES (Verified in `verify_all.py`)

1. **Sharpness of Weak Theorem 2.1 vs Theorem 2.1+ at $\Delta^- = 5$:** `Din5_4k(5)` ($n = 20$, oriented, source-free, sink-free, $\Delta^- = 5$, $h_i \to \{h_{i+1}, h_{i+2}\} \cup L_i$, $L_i \to h_{i+3}$, $|L_i| = 3$) achieves exact `0` margin on Weak Theorem 2.1 against `req = 2` (`|S_v| - d^+(v) = 2` at every vertex), showing why the extra $+|V_1|$ and $d^+(v) \ge 2$ on $V_0$ from Theorem 2.1+ are essential in Theorem 1.1; on Theorem 2.1+ (`req = 2`), `Din5_4k(5)` fails at `-9`.
2. **Exact `G(k,m,L)` threshold & $m$-Seed kills:** `G(3,3,3)` ($n = 36, \Delta^+ = 6$) has $\min M(v) = +1$, while `G(3,3,4)` ($n = 45, \Delta^+ = 7$) has $\min M(v) = +2$. All six tested $G(k,m,L)$ instances (`G(3,3,4)`, `G(3,5,2)`, `G(3,4,4)`, `G(3,3,6)`, `G(4,3,4)`, `G(5,3,4)`) are killed by Theorem 2.3 with exact margin `-(3 + e)`.
3. **Constructive lift certificates:** 60/60 random even-order digon/sink dominated-in-twin QK lifts (Theorem 2.1), 60/60 random odd/even digon/sink arc-dominated QK lifts (Theorem 2.2), and 200/200 random oriented sink-free $\Delta^- \le 5$ (odd) / $\Delta^- \le 6$ (even) checks (Theorem 1.1).

---

## (C) EMPIRICAL SEARCH EVIDENCE (NOT PROOF — General Oriented Sink-Free $\Delta^+ \le 6$ Remains Open)

Across four C++17 search suites targeting oriented, source-free, sink-free $\Delta^+(D) \le 6$ digraphs on Theorem 2.1+ ($\min_v M(v) \ge 2 + e$):
- **Unseeded SA** (`probe_d6_and_din5.cpp`, $n \in \{25, 31, 35, 39, 45, 51, 57, 63, 75\}$): **0 witnesses** (best deficit `89`, best `minM` margin `-4`).
- **Asymmetric $G$-variants & seeded SA** (`probe_structured_d6_and_din5.cpp`, $n = 34 \dots 47$): **0 witnesses** (best `minM = +1` on `G(3,3,3)`, `-1` vs `req = 2`).
- **3-type (hub/buffer/leaf) cyclic search** (`probe_symmetric_d6_din5.cpp`, `3,538` valid oriented SF $\Delta^+ \le 6$ graphs): **0 witnesses** (best `minM = 0`).
- **$\mathbb{Z}_k \times \mathbb{Z}_m$-symmetric 2-orbit & Cayley search** (`probe_zk_d6.cpp`, `50,328` valid $\mathbb{Z}_k \times \mathbb{Z}_m$ oriented SF $\Delta^+ \le 6$ graphs + `17,700` Cayley graphs up to $n = 65$): **0 witnesses** (best `minM = 0`).
- **Status:** While Theorem 1.2 unconditionally proves $\Delta^+ \ge 7$ for all generalized asymmetric $G$-graphs (and closes $\Delta^+ \le 2$), the **full general claim** that *no* oriented sink-free $\Delta^+(D) \le 6$ digraph satisfies Theorem 2.1+ remains **open** (strongly supported empirically with 0 witnesses across $>71,000$ structured/symmetric graphs and SA up to $n = 75$).
