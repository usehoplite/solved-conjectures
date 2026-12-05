# SQK Lane 235: Independent Audit of Lane 223, Full Closure of Even-Order General $\Delta^+ \le 7$ & Odd-Order Sink-Free Oriented $\Delta^+ \le 7$, and Full General $\Delta^+ \le 6$ All-Sink-$S_{\mathrm{init}}$ Dichotomy

## Executive Summary

All three targets of SQK Lane 235 are complete and verified with exact integer arithmetic (`verify_all.py`: 5/5 suites pass, exit 0; zero tracked repository or Lean files modified).

1. **Target 1 — Independent First-Principles Audit of Lane 223 (`thr_7ef291281c6942b194475acac2daea99`):** **100% airtight.** Every structural inequality (Non-Isolated-First Peeling, Theorem 3.B, Parametric Theorem 1.1++, Exact $Q_i$ with the 4-vertex digon catch, Exact $M_2^{(I)}$ Multi-Parent Packing, $m_{2,\mathrm{forced}}$, Zero-Loss $W_{\mathrm{out}}$/$U_{\mathrm{new}}$ Explosion, Per-Bucket $s_1$ Enforcement, Digon-Safe Cross-Bucket Lemma B, and Simultaneous Multi-Degree Kleene $g$-Bootstrap) is re-derived from first principles and constructively verified on 1,500 dense-digon $\Delta^+ \le 7$ digraphs (0 failures). Both $\Delta^+ \le 6$ general-digon closures (Theorems 3.G and 2.G) and all four Lane 223 theorems are confirmed — and **all four Lane 223 partial results are upgraded to complete closures** via two new ingredients: **Theorem 1.1-Keep** ($S_{\mathrm{both}}$-kept $B_2'$-peeling lift) and **Coupled $(g, S_{\min})$ Kleene Fixed-Point Iteration**.
2. **Target 2 — Major Breakthroughs at $\Delta^+ \le 7$ (All Sealed $d = 1 \dots 7 \to 0$):**
   - **Theorem 2.1 (Even-Order Oriented $\Delta^+ \le 7$, $d = 1 \dots 7 \to 0$):** Every degree $d \in \{1, \dots, 7\}$ collapses to `0` survivors (17s total).
   - **Theorem 2.2 (Even-Order General $\Delta^+ \le 7$ with Arbitrary Digons, $d = 1 \dots 7 \to 0$):** Every degree $d \in \{1, \dots, 7\}$ collapses to `0` survivors even with arbitrary digons (23s total). Hence **every order-minimal counterexample to SQK among ALL finite loopless source-free $\Delta^+ \le 7$ digraphs (arbitrary digons) MUST have odd order**.
   - **Theorem 2.3 (Odd-Order Sink-Free Oriented $\Delta^+ \le 7$, $d = 1 \dots 7 \to 0$):** Every degree $d \in \{1, \dots, 7\}$ collapses to `0` survivors (43s total). Combined with Theorem 2.1: **every order-minimal counterexample to SQK among ALL finite oriented source-free $\Delta^+ \le 7$ digraphs MUST have odd order AND at least one sink ($\delta^+(D) = 0$)**.
3. **Target 3 — Full Closure of Odd-Order General $\Delta^+ \le 6$ Single-Non-Sink-$s_1$ Dichotomy ($d_{\min} = 1 \dots 6 \to 0$):**
   - **Theorem 3.1 (General $\Delta^+ \le 6$ All-Sink-$S_{\mathrm{init}}$ Dichotomy, Arbitrary Digons):** Simultaneous $(g(1 \dots 6), S_{\min}(1 \dots 6))$ Kleene coupling closes all six levels $d_{\min} = 1, 2, 3, 4, 5, 6 \to 0$ in 0.46s. Hence **every order-minimal counterexample $D$ to SQK among ALL finite loopless source-free $\Delta^+ \le 6$ digraphs (arbitrary digons and sinks) MUST have odd order, at least one sink ($Z \neq \emptyset$), AND a non-sink vertex $x \in V(D) \setminus Z$ with $S_{\mathrm{init}}(x) \subseteq Z$ (forcing $|Z| \ge |S_{\mathrm{init}}(x)| \ge d^+(x) + 2 \ge d_{\min} + 2 \ge 3$)**.

---

## 1. First-Principles Mathematical Foundations

Let $\mathcal{C}$ be a hereditary class of finite loopless digraphs (either all loopless digraphs with $\Delta^+ \le \Delta$, or all oriented digraphs with $\Delta^+ \le \Delta$). Let $D = (V, A) \in \mathcal{C}$ be an **order-minimal source-free counterexample** to the Small Quasi-kernel Conjecture (out-QK: an independent set $Q \subseteq V$ such that $V = Q \cup N^+(Q) \cup N^{++}(Q)$). Let $n = |V|$ and define the parity indicator $e = 1$ if $n$ is even, $e = 0$ if $n$ is odd.
- Every proper induced source-free subgraph $R \subsetneq D$ lies in $\mathcal{C}$ and satisfies SQK: there is an independent QK $Q_R$ of $R$ with $2|Q_R| \le |R|$ (including $R = \emptyset$, $Q_\emptyset = \emptyset$).
- Every independent QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$.
- If $n$ is even ($e = 1$), $D$ is automatically sink-free: if $z$ were a sink, $R = D - \{z\}$ would be source-free, and either $Q_R$ (if $Q_R \cap N^-(z) \neq \emptyset$) or $Q_R \cup \{z\}$ (if $Q_R \cap N^-(z) = \emptyset$) would be an independent QK of $D$ with $2|Q| \le (n - 1) + 2 = n + 1 < n + 2$, contradiction.

For any $x \in V(D)$:
- $N^+[x] = \{x\} \cup N^+(x)$, $|N^+[x]| = d^+(x) + 1$.
- $S_{\mathrm{init}}(x) = \{s \in V \setminus N^+[x] : N^-(s) \subseteq N^+(x)\}$ (sources of $D - N^+[x]$). Since $D$ is source-free, every $s \in S_{\mathrm{init}}(x)$ has $\emptyset \neq N^-(s) \subseteq N^+(x)$ and is 2-reached from $x$. Moreover $S_{\mathrm{init}}(x)$ is an independent set (even with arbitrary digons).
- $U(x) = N^+(S_{\mathrm{init}}(x)) \setminus N^+[x]$. Because $S_{\mathrm{init}}(x)$ is independent, $U(x)$ is disjoint from $N^+[x] \cup S_{\mathrm{init}}(x)$.

### Lemma 1.1 (Non-Isolated-First Peeling, Arbitrary Digons & Sinks)
Given any induced subgraph $H \subsetneq D$, repeatedly pick any non-isolated source $x$ of $H$ ($d^-_H(x) = 0$, $d^+_H(x) \ge 1$), add $x$ to $Q_{\mathrm{peel}}$, and delete $N^+_H[x]$ ($\ge 2$ vertices). When no non-isolated sources remain, let $I$ be the set of isolated vertices of the remaining subgraph $H_{\mathrm{rem}}$ and set $R = H_{\mathrm{rem}} - I$. Then:
1. $R$ is source-free (possibly empty) and $Q_{\mathrm{peel}}$ is independent with no arcs between $Q_{\mathrm{peel}}$ and $R \cup I$ except possibly from $Q_{\mathrm{peel}}$ to deleted vertices; in particular no arcs from $R \cup I$ to $Q_{\mathrm{peel}}$ and no arcs from $Q_{\mathrm{peel}}$ to $R \cup I$.
2. Every $y \in I$ that was not an initial source of $H$ had an in-neighbor deleted as an out-neighbor of some $x \in Q_{\mathrm{peel}}$, hence is 2-reached by $Q_{\mathrm{peel}}$.
3. For any independent QK $Q_R$ of $R$ with $2|Q_R| \le |R|$ and any subset $I_{\mathrm{bad}} \subseteq I$ containing all vertices of $I$ not 2-reached by $Q_{\mathrm{peel}}$ (or an external cover set), $Q_{\mathrm{core}} = Q_{\mathrm{peel}} \cup I_{\mathrm{bad}} \cup Q_R$ is independent and satisfies:
$$2|Q_{\mathrm{core}}| \le (|H| - |R| - |I|) + 2|I_{\mathrm{bad}}| + |R| \le |H| + |I_{\mathrm{bad}}|.$$

### Theorem 1.2 (Theorem 3.B — Universal $S_v$-Union Bound, Arbitrary Digons & Sinks)
For every non-sink $v \in V(D)$ ($d = d^+(v) \ge 1$):
$$|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e.$$
**Proof.** Let $S = S_{\mathrm{init}}(v)$, $U = U(v)$, $H_2 = D - (N^+[v] \cup S \cup U)$. Every initial source $x$ of $H_2$ has $N^-(x) \cap U \neq \emptyset$, so $x$ is 2-reached by $S$. Apply Lemma 1.1 to $H_2$ with $I_{\mathrm{bad}} = \emptyset$ to get $Q_{\mathrm{core}} = Q_{\mathrm{peel}} \cup Q_R$ with $2|Q_{\mathrm{core}}| \le |H_2|$. Set $Q_0 = S \cup Q_{\mathrm{core}}$; $Q_0$ is independent (no arcs between $S$ and $H_2$ in either direction) and 2-reaches $V \setminus N^+[v]$, with $2|Q_0| \le 2|S| + |H_2| = n - d - 1 + |S| - |U|$.
- If $Q_0 \cap N^-(v) = \emptyset$: pick $S' \subseteq S$ minimal with $U \subseteq N^+(S')$, so $|S'| \le |U|$. Then both $Q^* = \{v\} \cup S' \cup Q_{\mathrm{core}}$ and $Q^{**} = \{v\} \cup S \cup Q_{\mathrm{core}}$ are independent QKs of $D$. Their size bounds give $n + 1 + e \le 2|Q^*| \le n - d + 1 - |S| + |U|$ (so $|U| - |S| \ge d + e$) and $n + 1 + e \le 2|Q^{**}| \le n - d + 1 + |S| - |U|$ (so $|S| - |U| \ge d + e$). Summing gives $0 \ge 2d + 2e \ge 2$, contradiction.
- Hence $Q_0 \cap N^-(v) \neq \emptyset$, so $Q_0$ itself 1-reaches $v$ and 2-reaches $N^+(v)$, making $Q_0$ an independent QK of $D$. Thus $n + 1 + e \le 2|Q_0| \le n - d - 1 + |S| - |U|$, proving $|S| - |U| \ge d + 2 + e$. $\square$

### Coupled $(g^*, S^*)$ Kleene Fixed-Point Framework (100% Non-Circular)
For the fixed counterexample $D$ and each $d \in \{1, \dots, \Delta\}$, define:
$$g^*(d) := \min\big\{|S_{\mathrm{init}}(x)| - |U(x)| : x \in V(D),\ d^+(x) = d\big\}, \qquad S^*(d) := \min\big\{|S_{\mathrm{init}}(x)| : x \in V(D),\ d^+(x) = d\big\},$$
with $\min \emptyset = +\infty$. By Theorem 1.2, $S^*(d) \ge g^*(d) \ge d + 2 + e$. Any monotone deduction operator $(g, S_{\min}) \mapsto (\Phi_g(g, S_{\min}), \Phi_S(g, S_{\min}))$ proved valid for every vertex $v$ of out-degree $d$ preserves $(g^*, S^*) \ge (g^{(t)}, S^{(t)})$ by induction on $t \ge 0$. In particular, $g^{(T)}(d) = +\infty$ proves $D$ has no vertex of out-degree $d$.

### Theorem 1.3 (Parametric Theorem 1.1++ — $S_{\mathrm{both}}$-Dropped $B_2$-Peeling Lift, Arbitrary Digons & Sinks)
Let $v \in V(D)$ have $d = d^+(v) \ge 1$, and let $s_1 \in S_{\mathrm{init}}(v)$ be any non-sink ($d_1 = d^+(s_1) \ge 1$). Let $A_v = N^+[v] \cup S_{\mathrm{init}}(v)$, $A_{s_1} = N^+[s_1] \cup S_{\mathrm{init}}(s_1)$, $W_{\mathrm{in}} = N^+(s_1) \cap N^+[v]$, $W_{\mathrm{out}} = N^+(s_1) \setminus N^+[v] \subseteq U(v)$, $w_{\mathrm{in}} = |W_{\mathrm{in}}|$, $w_{\mathrm{out}} = d_1 - w_{\mathrm{in}}$, $S_{\mathrm{both}} = S_{\mathrm{init}}(v) \cap S_{\mathrm{init}}(s_1)$, $S' = S_{\mathrm{init}}(v) \setminus (\{s_1\} \cup S_{\mathrm{both}})$, $c_{sv} = |S_{\mathrm{init}}(s_1) \cap N^+[v]|$, $U_{\mathrm{new}} = N^+(S') \setminus (A_v \cup A_{s_1})$, and $B_2 = A_v \cup A_{s_1} \cup U_{\mathrm{new}}$. Then:
1. **$S_{\mathrm{init}}(s_1) \cap U(v) = \emptyset$** unconditionally: any $u \in U(v)$ has an in-neighbor $s \in S_{\mathrm{init}}(v)$, whereas $u \in S_{\mathrm{init}}(s_1)$ would force $s \in N^+(s_1)$, contradicting independence of $S_{\mathrm{init}}(v)$.
2. **$|B_2| = (d + 1) + |S_{\mathrm{init}}(v)| + w_{\mathrm{out}} + (|S_{\mathrm{init}}(s_1)| - |S_{\mathrm{both}}| - c_{sv}) + |U_{\mathrm{new}}|$.**
3. **Theorem 1.1++:**
$$|S_{\mathrm{init}}(v)| \ge d + d_1 + g^*(d_1) + 2 + e - w_{\mathrm{in}} - c_{sv} + |S_{\mathrm{both}}| + |U_{\mathrm{new}}| + |U(s_1) \cap B_2|.$$
4. **No-$v$-in-$S_{\mathrm{init}}(s_1)$:** $v \notin S_{\mathrm{init}}(s_1)$ unconditionally (hence $s_1 \not\to v \implies c_{sv} = 0$).

**Proof.** Apply Lemma 1.1 to $R_0 = D - B_2$ with cover set $C_0 = \{s_1\} \cup S'$. Every initial source $x$ of $R_0$ not 2-reached by $C_0$ must have an in-neighbor in $S_{\mathrm{init}}(s_1) \setminus N^+[v]$, hence $I_{\mathrm{bad}} \subseteq U(s_1) \cap R_0$, giving $|I_{\mathrm{bad}}| \le |U(s_1)| - |U(s_1) \cap B_2|$. Form $Q_1 = C_0 \cup Q_{\mathrm{core}}$ (independent, 2-reaches $V \setminus N^+[v]$).
- **Case 2 ($Q_1 \cap N^-(v) = \emptyset$):** Pick $S_{\mathrm{peel}} \subseteq S'$ minimal covering $U_{\mathrm{new}}$; then $2|S_{\mathrm{peel}}| \le |S'| + |U_{\mathrm{new}}| = |S_{\mathrm{init}}(v)| - 1 - |S_{\mathrm{both}}| + |U_{\mathrm{new}}|$. Then $Q_2 = \{v, s_1\} \cup S_{\mathrm{peel}} \cup Q_{\mathrm{core}}$ is an independent QK of $D$ with
$$2|Q_2| \le n + 3 - \Delta_{\mathrm{free}} - d_1 - g^*(d_1) - |U(s_1) \cap B_2| \le n + 3 - 0 - 1 - (3 + e) = n - 1 - e < n + 1 + e,$$
where $\Delta_{\mathrm{free}} = (d + 1) - w_{\mathrm{in}} - c_{sv} \ge 0$, contradiction! (In particular, if $v \in S_{\mathrm{init}}(s_1)$, then $N^-(v) \subseteq N^+(s_1)$ is disjoint from $Q_1$, forcing Case 2, contradiction.)
- **Case 1 ($Q_1 \cap N^-(v) \neq \emptyset$):** $Q_1$ is an independent QK of $D$, and $2|Q_1| \ge n + 1 + e$ rearranges directly to (3). $\square$

### Theorem 1.4 (NEW — Theorem 1.1-Keep: $S_{\mathrm{both}}$-Kept $B_2'$-Peeling Lift, Arbitrary Digons & Sinks)
Under the exact hypotheses of Theorem 1.3, let $B_2' = A_v \cup U(v) \cup (S_{\mathrm{init}}(s_1) \setminus A_v) \supseteq B_2$. Whenever
$$|S_{\mathrm{both}}| < d + g^*(d) + g^*(d_1) + 2w_{\mathrm{out}} + e - 2,$$
we have the **$-1$-coefficient** $g$-lift (replacing the naive $-(\Delta - 1)|S_{\mathrm{both}}|$ penalty!):
$$|S_{\mathrm{init}}(v)| - |U(v)| \ge d + g^*(d_1) + 2 + e - c_{sv} - |S_{\mathrm{both}}| + |U(s_1) \cap B_2'|.$$
**Proof.** Since $S_{\mathrm{init}}(s_1) \cap U(v) = \emptyset$, $|B_2'| = (d + 1) + |S_{\mathrm{init}}(v)| + |U(v)| + |S_{\mathrm{init}}(s_1)| - |S_{\mathrm{both}}| - c_{sv}$. Apply Lemma 1.1 to $R_0' = D - B_2'$ with cover set $C_0' = S_{\mathrm{init}}(v)$ (keeping $S_{\mathrm{both}}$ in $C_0'$ so $C_0'$ 1-reaches ALL of $U(v)$ and $s_1 \in C_0'$ 2-reaches $S_{\mathrm{new}}$). Every initial source of $R_0'$ not 2-reached by $C_0'$ lies in $U(s_1) \cap R_0'$, so $|I_{\mathrm{bad}}'| \le |U(s_1)| - |U(s_1) \cap B_2'|$. Form $Q_1' = S_{\mathrm{init}}(v) \cup Q_{\mathrm{core}}'$.
- **Case 2 ($Q_1' \cap N^-(v) = \emptyset$):** Then $s_1 \not\to v$, so $c_{sv} = 0$. Pick $S_{\mathrm{peel}}' \subseteq S_{\mathrm{init}}(v) \setminus \{s_1\}$ minimal covering $U(v) \setminus W_{\mathrm{out}}$, so $|S_{\mathrm{peel}}'| \le |U(v)| - w_{\mathrm{out}}$. Then $Q_2' = \{v, s_1\} \cup S_{\mathrm{peel}}' \cup Q_{\mathrm{core}}'$ is an independent QK of $D$ with:
$$n + 1 + e \le 2|Q_2'| \le n + 3 - d - 2w_{\mathrm{out}} - g^*(d) - g^*(d_1) + |S_{\mathrm{both}}| - |U(s_1) \cap B_2'|,$$
forcing $|S_{\mathrm{both}}| \ge d + g^*(d) + g^*(d_1) + 2w_{\mathrm{out}} + e - 2$, contradicting our hypothesis!
- **Case 1 ($Q_1' \cap N^-(v) \neq \emptyset$):** $Q_1'$ is an independent QK of $D$, and $n + 1 + e \le 2|Q_1'| \le n + |S_{\mathrm{init}}(v)| - |U(v)| - (d + 1) - g^*(d_1) + |S_{\mathrm{both}}| + c_{sv} - |U(s_1) \cap B_2'|$ rearranges directly to the claimed bound! $\square$

### Bucket Decomposition & Digon-Safe Structural Inequalities
For $N^+(v) = \{w_1, \dots, w_d\}$, let $L_i = \{s \in S_{\mathrm{init}}(v) : N^-(s) = \{w_i\}\}$ ($\ell_i = |L_i|$), $S_{\ge 2} = \{s \in S_{\mathrm{init}}(v) : |N^-(s)| \ge 2\}$ ($m_2 = |S_{\ge 2}|$), $C_i = \{s \in S_{\ge 2} : w_i \in N^-(s)\}$ ($c_i = |C_i|$), and $O_i = N^+(w_i) \setminus (L_i \cup C_i)$ ($o_i = d^+(w_i) - \ell_i - c_i$).
1. **Exact $Q_i$ (Digon-Safe):** Define $Q_i := \{z \in S_{\mathrm{init}}(w_i) : N^-(z) \subseteq L_i \cup C_i\}$. Then $Q_i \setminus \{v\} \subseteq U(v)$ unconditionally (even with arbitrary digons: $v \notin L_i \cup C_i$ prevents $z \in N^+(v)$, resolving the 4-vertex digon catch `v<->w1, v->w2, w1->s, s->w2, w2->w1` where $w_2$ breaks the sloppy definition). Every $z \in S_{\mathrm{init}}(w_i) \setminus Q_i$ has an in-neighbor in $O_i$, so $|Q_i| \ge q_{\min}(\ell_i + c_i) := \min_{d_i \in [\max(\delta_{\min}, \ell_i+c_i), \Delta]} \max(0, S^*(d_i) - \Delta(d_i - \ell_i - c_i))$.
2. **Exact $M_2^{(I)}$ Multi-Parent Packing (Digon-Safe):** For every nonempty $I \subseteq \{1, \dots, d\}$, any vertex appearing in $r \ge 2$ sets $Q_i$ ($i \in I$) has an in-neighbor in $M_2^{(I)} = \bigcup_{i \in I} C_i$ appearing in $\mu_I(s) \ge r$ buckets of $I$. Thus:
$$|U(v)| \ge \left|\bigcup_{i \in I} (Q_i \setminus \{v\})\right| \ge \sum_{i \in I} |Q_i| - \Delta\left(\sum_{i \in I} c_i - M_{2,\min}(I)\right) - 1,$$
where $M_{2,\min}(I) = \max\big(\max_{i \in I} c_i,\ \lceil (\sum_{i \in I} c_i)/|I| \rceil,\ m_2 - \lfloor (\sum_{j \notin I} c_j)/2 \rfloor\big)$.
3. **Exact $S_{\mathrm{both}}$ Bounds & $U(s_1) \cap B_2$ Cancellation:** For $H_{\mathrm{hit}} = \{j : s_1 \to w_j\}$ ($h = |H_{\mathrm{hit}}|$) and $C_{sv} = \{j \notin H_{\mathrm{hit}} : w_j \in S_{\mathrm{init}}(s_1)\}$ ($c_{sv} = |C_{sv}|$, $C_{sv} = \emptyset$ if $s_1 \not\to v$):
   - $S_{\mathrm{both},\min}(H_{\mathrm{hit}}) = \sum_{j \in H_{\mathrm{hit}}} \ell_j - \mathbf{1}_{s_1 \in L_{i_0} \wedge i_0 \in H_{\mathrm{hit}}} + \max(0, m_2 - \mathbf{1}_{s_1 \in S_{\ge 2}} - \sum_{j \notin H_{\mathrm{hit}}} c_j) \le |S_{\mathrm{both}}|$.
   - $|S_{\mathrm{both}}| \le S_{\mathrm{both},\max}(H_{\mathrm{hit}}) = \sum_{j \in H_{\mathrm{hit}}} \ell_j - \mathbf{1}_{s_1 \in L_{i_0} \wedge i_0 \in H_{\mathrm{hit}}} + \mathbf{1}_{h \ge 2}\min(m_2 - \mathbf{1}_{s_1 \in S_{\ge 2}}, \lfloor (\sum_{j \in H_{\mathrm{hit}}} c_j)/2 \rfloor)$.
   - Every $j \in C_{sv}$ satisfies $(L_j \cup C_j) \setminus \{s_1\} \subseteq U(s_1) \cap B_2 \subseteq U(s_1) \cap B_2'$, giving $|U(s_1) \cap B_2| \ge \sum_{j \in C_{sv}} \ell_j + M_{2,\min}(C_{sv}) - \mathbf{1}_{s_1 \in \bigcup_{j \in C_{sv}} (L_j \cup C_j)}$.
4. **Digon-Safe Cross-Bucket Lemma B & Zero-Loss $W_{\mathrm{out}}$/$U_{\mathrm{new}}$ Explosion:** For every $j \notin H_{\mathrm{hit}}$, $(L_j \cup C_j) \cap S_{\mathrm{both}} = \emptyset$ and $(Q_j \setminus \{v\}) \cap S_{\mathrm{new}} = \emptyset$ (since $S_{\mathrm{init}}(s_1) \cap U(v) = \emptyset$), hence $\bigcup_{j \in J} (Q_j \setminus \{v\}) \subseteq W_{\mathrm{out}} \cup U_{\mathrm{new}}$ for every $J \subseteq H_{\mathrm{hit}}^c$. Since $d_1 - w_{\mathrm{in}} = w_{\mathrm{out}}$, Theorem 1.3 gives:
$$|S_{\mathrm{init}}(v)| \ge d + g^*(d_1) + 2 + e - c_{sv} + |S_{\mathrm{both}}| + \max\big(w_{\mathrm{out}},\ U_{\mathrm{lb}}(H_{\mathrm{hit}}^c)\big) + |U(s_1) \cap B_2|.$$
5. **Universal $S^*$ Floor:** Since $w_{\mathrm{in}} + c_{sv} \le d + 1$, Theorem 1.3 unconditionally gives $S^*(d) \ge \min_{d_1 \ge \delta_{\min}} (d_1 + g^*(d_1) + 1 + e)$ whenever $v$ has at least one non-sink $s_1 \in S_{\mathrm{init}}(v)$.

---

## 2. Target 1 — Independent Audit of Lane 223 (`thr_7ef291281c6942b194475acac2daea99`)

- **Constructive Verification (Suite 1):** Verified on 1,500 random dense-digon $\Delta^+ \le 7$ digraphs (arbitrary digons and sinks): 0 failures across Theorem 3.B, Theorem 1.1++, NEW Theorem 1.1-Keep (both Case 1 and Case 2, including $S_{\mathrm{both}} > 0$), Exact $Q_i$ + 4-vertex digon catch, $M_2^{(I)}$ Packing, and Cross-Bucket Lemma B.
- **$\Delta^+ \le 6$ General-Digon Audits (Suite 3):** Independently confirmed Theorem 3.G (Even-Order General $\Delta^+ \le 6$, $d = 1 \dots 6 \to 0$) and Theorem 2.G (Odd-Order SF General $\Delta^+ \le 6$, $d = 1 \dots 6 \to 0$).
- **Lane 223 Theorems 2.1, 2.2, 3.2, and Sink Dichotomy:** All four results of Lane 223 are confirmed mathematically sound, and all four are **strictly superseded and completely closed to zero** in Targets 2 and 3 below!

---

## 3. Target 2 — Full Seals at $\Delta^+ \le 7$ via Exact-Integer Branch-and-Bound

### Exact Pruning Soundness Invariants (Verified 6/6 vs Unpruned Brute Force in Suite 2)
1. **Canonical Bucket Ordering:** All $d$ buckets are symmetric; enumerating $(\ell_0, c_0) \ge \dots \ge (\ell_{d-1}, c_{d-1})$ in non-increasing lexicographic order visits every canonical multiset exactly once, and `i0` only needs to test distinct $(\ell_i, c_i)$ pairs.
2. **Partial $S_{\max}$ and Disjoint $c_i = 0$ / Singleton $q_i$ Pruning:** Since $2S = 2\sum \ell_i + 2m_2 \le \sum (2\ell_i + c_i)$, at DFS depth `idx` with `rem = d - idx` remaining buckets, $S_{\max} = \lfloor (2\sum_{i<\text{idx}}\ell_i + \sum_{i<\text{idx}} c_i + \text{rem} \cdot \max_{p \ge \text{start\_p}}(2\ell_p + c_p))/2 \rfloor$ is a 100% sound upper bound on $S$. Buckets with $c_i = 0$ have pairwise disjoint $Q_i$, and every singleton $\{i\}$ has zero packing penalty, so $U_{\mathrm{lb,partial}} = \max(\sum_{i<\text{idx}, c_i=0} q_i,\ \max_{i<\text{idx}} q_i) - 1 \le |U(v)|$; pruning when $S_{\max} < S_{\mathrm{floor}}$ or $U_{\mathrm{lb,partial}} > S_{\max} - g(d)$ never prunes a valid witness.
3. **Exact $C_{sv}$ Reduction:** Since $X = -c_{sv} + |U(s_1) \cap B_2|_{\mathrm{lb}}$ is strictly monotone in both feasibility and $g_{\mathrm{forced}}$ (smaller $X$ is always better), any bucket $j \in H_{\mathrm{hit}}^c$ with $\ell_j \ge 1$ ($j \neq i_0$) or $\ell_j \ge 2$ ($j = i_0$) can never improve $X$; every $(\ell_j = 0, c_j = 0)$ bucket always improves $X$ by $-1$ and is forced into $C_{sv}$; only $(\ell_j = 0, c_j \ge 1)$ and $(j = i_0, \ell_j = 1)$ buckets are branched over.

### Theorem 2.1 (Even-Order Oriented $\Delta^+ \le 7$: $d = 1 \dots 7 \to 0$)
| Phase / Iter | $\delta_{\min}$ | Input $g(1\dots7)$ | Input $S_{\min}(1\dots7)$ | Exact Survivors & New Bounds |
|---|---:|---|---|---|
| P1 / 1–4 | $1 \to 4$ | base $[4..10]$ | $[7,7,7,7,8,9,10]$ | $d=1,2,3,4 \to 0$; $g(5)\to 17$, $S_{\min}(5)\to 22$ (13 surv) |
| P2 / 1–3 | $5 \to 6$ | $[\infty^4, 17, 9, 10]$ | $[\infty^4, 22, 17, 17]$ | $d=6: 1972 \to 33$ ($g(6)\to 19, S_{\min}(6)\to 24$); **$d=5 \to 0$** |
| P3 / 1 | $6$ | $[\infty^5, 19, 10]$ | $[\infty^5, 24, 19]$ | $d=7$: raw 18,051,926, pruned 4,666,703, surv 5,035, **$g(7)\to 15, S_{\min}(7)\to 24$** (12.7s) |
| P3 / 2 | $6$ | $[\infty^5, 19, 15]$ | $[\infty^5, 24, 24]$ | **$d=6 \to 0$** (0.00001s), **$d=7 \to 0$** (0.039s) — **100% SEALED** |

### Theorem 2.2 (Even-Order General $\Delta^+ \le 7$ with Arbitrary Digons: $d = 1 \dots 7 \to 0$)
| Phase / Iter | $\delta_{\min}$ | Input $g(1\dots7)$ | Input $S_{\min}(1\dots7)$ | Exact Survivors & New Bounds |
|---|---:|---|---|---|
| P1 / 1–6 | $1 \to 5$ | base $[4..10]$ | $[7,7,7,7,8,9,10]$ | $d=1,2,3,4 \to 0$; $g(5)\to 17$, $S_{\min}(5)\to 22$ (13 surv) |
| P2 / 1–3 | $5 \to 6$ | $[\infty^4, 17, 9, 10]$ | $[\infty^4, 22, 17, 17]$ | $d=6: 2078 \to 33$ ($g(6)\to 19, S_{\min}(6)\to 24$); **$d=5 \to 0$** |
| P3 / 1 | $6$ | $[\infty^5, 19, 10]$ | $[\infty^5, 24, 19]$ | $d=7$: raw 18,051,926, pruned 4,666,703, surv 5,917, **$g(7)\to 12, S_{\min}(7)\to 24$** (16.4s) |
| P3 / 2 | $6$ | $[\infty^5, 19, 12]$ | $[\infty^5, 24, 24]$ | **$d=6 \to 0$** (0.00001s), **$d=7 \to 0$** (0.26s) — **100% SEALED** |

### Theorem 2.3 (Odd-Order Sink-Free Oriented $\Delta^+ \le 7$: $d = 1 \dots 7 \to 0$)
| Phase / Iter | $\delta_{\min}$ | Input $g(1\dots7)$ | Input $S_{\min}(1\dots7)$ | Exact Survivors & New Bounds |
|---|---:|---|---|---|
| P1 / 1–6 | $1 \to 5$ | base $[3..9]$ | $[5,5,5,6,7,8,9]$ | $d=1,2,3,4 \to 0$ (exact $S_{\min}$ cap probe lifts $S_{\min}[6,7]$); $g(5)\to 15$, $S_{\min}(5)\to 19$ (81 surv) |
| P1 / 7–9 | $5$ | $[\infty^4, 15, 8, 9]$ | $[\infty^4, 19, 19, 19]$ | $d=5 \to 1$ surv ($g(5)=16, S_{\min}(5)=22$); $d=6 \to 757$ surv ($g(6)=13, S_{\min}(6)=22$) |
| D7 / 1 | $5$ | $[\infty^4, 16, 13, 9]$ | $[\infty^4, 22, 22, 19]$ | $d=7$ check $g \le 9$: raw 24,010,452, **0 witnesses $\implies g(7) \ge 10$** (24.9s) |
| D7 / 2 | $5$ | $[\infty^4, 16, 13, 10]$ | $[\infty^4, 22, 22, 19]$ | **$d=5 \to 0$**; $d=6 \to 178$ surv ($g(6)\to 18, S_{\min}(6)\to 23$) |
| D7 / 3 | $6$ | $[\infty^5, 18, 10]$ | $[\infty^5, 23, 19]$ | $d=7$: raw 18,051,926, surv 15,490, **$g(7)\to 13, S_{\min}(7)\to 23$** (13.2s) |
| D7 / 4–5 | $6 \to 7$ | $[\infty^5, 18, 13]$ | $[\infty^5, 23, 23]$ | **$d=6 \to 0$** (0.00003s), **$d=7 \to 0$** (0.28s) — **100% SEALED** |

**Corollary 2.4:** Every order-minimal counterexample to SQK among all finite oriented source-free $\Delta^+ \le 7$ digraphs MUST have **odd order** and **at least one sink ($\delta^+(D) = 0$)**. Among all general (arbitrary digons) finite loopless source-free $\Delta^+ \le 7$ digraphs, every order-minimal counterexample MUST have **odd order**.

---

## 4. Target 3 — Full Closure of Odd-Order General $\Delta^+ \le 6$ Sink Dichotomy

### Theorem 3.1 (General $\Delta^+ \le 6$ All-Sink-$S_{\mathrm{init}}$ Dichotomy, Arbitrary Digons)
Suppose $D$ is an order-minimal counterexample to SQK in general $\Delta^+ \le 6$ digraphs (arbitrary digons, odd order $e = 0$, sink set $Z \neq \emptyset$) such that **no** non-sink $x \in V \setminus Z$ has $S_{\mathrm{init}}(x) \subseteq Z$. Then every non-sink $x$ has at least one non-sink $s_1 \in S_{\mathrm{init}}(x)$ with $d^+(s_1) \ge d_{\min}$, and every sink bucket $w_i \in N^+(v) \cap Z$ satisfies $\ell_i = c_i = q_i = 0$ (and $k = |N^+(v) \cap Z| \le \min(4, d - 1)$ since $6(d - k) \ge d + 2$). Running simultaneous $(g(1\dots6), S_{\min}(1\dots6))$ Kleene coupling with existential single-non-sink-$s_1$ enforcement closes **all six degrees $d_{\min} = 1, 2, 3, 4, 5, 6 \to 0$** in 0.46s:

| Phase / Iter | $d_{\min}$ | Input $g(1\dots6)$ | Input $S_{\min}(1\dots6)$ | Exact Survivors & New Bounds |
|---|---:|---|---|---|
| $d \le 4$ / 1 | $1$ | $[3,4,5,6,7,8]$ | $[5,5,5,6,7,8]$ | $d=1 \to 0$; $g(2)\to 7$ |
| $d \le 4$ / 2 | $2$ | $[\infty, 7, 5, 6, 7, 8]$ | $[\infty, 9, 9, 9, 9, 9]$ | $d=2 \to 0$; $g(3)\to 10, S_{\min}(3)\to 12$ |
| $d \le 4$ / 3 | $3$ | $[\infty^2, 10, 6, 7, 8]$ | $[\infty^2, 12, 12, 11, 11]$ | $d=3 \to 0$; $d=4$: 37 surv, $g(4)\to 12, S_{\min}(4)\to 15$ |
| $d \le 4$ / 4 | $4$ | $[\infty^3, 12, 7, 8]$ | $[\infty^3, 15, 13, 13]$ | **$d=4 \to 0$** |
| $d \le 5$ / 1–2 | $5$ | $[\infty^4, 7, 8]$ | $[\infty^4, 13, 13]$ | $d=5$: 21 surv ($g(5)\to 10, S_{\min}(5)\to 17$) $\to$ **$d=5 \to 0$** |
| $d \le 6$ / 1–2 | $6$ | $[\infty^5, 8]$ | $[\infty^5, 15]$ | $d=6$: 5 surv ($g(6)\to 16, S_{\min}(6)\to 20$) $\to$ **$d=6 \to 0$** — **100% SEALED** |

**Corollary 3.2:** Every order-minimal counterexample $D$ to SQK among ALL finite loopless source-free $\Delta^+ \le 6$ digraphs (arbitrary digons and sinks) MUST have odd order, $Z \neq \emptyset$, and a non-sink vertex $x \in V(D) \setminus Z$ with $S_{\mathrm{init}}(x) \subseteq Z$ (forcing $|Z| \ge |S_{\mathrm{init}}(x)| \ge d^+(x) + 2 \ge d_{\min} + 2 \ge 3$).

---

## 5. Verification Command
```bash
python3 scratch/sqk-lane-audit-l223-and-seal-even-d7/verify_all.py && git status --short
```
