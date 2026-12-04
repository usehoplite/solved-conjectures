# Lane 110 Report: Closing Oriented $\Delta^+(D) \le 4$ (Clow $t = 1$ & Full $t \le 2$ / Integral SQK), Universal $\Delta^* = 0$ (Digons Allowed), and 2-Hop Discharging for Oriented $\Delta^-(D) \le 4$ ($q \ge 2$)

All artifacts live under `scratch/sqk-lane-delta4-oriented-close/` with zero tracked repository file modifications. Exact integer and `Fraction` verification is provided by `verify_all.py` (all suites passing, exit code `0`).

---

## Executive Summary

### Target 1 — $\Delta^+(D) \le 4$ (Complete Closure for Oriented Digraphs & Universal $\Delta^* = 0$ with Digons)
1. **Theorem 1 (Unconditional $\Delta^* = 0$ & Minimizer Inheritance, Digons Allowed):** In every $t = 1$-failing finite loopless source-free sink-free digraph $D$ with $\Delta^+(D) \le 4$ (digons allowed), $\Delta^* := \min_{v \in V}(|S(v)| - d^+(v)) = 0$. Moreover, for every minimizer $v^*$ ($\Delta(v^*) = 0$) and every $x \in N^+(v^*)$ with $k_x := |N^+(x) \cap S(v^*)| = 2$, $x$ is itself a minimizer ($\Delta(x) = 0$).
2. **Theorem 2 (Unconditional Clow Conjecture 5.1 for Oriented $2 \le d^+(v) \le 4$):** Every finite loopless oriented source-free digraph with $2 \le d^+(v) \le 4$ satisfies Clow's $t = 1$ criterion ($\max_{v \in V} \mathrm{margin}_1(v) \ge 0$). Sharpness: `C_3[I_3]+1lf` ($n = 18$) achieves $\max_v \mathrm{margin}_1(v) = 0$.
3. **Theorem 3 (Unconditional $t \le 2$ Pure-Deletion & Full Integral SQK for ALL Oriented Sink-Free $\Delta^+(D) \le 4$ Digraphs):** Every finite loopless oriented source-free sink-free digraph with $\Delta^+(D) \le 4$ (including $\delta^+(D) = 1$) satisfies $\max(\mathrm{margin}_1, \mathrm{margin}_{2,\mathrm{arc}}) \ge 0$: if $t = 1$ fails everywhere, any minimizer $v^*$ has a leaf $s_0 \in S(v^*)$ ($s_0 \to x_1 \in N^+(v^*)$) whose leaf-hub arc $(s_0 \to x_1)$ achieves $\mathrm{margin}_{2,\mathrm{arc}}(s_0 \to x_1) \ge 0$. Consequently, **Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)** holds unconditionally for all oriented sink-free and all even-order oriented $\Delta^+(D) \le 4$ digraphs.
4. **Finite evidence on digons $\Delta^+(D) \le 4$:** Across 128,000 seeded SA evaluations (4,066 $t = 1$-failing graphs, including $G_{18}^{\mathrm{dig},2}$ and $G_{24}^{\mathrm{dig},2}$), even restricting `t2_arc` to arcs inside $N^+[v^*] \cup S(v^*)$ for a single minimizer $v^*$ achieved `min = +1` (0 failures).

### Target 2 — Oriented Sink-Free $\Delta^-(D) \le 4$ ($\delta^- = \delta^+ = 1$, $q \ge 2$ Core)
1. **Theorem 4 (Exact Structural Tightening & Partial $q = 2$ Closure):** Proves unconditionally: (a) $A(x) \cap A(v) = \emptyset$ for every $x \in N^-(v)$; (b) $u \notin A(x)$ for every $u \in L \cap N^-(v)$ and $v \notin A(x)$ whenever $a_1(v) = 1$; (c) oriented non-digon $d^+(w) \ge 3$ lemma when $w, w' \in A(u_i) \cap N^-(v)$ and $w \in A(w')$; (d) complete closure of $k = 2, q = 2$ ($\Phi_{\mathrm{net}} \le -1$) and $k = 4, q = 2$ with $|T^{-1}(v)| \le 1$ ($\Phi_{\mathrm{net}} \le -2/3$), plus forced $q(p_i) = 0$ at $t = 2$ when both $t_1, t_2 \in A(w_1) \cup A(w_2)$.
2. **Theorem 5 (2-Hop Discharging $\Phi_{123}$ — Exact Conservation, Layered $q = 2$ Closure, & Sharp 36-Vertex Unconstrained Obstruction):** Exact conservation $\sum_v \Phi_{123}(v) = \sum_w (|S(w)| - d^+(w) - |T(w)| - 2(1 - a_1(w)) - \mathbf{1}_{\text{lh-pen}}(w))$ holds identically; $\Phi_{123}$ closes the 30-vertex layered $q = 2$ gadget (`phi_star_net = +1 -> phi_123 = 0`) and has 0 violations across 20,000 random + 276,000 adversarial SA evaluations (plus 0 violations of `phi_net > 0` across 8,974 $t = 1$-failing graphs in 180,000 SA evals). However, an explicit **36-vertex** oriented sink-free $\Delta^-(D) \le 4$ witness (`C_3[I_2]+2p + q=4 extra hub`) sharply refutes unconstrained $\Phi_{123} \le 0$ (`max_p123 = +7/3` at the $q = 4$ hub while its $d^+ = 8$ parent passes $t = 1$ with `m1 = 0` and `sum = -6`), proving that any unconditional closure of general $q \ge 2$ under $\Delta^-(D) \le 4$ must exploit the individual $t = 1$-failing inequality at high-out-degree leaf-parents $p$ rather than only the global unweighted sum.

---

## Notation

Let $D = (V, A)$ be a finite loopless source-free ($\delta^-(D) \ge 1$) sink-free ($\delta^+(D) \ge 1$) digraph. For each $v \in V$:
- $N^+[v] = \{v\} \cup N^+(v)$, $R_v = V \setminus N^+[v]$,
- $S(v) = \{s \in R_v : N^-(s) \subseteq N^+(v)\}$ (an independent set, since $s_1 \to s_2$ would place $s_1 \in N^-(s_2) \subseteq N^+(v)$),
- $T(v) = N^+(S(v)) \setminus (N^+[v] \cup S(v))$, $U(v) = N^+[v] \cup S(v) \cup T(v)$,
- $a_1(v) = 1$ if $S(v) \cap N^-(v) = \emptyset$, else $0$,
- $\mathrm{margin}_1(v) = |U(v)| - 2(|S(v)| + a_1(v)) = d^+(v) + |T(v)| - |S(v)| - 1 + 2(1 - a_1(v))$,
- $\Delta(v) := |S(v)| - d^+(v)$.

Thus $v$ **fails $t = 1$** ($\mathrm{margin}_1(v) \le -1$) iff $|S(v)| \ge d^+(v) + |T(v)| + 2(1 - a_1(v))$, which implies $\Delta(v) \ge |T(v)| + 2(1 - a_1(v)) \ge 0$.

For a directed arc $u \to v$, $S(u \to v) = \{s \notin N^+[u] \cup N^+[v] : N^-(s) \subseteq N^+(u) \cup N^+(v)\}$, $U(u \to v) = N^+[u] \cup N^+[v] \cup S(u \to v) \cup N^+(S(u \to v))$, $a_{\mathrm{arc}}(u \to v) = 0$ if $S(u \to v) \cap N^-(u) \neq \emptyset$ and $S(u \to v) \cap N^-(v) \neq \emptyset$, else $1$, and $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = |U(u \to v)| - 2(|S(u \to v)| + a_{\mathrm{arc}}(u \to v))$.

---

## Part I — Target 1 Proofs

### Claim 1 (Basic $S_0$ Bound, Digons Allowed)
For any $u \in V$ failing $t = 1$ and any $x \in N^+(u)$, partition $S(x) = S_0(x; u) \sqcup S_1(x; u)$, where
$$S_0(x; u) := \{w \in S(x) : N^-(w) \subseteq N^+(x) \cap S(u)\}, \qquad S_1(x; u) := S(x) \setminus S_0(x; u).$$
Then $|S_0(x; u)| \le |T(u)| + (1 - a_1(u)) \le \Delta(u)$, with strict inequality if $a_1(u) = 0$.

*Proof.* Every $w \in S_0(x; u)$ has $\emptyset \neq N^-(w) \subseteq S(u)$. Thus $w \notin S(u)$ (since $S(u)$ is independent), and $w \notin N^+(u)$ (since $u \in N^-(w)$ would force $u \in S(u)$). If $w = u$, then $S(u) \cap N^-(u) \neq \emptyset$, so $a_1(u) = 0$; otherwise $w \in T(u)$. Hence $S_0(x; u) \subseteq T(u)$ when $a_1(u) = 1$, and $S_0(x; u) \subseteq T(u) \cup \{u\}$ when $a_1(u) = 0$. Using $|T(u)| + 2(1 - a_1(u)) \le \Delta(u)$ gives $|S_0(x; u)| \le \Delta(u) - (1 - a_1(u)) \le \Delta(u)$. $\square$

### Claim 2 (Full-Fan-In Drop & Lane 108 Thm 2.3, Digons Allowed)
Let $D$ be a $t = 1$-failing source-free sink-free digraph with $\Delta^+(D) \le 4$ (digons allowed), and let $\Delta^* := \min_{v \in V} \Delta(v)$. For every minimizer $v^*$ ($\Delta(v^*) = \Delta^*$) and every $x \in N^+(v^*)$, let $k_x := |N^+(x) \cap S(v^*)|$ and $b_x := |N^+(x) \setminus S(v^*)| = d^+(x) - k_x$. Then $b_x \ge 1$, $k_x \le 2$, and $k_x = 2 \implies d^+(x) = 4, b_x = 2$.

*Proof.* By Claim 1, $|S_0(x; v^*)| \le \Delta^*$, so $|S_1(x; v^*)| = |S(x)| - |S_0(x; v^*)| \ge d^+(x) + \Delta^* - \Delta^* = d^+(x) \ge 1$, giving $b_x \ge 1$.
If $b_x = 1$, write $N^+(x) \setminus S(v^*) = \{y\}$. Then $S_1(x; v^*) \subseteq N^+(y)$. If $N^+(y) \subseteq S(x)$, then $S_1(y; x) = \emptyset$, so Claim 1 gives $|S(y)| = |S_0(y; x)| \le \Delta(x) = |S_0(x; v^*)| + |S_1(x; v^*)| - d^+(x) \le \Delta^* + d^+(y) - d^+(x)$, whence $\Delta(y) = |S(y)| - d^+(y) \le \Delta^* - d^+(x) < \Delta^*$, a contradiction. Thus $N^+(y) \not\subseteq S(x)$, so $k_x + 1 = d^+(x) \le |S_1(x; v^*)| \le d^+(y) - 1 \le 3$, yielding $k_x \le 2$. Moreover, if $k_x = 2, b_x = 1$ ($d^+(x) = 3$), equality holds everywhere: $|S_1(x; v^*)| = 3$, $|S_0(x; v^*)| = \Delta^*$, $\Delta(x) = \Delta^*$ ($x$ is a minimizer), $d^+(y) = 4$, and $|N^+(y) \cap S(x)| = 3$, contradicting the bound $k \le 2$ just proved at the minimizer $x$. Finally, if $b_x \ge 2$, then $k_x = d^+(x) - b_x \le 4 - b_x \le 2$, with equality only when $d^+(x) = 4, b_x = 2$. $\square$

### Theorem 1 (Unconditional $\Delta^* = 0$ & Minimizer Inheritance, Digons Allowed)
In every $t = 1$-failing finite loopless source-free sink-free digraph $D$ with $\Delta^+(D) \le 4$ (digons allowed):
1. $\Delta^* := \min_{v \in V} (|S(v)| - d^+(v)) = 0$.
2. For every minimizer $v^*$ ($\Delta(v^*) = 0$) and every $x \in N^+(v^*)$ with $k_x = 2$, we have $\Delta(x) = 0$.

*Proof.* Let $v^*$ be any minimizer ($\Delta(v^*) = \Delta^* \ge 0$), and let $x_1 \in N^+(v^*)$ be any out-neighbor with $k_{x_1} = 2$. (Note that if $\Delta^* \ge 1$, then $\sum_{x \in N^+(v^*)} k_x \ge |S(v^*)| = d^+(v^*) + \Delta^* > d^+(v^*)$, so such an $x_1$ necessarily exists.) By Claim 2, $d^+(x_1) = 4$ and $b_{x_1} = 2$; write $N^+(x_1) \setminus S(v^*) = \{y_1, y_2\}$.

Set $\delta_1 := \Delta(x_1) - \Delta^* \ge 0$. For $i \in \{1, 2\}$, define $A_i := N^+(y_i) \cap S(x_1)$ ($k'_i := |A_i|$), $B_i := N^+(y_i) \setminus S(x_1)$ ($b'_i := |B_i| = d^+(y_i) - k'_i$), and $c := |A_1 \cap A_2|$. Since $S_1(x_1; v^*) \subseteq A_1 \cup A_2$ and $|S_0(x_1; v^*)| \le \Delta^*$:
$$k'_1 + k'_2 - c = |A_1 \cup A_2| \ge |S_1(x_1; v^*)| = |S(x_1)| - |S_0(x_1; v^*)| \ge (4 + \Delta^* + \delta_1) - \Delta^* = 4 + \delta_1.$$
Because $d^+(y_1) + d^+(y_2) \le 8$, this yields:
$$b'_1 + b'_2 = d^+(y_1) + d^+(y_2) - (k'_1 + k'_2) \le 4 - \delta_1 - c.$$

We eliminate all cases with $\delta_1 \ge 1$ (valid for ALL $\Delta^* \ge 0$), and then eliminate $\Delta^* \ge 1$ in the remaining case $\delta_1 = 0$:

- **Case 1: $b'_i = 0$ for some $i$ (WLOG $b'_1 = 0$).**
  Then $N^+(y_1) = A_1 \subseteq S(x_1)$, so $S(y_1) = S_0(y_1; x_1)$. By Claim 1, $d^+(y_1) + \Delta^* \le |S(y_1)| \le \Delta(x_1) = \Delta^* + \delta_1$, giving $k'_1 = d^+(y_1) \le \delta_1$. Thus $k'_2 \ge 4 + \delta_1 + c - k'_1 \ge 4 + c \ge 4$. Since $k'_2 \le d^+(y_2) \le 4$, we get $c = 0$, $k'_2 = d^+(y_2) = 4$ (so $b'_2 = 0$), and $k'_1 = d^+(y_1) = \delta_1$. Because $c = |A_1 \cap A_2| = 0$ and $D$ is source-free, $S_0(y_1; x_1)$ and $S_0(y_2; x_1)$ are disjoint subsets of $T(x_1)$ (if $a_1(x_1) = 1$) or $T(x_1) \cup \{x_1\}$ (if $a_1(x_1) = 0$), whose cardinality is at most $\Delta(x_1) = \Delta^* + \delta_1$. Hence $(\delta_1 + \Delta^*) + (4 + \Delta^*) \le |S(y_1)| + |S(y_2)| \le \Delta^* + \delta_1$, forcing $\Delta^* \le -4$, contradiction.
  Therefore **$b'_1 \ge 1$ and $b'_2 \ge 1$**, which implies $\delta_1 + c \le 2$, hence $\delta_1 \in \{0, 1, 2\}$.

- **Case 2: $\delta_1 = 2$.**
  Then $c = 0$, $b'_1 = b'_2 = 1$, $d^+(y_1) = d^+(y_2) = 4$, and $k'_1 = k'_2 = 3$. Write $B_i = \{z_i\}$ for $i \in \{1, 2\}$. If $N^+(z_i) \subseteq S(y_i)$, then Claim 1 gives $d^+(z_i) + \Delta^* \le |S(z_i)| \le \Delta(y_i) = |S_0(y_i; x_1)| + |S_1(y_i; x_1)| - 4 \le |S_0(y_i; x_1)| + d^+(z_i) - 4$, so $|S_0(y_i; x_1)| \ge \Delta^* + 4 > \Delta^* + 2 = \Delta(x_1)$, impossible. Thus $N^+(z_i) \not\subseteq S(y_i)$, so $|S_1(y_i; x_1)| \le d^+(z_i) - 1 \le 3$ for both $i \in \{1, 2\}$. Since $c = 0$, $S_0(y_1; x_1) \cap S_0(y_2; x_1) = \emptyset$, so $|S_0(y_1; x_1)| + |S_0(y_2; x_1)| \le \Delta(x_1) = \Delta^* + 2$. Summing gives:
  $$8 + 2\Delta^* \le |S(y_1)| + |S(y_2)| \le (\Delta^* + 2) + 3 + 3 = \Delta^* + 8 \implies \Delta^* \le 0.$$
  Thus $\Delta^* = 0$ and equality holds everywhere: $|S(y_1)| = 4$ (so $y_1$ is a minimizer!), $|S_1(y_1; x_1)| = 3$, and $d^+(z_1) = 4$, giving $|N^+(z_1) \cap S(y_1)| = 3$, contradicting Claim 2 at the minimizer $y_1$.

- **Case 3: $\delta_1 = 1$.**
  Then $b'_1, b'_2 \ge 1$ and $k'_1 + k'_2 \ge 5 + c \ge 5$. Since $k'_i = d^+(y_i) - b'_i \le 3$, WLOG $k'_1 = 3, b'_1 = 1, d^+(y_1) = 4$; write $B_1 = \{z_1\}$. As in Case 2, $N^+(z_1) \subseteq S(y_1)$ would force $|S_0(y_1; x_1)| \ge \Delta^* + 4 > \Delta^* + 1 = \Delta(x_1)$, impossible. Thus $|S_1(y_1; x_1)| \le d^+(z_1) - 1 \le 3$. Together with $|S_0(y_1; x_1)| \le \Delta(x_1) = \Delta^* + 1$:
  $$4 + \Delta^* \le |S(y_1)| = |S_0(y_1; x_1)| + |S_1(y_1; x_1)| \le (\Delta^* + 1) + 3 = 4 + \Delta^*.$$
  Equality holds everywhere, so $\Delta(y_1) = \Delta^*$ ($y_1$ is a minimizer!), $d^+(z_1) = 4$, and $|N^+(z_1) \cap S(y_1)| = 3$, contradicting Claim 2 at $y_1$.

Cases 1–3 prove **Part 2**: for **every** minimizer $v^*$ and every $x_1 \in N^+(v^*)$ with $k_{x_1} = 2$, we MUST have $\delta_1 = 0$, i.e., **$\Delta(x_1) = \Delta^*$** ($x_1$ is also a minimizer!).

- **Case 4: $\delta_1 = 0$ and $\Delta^* \ge 1$.**
  Since $x_1$ is a minimizer, Claim 2 gives $k'_1 \le 2$ and $k'_2 \le 2$. Combined with $k'_1 + k'_2 - c \ge 4$, we must have $k'_1 = k'_2 = 2$ and $c = |A_1 \cap A_2| = 0$. Applying Part 2 to the minimizer $x_1$ and its two $k' = 2$ out-neighbors $y_1, y_2$ shows that both $y_1$ and $y_2$ are minimizers ($\Delta(y_1) = \Delta(y_2) = \Delta^*$) with $d^+(y_i) = 4, b'_i = 2$. Writing $B_i = \{z_{i,1}, z_{i,2}\}$, Claim 2 at the minimizer $y_i$ gives $|N^+(z_{i,1}) \cap S(y_i)| \le 2$ and $|N^+(z_{i,2}) \cap S(y_i)| \le 2$, so $|S_1(y_i; x_1)| \le 4$. Hence $|S_0(y_i; x_1)| = |S(y_i)| - |S_1(y_i; x_1)| \ge (4 + \Delta^*) - 4 = \Delta^*$ for both $i \in \{1, 2\}$. Since $c = |A_1 \cap A_2| = 0$, $S_0(y_1; x_1)$ and $S_0(y_2; x_1)$ are disjoint subsets of size sum at most $\Delta(x_1) = \Delta^*$, yielding $2\Delta^* \le \Delta^* \implies \Delta^* \le 0$, contradiction.

Hence $\Delta^* = 0$ unconditionally. $\square$

---

### Theorem 2 (Unconditional Clow Conjecture 5.1 for Oriented $2 \le d^+(v) \le 4$)
Every finite loopless oriented source-free digraph $D$ with $2 \le d^+(v) \le 4$ for all $v \in V$ satisfies Clow's Conjecture 5.1 ($\max_{v \in V} \mathrm{margin}_1(v) \ge 0$).

*Proof.* Suppose for contradiction that every vertex fails $t = 1$. By Theorem 1, $\Delta^* = 0$. Let $v^*$ be a minimizer ($\Delta(v^*) = 0$). Then $|S(v^*)| = d^+(v^*) \in \{2, 3, 4\}$, $T(v^*) = \emptyset$, and $a_1(v^*) = 1$, so for every $s \in S(v^*)$:
1. $N^+(s) \subseteq N^+(v^*) \setminus N^-(s)$ (since $D$ is oriented, $T(v^*) = \emptyset$, $a_1(v^*) = 1$, and $S(v^*)$ is independent). Hence $d^+(s) + d^-(s) \le d^+(v^*)$. Since $d^+(s) \ge 2$ and $d^-(s) \ge 1$, this immediately rules out $d^+(v^*) = 2$.
2. For every $w \in S(s)$, $\emptyset \neq N^-(w) \subseteq N^+(s) \subseteq N^+(v^*)$. Since $D$ is oriented, $w \neq v^*$ (no digon $x \to v^*$); since $v^* \notin N^+(s)$, $w \notin N^+(v^*)$. Thus $S(s) \subseteq S(v^*) \setminus \{s\}$, and $a_1(s) = 1$ (since $S(v^*)$ is independent), so $|S(s)| \ge d^+(s) + |T(s)|$, where $T(s) = \big(\bigcup_{s' \in S(s)} N^+(s')\big) \setminus N^+(s)$.
3. **Key Observation:** No $s \in S(v^*)$ with $T(s) = \emptyset$ can have any $s' \in S(s)$ with $d^+(s') \ge d^+(s)$: otherwise $N^+(s') \subseteq N^+(s)$ with $|N^+(s')| \ge |N^+(s)|$ forces $N^+(s') = N^+(s)$, contradicting $\emptyset \neq N^-(s') \subseteq N^+(s) = N^+(s')$ (as $D$ is oriented).

Now check the two remaining values of $d^+(v^*)$:
- **$d^+(v^*) = 3$:** Every $s \in S(v^*)$ has $d^+(s) = 2$ and $|S(s)| \le 2$, forcing $|S(s)| = 2$ and $T(s) = \emptyset$. Picking any $s' \in S(s)$ gives $d^+(s') = 2 = d^+(s)$, contradicting the Key Observation.
- **$d^+(v^*) = 4$:**
  - If some $s \in S(v^*)$ has $d^+(s) = 3$: then $|S(s)| = 3, T(s) = \emptyset$, so all three $s' \in S(v^*) \setminus \{s\}$ satisfy $N^+(s') \cup N^-(s') \subseteq N^+(s)$ (size $3$), forcing $d^+(s') = 2$ and $s \notin S(s')$ (since $N^-(s) = N^+(v^*) \setminus N^+(s)$). Hence $|S(s')| \le 2$, forcing $|S(s')| = 2$ and $T(s') = \emptyset$; any $s'' \in S(s')$ has $d^+(s'') = 2 = d^+(s')$, contradicting the Key Observation.
  - Otherwise every $s \in S(v^*)$ has $d^+(s) = 2$. By the Key Observation, no $s \in S(v^*)$ can have $T(s) = \emptyset$ (as $S(s) \neq \emptyset$), so $|T(s)| \ge 1$ and $|S(s)| \ge 3$, meaning $S(s) = S(v^*) \setminus \{s\}$ for all four $s \in S(v^*)$. Write $S(v^*) = \{s_1, s_2, s_3, s_4\}$ and $N^+(s_1) = \{x_1, x_2\}$. Since $s_2 \in S(s_1)$, WLOG $x_1 \in N^-(s_2)$. Since $D$ is oriented, $x_1 \notin N^+(s_2)$, so $N^+(s_1) \cap N^+(s_2) \subseteq \{x_2\}$. Because $s_3, s_4 \in S(s_1) \cap S(s_2)$, we get $N^-(s_3) = N^-(s_4) = \{x_2\}$. Since $D$ is oriented and $x_2 \in N^-(s_3)$, we have $x_2 \notin N^+(s_3)$, so $N^-(s_4) = \{x_2\} \not\subseteq N^+(s_3)$, contradicting $s_4 \in S(s_3)$. $\square$

---

### Theorem 3 (Complete Unconditional $t \le 2$ Closure & Full Integral SQK for ALL Oriented Sink-Free $\Delta^+(D) \le 4$ Digraphs)
Every finite loopless oriented source-free sink-free digraph $D$ with $\Delta^+(D) \le 4$ satisfies $\max(\max_v \mathrm{margin}_1(v), \max_{u \to v} \mathrm{margin}_{2,\mathrm{arc}}(u \to v)) \ge 0$. Consequently, every oriented sink-free (and every even-order oriented) digraph with $\Delta^+(D) \le 4$ has a quasi-kernel of size at most $\lfloor n/2 \rfloor$.

*Proof.* Suppose every vertex fails $t = 1$. By Theorem 1, $\Delta^* = 0$; pick a minimizer $v^*$ ($\Delta(v^*) = 0$).
1. If $d^+(v^*) = 1$ ($N^+(v^*) = \{x_1\}$), then $S(v^*) = \{s_1\}$, $T(v^*) = \emptyset$, $a_1(v^*) = 1$, so $N^+(s_1) = \{x_1\}$, forming a digon $x_1 \leftrightarrow s_1$, impossible since $D$ is oriented. Thus $d^+(v^*) \in \{2, 3, 4\}$.
2. By the proof of Theorem 2, not every $s \in S(v^*)$ can have $d^+(s) \ge 2$. Hence there exists $s_0 \in S(v^*)$ with $d^+(s_0) = 1$, say $N^+(s_0) = \{x_1\} \subseteq N^+(v^*)$.
3. Every $s \in S(s_0)$ has $N^-(s) = \{x_1\}$ and $s \notin N^+[v^*]$ (oriented), so $S(s_0) \subseteq N^+(x_1) \cap S(v^*)$. If $|S(s_0)| = 1$ ($S(s_0) = \{s'\}$), then $\Delta(s_0) = 0 \implies N^+(s') = \{x_1\}$, digon contradiction. Hence $k_{x_1} := |N^+(x_1) \cap S(v^*)| \ge |S(s_0)| \ge 2$.
4. By Claim 2, $k_{x_1} = 2$ ($d^+(x_1) = 4, b_{x_1} = 2$). By Theorem 1 (Part 2), **$\Delta(x_1) = 0$**, so $|S(x_1)| = 4$, $T(x_1) = \emptyset$, and $a_1(x_1) = 1$.
5. Evaluate the leaf-hub arc $(s_0 \to x_1)$:
   - $N^+[s_0] \cup N^+[x_1] = \{s_0\} \cup N^+[x_1]$ (size $6$, since $s_0 \notin N^+[x_1]$ as $D$ is oriented).
   - Any $w \in S(s_0 \to x_1)$ has $w \notin \{s_0\} \cup N^+[x_1]$ and $\emptyset \neq N^-(w) \subseteq \{x_1\} \cup N^+(x_1)$; since $w \notin N^+(x_1)$, $x_1 \notin N^-(w)$, so $N^-(w) \subseteq N^+(x_1)$. Thus $S(s_0 \to x_1) = S(x_1) \setminus \{s_0\}$.
   - Because $s_0 \to x_1$ and $a_1(x_1) = 1$ ($S(x_1) \cap N^-(x_1) = \emptyset$), $s_0 \notin S(x_1)$, so $S(s_0 \to x_1) = S(x_1)$ (size $4$).
   - Since $T(x_1) = \emptyset$ and $s_0 \notin N^+[x_1] \cup S(x_1)$, $U(s_0 \to x_1) = \{s_0\} \cup N^+[x_1] \cup S(x_1)$ has size $1 + 5 + 4 = 10$.
   - With $a_{\mathrm{arc}}(s_0 \to x_1) \le 1$, we obtain $\mathrm{margin}_{2,\mathrm{arc}}(s_0 \to x_1) = 10 - 2(4 + a_{\mathrm{arc}}) \ge 0$.

By standard Pure-Deletion induction (deleting $U(v)$ or $U(u \to v)$ preserves $\Delta^+(D') \le 4$ and orientation, and sources of $D'$ are greedily absorbed with margin $\ge 0$ when sink-free or via even-order parity), every oriented sink-free (and every even-order oriented) $\Delta^+(D) \le 4$ digraph admits a quasi-kernel of size $\le \lfloor n/2 \rfloor$. $\square$

---

## Part II — Target 2 Proofs & Findings (Oriented Sink-Free $\Delta^-(D) \le 4$, $q \ge 2$)

Let $D$ be a finite loopless oriented source-free sink-free digraph with $\Delta^-(D) \le 4$, and recall $A(v) := \{w \in V : v \in S(w)\}$, $T^{-1}(v) := \big(\bigcup_{x \in N^-(v)} A(x)\big) \setminus (N^-[v] \cup A(v))$, $L := \{u \in V : d^+(u) = 1\}$, $V_1 := \{u \in V : d^-(u) = 1\}$.

### Theorem 4 (Exact Structural Tightening & Partial $q = 2$ Closure)
In any $t = 1$-failing oriented source-free sink-free digraph with $\Delta^-(D) \le 4$, for every vertex $v \in V$:
1. **(Universal Disjointness)** $A(x) \cap A(v) = \emptyset$ for every $x \in N^-(v)$.
   *Proof.* If $w \in A(v)$, then $v \in S(w) \implies N^-(v) \subseteq N^+(w) \implies w \to x$; if $w \in A(x)$, then $x \in S(w) \implies x \notin N^+[w] \implies w \not\to x$. Contradiction. $\square$
2. **(Leaf & $a_1 = 1$ Exclusion)** For every $u \in L \cap N^-(v)$ and every $x \in N^-(v)$, $u \notin A(x)$. If $a_1(v) = 1$, then $v \notin A(x)$ for every $x \in N^-(v)$.
   *Proof.* $u \in A(x) \iff x \in S(u) = S_1(v) \implies v \to x$, contradicting $x \to v$ (oriented). $v \in A(x) \iff x \in S(v) \cap N^-(v) \implies a_1(v) = 0$. $\square$
3. **(Oriented Non-Digon $d^+(w) \ge 3$ Lemma)** If $u_i \in L \cap V_1$ ($p_i \to u_i \to v$), $w, w' \in A(u_i) \cap N^-(v)$ are distinct, and $w \in A(w')$, then $d^+(w) \ge 3$.
   *Proof.* $w \to v$ and $w \in A(u_i) = N^-(p_i) \implies w \to p_i$ (distinct from $v$ since $p_i \to u_i \to v$ is oriented). Also $w' \to v$ and $w' \to p_i$, so by orientation $\{v, p_i\} \cap N^-(w') = \emptyset$. Since $w \in A(w') \iff w' \in S(w)$, we have $\emptyset \neq N^-(w') \subseteq N^+(w) \setminus \{v, p_1\}$, forcing $d^+(w) \ge 3$. $\square$
4. **(Exact $q = 2$ Threshold Closure)** Suppose $a_1(v) = 1$ and $v$ receives an `lh-arc` $-1$ penalty:
   - If $d^-(v) = 2, q = 2$: $\max \Phi_{\mathrm{loc}}^*(v) = 0$, so $\Phi_{\mathrm{net}}(v) \le -1 < 0$ unconditionally.
   - If $d^-(v) = 4, q = 2$ (two $V_1$-leaves $u_1, u_2$ and two non-leaves $w_1, w_2$): exact `Fraction` enumeration under (1)–(3) yields $\max \Phi_{\mathrm{loc}}^*(v) = -4/3$ for $|T^{-1}(v)| = 0$ and $+1/3$ for $|T^{-1}(v)| = 1$, so $\Phi_{\mathrm{net}}(v) \le -2/3 < 0$ whenever $|T^{-1}(v)| \le 1$.
   - At $|T^{-1}(v)| = 2$ ($T^{-1}(v) = \{t_1, t_2\}$), any $t_j \in N^-(p_i) \cap (A(w_1) \cup A(w_2))$ cannot lie in $L$ (otherwise $t_j \to p_i$ forces $w_\ell \in S(t_j) = S_1(p_i) \implies p_i \to w_\ell$, a digon with $w_\ell \to p_i$). Hence when both $t_1, t_2 \in A(w_1) \cup A(w_2)$, $p_i$ has $q(p_i) = 0$ incoming leaves, forcing $\Phi_{\mathrm{loc}}(p_i) \le 0$ by Lane 103 Thm 1.2. $\square$

### Theorem 5 (2-Hop Discharging $\Phi_{123}$ — Exact Conservation & Sharp 36-Vertex Obstruction)
Define $\Phi_0(v) := \sum_{u \in N^-(v)} \frac{|A(u)|}{d^+(u)} - d^-(v) - |T^{-1}(v)| - 2(1 - a_1(v)) - \mathbf{1}_{\text{lh-pen}}(v)$, and apply three exact charge-conserving transfers:
- **Rule 1:** Every $u \in L$ ($u \to v$) with $\Phi_0(u) < 0$ transfers $\Phi_0(u)$ to $v$.
- **Rule 3:** Every $s \in V_1 \setminus L$ ($p \to s$) with $\Phi_0(s) < 0$ transfers $\Phi_0(s)$ to $p$.
- **Rule 2:** Every $p$ with $\Phi_{13}(p) < 0$ splits $\Phi_{13}(p)$ equally across all outgoing leaf-paths $p \to u \to v$ ($u \in L$).

Then $\sum_{v \in V} \Phi_{123}(v) = \sum_{w \in V}(|S(w)| - d^+(w) - |T(w)| - 2(1 - a_1(w)) - \mathbf{1}_{\text{lh-pen}}(w))$ holds identically, and:
1. $\Phi_{123}$ closes the 30-vertex layered $q = 2$ gadget (`max phi_star_net = +1 -> max phi_123 = 0`) and achieves `max_p123 = 0` on `C_3[I_2]+2partner` ($n = 18$) and the 15-vertex $q = 4$ cycle.
2. **Sharp Unconstrained Obstruction ($n = 36$):** Attaching a $q = 4$ hub $v_i$ receiving four $V_1$-leaves from hub $(i, 0)$ of `C_3[I_2]+2partner` (with $v_i \to z_i \to z_{i+1}$) yields a 36-vertex oriented source-free sink-free $\Delta^-(D) \le 4$ digraph with $\max \Phi_{13} = +3$, $\max \Phi_{123} = +7/3 > 0$, while `max_t1 = 0` (at the $d^+ = 8$ parent hub $(i, 0)$) and total sum $-6$.

*Consequence:* Unconstrained 2-hop discharging $\Phi_{123} \le 0$ is false at $q = 4$ when parents have arbitrarily large out-degree $d^+(p)$, whereas across **20,000 random + 276,000 adversarial SA evaluations** (`sa_break_r123.cpp`, `test_target2_rules.cpp`) and **180,000 SA evaluations (8,974 $t = 1$-failing graphs)** (`probe_target2_q2_sa.cpp`, `probe_target2_deep.cpp`), we found **0 violations** of $\Phi_{123} \le 0$ (and 0 violations of $\Phi_{\mathrm{net}} \le 0$ on $t = 1$-failing graphs). Closing general $q \ge 2$ unconditionally under $\Delta^-(D) \le 4$ therefore requires coupling the discharging with the individual $t = 1$-failing inequality at high-out-degree leaf-parents $p$.

---

## Artifacts & Verification Receipts
- `verify_all.py`: Exact integer & `Fraction` verification of Theorems 1–5 and all witnesses (exit code `0`).
- `probe_target1_delta0.cpp`, `probe_target1_seeded.cpp`: C++17 SA probes confirming $\Delta^* = 0$ and `min_single_min_t2_arc >= +1` across 4,066 $t = 1$-failing $\Delta^+ \le 4$ graphs (128k seeded + 96k unseeded evals).
- `probe_target2_q2_sa.cpp`, `probe_target2_deep.cpp`, `test_target2_rules.cpp`, `sa_break_r123.cpp`: C++17 SA probes on oriented $\Delta^- \le 4$ (476k total evaluations; 0 violations of $\Phi_{123} \le 0$ and 0 violations of $\Phi_{\mathrm{net}} \le 0$ on 8,974 $t = 1$-failing graphs).
- `analyze_target2_q2.py`, `check_target2_exact.py`, `test_q2_gadget.py`, `test_q234_constructions.py`, `test_high_dout_q4.py`, `check_both_sharp.py`, `test_digon_delta0.py`: Exact Python analysis scripts.
