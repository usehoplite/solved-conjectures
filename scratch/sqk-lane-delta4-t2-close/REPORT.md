# Lane 108 Report: Oriented Sink-Free $\Delta^-(D) \le 4$ ($\delta^- = \delta^+ = 1$) & Sink-Free $\Delta^+(D) \le 4$ under $t \le 2$ Pure-Deletion

All artifacts live under `scratch/sqk-lane-delta4-t2-close/` with zero tracked repository file modifications. Every theorem, exact `Fraction` discharging bound, and explicit witness is independently verified by `verify_all.py` (exit code `0`).

---

## Preliminaries & Exact Pure-Deletion Notation

For a finite loopless source-free digraph $D = (V, A)$ and nonempty seed $X \subseteq V$:
- $N^+[X] = X \cup N^+(X)$,
- $S(X) = \{s \in V \setminus N^+[X] : N^-(s) \subseteq N^+[X]\}$ (sources of $D - N^+[X]$),
- $T(X) = N^+(S(X)) \setminus (N^+[X] \cup S(X))$,
- $U(X) = N^+[X] \sqcup S(X) \sqcup T(X)$.
- **1-vertex ($t = 1$, $X = \{v\}$):** $a_1(v) = \mathbf{1}[v \notin N^+(S(v))]$,
  $$\mathrm{margin}_1(v) = |U(v)| - 2(|S(v)| + a_1(v)) = d^+(v) + |T(v)| - |S(v)| + 1 - 2a_1(v).$$
  Hence $\mathrm{margin}_1(v) \le -1 \iff |S(v)| - d^+(v) - |T(v)| - 2(1 - a_1(v)) \ge 0$.
- **2-IS ($X = \{u, v\}$ independent):** $a_{\mathrm{IS}}(X) = |X \setminus N^+(S(X))| \in \{0, 1, 2\}$, $\mathrm{margin}_{2,\mathrm{IS}}(X) = |U(X)| - 2(|S(X)| + a_{\mathrm{IS}}(X))$.
- **2-arc ($X = \{u, v\}$ with $u \to v$):** $a_{\mathrm{arc}}(u \to v) = \mathbf{1}[\{u, v\} \not\subseteq N^+(S(X))] \in \{0, 1\}$, $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = |U(X)| - 2(|S(X)| + a_{\mathrm{arc}}(u \to v))$.
- Write $V_1 = \{v \in V : d^-(v) = 1\}$, $S_1(v) = \{s \in V_1 : N^-(s) = \{v\}\}$, $L = \{u \in V : d^+(u) = 1\}$, and $A(u) = \{w \in V : u \in S(w)\}$.

---

## Target 1: Oriented Sink-Free $\Delta^-(D) \le 4$ ($\delta^- = \delta^+ = 1$)

### Theorem 1.1 (Oriented $L$ Independent-Set & $|S_1(v)| \ge 2$ Theorem — Arbitrary $\Delta^-$)
Let $D$ be any finite loopless oriented sink-free source-free digraph such that $\mathrm{margin}_1(w) \le -1$ for all $w \in V$. Then:
1. For every $u \in L$ with unique out-neighbor $v$, $S(u) = S_1(v)$ and $|S_1(v)| \ge 2$ (hence $d^+(v) \ge 2$).
2. $L$ is an **independent set** in $D$, and every $p \in N^-(u)$ ($u \in L$) satisfies $d^+(p) \ge 2$.
3. For every $u \in L$ ($u \to v$) and every $p \in N^-(v)$, $u \notin A(p)$.

**Proof.**
1. Since $N^+[u] = \{u, v\}$ and $d^+(u) = 1$, no vertex outside $\{u, v\}$ has $u$ as an in-neighbor, so $S(u) = \{s \in V \setminus \{u, v\} : N^-(s) = \{v\}\}$. Because $D$ is oriented and $u \to v$, $v \not\to u$, so $u \notin S_1(v)$ and $S(u) = S_1(v)$. Failing $t = 1$ at $u$ gives $|S_1(v)| \ge 1 + |T(u)| + 2(1 - a_1(u)) \ge 1$. If $|S_1(v)| = 1$, say $S_1(v) = \{s\}$, then $a_1(u) = 1$ ($s \not\to u$) and $T(u) = \emptyset$ ($N^+(s) \subseteq \{u, v, s\}$); since $D$ is loopless and oriented ($v \to s \implies s \not\to v$), $N^+(s) = \emptyset$, contradicting sink-freeness. Thus $|S_1(v)| \ge 2$.
2. If $u_1 \to u_2$ with $u_1, u_2 \in L$, then (1) gives $d^+(u_2) \ge |S_1(u_2)| \ge 2$, contradicting $u_2 \in L$. Thus $L$ is independent and every in-neighbor of $u \in L$ lies in $V \setminus L$.
3. If $u \in A(p)$ for some $p \in N^-(v)$, then $p \in S(u) = S_1(v)$, so $v \to p$, contradicting $p \to v$ in an oriented digraph. $\square$

### Theorem 1.2 (Complete Leaf-Hub Arc Upgrade — All Cases, Oriented)
Let $D$ be an oriented source-free digraph and let $u \in L$ with unique out-neighbor $v$. Then $S(u \to v) = S(v) \setminus \{u\}$, $U(u \to v) = \{u\} \cup U(v)$, and:
- **Case 1 ($u \notin U(v)$ and $a_1(v) = 1$):** $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = \mathrm{margin}_1(v) + 1$.
- **Case 2 ($u \in T(v)$):** $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = \mathrm{margin}_1(v)$.
- **Case 3 ($u \in S(v)$):** $a_1(v) = 0$ and $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = \mathrm{margin}_1(v) + 2(1 - a_{\mathrm{arc}}(u \to v)) \ge \mathrm{margin}_1(v)$.
- **Case 4 ($u \notin U(v)$ and $a_1(v) = 0$):** $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = \mathrm{margin}_1(v) - 1$.

**Proof.**
Since $N^+(u) = \{v\}$, $N^+[u \to v] = \{u\} \cup N^+[v]$, and no vertex $s \notin \{u\} \cup N^+[v]$ has $u \in N^-(s)$. Hence $S(u \to v) = S(v) \setminus \{u\}$. Because $N^+(u) = \{v\} \subseteq N^+[v]$, removing $u$ from $S(v)$ (when $u \in S(v)$) loses no vertex of $U(v)$, so $U(u \to v) = \{u\} \cup U(v)$ in all cases.
- If $u \notin U(v)$: $|U(u \to v)| = |U(v)| + 1$, $|S(u \to v)| = |S(v)|$, and $u \notin N^+(S(v)) \implies a_{\mathrm{arc}}(u \to v) = 1$, giving $\mathrm{margin}_1(v) + 1$ when $a_1(v) = 1$ and $\mathrm{margin}_1(v) - 1$ when $a_1(v) = 0$.
- If $u \in T(v)$: $U(u \to v) = U(v)$, $S(u \to v) = S(v)$, and $u \in N^+(S(v)) \implies a_{\mathrm{arc}}(u \to v) = a_1(v)$, giving $\mathrm{margin}_1(v)$.
- If $u \in S(v)$: $u \to v \implies v \in N^+(S(v)) \implies a_1(v) = 0$; $U(u \to v) = U(v)$ and $|S(u \to v)| = |S(v)| - 1$, so $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) - \mathrm{margin}_1(v) = 2 - 2 a_{\mathrm{arc}}(u \to v) \ge 0$. $\square$

### Theorem 1.3 (Exact $\Phi_{\mathrm{loc}}^*$ Conservation, Universal $V_1$ Surplus, Exact $q = 1$ Bounds, & $q = 2$ Local Obstruction)
For any finite loopless sink-free digraph $D$, define
$$\Phi_{\mathrm{loc}}^*(v) := \mathbf{1}[v \in V_1] + \sum_{p \in N^-(v)} \frac{|A(p)| - \mathbf{1}[p \in V_1]}{d^+(p)} - d^-(v) - |T^{-1}(v)|,$$
where $T^{-1}(v) = \big(\bigcup_{p \in N^-(v)} A(p)\big) \setminus (\{v\} \cup N^-(v))$. Then:
1. **Exact Conservation:** $\sum_{w \in V} \big(|S(w)| - d^+(w) - |T(w)|\big) = \sum_{v \in V} \Phi_{\mathrm{loc}}^*(v)$, with $a_1(v) = 0 \iff v \in \bigcup_{p \in N^-(v)} A(p)$.
2. **Universal $V_1$ Surplus (all $\Delta^-$ and $d^+(p) \ge 1$):** Every $v \in V_1$ (unique in-neighbor $p$) satisfies
   $$\Phi_{\mathrm{loc}}^*(v) - 2(1 - a_1(v)) = -|A(p)|\left(1 - \frac{1}{d^+(p)}\right) - \frac{\mathbf{1}[p \in V_1]}{d^+(p)} - (1 - a_1(v)) \le 0.$$
3. **Exact $q = 1$ Discharging Bounds (`Fraction`-verified in `verify_all.py`):** In an oriented $\Delta^-(D) \le 4$ digraph, for $v \notin V_1$ ($k = d^-(v) \in \{2, 3, 4\}$) with $q = 1$ incoming leaf $p_0 \in L \cap V_1$ and $k - 1$ in-neighbors of $d^+ \ge 2$ (enforcing Theorem 1.1(3) and the $d^+(p_j) = 2$ singleton-$N^-(p_i)$ constraint), $\max \Phi_{\mathrm{loc}}^*(v)$ equals $-1/2$ ($k = 2$), $+1/6$ ($k = 3$), and $+1$ ($k = 4$). Hence whenever `lh-arc` ($p_0 \to v$) forces $\mathrm{margin}_1(v) \le -2$ (giving an extra $-1$ at $v$), $\Phi_{\mathrm{loc}}^*(v) - 1 \le 0$ for all $k \in \{2, 3, 4\}$ (strictly negative for $k \le 3$).
4. **Sharp Obstruction to Purely Local $\Phi_{\mathrm{loc}}^*$ at $q \ge 2$:** For $k = 4, q = 2$ ($p_0, p_1 \in L \cap V_1$, $d^+(p_2) = d^+(p_3) = 2$, $p_2, p_3 \notin V_1$, all four sharing the same 4-element external set $A(p_i)$), $\Phi_{\mathrm{loc}}^*(v) = 3 + 3 + 2 + 2 - 4 - 4 = +2$ ($+1 > 0$ even after $-1$ from `lh-arc`). Thus closing general $q \ge 2$ requires a non-local (2-step or global in-degree budget) discharging rule beyond $\Phi_{\mathrm{loc}}^*$.

**Proof.**
1. For every $p \in N^-(v)$, $A(p) \cap A(v) = \emptyset$ (since $w \in A(v) \implies v \in S(w) \implies p \in N^+(w) \implies p \notin S(w)$). Thus $w \in T^{-1}(v) \iff v \in T(w)$, and $v \in \bigcup_{p \in N^-(v)} A(p) \iff v \in N^+(S(v)) \iff a_1(v) = 0$. Summing over $v \in V$ gives $\sum_{v \in V} \sum_{p \in N^-(v)} \frac{|A(p)| - \mathbf{1}[p \in V_1]}{d^+(p)} = \sum_{u \in V} (|A(u)| - \mathbf{1}[u \in V_1]) = \sum_{w \in V} |S(w)| - |V_1|$, so the $+|V_1|$ and $-|V_1|$ cancel identically.
2. For $v \in V_1$ with $N^-(v) = \{p\}$, since $p \notin A(p)$, $|T^{-1}(v)| = |A(p)| - (1 - a_1(v))$, yielding the exact formula.
3–4. Verified exhaustively with exact `Fraction` arithmetic in `verify_all.py` (Suite 1). $\square$

### Target 1 Finite Evidence
- **Adversarial SA (`probe_t1_delta4in_sa.cpp`):** 101,992 evaluations across $n = 12 \dots 30$ (attacking `max(t1, lh-arc)` and full `t <= 2` separately) found **0 counterexamples** (`min max(t1, lh-arc) = 0`, `min full_t2 = 0`).
- **Multi-layer super-hub / absorber families (`probe_discharging_configs.py`, `test_superhub_gadgets.py`):** 0 counterexamples across `CoreAbs` ($n = 21 \dots 72$), `2LvlAbs` ($n = 26 \dots 72$), and `F1` ($n = 24 \dots 90$). Explicit `lh-arc < 0` witnesses such as `CoreAbs(k=3, m=4)` ($n = 36$, `t1 = +1, lh = -4, t2_arc = +3`) demonstrate that `lh-arc` alone can be arbitrarily negative when `t1(u)` passes.

---

## Target 2: Sink-Free $\Delta^+(D) \le 4$ under $t \le 2$ Pure-Deletion (Oriented & Digons)

### Theorem 2.1 (Sharp Refutation of Clow $t = 1$ on $2 \le d^+(v) \le 4$ with Digons — $n = 18$)
For every $k \ge 3$, let $G_{6k}^{\mathrm{dig},2} = C_k[I_2] + 2\text{ digon-partner-leaves/v}$ have $2k$ core hubs $(i, a)$ ($i \in \mathbb{Z}_k, a \in \{0, 1\}$) with complete arcs $(i, a) \to (i+1, b)$ and two leaves $\ell_{i,a,0}, \ell_{i,a,1}$ per hub with arcs $(i, a) \to \ell_{i,a,t}$, $\ell_{i,a,t} \to (i, a)$ (digon), and $\ell_{i,a,t} \to (i, 1-a)$ (partner). Then $G_{6k}^{\mathrm{dig},2}$ is strongly connected, source-free, sink-free, satisfies $2 \le d^+(v) \le 4$ for every vertex $v$, and satisfies:
- $\mathrm{margin}_1(h) = -1$ for every hub $h$ and $\mathrm{margin}_1(\ell) = -2$ for every leaf $\ell$ (refuting Clow $t = 1$ at $n = 18$ even with $\delta^+(D) = 2$!),
- $\max \mathrm{margin}_{2,\mathrm{IS}} = 0$ and $\max \mathrm{margin}_{2,\mathrm{arc}} = +1$ (closed by $t = 2$).

(Verified exactly for $k = 3, 4, 5$ in `verify_all.py`, Suite 2.)

### Theorem 2.2 (Complete Local $\delta^+(D) = 1, c \le 1$ Closure for ALL Sink-Free $\Delta^+(D) \le 4$, Digons Allowed)
Let $D$ be any finite loopless source-free sink-free digraph (digons allowed) with $\Delta^+(D) \le 4$. Suppose $u \in V$ has $d^+(u) = 1$, say $N^+(u) = \{v\}$, and let $C := N^+(v) \setminus (S(u) \cup \{u\})$ with $c := |C|$. If $c \le 1$ (in particular, whenever $d^+(v) \le 2$, or $v \to u$ and $d^+(v) \le 3$), then
$$\max\Big(\mathrm{margin}_1(u),\ \mathrm{margin}_1(v),\ \mathrm{margin}_{2,\mathrm{arc}}(u \to v),\ \max_{w \in C} \mathrm{margin}_{2,\mathrm{arc}}(v \to w)\Big) \ge 0.$$

**Proof.**
Suppose for contradiction that all listed margins are $\le -1$. Let $m = |S(u)|$, $b = \mathbf{1}[v \to u] \in \{0, 1\}$, so $d := d^+(v) = m + b + c \le 4$.
1. From $\mathrm{margin}_1(u) = 2 + |T(u)| - m - 2 a_1(u) \le -1$, we have $|T(u)| \le m - 1 - 2(1 - a_1(u))$ and $m \ge 1$. Let $F_u = N^+(S(u)) \setminus N^+[v]$. If $b = 1$ or $a_1(u) = 1$, then $F_u \subseteq T(u)$, so $|F_u| \le m - 1$; if $b = 0$ and $a_1(u) = 0$, then $F_u \subseteq T(u) \cup \{u\}$, so $|F_u| \le (m - 3) + 1 = m - 2 \le m - 1$. Thus $|F_u| \le m - 1$ in all cases.
2. Since $N^+(u) = \{v\} \subseteq N^+[v]$, every $s \in S(v) \setminus F_u$ has an in-neighbor in $C$. From $\mathrm{margin}_1(v) \le -1$, $|S(v)| \ge d + |T(v)| + 2(1 - a_1(v)) + \epsilon$, where $\epsilon = \mathbf{1}[\mathrm{margin}_1(v) \le -2]$. Thus
   $$|S(v) \setminus F_u| \ge (b + c + 1) + |T(v)| + 2(1 - a_1(v)) + \epsilon.$$
   If $c = 0$, then $S(v) \setminus F_u = \emptyset$, giving $0 \ge b + 1 \ge 1$, contradiction.
3. Hence $c = 1$, say $C = \{w\}$. Let $A_w = N^+(w) \cap S(v)$ and $B_w = (N^+(w) \setminus N^+[v]) \setminus S(v)$, so $|A_w| + |B_w| \le d^+(w) \le 4$ and $S(v) \setminus F_u \subseteq A_w$. Therefore $|A_w| \ge (b + 2) + |T(v)| + 2(1 - a_1(v)) + \epsilon$, and $|S(v)| \le |F_u| + |A_w| \le (m - 1) + |A_w|$.
4. For the arc $(v \to w)$, $S(v \to w) = (S(v) \setminus A_w) \sqcup S_{\mathrm{new}}$, where $S_{\mathrm{new}} = S_{\mathrm{new}}^{(A)} \sqcup S_{\mathrm{new}}^{(B)}$ satisfies $S_{\mathrm{new}}^{(A)} \subseteq T(v)$ (since $A_w \subseteq S(v)$) and $|S_{\mathrm{new}}^{(B)}| \le \sum_{y \in B_w} d^+(y) \le 4 |B_w|$. Using $a_{\mathrm{arc}}(v \to w) \le 1$:
   $$\mathrm{margin}_{2,\mathrm{arc}}(v \to w) \ge (1 + d) + 2|A_w| + |B_w| - |S(v)| - (|T(v)| + 4|B_w|) - 2 \ge b + 1 + (|A_w| - |T(v)|) - 3|B_w|.$$
   - If $b = 1$: $|A_w| - |T(v)| \ge 3$ and $|B_w| \le 4 - |A_w| \le 1$, giving $\ge 1 + 1 + 3 - 3 = +2$.
   - If $b = 0, a_1(v) = 0$: $|A_w| - |T(v)| \ge 4$ and $|B_w| = 0$, giving $\ge 0 + 1 + 4 = +5$.
   - If $b = 0, a_1(v) = 1, u \notin U(v)$: $\mathrm{margin}_{2,\mathrm{arc}}(u \to v) = \mathrm{margin}_1(v) + 1 \le -1 \implies \epsilon = 1$, so $|A_w| - |T(v)| \ge 3$ and $|B_w| \le 1$, giving $\ge 0 + 1 + 3 - 3 = +1$.
   - If $b = 0, a_1(v) = 1, u \in U(v)$: since $b = 0$ ($u \notin N^+[v]$) and $a_1(v) = 1$ ($u \notin S(v)$, else $u \to v \implies a_1(v) = 0$), we have $u \in T(v)$, so $|T(v)| \ge 1$, hence $|A_w| \ge 2 + |T(v)| \ge 3$ and $|B_w| \le 1$, giving $\ge 0 + 1 + 2 - 3 = 0$.
   All cases contradict $\mathrm{margin}_{2,\mathrm{arc}}(v \to w) \le -1$. $\square$

- **Sharp Obstruction at $c = 2$:** `verify_all.py` (Suite 3) verifies an explicit **25-vertex** sink-free $\Delta^+(D) \le 4$ digon digraph with $d^+(u) = 1$ ($u \leftrightarrow v$, $c = 2$) where `t1(u) = t1(v) = t2_arc(u -> v) = -1` and `t2_arc(v -> w) = -1` for every $w \in N^+(v)$ (while global $t = 1$ passes at vertex $7$ with margin $0$).

### Theorem 2.3 (Full-Fan-In Drop Lemma & 2-Step $k_x \le 2$ Structural Theorem for ALL Sink-Free $\Delta^+(D) \le 4$, Digons Allowed)
Let $D$ be any finite loopless source-free sink-free digraph (digons allowed) with $\Delta^+(D) \le 4$ such that $\mathrm{margin}_1(v) \le -1$ for all $v \in V$. Set $\Delta(v) := |S(v)| - d^+(v) \ge 0$, $\Delta^* := \min_{v \in V} \Delta(v)$, and let $v^* \in \arg\min_v \Delta(v)$. Then for every $x \in N^+(v^*)$, writing $k_x := |N^+(x) \cap S(v^*)|$ and $b_x := |N^+(x) \setminus S(v^*)| = d^+(x) - k_x$:
1. **Full-Fan-In Drop:** For any $u \in V$ failing $t = 1$ and any $x \in N^+(u)$, $|\{y \in S(x) : N^-(y) \subseteq N^+(x) \cap S(u)\}| \le |T(u)| + (1 - a_1(u)) \le \Delta(u)$. In particular, if $N^+(x) \subseteq S(u)$, then $|S(x)| \le \Delta(u)$.
2. **$k_x \le 2$ Bound:** $k_x \le 2$ for every $x \in N^+(v^*)$, and if $k_x = 2$ then $d^+(x) = 4$ and $b_x = 2$.
3. **Consequences:** $|S(v^*)| \le 2 d^+(v^*) \le 8$, $\Delta^* \le d^+(v^*) \le 4$, and for $\Delta^+(D) \le 3$ we recover $\Delta^* = 0$ immediately (since $d^+(x) \le 3 \implies k_x \le 1$).
4. **$\Delta^* = 0$ 2-Arc Lower Bound:** Whenever $\Delta^* = 0$, $T(v^*) = \emptyset$, $a_1(v^*) = 1$, and for any $w \in N^+(v^*)$, $\mathrm{margin}_{2,\mathrm{arc}}(v^* \to w) \ge 2 k_w + b_w - |S_{\mathrm{new}}^{(B)}| - 1$.

**Proof.**
1. Let $A = N^+(x) \cap S(u)$. If $y \in S(x)$ has $\emptyset \neq N^-(y) \subseteq A \subseteq S(u)$, then $y \notin N^+(u)$ (since $u \in N^-(y)$ would force $u \in A \subseteq S(u)$, impossible) and $y \notin S(u)$ (since $N^-(y) \subseteq N^+(u)$ is disjoint from $A \subseteq S(u)$). Thus $y \in T(u)$ or ($y = u$ and $a_1(u) = 0$). Since $u$ fails $t = 1$, $|T(u)| + 2(1 - a_1(u)) \le \Delta(u)$, so $|T(u)| + (1 - a_1(u)) \le \Delta(u)$.
2. Suppose $x \in N^+(v^*)$ has $k_x \ge 1$.
   - If $b_x = 0$: then $N^+(x) \subseteq S(v^*)$, so (1) gives $|S(x)| \le \Delta^* < d^+(x) + \Delta^* \le |S(x)|$, contradiction. Thus $b_x \ge 1$, hence $k_x \le 3$.
   - If $k_x = 3$ (forcing $b_x = 1$, $d^+(x) = 4$, $N^+(x) \setminus S(v^*) = \{z\}$): by (1), $4 + \Delta(x) = |S(x)| \le \Delta^* + |N^+(z) \cap S(x)| \le \Delta^* + d^+(z) \le \Delta^* + 4$. Since $\Delta(x) \ge \Delta^*$, equality holds throughout: $\Delta(x) = \Delta^*$ and $N^+(z) \subseteq S(x)$ ($d^+(z) = 4$). Applying (1) to $(x, z)$ gives $|S(z)| \le \Delta(x) = \Delta^* < 4 + \Delta^* \le |S(z)|$, contradiction. Thus $k_x \le 2$ for every $x \in N^+(v^*)$ and every minimizer $v^*$.
   - If $k_x = 2$ and $b_x = 1$ ($d^+(x) = 3$, $N^+(x) \setminus S(v^*) = \{z\}$): by (1), $3 + \Delta(x) = |S(x)| \le \Delta^* + |N^+(z) \cap S(x)| \le \Delta^* + 4$. If $\Delta(x) = \Delta^*$, then $x$ is itself a minimizer, so $|N^+(z) \cap S(x)| \le 2$, giving $3 + \Delta^* \le 2 + \Delta^*$, contradiction. If $\Delta(x) \ge \Delta^* + 1$, then $4 + \Delta^* \le 3 + \Delta(x) \le \Delta^* + |N^+(z) \cap S(x)| \le \Delta^* + 4$, forcing $\Delta(x) = \Delta^* + 1$ and $N^+(z) \subseteq S(x)$ ($d^+(z) = 4$); then (1) at $(x, z)$ gives $|S(z)| \le \Delta(x) = \Delta^* + 1 < 4 + \Delta^* \le |S(z)|$, contradiction. Thus $k_x = 2 \implies b_x = 2$ and $d^+(x) = 4$.
3–4. Direct from $\sum_{x \in N^+(v^*)} k_x \ge |S(v^*)| = d^+(v^*) + \Delta^*$ and Step 4 of Theorem 2.2 with $|S(v^*)| = d^+(v^*)$ and $T(v^*) = \emptyset$. $\square$

### Target 2 Finite Evidence
| Search / Family | Digons? | Size $n$ | Evaluations | Observed Minimum / Maximum |
|---|---:|---:|---:|---|
| General SA (`probe_t2_delta4out_sa.cpp`) | Both | 9–30 | 53,393 | `min BEST(t<=2) = +1` (0 CEs) |
| Seeded SA (`probe_t2_delta_star_and_deep_sa.cpp`) | Yes | 18–42 | 17,130 | `min max(t1, t2_arc) = +1` (0 CEs) |
| Oriented $2 \le d^+ \le 4$ $t=1$ SA (`probe_t2_delta4out_local_and_deep.cpp` + `probe_t2_dstar_and_ori24.cpp`) | No | 10–30 | 100,302 | `min t1 = +1` (0 CEs; `Ck[I3]+1lf` achieves `t1 = 0`) |
| Digon $2 \le d^+ \le 4$ $t=1$ structured (`probe_t2_hypotheses.cpp`) | Yes | 18–30 | — | **Refuted:** `C_k[I_2]+2dig-partner` (`t1 = -1`, `t2_arc = +1`) |
| Maximize $\Delta^*$ SA (`probe_t2_delta_star_and_deep_sa.cpp` + `probe_t2_dstar_and_ori24.cpp`) | Yes | 9–30 | 123,827 | `max Delta* = 0` (0 graphs with $\Delta^* \ge 1$) |
| Local $d^+(u)=1$ SA (`probe_t2_delta4out_local_and_deep.cpp` + `probe_t2_hypotheses.cpp`) | Both | 8–21 | 304,457 | `min local = 0` (yet 25v structured $c=2$ breaks purely local) |

---

## Remaining Open Cores
1. **Target 1 ($\Delta^-(D) \le 4$):** Oriented sink-free $\Delta^-(D) \le 4$ with $\delta^- = \delta^+ = 1$ and vertices having $q \ge 2$ incoming $d^+ = 1$ leaves (0 CEs across 101,992 SA evals and all multi-layer super-hub/absorber families; requires a non-local 2-step or global in-degree-budget discharging rule).
2. **Target 2 ($\Delta^+(D) \le 4$):** Proving $\Delta^* = 0$ unconditionally at $\Delta^+ \le 4$ (0 exceptions in 123,827 SA evals) and closing $k_w = 2, b_w = 2$ at $\Delta^* = 0$ (plus oriented $2 \le d^+ \le 4$ under $t = 1$, 0 CEs in 100,302 SA evals).
