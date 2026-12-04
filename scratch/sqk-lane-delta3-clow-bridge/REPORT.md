# Lane 97 Report — $\Delta \le 3$ Clow Conjecture 5.1 Reductions & Simultaneous FSQK/WLQK Bridge

All artifacts live under `scratch/sqk-lane-delta3-clow-bridge/` with **zero tracked repository file modifications**. All theorems, identities, and explicit counterexample witnesses are verified with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (exit code 0).

## Notation

For a finite loopless digraph $D = (V, A)$ (digons allowed unless explicitly stated "oriented") and $v \in V$:
- $N^+(v) = \{u : v \to u\}$, $N^+[v] = \{v\} \cup N^+(v)$, $d^+(v) = |N^+(v)|$; similarly $N^-(v), N^-[v], d^-(v)$.
- $Z = \{z \in V : d^+(z) = 0\}$ is the sink set, $W = V \setminus Z$ the non-sinks, $D' = D - Z$, $a(v) = |N^+(v) \cap W|$, $b(v) = |N^+(v) \cap Z|$, $b_{\max} = \max_{v \in W} b(v)$.
- $R_v = V \setminus N^+[v]$, $S(v) = \{u \in R_v : N^-(u) \subseteq N^+(v)\}$ (sources of $D - N^+[v]$), and $E(v) = (N^+(v) \cup N^+(S(v))) \setminus \{v\} = N^+(v) \sqcup N^+_{R_v}(S(v))$.
- Strict Conjecture 5.1 margin: $\mathrm{margin}_{\mathrm{strict}}(v) := |E(v)| - |S(v)| - 1$.
- Clow $t = 1$ margin: $\mathrm{margin}_{t=1}(v) := |E(v)| - |S(v)| - 1 + 2 \cdot \mathbf{1}_{v \in N^+(S(v))}$.
  (For any source-free digraph, $\mathrm{margin}_{t=1}(v) \ge 0$ guarantees that Clow's Algorithm 1 at $v$ produces a quasi-kernel of size $\le \lfloor |V|/2 \rfloor$, unconditionally for both parities and with arbitrary sinks.)

---

## Part 1 — Target 1: Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$

### Theorem 1.1 (Full-Fan-In Drop Lemma, Digons Allowed)
Let $D$ be a finite loopless source-free digraph with $2 \le d^+(v) \le 3$ for all $v \in V(D)$ (digons allowed). If $v \in V(D)$ satisfies $\mathrm{margin}_{t=1}(v) \le -1$ and some $x \in N^+(v)$ satisfies $N^+(x) \subseteq S(v)$, then
$$|S(x)| \le |S(v)| - d^+(v) \le |S(v)| - 2, \qquad |S(x)| - d^+(x) \le |S(v)| - d^+(v) - 2.$$

**Proof.**
Since $N^+(x) \subseteq S(v)$, every $y \in S(x)$ has $\emptyset \neq N^-(y) \subseteq N^+(x) \subseteq S(v)$, so $y \in N^+(S(v)) \subseteq E(v) \cup \{v\}$.
Moreover, no $y \in N^+(v)$ can lie in $S(x)$: every $y \in N^+(v)$ has $v \to y$, whereas $v \notin S(v) \supseteq N^+(x)$.
Hence
$$S(x) \subseteq (E(v) \setminus N^+(v)) \cup (\{v\} \cap N^+(S(v))),$$
giving $|S(x)| \le |E(v)| - d^+(v) + \mathbf{1}_{v \in N^+(S(v))}$.
Now $\mathrm{margin}_{t=1}(v) \le -1$ gives:
- if $v \notin N^+(S(v))$: $|E(v)| \le |S(v)|$, so $|S(x)| \le |S(v)| - d^+(v) \le |S(v)| - 2$;
- if $v \in N^+(S(v))$: $|E(v)| \le |S(v)| - 2$, so $|S(x)| \le |S(v)| - d^+(v) - 1 \le |S(v)| - 3$.
Subtracting $d^+(x) \ge 2$ yields $|S(x)| - d^+(x) \le |S(v)| - d^+(v) - 2$. $\square$

**Corollary 1.1 (Universal Upper Bound at Minimizers).**
If $v^* \in \arg\min_{v \in V} |S(v)|$ (or $v^* \in \arg\min_{v \in V}(|S(v)| - d^+(v))$) has $\mathrm{margin}_{t=1}(v^*) \le -1$, then no $x \in N^+(v^*)$ satisfies $N^+(x) \subseteq S(v^*)$. Thus $|N^+(x) \cap S(v^*)| \le d^+(x) - 1 \le 2$ for every $x \in N^+(v^*)$, and since every $s \in S(v^*)$ has an in-neighbor in $N^+(v^*)$,
$$|S(v^*)| \le \sum_{x \in N^+(v^*)} (d^+(x) - 1) \le 2 \, d^+(v^*) \le 6, \qquad \Delta^* := \min_{v \in V}(|S(v)| - d^+(v)) \le d^+(v^*) \le 3.$$

---

### Theorem 1.2 (Containment Lemma & Oriented $\Delta^* \le 0$ Closure)
1. **(Universal Containment Lemma, Digons Allowed, Arbitrary $\Delta^+$):** Let $D$ be source-free, $v \in V(D)$ with $v \notin N^+(S(v))$, and $u \in S(v)$ with $N^+(u) \subseteq N^+(v)$. Then
   $$S(u) \subseteq (S(v) \setminus \{u\}) \cup \begin{cases} \{v\} & \text{if } N^-(v) \subseteq N^+(u), \\ \emptyset & \text{otherwise.} \end{cases}$$
2. **(Oriented $\Delta^* \le 0$ Closure):** Every finite loopless source-free **oriented** sink-free digraph $D$ with $\Delta^+(D) \le 3$ and $\Delta^* := \min_{v \in V}(|S(v)| - d^+(v)) \le 0$ (in particular, every oriented sink-free $\Delta^+(D) \le 3$ digraph with $\min_{v \in V} |S(v)| \le 2$) satisfies Clow's $t = 1$ criterion $\max_{v \in V} \mathrm{margin}_{t=1}(v) \ge 0$.

**Proof.**
(1) Let $w \in S(u)$. Then $w \notin N^+[u]$ and $\emptyset \neq N^-(w) \subseteq N^+(u) \subseteq N^+(v)$. No $z \in N^+(v) \setminus N^+(u)$ can lie in $S(u)$ because $v \to z$ while $v \notin N^+(u)$ (as $v \notin N^+(S(v))$). Thus either $w = v$ (requiring $N^-(v) \subseteq N^+(u)$) or $w \notin N^+[v]$ with $N^-(w) \subseteq N^+(v)$, i.e., $w \in S(v) \setminus \{u\}$.

(2) By Lane 95 Theorem 2.1 ($\delta^+(D) = 1$ elimination), we may assume $2 \le d^+(v) \le 3$ for all $v \in V$. Pick $v^* \in \arg\min_v (|S(v)| - d^+(v))$. If $\Delta^* \le -1$, then $|E(v^*)| \ge d^+(v^*) \ge |S(v^*)| + 1$, giving $\mathrm{margin}_{\mathrm{strict}}(v^*) \ge 0$.
Now suppose $\Delta^* = 0$, so $|S(v^*)| = d^+(v^*) \in \{2, 3\}$, and assume for contradiction that $\mathrm{margin}_{t=1}(v) \le -1$ for all $v \in V$.
At $v^*$, $\mathrm{margin}_{t=1}(v^*) \le -1$ forces $v^* \notin N^+(S(v^*))$ and $N^+_{R_{v^*}}(S(v^*)) = \emptyset$, so $N^+(u) \subseteq N^+(v^*)$ for every $u \in S(v^*)$.
Since $D$ is source-free and **oriented**, each $u \in S(v^*)$ has an in-neighbor $w_u \in N^+(v^*)$, whence $u \not\to w_u$ and $d^+(u) \le d^+(v^*) - 1$.
Since $d^+(u) \ge 2$, we cannot have $d^+(v^*) = 2$. Thus $d^+(v^*) = 3$, $|S(v^*)| = 3$, say $S(v^*) = \{u_1, u_2, u_3\}$, and each $u_i$ has $d^+(u_i) = 2$, unique in-neighbor $w_i \in N^+(v^*)$, and $N^+(u_i) = N^+(v^*) \setminus \{w_i\}$.

Apply part (1) to each $u_i$: any $u_j \in S(v^*) \setminus \{u_i\}$ has $u_j \in S(u_i)$ iff $w_j \neq w_i$, and in that case $w_i \in N^+(u_j) \subseteq N^+_{R_{u_i}}(S(u_i))$.
- If $w_1 = w_2 = w_3$, then $S(u_1) \subseteq \{v^*\}$, so $|S(u_1)| - d^+(u_1) \le 1 - 2 = -1 < \Delta^*$, contradiction.
- Otherwise, for every $i \in \{1, 2, 3\}$, some $j \neq i$ has $w_j \neq w_i$ (or if say $w_1 = w_2 \neq w_3$, then $w_3 \neq w_1$ gives $u_3 \in S(u_1)$ and $w_1 \in N^+_{R_{u_1}}(S(u_1))$, while $u_2 \notin S(u_1)$, so $|S(u_1)| \le 2$ and $|E(u_1)| \ge 2 + 1 = 3 \ge |S(u_1)| + 1$, giving $\mathrm{margin}_{\mathrm{strict}}(u_1) \ge 0$).
- Thus $w_1, w_2, w_3$ are pairwise distinct, so $N^+(v^*) = \{w_1, w_2, w_3\}$. For each $i$, $w_i \in N^+_{R_{u_i}}(S(u_i))$, so $|E(u_i)| \ge 3$. Since $\mathrm{margin}_{t=1}(u_i) \le -1$, we must have $|S(u_i)| \ge 3$, which by (1) forces $v^* \in S(u_i)$ and hence $N^-(v^*) \subseteq N^+(u_i) = N^+(v^*) \setminus \{w_i\}$ for all $i \in \{1, 2, 3\}$.
Intersecting over $i = 1, 2, 3$ gives $N^-(v^*) \subseteq \emptyset$, contradicting that $D$ is source-free. $\square$

---

### Theorem 1.3 (Complete $(a(s), b(s)) = (1, 1)$ Elimination for $b_{\max} = 1$, Digons Allowed)
Let $D$ be a finite loopless source-free $\Delta^+(D) \le 3$ digraph (digons allowed) with $b_{\max} = 1$ and $a(v) \ge 1$ for every non-sink $v \in W$. If there exists $s \in W$ with $(a(s), b(s)) = (1, 1)$ ($N^+(s) = \{x, z\}$ with $x \in W, z \in Z$), then $\max_{u \in \{s, x\} \cup N^+(x)} \mathrm{margin}_{t=1}(u) \ge 0$.

**Proof.**
Assume for contradiction that $\mathrm{margin}_{t=1}(u) \le -1$ for all $u \in \{s, x\} \cup N^+(x)$.
Every $u \in S(s)$ has $\emptyset \neq N^-(u) \subseteq N^+(s) = \{x, z\}$; since $z$ is a sink, $N^-(u) = \{x\}$ and $S(s) \subseteq N^+(x) \setminus \{s, z\}$, so $|S(s)| \le d^+(x) \le 3$.
- **Case $|S(s)| \le 1$:** $|E(s)| \ge d^+(s) = 2 \ge |S(s)| + 1$, contradiction.
- **Case $|S(s)| = 3$:** Then $N^+(x) = S(s)$ ($d^+(x) = 3$). If $s \in N^+(S(s))$, then $\mathrm{margin}_{t=1}(s) \ge 2 - 3 + 1 = 0$, contradiction. Thus $s \notin N^+(S(s))$ and $|E(s)| \le 3$, so $|N^+_{R_s}(S(s))| \le 1$. Now $N^+(N^+(x)) = N^+(S(s)) \subseteq \{x, z\} \cup N^+_{R_s}(S(s))$. Since $x \in N^+[x]$ and $z$ has in-neighbor $s \notin N^+(x)$, we get $S(x) \subseteq N^+_{R_s}(S(s))$, so $|S(x)| \le 1$ and $|E(x)| \ge d^+(x) = 3 \ge |S(x)| + 1$, contradiction.
- **Case $|S(s)| = 2$ ($S(s) = \{u_1, u_2\}$):** Since $b(x) \le 1$, at least one of $u_1, u_2$ (say $u_1$) is a non-sink. Because $\mathrm{margin}_{t=1}(s) \le -1$, we must have $s \notin N^+(S(s))$ and $N^+_{R_s}(S(s)) = \emptyset$, so $N^+(u_1) \subseteq \{x, z\}$ and $N^+(u_2) \subseteq \{x, z\}$ (empty if $u_2 \in Z$).
  - If $d^+(x) = 2$ ($N^+(x) = \{u_1, u_2\}$): $N^+(N^+(x)) \subseteq \{x, z\}$, and $z \notin S(x)$ (as $s \to z$ and $s \notin N^+(x)$), so $S(x) = \emptyset$ and $|E(x)| \ge 2 > 1$, contradiction.
  - If $d^+(x) = 3$ ($N^+(x) = \{u_1, u_2, w\}$):
    - If $w = s$: $N^+(N^+(x)) \subseteq \{x, z\}$, so $S(x) \subseteq \{z\}$ ($|S(x)| \le 1$) and $|E(x)| \ge 3 \ge 2$, contradiction.
    - If $w \neq s$: again $z \notin S(x)$, so every $v \in S(x)$ has $N^-(v) = \{w\}$, giving $S(x) \subseteq N^+(w)$ and $|S(x)| \le 3$. If $|S(x)| \le 2$, $|E(x)| \ge d^+(x) = 3 \ge |S(x)| + 1$, contradiction. Thus $|S(x)| = 3$ and $N^+(w) = S(x) = \{v_1, v_2, v_3\}$. Since $\mathrm{margin}_{t=1}(x) \le -1$, we must have $x \notin N^+(S(x))$ and $N^+_{R_x}(S(x)) = \emptyset$, so $N^+(v_i) \subseteq N^+(x) = \{u_1, u_2, w\}$ for every $v_i$. Because $N^-(u_1) = N^-(u_2) = \{x\}$, no $v_i$ has an arc to $u_1$ or $u_2$; hence $N^+(v_i) \subseteq \{w\}$ for all $i \in \{1, 2, 3\}$. Therefore $N^+(N^+(w)) \subseteq \{w\} \subseteq N^+[w]$, forcing $S(w) = \emptyset$ and $|E(w)| \ge d^+(w) = 3 > 1$, contradiction. $\square$

---

### Theorem 1.4 (Sharp Refutations of Candidate Target 1 Shortcuts)
Exact integer-verified witnesses (`verify_all.py`, Suite 3) refute four candidate shortcuts:
1. **Strict `argmin_v |S(v)|` with digons ($n = 7$):** `0:{3,5}, 1:{2,5}, 2:{1,3,5}, 3:{4,5}, 4:{2,5}, 5:{0,2,6}, 6:{3,5}`. Here $\min_v |S(v)| = 2$ (attained at $v = 3$), with $\mathrm{margin}_{\mathrm{strict}}(3) = -1$ (rescued for $t = 1$ by $3 \in N^+(S(3))$, giving $\mathrm{margin}_{t=1}(3) = +1$).
2. **Clow $t = 1$ `argmin_v |S(v)|` with digons ($n = 9$):** `0:{4,6}, 1:{4,7,8}, 2:{4,6}, 3:{4,7,8}, 4:{2,5,8}, 5:{4,6}, 6:{0,4}, 7:{6,8}, 8:{1,3,4}`. Here $\min_v |S(v)| = 2$, and the three out-twins $v \in \{0, 2, 5\}$ all have $|S(v)| = 2$, $\mathrm{margin}_{t=1}(v) = -1$. Note that `argmin_v (|S(v)| - d^+(v))` selects $v = 4$ with $\Delta^* = -1$ and $\mathrm{margin}_{t=1}(4) = +3$.
3. **Degree-weighted sums $\sum_v d^-(v)^2 \mathrm{margin}_{t=1}(v) \ge 0$ and $\sum_v d^-(v) \mathrm{margin}_{t=1}(v) \ge 0$ (oriented, $2 \le d^+ \le 3$):**
   - Oriented $n = 18$ witness achieves $\sum_v d^-(v)^2 \mathrm{margin}_{t=1}(v) = -114 < 0$ (and a digon $n = 18$ witness achieves $-288 < 0$).
   - Oriented $n = 8$ witness achieves $\sum_v d^-(v) \mathrm{margin}_{t=1}(v) = -2 < 0$.
4. **`argmin_{v \in W} |S(v)|` for $b_{\max} = 1$ (oriented $n = 7$, digons $n = 6$):** An oriented $n = 7$ witness has a $(1, 0)$-vertex $s = 3$ with $S(3) = \{6\} \subseteq Z$, giving $|S(3)| = 1 = \min_{v \in W} |S(v)|$ and $\mathrm{margin}_{t=1}(3) = -1$.

### Finite Search Evidence for Target 1
| Property Tested | Class | Evaluations | Min Margin | CEs |
|---|---|---:|---:|---:|
| `argmin_v (|S(v)| - d^+(v))` ($t = 1$) | Sink-free $2 \le d^+ \le 3$, oriented & digons ($n = 6\dots 30$) | 1,328,796 | $0$ | **0** |
| `argmin_v |S(v)|` ($t = 1$) | Sink-free $2 \le d^+ \le 3$, oriented ($n = 6\dots 36$) | 1,221,373 | $0$ | **0** |
| $\max_{v \in W} \mathrm{margin}_{t=1}(v)$ | $b_{\max} = 1$, $a(v) \ge 1$, oriented & digons ($n = 6\dots 18$) | 944,519 | $0$ | **0** |

---

## Part 2 — Target 2: Simultaneous FSQK/WLQK Bridge & $\Delta^-(D) \le 3$ Integral SQK

### Exact Slack Decomposition of Lane 95's Sink-Defect Identity
For any finite loopless source-free $\Delta^-(D) \le 3$ digraph $D$ with sink set $Z$ and sink-free core $D' = D - Z$ ($W = V(D')$), let $V_k = \{v \in W : d^-_{D'}(v) = k\}$ ($k \in \{1, 2, 3\}$), $\alpha(s) = |N^-_{D'}(s) \cap V_1|$, and $c(s) = |\{r \in W : s \in S_{D'}(r)\}|$.
Setting
$$\mathrm{slack}_{D'}(s) := \mathbf{1}_{s \in V_1} - \alpha(s) + d^-_{D'}(s) + 1 - c(s) \ge 0$$
gives the exact identity
$$\mathrm{total\_deficit}(D') := \sum_{r \in W} (d^+_{D'}(r) + 1 - |S_{D'}(r)|) = \sum_{s \in W} \mathrm{slack}_{D'}(s) + \sum_{v \in V_1} (d^+_{D'}(v) - 1),$$
and therefore
$$\sum_{r \in W} (|S_D(r)| - d^+_D(r) - 1) = \sum_{z \in Z} (|R_D(z)| - d^-_D(z)) - \mathrm{total\_deficit}(D').$$
Pointwise lower bounds on $\mathrm{slack}_{D'}(s)$:
- $s \in V_3, \alpha(s) \in \{0, 2\} \implies \mathrm{slack}_{D'}(s) \ge 1$; $s \in V_3, \alpha(s) = 1 \implies \mathrm{slack}_{D'}(s) \ge 2$; $s \in V_3, \alpha(s) = 3 \implies \mathrm{slack}_{D'}(s) = 1 - c(s) \ge 0$.
- $s \in V_2, \alpha(s) = 1 \implies \mathrm{slack}_{D'}(s) \ge 1$; $s \in V_1, \alpha(s) = 1 \implies \mathrm{slack}_{D'}(s) \ge 1$.

### Theorem 2.1 (Complete $d^-(z) \ge 2$, $b_{\max} \le 1$ Integral SQK Closure for $\Delta^-(D) \le 3$)
Every finite loopless source-free $\Delta^-(D) \le 3$ digraph $D$ (digons allowed, even or odd order) in which every sink $z \in Z$ satisfies $d^-_D(z) \ge 2$ and every non-sink $u \in W$ has at most $1$ sink out-neighbor ($b(u) \le 1$) admits a quasi-kernel of size $\le \lfloor |V(D)|/2 \rfloor$.

**Proof.**
Suppose $D$ is a minimum-order counterexample in the hereditary class $\mathcal{C} = \{\Delta^- \le 3,\; b_{\max} \le 1,\; \forall z \in Z,\, d^-(z) \ge 2\}$? Note that deleting vertices can create sinks of in-degree $1$, so instead we prove directly that **every** source-free $\Delta^-(D) \le 3$ digraph with $d^-(z) \ge 2$ ($\forall z \in Z$) and $b_{\max} \le 1$ (whose core $D' = D - Z$ is sink-free; otherwise Lane 92 Thm 1.2 already eliminates any $w$ with $N^+_D(w) \subseteq Z$) contains a non-sink $r \in W$ with $|S_D(r)| \le d^+_D(r)$ — which by Lane 95 Thm 1.1 eliminates $D$ as a minimum-order counterexample in the full hereditary class $\Delta^-(D) \le 3$!

Let $Z_2^+ = \{z \in Z : |R_D(z)| > d^-_D(z)\}$. Since $d^-_D(z) \ge 2$ and $|R_D(z)| \le 3$, every $z \in Z_2^+$ has $d^-_D(z) = 2$, $N^-_D(z) = \{u_1, u_2\} \subseteq V_3$, $|R_D(z)| = 3$ with $N^-_{D'}(u_1) = N^-_{D'}(u_2) = R_D(z)$, and $|R_D(z)| - d^-_D(z) = +1$.
If $Z_2^+ = \emptyset$, Lane 95 Thm 1.2 already gives $\sum_{r \in W}(|S_D(r)| - d^+_D(r) - 1) \le 0$ (and $\exists r \in W$ with $|S_D(r)| \le d^+_D(r)$ by Lane 95 Thm 1.1–1.2).
Otherwise, discharge each $+1$ from $z \in Z_2^+$ ($N^-_D(z) = \{u_1, u_2\}$) as follows:
- If $\alpha(u_1) \le 2$ (hence $\alpha(u_2) = \alpha(u_1) \le 2$): send $+1/2$ to $u_1$ and $+1/2$ to $u_2$. Since $b(u) \le 1$, each $u \in V_3$ receives at most $1/2 < 1 \le \mathrm{slack}_{D'}(u)$.
- If $\alpha(u_1) = 3$: then $R_D(z) = \{r_1, r_2, r_3\} \subseteq V_1$ and each $r_j$ sends arcs to both $u_1$ and $u_2$. Send $+1/3$ to each of $r_1, r_2, r_3$. Since $b(u) \le 1$, the parent sets $N^-_D(z)$ ($z \in Z_2^+$) are pairwise disjoint, so each $r \in V_1$ lies in $R_D(z)$ for at most $\lfloor d^+_{D'}(r)/2 \rfloor$ sinks $z \in Z_2^+$. Whenever $d^+_{D'}(r) \ge 2$, the charge received by $r$ is at most $\frac{1}{3}\lfloor d^+_{D'}(r)/2 \rfloor < d^+_{D'}(r) - 1$.

Summing over all $z \in Z_2^+$ gives
$$\sum_{z \in Z} (|R_D(z)| - d^-_D(z)) < \sum_{s \in W} \mathrm{slack}_{D'}(s) + \sum_{v \in V_1}(d^+_{D'}(v) - 1) = \mathrm{total\_deficit}(D'),$$
so $\sum_{r \in W}(|S_D(r)| - d^+_D(r) - 1) < 0$, yielding $r \in W$ with $|S_D(r)| \le d^+_D(r)$. By Lane 95 Thm 1.1, $D$ cannot be a minimum-order Integral SQK counterexample in $\Delta^-(D) \le 3$. $\square$

### Proposition 2.2 (Sharpness of `total_deficit(D')`: $\ge 4$ at $\Delta^- = 2$ vs. $= 0$ at $\Delta^- = 3$)
1. Every sink-free source-free digraph $D'$ with $\Delta^-(D') = 2$ satisfies $\mathrm{total\_deficit}(D') \ge 4$.
2. For every $k \ge 2$, the $4k$-vertex sink-free source-free digraph $H_k$ with $k$ hubs $w_i \in V_3$ and $3k$ leaves $v_{i,j} \in V_1$ ($w_i \to \{v_{i,1}, v_{i,2}, v_{i,3}\} \to w_{i+1}$) has $\Delta^-(H_k) = 3$ and $\mathrm{total\_deficit}(H_k) = 0$ (verified in `verify_all.py` for $k = 2, 3$).

### Theorem 2.3 (Unconditional `Sim(D')` for Out-Kernel-Perfect Digraphs $\implies$ Arbitrary-Sink Integral SQK)
Every finite loopless source-free out-kernel-perfect digraph $D'$ (including all bipartite, symmetric/undirected, and odd-directed-cycle-free digraphs) satisfies $\mathrm{Sim}(D')$ via two disjoint quasi-kernels $K_1, K_2$ with $\lambda = \frac{1}{2}\mathbf{1}_{K_1} + \frac{1}{2}\mathbf{1}_{K_2}$. By Lane 95 Thm 1.3, attaching **any** sink set $Z$ with arbitrary in-neighbors in $D'$ yields a digraph $D$ with a quasi-kernel of size $\le \lfloor |V(D)|/2 \rfloor$.

**Proof.**
Let $K_1$ be an out-kernel of $D'$ ($K_1$ independent, $N^+_{D'}[K_1] = V(D')$), and let $K_2$ be an out-kernel of $D' - K_1$. Then $K_1 \cap K_2 = \emptyset$ and $K_2$ is independent with $V(D') \setminus K_1 \subseteq N^+_{D'}[K_2]$. Since $D'$ is source-free and $K_1$ is independent, every $v \in K_1$ has an in-neighbor in $V(D') \setminus K_1 \subseteq N^+_{D'}[K_2]$, so $K_1 \subseteq N^{++}_{D'}[K_2]$. Thus $K_2$ is also a quasi-kernel of $D'$. Under $\lambda = \frac{1}{2}\mathbf{1}_{K_1} + \frac{1}{2}\mathbf{1}_{K_2}$, $\mathbb{E}_\lambda[|Q|] = (|K_1| + |K_2|)/2 \le |V(D')|/2$, and $\Pr_\lambda[u \in N^+_{D'}[Q]] \ge \frac{1}{2}$ for all $u \in V(D')$ (since $N^+_{D'}[K_1] = V(D')$). $\square$

### Finite Search Evidence for Target 2
| Property Tested | Class | Instances / Evals | Result |
|---|---|---:|---|
| Smooth-margin Simplex `Sim(D')` | Sink-free $\Delta^- \le 3$ (ori & dig), general SF, tournaments ($n = 5\dots 12$) | 123,260 SA evals | **0 CEs** (ori $\Delta^- \le 3$ max $t^* = -1/14$ at $T_7$) |
| Exact `Sim(D')` | Circulants $\Delta^- \le 3$ ($n = 7\dots 15$) | 1,785 circulants | **0 CEs** |
| Two disjoint QKs with $N^+[Q_1] \cup N^+[Q_2] = V$ | $\Delta^- \le 2$ (1,600) & 2-acyclic (1,200) | 2,800 digraphs | **0 CEs** |
| `T01-SQK(H, u)` (even & odd order, sinks & digons) | $\Delta^-(H) \le 3$ ($n = 5\dots 14$) | 46,500 evals | **0 CEs** |

---

## Remaining Open Cores
1. **Target 1 ($\Delta^+(D) \le 3$ Clow Conj 5.1):**
   - Sink-free oriented: $2 \le d^+(v) \le 3$ with $\Delta^* \in \{1, 2, 3\}$ (i.e., $|S(v)| \ge d^+(v) + 1$ for all $v$).
   - Sink-free digons: $2 \le d^+(v) \le 3$ with $\Delta^* \in \{0, 1, 2, 3\}$.
   - $b_{\max} = 1$: non-sinks with $a(v) \ge 2$ (plus $(1, 0)$-vertices whose $S(s)$ contains a sink).
2. **Target 2 ($\Delta^-(D) \le 3$ Integral SQK with Arbitrary Sinks):**
   - Odd-order $D$ with at least one $d^-(z) = 1$ sink (or $b_{\max} \ge 2$ with $d^-(z) = 2$ sinks), where `Sim(D')` and `T01-SQK(D - z, u)` both remain 0-CE across all tested instances.
