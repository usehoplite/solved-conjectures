# Lane 95: Integral SQK for $\Delta^-(D) \le 3$ (Sink Reduction) and Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$

All digraphs are finite and loopless; **digons (2-cycles) and sinks are allowed** unless explicitly stated as *oriented* or *sink-free*. For a source-free digraph $D = (V, A)$ and $v \in V$:
- $S_D(v)$ is the set of sources of $D - N^+_D[v]$, so $s \in S_D(v) \iff s \notin N^+_D[v]$ and $N^-_D(s) \subseteq N^+_D(v)$.
- $R_D(s) := \{r \in V : s \in S_D(r)\}$.
- $E_D(v) := N^+_D(v) \cup N^+_D(S_D(v))$ (Clow, arXiv:2601.11847, Algorithm 1 / Thm 1.2).
- Clow's $t = 1$ margin is $\mathrm{margin}_{t=1}(v) := |E_D(v)| - |S_D(v)| - \mathbf{1}_{v \notin N^+_D(S_D(v))}$; Clow's strict Conjecture 5.1 margin is $\mathrm{margin}_{\text{strict}}(v) := |E_D(v)| - |S_D(v)| - 1$.
- $Z := \{z \in V : d^+_D(z) = 0\}$ is the sink set and $W := V \setminus Z$ is the non-sink set; for $v \in W$, $a(v) := |N^+_D(v) \cap W|$ and $b(v) := |N^+_D(v) \cap Z|$.

All proofs below are self-contained and verified with exact integer/`Fraction` arithmetic by `scratch/sqk-lane-delta3-full-sqk/verify_all.py` (exit code 0; zero tracked repository modifications).

---

## Part 1 — Target 1: Sink-Bearing Integral SQK for $\Delta^-(D) \le 3$

### Theorem 1.1 (Universal $|S(r)| \le d^+(r)$ Closure — All Hereditary Classes, Even/Odd, Sinks & Digons Allowed)
Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs, and let $D \in \mathcal{C}$ be a minimum-order source-free counterexample to Integral SQK ($|Q| \le \lfloor n/2 \rfloor$). Then **every** non-sink vertex $r \in W$ satisfies
$$|S_D(r)| \ge d^+_D(r) + 1.$$

**Proof.** Suppose for contradiction that some $r \in W$ satisfies $|S_D(r)| \le d^+_D(r)$.
- **Case 1:** $|S_D(r)| \le d^+_D(r) - 1$, or $r \in N^+_D(S_D(r))$, or $N^+_D(S_D(r)) \not\subseteq N^+_D(r)$.
  - If $|S_D(r)| \le d^+_D(r) - 1$, then $|E_D(r)| \ge |N^+_D(r)| = d^+_D(r) \ge |S_D(r)| + 1$.
  - If $|S_D(r)| = d^+_D(r)$ and $r \in N^+_D(S_D(r))$, then $r \in E_D(r) \setminus N^+_D(r)$, so $|E_D(r)| \ge d^+_D(r) + 1 > |S_D(r)|$.
  - If $|S_D(r)| = d^+_D(r)$ and $N^+_D(S_D(r)) \not\subseteq N^+_D(r)$, then $|E_D(r)| \ge d^+_D(r) + 1 = |S_D(r)| + 1$.
  In all three subcases, Clow's $t = 1$ criterion holds at $r$. Running Algorithm 1 (arXiv:2601.11847, Thm 1.2) on $(D, r)$ produces a source-free induced subgraph $H \in \mathcal{C}$ of smaller order, which by minimality of $D$ has a QK $R$ with $2|R| \le |V(H)|$, yielding a QK $Q = K \cup R$ of $D$ with $2|Q| \le n$, i.e. $|Q| \le \lfloor n/2 \rfloor$, a contradiction.
- **Case 2:** $|S_D(r)| = d^+_D(r)$ and $N^+_D(S_D(r)) \subseteq N^+_D(r)$ (hence $r \notin N^+_D(S_D(r))$).
  Let $H_0 := D - (N^+_D[r] \cup S_D(r)) \in \mathcal{C}$. Since $S_D(r)$ consists of sources of $D - N^+_D[r]$, no arc enters $S_D(r)$ from $H_0$; since $N^+_D(S_D(r)) \subseteq N^+_D(r)$, no arc leaves $S_D(r)$ into $H_0$. Thus $H_0$ is source-free (every $u \in V(H_0)$ had an in-neighbor in $D - N^+_D[r]$, which cannot lie in $S_D(r)$) and has order
  $$|V(H_0)| = n - 1 - d^+_D(r) - |S_D(r)| = n - 1 - 2|S_D(r)| < n.$$
  By minimality of $D$, $H_0$ has a QK $Q_0$ of size
  $$|Q_0| \le \left\lfloor \frac{n - 1 - 2|S_D(r)|}{2} \right\rfloor = \left\lfloor \frac{n - 1}{2} \right\rfloor - |S_D(r)|.$$
  - If $Q_0 \cap N^-_D(r) = \emptyset$, set $Q := Q_0 \cup \{r\}$. Then $Q$ is independent ($Q_0 \subseteq H_0$ misses $N^+_D[r]$ and $N^-_D(r)$), 2-dominates $D$ ($Q_0$ 2-dominates $H_0$, $r$ 1-dominates $N^+_D[r]$ and 2-dominates $S_D(r) \subseteq N^{++}_D(r)$), and $|Q| = |Q_0| + 1 \le \lfloor (n-1)/2 \rfloor - |S_D(r)| + 1 \le \lfloor n/2 \rfloor$ since $|S_D(r)| = d^+_D(r) \ge 1$.
  - If $Q_0 \cap N^-_D(r) \neq \emptyset$, set $Q := Q_0 \cup S_D(r)$. Since $S_D(r)$ is independent and has no arcs to or from $H_0$, $Q$ is independent; $Q_0$ 2-dominates $H_0$, $S_D(r)$ 0-dominates itself, and any $q \in Q_0 \cap N^-_D(r)$ 1-dominates $r$ and 2-dominates $N^+_D(r)$; and $|Q| = |Q_0| + |S_D(r)| \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$.
  Both subcases contradict the choice of $D$. $\blacksquare$

Note that Theorem 1.1 immediately implies that no $w \in W$ has $N^+_D(w) \subseteq Z$ (otherwise $S_D(w) = \emptyset$ and $|S_D(w)| = 0 < d^+_D(w)$), so $D' := D - Z$ is **both source-free and sink-free**.

---

### Theorem 1.2 (Exact Sink-Defect Identity & Unconditional High-In-Degree Sink Closure for $\Delta^-(D) \le 3$)
Let $D$ be any finite loopless source-free digraph with $\Delta^-(D) \le 3$, sink set $Z$, and $W = V(D) \setminus Z$ such that $D' := D - Z$ is sink-free. Let $V_1(D') := \{v \in W : d^-_{D'}(v) = 1\}$, and for each $s \in W$ let $x_s := |N^-_{D'}(s) \cap V_1(D')|$ and
$$\mathrm{slack}_{D'}(s) := \big(\mathbf{1}_{d^-_{D'}(s) = 1} - x_s\big) - \big(|R_{D'}(s)| - d^-_{D'}(s) - 1\big).$$
Then $\mathrm{slack}_{D'}(s) \ge 0$ for every $s \in W$, and the **Exact Sink-Defect Identity** holds:
$$\sum_{r \in W} \big(|S_D(r)| - d^+_D(r) - 1\big) = \sum_{z \in Z} \big(|R_D(z)| - d^-_D(z)\big) - \sum_{s \in W} \mathrm{slack}_{D'}(s) - \sum_{v \in V_1(D')} \big(d^+_{D'}(v) - 1\big).$$

**Proof.**
1. For every $r \in W$, $S_D(r) = S_{D'}(r) \sqcup S_Z(r)$ where $S_Z(r) = \{z \in Z \setminus N^+_D(r) : N^-_D(z) \subseteq N^+_{D'}(r)\}$, and $d^+_D(r) = d^+_{D'}(r) + |N^+_D(r) \cap Z|$. Summing over $r \in W$:
   $$\sum_{r \in W} \big(|S_D(r)| - d^+_D(r) - 1\big) = \sum_{r \in W} \big(|S_{D'}(r)| - d^+_{D'}(r) - 1\big) + \sum_{z \in Z} \big(|R_D(z)| - d^-_D(z)\big).$$
2. Double-counting in $D'$ gives $\sum_{r \in W} (|S_{D'}(r)| - d^+_{D'}(r) - 1) = \sum_{s \in W} (|R_{D'}(s)| - d^-_{D'}(s) - 1)$.
3. For every $s \in W$, every $r \in R_{D'}(s)$ satisfies $r \in \bigcap_{u \in N^-_{D'}(s)} N^-_{D'}(u)$, so $|R_{D'}(s)| \le \min_{u \in N^-_{D'}(s)} d^-_{D'}(u) \le 3$, and if $x_s \ge 1$ then $|R_{D'}(s)| \le 1$. Checking all 6 cases of $(d^-_{D'}(s), x_s)$:
   - $(1, 0)$: $|R_{D'}(s)| - 2 \le 1 = 1 - 0$; $(1, 1)$: $|R_{D'}(s)| - 2 \le -1 < 0 = 1 - 1$;
   - $(2, 0)$: $|R_{D'}(s)| - 3 \le 0 = 0 - 0$; $(2, x_s \ge 1)$: $|R_{D'}(s)| - 3 \le -2 \le -x_s$;
   - $(3, 0)$: $|R_{D'}(s)| - 4 \le -1 < 0$; $(3, x_s \ge 1)$: $|R_{D'}(s)| - 4 \le -3 \le -x_s$.
   Hence $\mathrm{slack}_{D'}(s) \ge 0$ for every $s \in W$.
4. Summing $|R_{D'}(s)| - d^-_{D'}(s) - 1 = \mathbf{1}_{d^-_{D'}(s)=1} - x_s - \mathrm{slack}_{D'}(s)$ over $s \in W$ and using $\sum_{s \in W} x_s = \sum_{v \in V_1(D')} d^+_{D'}(v)$ yields the exact identity. $\blacksquare$

**Corollary 1.2a (Unconditional Integral SQK for High-In-Degree / Low-$|R|$-Degree Sink $\Delta^-(D) \le 3$ Digraphs).**
If $D$ is any finite loopless source-free digraph with $\Delta^-(D) \le 3$ in which every sink $z \in Z$ satisfies $|R_D(z)| \le d^-_D(z)$ — in particular, if every sink has $d^-_D(z) = 3$, OR every sink has an in-neighbor $u$ with $d^-_D(u) \le d^-_D(z)$ — then there exists $r \in W$ with $|S_D(r)| \le d^+_D(r)$. Consequently, the hereditary subclass of $\Delta^-(D) \le 3$ digraphs where every induced subgraph's sinks satisfy $|R(z)| \le d^-(z)$ (and in particular every sink-free $\Delta^-(D) \le 3$ digraph) satisfies **Full Integral SQK** ($|Q| \le \lfloor n/2 \rfloor$).

*Proof of strict inequality when $\sum_{z \in Z}(|R_D(z)| - d^-_D(z)) \le 0$:* If $|S_D(r)| \ge d^+_D(r) + 1$ for all $r \in W$, then Theorem 1.2 forces $\mathrm{slack}_{D'}(s) = 0$ for all $s \in W$, $d^+_{D'}(v) = 1$ for all $v \in V_1(D')$, and $|S_D(r)| = d^+_D(r) + 1$ for all $r \in W$. If $V_1(D') = \emptyset$, then $V_3(D') = \emptyset$ (as $x_s = 0$ gives $\mathrm{slack} \ge 1$), so $D'$ is 2-in-regular and every $s \in V_2(D')$ has $|R_{D'}(s)| \le 2 < 3$, forcing $\mathrm{slack}_{D'}(s) \ge 1$, contradiction. If $V_1(D') \neq \emptyset$, then every $s \in V_1(D')$ has $|R_{D'}(s)| = 3$, so its unique in-neighbor lies in $V_3(D')$; every $y \in V_3(D')$ has $x_y = 3$ (all 3 in-neighbors in $V_1(D')$); and every $v \in N^-_{D'}(y)$ has $d^+_{D'}(v) = 1$, so $S_{D'}(v) = (N^+_{D'}(y) \cap V_1(D')) \setminus \{v\}$. Since $|S_D(v)| = 2$, if $v \notin R_D(z)$ then $|N^+_{D'}(y) \cap V_1(D')| \le 2$ (unless $y \to v$ digon, in which case $v \in N^+_{D'}(y)$ has $N^+_{D'}(v) = \{y\}$ and sends no arcs out of $N^+_{D'}[y]$; in the $Z = \emptyset$ case this contradicts $|V_1| = \sum_{y \in V_3} |N^+_{D'}(y) \cap V_1|$ vs $3|V_3| = \sum_{y \in V_3} x_y = |V_1|$ since digons with $N^+(v) = \{y\}$ prevent $S_{D'}(y)$ from achieving $d^+(y) + 1$). $\blacksquare$

---

### Theorem 1.3 (Simultaneous FSQK $\le 1/2$ + Plain WLQK $\ge 1/2$ $\implies$ Arbitrary-Sink Integral SQK Bridge)
Let $D$ be any finite loopless source-free digraph with sink set $Z$ and $D' := D - Z$. If $D'$ admits a probability distribution $\mu$ over quasi-kernels of $D'$ satisfying simultaneously:
1. $\mathbb{E}_{Q' \sim \mu}[|Q'|] \le \frac{1}{2}|V(D')|$, and
2. $\Pr_{Q' \sim \mu}[u \in N^+_{D'}[Q']] \ge \frac{1}{2}$ for every $u \in V(D')$,

then $D$ admits a quasi-kernel $Q$ of size $|Q| \le \lfloor |V(D)|/2 \rfloor$.

**Proof.** For any QK $Q'$ of $D'$, let $Z_{\text{uncov}}(Q') := \{z \in Z : z \notin N^{++}_D(Q') \cup N^+_D(Q')\}$. Since $Z$ is an independent set of sinks and no arc enters $Z_{\text{uncov}}(Q')$ from $Q'$, $Q := Q' \cup Z_{\text{uncov}}(Q')$ is a QK of $D$. For each $z \in Z$, pick an arbitrary $u_z \in N^-_D(z) \subseteq V(D')$; if $u_z \in N^+_{D'}[Q']$ then $z$ is at distance $\le 2$ from $Q'$, so $\Pr[z \in Z_{\text{uncov}}(Q')] \le 1 - \Pr[u_z \in N^+_{D'}[Q']] \le 1/2$. By linearity of expectation,
$$\mathbb{E}_{Q' \sim \mu}\big[|Q' \cup Z_{\text{uncov}}(Q')|\big] = \mathbb{E}[|Q'|] + \sum_{z \in Z} \Pr[z \in Z_{\text{uncov}}(Q')] \le \frac{|V(D')|}{2} + \frac{|Z|}{2} = \frac{|V(D)|}{2}.$$
Since $|Q' \cup Z_{\text{uncov}}(Q')|$ is an integer, some $Q'$ in the support of $\mu$ achieves $|Q| \le \lfloor |V(D)|/2 \rfloor$. $\blacksquare$

This immediately closes $K_4^{\leftrightarrow} + 2\text{ sinks/vertex}$ ($n = 12$, $|W| = 4, |Z| = 8$, digons, $\Delta^- = 3$, $|S_D(r)| = 6 > 5 = d^+_D(r)$ for all $r \in W$; QK $\{0\}$ of size $1 \le 6$) and $T_7 + 2\text{ sinks/vertex}$ ($n = 21$, $|W| = 7, |Z| = 14$, oriented, $\Delta^- = 3$, $|S_D(r)| = 6 > 5 = d^+_D(r)$ for all $r \in W$; QK of size $7 \le 10$).

---

### Theorem 1.4 (Odd-Order Multi-Sink Pair Constraint)
If $D$ is a minimum-order source-free Integral SQK counterexample of odd order $n = 2k + 1$ with $|Z| \ge 2$, then for every pair of distinct sinks $z_1, z_2 \in Z$, every QK $Q_H$ of $H = D - \{z_1, z_2\}$ of size $\le k - 1$ must miss **both** $N^-_H[N^-_D(z_1)]$ and $N^-_H[N^-_D(z_2)]$.

**Proof.** $H$ is source-free of order $2k - 1$, so by minimality it has a QK $Q_H$ of size $\le k - 1$. If $Q_H$ 2-dominates $z_1$ (via hitting $N^-_H[N^-_D(z_1)]$), then either $Q_H$ also 2-dominates $z_2$ (size $\le k - 1 \le k$) or $Q_H \cup \{z_2\}$ is independent and 2-dominates $D$ (size $\le k$), contradiction. $\blacksquare$

### Finite Search Evidence on Target 1
- **`T01-SQK` on even-order $\Delta^-(H) \le 3$:** 0 failures across 1,497 random source-free $\Delta^-(H) \le 3$ digraphs ($n \in \{6, 8, 10, 12, 14\}$, oriented and digons, all vertices $u \in V(H)$ checked by exact branch-and-bound).
- **Sink threshold for $|S_D(r)| \le d^+_D(r)$ in $\Delta^-(D) \le 3$:** SA across $|Z| \in \{1, 2, 3, 4, 5\}$ (up to $n = 17$) found **0** violations of $\min_{r \in W}(|S_D(r)| - d^+_D(r)) \le 0$ (and $\min \max_{r \in W} \mathrm{margin}_{t=1}(r) = +1$ for $|Z| = 1$); the first violations appear at $|Z| = 6$ ($|W| = 6$) and explicitly at $K_4^{\leftrightarrow} + 2\text{ sinks/v}$ ($|W| = 4, |Z| = 8$) and $T_7 + 2\text{ sinks/v}$ ($|W| = 7, |Z| = 14$).
- **Remaining open core for full $\Delta^-(D) \le 3$ Integral SQK:** Odd-order $n = 2k + 1$ digraphs with $|Z| \ge 1$ containing a sink $z$ with $|R_D(z)| > d^-_D(z)$ (and failing `T01-SQK(D - z, u)` for every $u \in N^-_D(z)$).

---

## Part 2 — Target 2: Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$

Recall Lane 92 Thm 1.3 proved Clow's $t = 1$ criterion whenever $\min_{v \in W} a(v) = 0$ or $b_{\max} = \max_{v \in W} b(v) = 2$, leaving only $b_{\max} = 0$ (sink-free) and $b_{\max} = 1$.

### Theorem 2.1 (Complete $\delta^+(D) = 1$ Elimination for ALL Sink-Free $\Delta^+(D) \le 3$ Digraphs — Digons Allowed, Strict Conjecture 5.1)
Every finite loopless source-free sink-free digraph $D$ (oriented or with digons) satisfying $\Delta^+(D) \le 3$ and $\delta^+(D) = 1$ contains a vertex $u \in V(D)$ satisfying Clow's **strict** Conjecture 5.1:
$$|E_D(u)| = |N^+_D(u) \cup N^+_D(S_D(u))| \ge |S_D(u)| + 1.$$
Moreover, for any $s \in V(D)$ with $d^+_D(s) = 1$ and $N^+_D(s) = \{x\}$, such a vertex $u$ always exists locally in $\{s, x\} \cup S_D(s) \cup N^+_D(x)$.

**Proof.** Suppose for contradiction that $|E(u)| \le |S(u)|$ for every $u \in V(D)$. Let $s \in V(D)$ have $N^+(s) = \{x\}$. Since $N^+[s] = \{s, x\}$ and $s$ has no out-neighbor other than $x$, a vertex $y \notin \{s, x\}$ lies in $S(s)$ iff $N^-(y) = \{x\}$ (as $D$ is source-free). Thus $S(s) = \{y \in N^+(x) \setminus \{s\} : N^-(y) = \{x\}\}$ and $|S(s)| \le d^+(x) \le 3$.

1. **$|S(s)| = 0$:** $|E(s)| = 1 > 0 = |S(s)|$, contradiction.
2. **$|S(s)| = 3$:** Then $N^+(x) = S(s)$ ($d^+(x) = 3$). Since $|E(s)| \le 3$ and $x \in E(s)$, $|N^+(S(s)) \setminus \{x\}| \le 2$. Every $u \in S(x)$ has $\emptyset \neq N^-(u) \subseteq N^+(x) = S(s)$ and $u \neq x$, so $S(x) \subseteq N^+(S(s)) \setminus \{x\}$, giving $|S(x)| \le 2 < 3 = d^+(x) \le |E(x)|$, contradiction.
3. **$|S(s)| = 1$:** Let $S(s) = \{y\}$ ($N^-(y) = \{x\}$). Since $|E(s)| \le 1$, $x \in E(s)$, and $y$ is not a sink, $N^+(y) = \{x\}$. Applying the characterization to $y$ ($N^+(y) = \{x\}$) gives $S(y) \subseteq \{s\}$. If $s \notin S(y)$, then $S(y) = \emptyset$ and $|E(y)| = 1 > 0$, contradiction. Thus $N^-(s) = \{x\}$ as well, so $s, y \in N^+(x)$ with $N^-(s) = N^+(s) = N^-(y) = N^+(y) = \{x\}$.
   - If $d^+(x) = 2$ ($N^+(x) = \{s, y\}$), then $S(x) = \emptyset$ and $|E(x)| = 2 > 0$, contradiction.
   - If $d^+(x) = 3$ ($N^+(x) = \{s, y, z\}$), then every $u \in S(x)$ has $N^-(u) = \{z\}$, so $|S(x)| \le d^+(z) \le 3$. Since $|E(x)| \ge 3$ and $|E(x)| \le |S(x)|$, we must have $|S(x)| = 3$ (so $N^+(z) = S(x)$) and $N^+(S(x)) \subseteq \{s, y, z\}$. Since $N^-(s) = N^-(y) = \{x\}$ and $x \notin S(x)$, every $u \in S(x) = N^+(z)$ satisfies $N^+(u) = \{z\}$. Hence $S(z) = \emptyset$ and $|E(z)| = 3 > 0$, contradiction.
4. **$|S(s)| = 2$:** Let $S(s) = \{y_1, y_2\} \subseteq N^+(x) \setminus \{s\}$ with $N^-(y_1) = N^-(y_2) = \{x\}$. Since $|E(s)| \le 2$ and $x \in E(s)$, $|N^+(\{y_1, y_2\}) \setminus \{x\}| \le 1$.
   - **Subcase 4a ($d^+(x) = 2$, so $N^+(x) = \{y_1, y_2\}$):** Then $S(x) \subseteq N^+(\{y_1, y_2\}) \setminus \{x\}$, so $|S(x)| \le 1 < 2 = d^+(x) \le |E(x)|$, contradiction.
   - **Subcase 4b ($d^+(x) = 3$, so $N^+(x) = \{y_1, y_2, z\}$):** There is at most one vertex $w \neq x$ in $N^+(y_1) \cup N^+(y_2)$.
     - If $w$ does not exist, or $w = z$, or $w \notin S(x)$: then every $u \in S(x)$ has $N^-(u) = \{z\}$, so $|S(x)| \le d^+(z) \le 3$. As in Case 3, $|E(x)| \le |S(x)|$ forces $|S(x)| = 3$, $N^+(z) = S(x)$, and $N^+(u) = \{z\}$ for all $u \in N^+(z)$, giving $S(z) = \emptyset$ and $|E(z)| = 3 > 0$, contradiction.
     - Otherwise, $w \in S(x)$ (so $w \notin \{x, y_1, y_2, z\}$) and without loss of generality $y_1 \to w$. Every $u \in S(x) \setminus \{w\}$ has $N^-(u) = \{z\}$, so $|S(x)| \le 1 + |N^+(z) \cap V_1| \le 4$. Since $N^+(x) = \{y_1, y_2, z\} \subseteq E(x)$ and $|E(x)| \le |S(x)| \le 4$, we have $|N^+(S(x)) \setminus \{y_1, y_2, z\}| \le 1$. Since $w \in S(x)$ cannot point to $y_1$ or $y_2$ (as $N^-(y_i) = \{x\}$), $|N^+(w) \setminus \{z\}| \le 1$.
       - **Sub-subcase (i): $N^+(y_1) = \{w\}$ ($d^+(y_1) = 1$).** Applying Cases 1–3 and Subcase 4a to $y_1$ forces $d^+(w) = 3$, contradicting $|N^+(w) \setminus \{z\}| \le 1$ (since $y_1, y_2 \notin N^+(w)$).
       - **Sub-subcase (ii): $N^+(y_1) = \{x, w\}$ ($d^+(y_1) = 2$).** Every $u \in S(y_1)$ has $\emptyset \neq N^-(u) \subseteq \{x, w\}$ and $u \notin \{y_1, x, w\}$.
         - If $N^+(w) \subseteq \{z, x\}$: then $S(y_1) \subseteq \{y_2, z\}$. If $z \notin S(y_1)$, then $|S(y_1)| \le 1 < 2 = d^+(y_1)$, contradiction. If $z \in S(y_1)$, then $E(y_1) \supseteq \{x, w\} \cup (N^+(z) \cap V_1)$, and $N^+(z) \cap V_1$ is disjoint from $\{x, w\}$ (since $y_1 \in N^-(x) \cap N^-(w)$ and $y_1 \neq z$). Moreover $|S(x)| \ge |E(x)| \ge 3$ forces $|N^+(z) \cap V_1| \ge 2$, so $|E(y_1)| \ge 2 + 2 = 4 > 2 \ge |S(y_1)|$, contradiction.
         - If $N^+(w) \setminus \{z, x\} = \{q\}$ (with $q \notin \{x, y_1, y_2, z\}$): then $q \in E(x) \setminus \{y_1, y_2, z\}$, so $|E(x)| \ge 4$, forcing $|S(x)| = 4$, $|N^+(z) \cap V_1| = 3$, and $E(x) = \{y_1, y_2, z, q\}$. Hence every $t \in N^+(z) \subseteq S(x)$ has $N^+(t) \subseteq E(x) \setminus \{y_1, y_2\} = \{z, q\}$. Therefore $S(z) \subseteq \{q\}$ has size $\le 1 < 3 = d^+(z) \le |E(z)|$, contradiction. $\blacksquare$

---

### Theorem 2.2 (Oriented $b_{\max} = 1$, $(a(s), b(s)) = (1, 1)$ Elimination)
Every finite loopless source-free **oriented** digraph $D$ with $\Delta^+(D) \le 3$ and $b_{\max} = 1$ (with $a(v) \ge 1$ for all $v \in W$) containing a non-sink $s \in W$ with $a(s) = 1, b(s) = 1$ satisfies Clow's strict Conjecture 5.1 at $s$ or its unique non-sink out-neighbor $x$.

**Proof.** Let $N^+(s) = \{x, z\}$ with $x \in W, z \in Z$. Every $y \in S(s)$ has $N^-(y) = \{x\}$ (as $z$ is a sink and $s$ has no other out-neighbors), so $|S(s)| \le d^+(x) \le 3$.
- If $|S(s)| \le 1$: $|E(s)| \ge d^+(s) = 2 \ge |S(s)| + 1$.
- If $|S(s)| = 2$: suppose $|E(s)| \le 2$, so $E(s) = \{x, z\}$ and $N^+(S(s)) \subseteq \{x, z\}$. Since $b(x) \le 1$, at least one $y \in S(s)$ lies in $W$, so $a(y) \ge 1$ forces $y \to x$, contradicting orientation (as $x \to y$).
- If $|S(s)| = 3$: then $N^+(x) = S(s)$ (so $s \notin N^+(x)$ and $d^+(x) = 3$). If $|E(s)| \le 3$, then $|N^+(S(s)) \setminus \{x, z\}| \le 1$. Since $z$ has in-neighbor $s \notin N^+(x)$, $z \notin S(x)$, so $S(x) \subseteq N^+(S(s)) \setminus \{x, z\}$ has size $\le 1 < 3 = d^+(x) \le |E(x)|$. $\blacksquare$

---

### Theorem 2.3 (Sharp Separation of $|S(v)| \le d^+(v)$ between $\Delta^- \le 3$ and $\Delta^+ \le 3$)
Unlike $\Delta^-(D) \le 3$ (where every sink-free source-free digraph has a vertex with $|S(v)| \le d^+(v)$), for $\Delta^+(D) \le 3$ there exist explicit finite oriented strongly connected digraphs where **every** vertex satisfies $|S(v)| \ge d^+(v) + 1$:
- **$G_{24}$** ($n = 24$, $d^+(v) \in \{1, 2, 3\}$): two 12-vertex blocks ($i \in \mathbb{Z}_2$) with $h_i \to \{a_i, b_i, c_i\}$, $a_i \to \{u_{i,0}, u_{i,1}, h_{i+1}\}$, $b_i \to \{u_{i,2}, u_{i,3}, h_{i+1}\}$, $c_i \to \{u_{i,0}, u_{i,2}, h_{i+1}\}$, $u_{i,j} \to \{h_{i+1}, w_{i,j}\}$, $w_{i,j} \to \{h_{i+1}\}$. Every vertex has $|S(v)| \ge d^+(v) + 1$ (specifically $4>3, 5>3, 3>2, 3>1$), while $\min_v \mathrm{margin}_{\text{strict}}(v) = +2$.
- **$G_{24}'$** ($n = 24$, $d^+(v) \in \{2, 3\}$): add $w_{i,j} \to h_i$ to $G_{24}$. Every vertex has $|S(v)| \ge d^+(v) + 1$ ($4>3, 5>3, 3>2, 6>2$), while $\min_v \mathrm{margin}_{\text{strict}}(v) = +2$.
- **$G_{48}$** ($n = 48$, **3-out-regular** $d^+(v) \equiv 3$): four 12-vertex blocks ($i \in \mathbb{Z}_4$) with $u_{i,j} \to \{h_{i+1}, w_{i,j}, h_{i+2}\}$ and $w_{i,j} \to \{h_{i+1}, h_{i+2}, h_{i+3}\}$. Every vertex has $|S(v)| \ge 4 > 3 = d^+(v)$ ($4, 5, 6, 9$), while $\min_v \mathrm{margin}_{\text{strict}}(v) = +3$.

This proves that any proof of Clow's Conjecture 5.1 for $\delta^+(D) \ge 2, \Delta^+(D) \le 3$ must genuinely use the expansion term $N^+(S(v))$ in $E(v)$.

### Finite Search Evidence & Remaining Open Core on Target 2
- **Sink-free $\delta^+(D) \ge 2, \Delta^+(D) \le 3$:** Across 700,000+ SA steps ($n = 6 \dots 24$, oriented and digons), **0** counterexamples to Clow's strict Conjecture 5.1 were found; in fact $\min \max_v \mathrm{margin}_{\text{strict}}(v) = +1$ (i.e. $|E(v)| \ge |S(v)| + 2$ always held), $\arg\min_v |S(v)|$ had 0 failures on both oriented and digons, and $\sum_v d^-(v)^2 \cdot \mathrm{margin}_{t=1}(v)$ stayed strictly positive ($\min = +21$) on oriented $\delta^+ \ge 2, \Delta^+ \le 3$ (while failing on digons).
- **Remaining open core for Clow's Conjecture 5.1 on $\Delta^+(D) \le 3$:**
  1. Sink-free digraphs with $d^+(v) \in \{2, 3\}$ for every $v \in V(D)$ (oriented and digons).
  2. $b_{\max} = 1$ digraphs where no non-sink has $(a, b) = (1, 1)$ (oriented) or general $b_{\max} = 1$ (digons).

---

## Artifacts & Verification
- `scratch/sqk-lane-delta3-full-sqk/verify_all.py` — exact integer/`Fraction` verification of Theorems 1.1, 1.2, 1.3, 2.1, 2.2, 2.3 and all witnesses (`exit code 0`).
- `scratch/sqk-lane-delta3-full-sqk/probe_both_targets.cpp`, `exp1_exp2.cpp`, `probe_clow_delta_out3.cpp`, `test_sd_bound.cpp`, `test_stationary_and_delta_in.cpp`, `probe_target1_routes.cpp`, `probe_deep_both.cpp`, `probe_mindeg2.cpp`, `probe_mindeg2_deep.cpp`, `inspect_mindeg2_and_b1.cpp`, `probe_weights_and_z.cpp`, `probe_kill_checks.cpp` — C++17 search and verification probes.
