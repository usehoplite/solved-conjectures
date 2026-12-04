# Lane 92 Report: $\Delta^-(D) \le 3$, $\Delta^+(D) \le 3$, and the $\alpha(D) \le 2$ Bipartisan Game

All artifacts live under `scratch/sqk-lane-delta3-bipartisan/` with zero tracked repository modifications. Every theorem below is proved completely and self-containedly (allowing digons unless stated "oriented"), and every explicit witness and rational certificate is verified with exact integer / `Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## Executive Summary

### Target 1 — Bounded Degree $\Delta^-(D) \le 3$ and $\Delta^+(D) \le 3$
1. **Theorem 1.1 (Zero-Exception $|S(r)|$ Collapse for Sink-Free $\Delta^-(D) \le 3$; Sharp at $\Delta^- = 4$):**
   Every finite loopless source-free ($\delta^-(D) \ge 1$) and sink-free ($\delta^+(D) \ge 1$) digraph $D$ with $\Delta^-(D) \le 3$ (digons allowed) contains a vertex $r \in V(D)$ with $|S(r)| \le d^+(r)$, where $S(r)$ is the set of sources of $D - N^+[r]$.
   - **Exact Sharpness Witness $D_{15}$** ($n = 15$, oriented, strongly connected, source-free, sink-free, $\Delta^-(D_{15}) = 4$): constructed from the regular tournament $C_5(1,2)$ plus two vertices $v_{x,0}, v_{x,1}$ per $x \in \mathbb{Z}_5$ with arcs $x \to v_{x,j} \to x+3$. Every vertex $r \in V(D_{15})$ satisfies $|S(r)| = d^+(r) + 1$ ($|S(x)| = 5 = 4 + 1$ and $|S(v_{x,j})| = 2 = 1 + 1$).
2. **Theorem 1.2 (Odd-Sink Reduction for Integral SQK on $\Delta^-(D) \le 3$):**
   Combining Theorem 1.1 with pure-deletion Algorithm 1 (Clow, arXiv:2601.11847, Theorem 1.2) and the $T(r) = \emptyset$ Lemma: in the hereditary class $\mathcal{C}_3 = \{D : \Delta^-(D) \le 3\}$ (digons allowed), **no** minimum-order source-free counterexample to Integral SQK ($|Q| \le \lfloor n/2 \rfloor$) can be sink-free (even or odd order) or have even order (with or without sinks). Any minimum-order counterexample in $\mathcal{C}_3$ must have **odd order $n$** and **at least one sink $z$** ($1 \le d^-(z) \le 3$), with no vertex $w$ having $N^+(w) = \{z\}$, and for every sink $z$, $D - z$ (even order $n - 1$) must satisfy $\min |Q(D - z)| = (n - 1)/2$ with no QK of size $(n - 1)/2$ 1-dominating any $u \in N^-(z)$.
   - We also note why sinks break Theorem 1.1 itself: $T_7 + 2\text{ sinks/vertex}$ ($n = 21$, oriented, $\Delta^- = 3$) has $|S(r)| = 6 > 5 = d^+(r) = |E(r)|$ for every non-sink $r$ (yet still has a QK of size $4 \le 10$).
   - On the non-2-OKP boundary witness $P_7^+$ ($n = 14$, oriented, sf, $\Delta^- = 3$, 0/56 disjoint QK pairs), we give explicit exact certificates showing $\mathrm{val}_{\mathrm{FSQK}}(P_7^+) \le 3/7 < 1/2$ and $\mathrm{val}_{\mathrm{WLQK}}(P_7^+) \ge 4/7 > 1/2$.
3. **Theorem 1.3 (Partial Resolution of Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$; Digons Allowed):**
   Every finite loopless source-free digraph $D$ with $\Delta^+(D) \le 3$ (digons allowed, sinks allowed) that has either a vertex with all out-neighbors sinks ($a(v) = 0$) or a vertex with at least 2 sink out-neighbors ($b_{\max} = 2$) satisfies Clow's $t = 1$ criterion ($|E(v)| \ge |S(v)| + 1$, or $v \in N^+(S(v))$ and $|E(v)| \ge |S(v)|$), where $E(v) = N^+(v) \cup N^+(S(v))$.
   - Smooth-gradient SA across $\approx 5.7 \times 10^6$ steps ($n = 6 \dots 26$, oriented and digons-allowed) found **0 counterexamples** to Clow's $t = 1$ criterion for $\Delta^+(D) \le 3$ (tight `margin = 0` witnesses exist at $n = 6, 8$ oriented and $n = 6$ digons `K_2^{<->}+2sinks`, `K_3^{<->}+1sink`).
   - We also show via SA that the unweighted sum $\sum_{v \in W} \mathrm{margin}(v)$ can be strictly negative (down to $-4$ oriented at $n = 8$ and $-34$ digons at $n = 12$), ruling out a naive unweighted sum proof for the remaining $b_{\max} \le 1$ cases.

### Target 2 — $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ via the Bipartisan Game
4. **Theorem 2.1 (Universal Deletion of Blocked Universal Vertices — All Digraphs):**
   In any finite loopless digraph $D$ (arbitrary $\alpha(D)$, digons allowed), if $u \in V(D)$ satisfies $M(u) = \emptyset$ and $B(u) \neq \emptyset$, then **every quasi-kernel of $D - u$ is automatically a quasi-kernel of $D$** (6-line proof). This immediately reduces Integral SQK and Full FSQK $\le 1/2$ by deleting $u$.
5. **Theorem 2.2 (Exact $M_{\mathrm{QK}}$-Completion Bipartisan Theorem for $\alpha(D) \le 2$):**
   Strictly generalizes Lane 89 Theorem 1.1: if an $\alpha(D) \le 2$ digraph $D$ admits an optimal bipartisan strategy $p \in \Delta(V)$ ($p^T M \ge 0$) such that every $u \in \mathrm{supp}(p)$ satisfies $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge 1/2$ (where $M_{\mathrm{QK}}(u) = \{x \in M(u) : \{u,x\} \in \mathcal{Q}(D)\}$), then M-Completion Plain WLQK $\ge 1/2$ holds unconditionally.
   - Strictly separates from Lane 89 Thm 1.1 via `G6_Blocked_OK` ($n = 6$, oriented, $\alpha = 2$, `adj = [8, 32, 1, 18, 3, 4]`): no optimal bipartisan strategy is supported on the unblocked set $\{3, 4\}$, yet $p = (1/4, 0, 0, 1/4, 1/4, 1/4)$ induces an M-Completion Plain WLQK distribution with $\min_v \mathbb{P}(v \in N^+[Q]) = 7/12 \ge 1/2$.
   - Empirically boosts random $\alpha(D) \le 2$ coverage from $79.8\%$ (Lane 89) to $98.5\%$ at $n = 10$ ($99.9\%$ at $n = 6$, $99.2\%$ at $n = 8$).
6. **Sharp Obstruction to Naive Bipartisan Support on $\alpha(D) \le 2$:**
   Unlike tournaments ($\alpha = 1$, where Fisher–Ryan forces $\mathrm{supp}(p) \subseteq \text{2-Kings} = V_{\mathrm{QK}}$), for $\alpha(D) \le 2$ there exist 6-vertex oriented source-free digraphs where **every** optimal bipartisan strategy $p$ must place positive weight on a vertex $u \notin V_{\mathrm{QK}}$ (belonging to 0 QKs of $D$):
   - `G6_Bip_NoQK_A` (`adj = [12, 57, 2, 36, 9, 17]`): $u = 0$ has $M(0) = \emptyset, B(0) = \{4\}$ and $p_0 = 1/4 > 0$;
   - `G6_Bip_NoQK_B` (`adj = [32, 1, 24, 16, 34, 6]`): $u = 4$ has $M(4) = \{0\}, B(4) = \{3\}, M_{\mathrm{QK}}(4) = \emptyset$ and $p_4 = 1/7 > 0$.
   - **Exact mechanism:** For $b \in B(u)$ in $\alpha(D) \le 2$, $N^+[u] \subseteq N^+[b] \cup M(b)$ rather than $N^+[u] \subseteq N^+[b]$, so $b$ fails to dominate $u$ in $M$ on $N^+(u) \cap M(b)$. Both witnesses still satisfy exact Plain WLQK $\ge 1/2$ (verified in `verify_all.py`).

---

## Section 1: Proofs for Target 1 ($\Delta^-(D) \le 3$ and $\Delta^+(D) \le 3$)

### Theorem 1.1 (Zero-Exception $|S(r)|$ Collapse for Sink-Free $\Delta^-(D) \le 3$)
**Statement.** Let $D = (V, A)$ be a finite loopless digraph (digons allowed) with $\delta^-(D) \ge 1$, $\delta^+(D) \ge 1$, and $\Delta^-(D) \le 3$. Then there exists $r \in V(D)$ such that $|S(r)| \le d^+(r)$, where $S(r) = \{s \in V \setminus N^+[r] : N^-(s) \subseteq N^+(r)\}$.

**Proof.** Suppose for contradiction that $|S(r)| \ge d^+(r) + 1$ for every $r \in V$.
1. Partition $V = V_1 \cup V_2 \cup V_3$ where $V_k = \{v \in V : d^-(v) = k\}$ and $n_k = |V_k|$, so $n = n_1 + n_2 + n_3$ and $|A| = n_1 + 2n_2 + 3n_3$. Summing over $r \in V$:
   $$\sum_{r \in V} |S(r)| \ge \sum_{r \in V} (d^+(r) + 1) = |A| + n = 2n_1 + 3n_2 + 4n_3.$$
2. For each $s \in V$, let $R(s) = \{r \in V : s \in S(r)\}$. Since $\delta^-(D) \ge 1$ and $N^-(s) \subseteq N^+(r)$ for every $r \in R(s)$, we have $R(s) \subseteq \bigcap_{u \in N^-(s)} N^-(u)$, hence $|R(s)| \le \min_{u \in N^-(s)} d^-(u)$.
3. Let $B_1 = \{s \in V : N^-(s) \cap V_1 \neq \emptyset\}$ and $B_2 = \{s \in V \setminus B_1 : N^-(s) \cap V_2 \neq \emptyset\}$. Then $|R(s)| \le 1$ on $B_1$, $|R(s)| \le 2$ on $B_2$, and $|R(s)| \le 3$ on $V \setminus (B_1 \cup B_2)$. Double counting gives
   $$\sum_{r \in V} |S(r)| = \sum_{s \in V} |R(s)| \le 3n - 2|B_1| - |B_2|.$$
4. Combining (1) and (3):
   $$2n_1 + 3n_2 + 4n_3 \le 3(n_1 + n_2 + n_3) - 2|B_1| - |B_2| \iff n_3 + 2|B_1| + |B_2| \le n_1.$$
5. Let $b_{1,k} = |B_1 \cap V_k|$ ($k = 1, 2, 3$), so $|B_1| = b_{1,1} + b_{1,2} + b_{1,3}$ and $b_{1,3} \le n_3$. Since $\delta^+(D) \ge 1$, every $u \in V_1$ has at least one outgoing arc, and all arcs leaving $V_1$ enter $B_1$. Each $s \in B_1 \cap V_k$ has at most $k$ incoming arcs in total, so
   $$n_1 \le \sum_{u \in V_1} d^+(u) \le b_{1,1} + 2b_{1,2} + 3b_{1,3} \le 2b_{1,1} + 2b_{1,2} + 2b_{1,3} + b_{1,3} = 2|B_1| + b_{1,3} \le 2|B_1| + n_3 + |B_2| \le n_1.$$
6. Every inequality must be an equality. Thus $b_{1,1} = 0$, $|B_2| = 0$, $b_{1,3} = n_3$ (so $V_3 \subseteq B_1$), every $u \in V_1$ has $d^+(u) = 1$, and every $s \in B_1$ has all its in-neighbors in $V_1$. Since $|B_2| = 0$ implies $N^+(V_2) \subseteq B_1$ while $\delta^+(D) \ge 1$ and no vertex of $B_1$ has an in-neighbor in $V_2$, we must have $V_2 = \emptyset$. Hence $V = V_1 \cup V_3$ with $n_1 = 3n_3 \ge 3$, $N^+(V_1) \subseteq V_3$, $N^-(V_3) \subseteq V_1$, and $N^-(V_1) \subseteq V_3$.
7. Pick any $r \in V_3$. Then $N^+(r) \subseteq V_1$, so no $u \in V_1$ can satisfy $N^-(u) \subseteq N^+(r)$ (as $N^-(u) \subseteq V_3$). Thus $S(r) \subseteq V_3$. Since every $u \in N^+(r) \subseteq V_1$ has $d^+(u) = 1$, the 3-element sets $N^-(s)$ for $s \in S(r)$ are pairwise disjoint subsets of $N^+(r)$, giving $3|S(r)| \le d^+(r)$ and hence $|S(r)| \le d^+(r)/3 < d^+(r) + 1$, contradiction. $\blacksquare$

### Theorem 1.2 (Odd-Sink Reduction for Full Integral SQK on $\Delta^-(D) \le 3$)
**Statement.** Let $\mathcal{C}_3$ be the hereditary class of all finite loopless digraphs (digons allowed) with $\Delta^-(D) \le 3$. Let $D \in \mathcal{C}_3$ be a minimum-order source-free counterexample to Integral SQK ($|Q| \le \lfloor |V(D)|/2 \rfloor$). Then $|V(D)|$ is odd and $D$ has at least one sink $z$ ($1 \le d^-(z) \le 3$). Moreover, no vertex $w$ has $N^+(w) = \{z\}$, and for every sink $z$, $D - z$ (even order $n - 1$) satisfies $\min |Q(D - z)| = (n - 1)/2$ with no QK of size $(n - 1)/2$ 1-dominating any $u \in N^-(z)$.

**Proof.**
1. *Even order forces sink-free:* If $n = |V(D)|$ is even and $D$ has a sink $z$, then $D - z \in \mathcal{C}_3$ is source-free of odd order $n - 1 < n$, so by minimality it has a QK $Q'$ of size $\le \lfloor (n - 1)/2 \rfloor = n/2 - 1$. Either $Q'$ 2-dominates $z$ (size $\le n/2 - 1$) or $Q' \cap N^-(z) = \emptyset$ and $Q' \cup \{z\}$ is a QK of $D$ (size $\le n/2$), contradiction.
2. *Sink-free is impossible (both parities):* Suppose $D$ is sink-free. By Theorem 1.1, there exists $r \in V(D)$ with $|S(r)| \le d^+(r)$. Let $T(r) = N^+(S(r)) \setminus N^+[r]$ and $E(r) = N^+(r) \cup N^+(S(r))$.
   - **Case A:** $|S(r)| \le d^+(r) - 1$, or $r \in N^+(S(r))$, or $T(r) \neq \emptyset$. Then either $r \notin N^+(S(r))$ with $|E(r)| \ge |S(r)| + 1$, or $r \in N^+(S(r))$ with $|E(r)| \ge |S(r)|$. Running Clow's pure-deletion Algorithm 1 (arXiv:2601.11847, Thm 1.2 with $t = 1$) removes $A = N^+[r] \cup N^+[S(r)]$ and iteratively deletes isolated sources (already 2-dominated by $K$) and adds non-isolated sources $x$ to $K$ while deleting $N^+_H[x]$, terminating at a source-free induced subgraph $H \in \mathcal{C}_3$ of order $< n$. By minimality of $D$, $H$ has a QK $R$ of size $\le |V(H)|/2$, yielding a QK $Q$ of $D$ with $|Q| \le |K| + |R| \le n/2$, hence $|Q| \le \lfloor n/2 \rfloor$ (both even and odd $n$), contradiction.
   - **Case B:** $|S(r)| = d^+(r)$, $r \notin N^+(S(r))$, and $T(r) = \emptyset$. Then $N^+(S(r)) \subseteq N^+(r)$, so deleting $N^+[r] \cup S(r)$ creates zero new sources: $H = D - (N^+[r] \cup S(r)) \in \mathcal{C}_3$ is source-free of order $n - 1 - 2 d^+(r) < n$. By minimality, $H$ has a QK $Q_H$ of size $\le \lfloor (n - 1 - 2d^+(r))/2 \rfloor = \lfloor (n - 1)/2 \rfloor - d^+(r)$.
     - If $Q_H \cap N^-(r) = \emptyset$, then $Q_H \cup \{r\}$ is a QK of $D$ (since $r$ 2-dominates $S(r)$) of size $\le \lfloor (n - 1)/2 \rfloor - d^+(r) + 1 \le \lfloor n/2 \rfloor$ (as $d^+(r) \ge 1$).
     - If $Q_H \cap N^-(r) \neq \emptyset$, then $Q_H$ 1-dominates $r$ and 2-dominates $N^+(r)$, and since $S(r)$ has no arcs to or from $H$, $Q_H \cup S(r)$ is a QK of $D$ of size $|Q_H| + d^+(r) \le \lfloor (n - 1)/2 \rfloor \le \lfloor n/2 \rfloor$, contradiction.
3. *Odd-order sink structure:* For any sink $z$, if $D - z$ had a QK $Q'$ of size $\le (n-3)/2$ then $Q'$ or $Q' \cup \{z\}$ has size $\le (n-1)/2$; if $D - z$ had a QK of size $(n-1)/2$ 1-dominating some $u \in N^-(z)$, it would 2-dominate $z$. Finally, if $N^+(w) = \{z\}$, deleting $\{z, w\}$ leaves a source-free digraph of odd order $n - 2$ with a QK $Q''$ of size $\le (n-3)/2$; if $Q''$ does not 2-dominate $w$, $Q'' \cup \{w\}$ is a QK of $D$ of size $\le (n-1)/2$; if $Q''$ 1-dominates $w$, $Q''$ 2-dominates $z$; if $Q''$ 2-dominates $w$ at distance 2, $Q'' \cup \{z\}$ is a QK of $D$ of size $\le (n-1)/2$. $\blacksquare$

### Theorem 1.3 (Partial Resolution of Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$)
**Statement.** Let $D = (V, A)$ be a finite loopless source-free digraph (digons allowed, sinks allowed) with $\Delta^+(D) \le 3$. Let $Z = \{z \in V : d^+(z) = 0\}$, $W = V \setminus Z$, $a(v) = |N^+(v) \cap W|$, and $b(v) = |N^+(v) \cap Z|$. If either $\min_{v \in W} a(v) = 0$ or $b_{\max} = \max_{v \in W} b(v) = 2$, then there exists $v \in W$ satisfying Clow's $t = 1$ criterion ($|E(v)| \ge |S(v)| + 1$, or $v \in N^+(S(v))$ and $|E(v)| \ge |S(v)|$).

**Proof.** Suppose for contradiction that Clow's $t = 1$ criterion fails for every $v \in W$.
1. If $a(v) = 0$ for some $v \in W$, then all out-neighbors of $v$ are sinks, so $S(v) = \emptyset$ and $|E(v)| = d^+(v) \ge 1 = |S(v)| + 1$, contradiction. Hence $a(v) \ge 1$ for all $v \in W$.
2. Now suppose $b_{\max} = 2$, and pick $v \in W$ with $b(v) = 2$. Since $a(v) \ge 1$ and $a(v) + b(v) \le 3$, we have $a(v) = 1$: write $N^+(v) = \{u, z_1, z_2\}$ with $u \in W$ and $z_1, z_2 \in Z$. Every $s \in S(v)$ has $N^-(s) \subseteq A(v) = \{u\}$, so $S(v) \subseteq N^+(u) \setminus \{v\}$ and $|S(v)| \le 3 \le 3 + |T(v)| = |E(v)|$ (where $T(v) = N^+(S(v)) \setminus N^+(v)$).
3. Failure at $v$ forces $|S(v)| = 3$, $|T(v)| = 0$, $v \notin N^+(S(v))$, and $S(v) = N^+(u)$ with $d^+(u) = 3$. Since $a(u) \ge 1$, at least one $w \in S(v) = N^+(u)$ lies in $W$. Since $|T(v)| = 0$ and $v \notin N^+(S(v))$, we have $N^+(w) \subseteq N^+(v) = \{u, z_1, z_2\}$. Because $a(w) \ge 1$ and $z_1, z_2 \in Z$, we must have $w \to u$ (already impossible in oriented graphs!).
4. Even with digons allowed, every $x \in S(v) = N^+(u)$ either is a sink ($N^+(x) = \emptyset$) or lies in $W$ and satisfies $N^+(x) \subseteq \{u, z_1, z_2\}$. Therefore $N^+(N^+(u)) \setminus N^+[u] \subseteq \{z_1, z_2\}$, so $|S(u)| \le 2 < 3 = d^+(u) \le |E(u)|$, contradiction at $u$. $\blacksquare$

---

## Section 2: Proofs and Obstructions for Target 2 ($\alpha(D) \le 2$ Bipartisan Game)

### Theorem 2.1 (Universal Deletion of Blocked Universal Vertices)
**Statement.** Let $D = (V, A)$ be any finite loopless digraph (digons allowed, arbitrary $\alpha(D)$). Suppose $u \in V$ satisfies $M(u) = \emptyset$ (i.e. $V \setminus \{u\} = N^-(u) \cup N^+(u)$) and $B(u) = N^-(u) \setminus N^{++}[u] \neq \emptyset$. Then every quasi-kernel $Q'$ of $D - u$ is a quasi-kernel of $D$.

**Proof.** Let $Q'$ be a QK of $D - u$; clearly $Q'$ is independent in $D$ and 2-dominates $V \setminus \{u\}$. Suppose for contradiction that $Q'$ does not 2-dominate $u$ in $D$. Then $Q' \cap N^-(u) = \emptyset$ and $N^+_{D-u}(Q') \cap N^-(u) = \emptyset$. Since $M(u) = \emptyset$, this forces $Q' \cup N^+_{D-u}(Q') \subseteq N^+(u)$. Pick $b \in B(u) \subseteq N^-(u) \setminus N^{++}[u]$. Because $b \notin N^+(u)$ (digons lie in $N^{++}[u]$), $b \notin Q' \cup N^+_{D-u}(Q')$. Since $Q'$ 2-dominates $b$ in $D - u$, there exists $y \in N^+_{D-u}(Q') \subseteq N^+(u)$ with $y \to b$. Then $u \to y \to b$, contradicting $b \notin N^{++}[u]$. $\blacksquare$

### Theorem 2.2 (Exact $M_{\mathrm{QK}}$-Completion Bipartisan Theorem for $\alpha(D) \le 2$)
**Statement.** Let $D = (V, A)$ be a finite loopless digraph with $\alpha(D) \le 2$ (digons allowed). For each $u \in V$, let $M_{\mathrm{QK}}(u) = \{x \in M(u) : \{u, x\} \in \mathcal{Q}(D)\}$. Suppose there exists an optimal strategy $p \in \Delta(V)$ of the skew-symmetric bipartisan game $M_{uv} = \mathbf{1}_{u\to v, v\not\to u} - \mathbf{1}_{v\to u, u\not\to v}$ ($p^T M \ge 0$) such that for every $u \in \mathrm{supp}(p)$:
- if $M(u) = \emptyset$, then $\{u\} \in \mathcal{Q}(D)$;
- if $M(u) \neq \emptyset$, then there exists $\nu_u \in \Delta(M_{\mathrm{QK}}(u))$ such that $\mathbb{P}_{x \sim \nu_u}(v \in N^+[x]) \ge 1/2$ for all $v \in M(u)$.
Then $D$ satisfies M-Completion Plain WLQK $\ge 1/2$.

**Proof.** Define a distribution $\mu$ on $\mathcal{Q}(D)$ by sampling $u \sim p$, returning $\{u\}$ if $M(u) = \emptyset$ and $\{u, x\}$ with $x \sim \nu_u$ if $M(u) \neq \emptyset$. By assumption, every sampled set is a valid QK of $D$. For any $v \in V$:
- if $u \in N^-[v]$, then $v \in N^+[u] \subseteq N^+[Q]$ with probability $1$;
- if $u \in M(v)$ (equivalently $v \in M(u)$), then $v \in N^+[x] \subseteq N^+[Q]$ with probability $\ge 1/2$.
Hence $\mathbb{P}_{Q \sim \mu}(v \in N^+[Q]) \ge p(N^-[v]) + \frac{1}{2} p(M(v)) = \frac{1}{2} + \frac{1}{2}(p^T M)_v + \frac{1}{2} p_v + \frac{1}{2} p(N^+(v) \cap N^-(v)) \ge \frac{1}{2}$. $\blacksquare$

### Sharp Obstructions to Naive Bipartisan Support on $\alpha(D) \le 2$
1. `G6_Blocked_OK` ($n = 6$, oriented, $\alpha = 2$, `adj = [8, 32, 1, 18, 3, 4]`): Unblocked set is $\{3, 4\}$, which supports no optimal bipartisan strategy; yet $p = (1/4, 0, 0, 1/4, 1/4, 1/4)$ satisfies Theorem 2.2 despite $B(0) = \{2\}$ and $B(5) = \{1\}$, giving $\min_v \mathbb{P}(v \in N^+[Q]) = 7/12 \ge 1/2$.
2. `G6_Bip_NoQK_A` ($n = 6$, oriented, sf, $\alpha = 2$, `adj = [12, 57, 2, 36, 9, 17]`): $u = 0$ has $M(0) = \emptyset, B(0) = \{4\}$ and belongs to $0/9$ QKs of $D$, yet every optimal bipartisan strategy has $p_0 > 0$ (e.g. $p = (1/4, 1/4, 3/8, 0, 0, 1/8)$). Verified Plain WLQK $\ge 1/2$ via $\frac{1}{2}\{1\} + \frac{1}{2}\{2, 4\}$.
3. `G6_Bip_NoQK_B` ($n = 6$, oriented, sf, $\alpha = 2$, `adj = [32, 1, 24, 16, 34, 6]`): $u = 4$ has $M(4) = \{0\}, B(4) = \{3\}, M_{\mathrm{QK}}(4) = \emptyset$ and belongs to $0$ QKs of $D$, yet $p = (2/7, 1/7, 2/7, 0, 1/7, 1/7)$ places $p_4 = 1/7$ on $u = 4$. Verified Plain WLQK $\ge 1/2$ via $\frac{1}{3}\{0, 2\} + \frac{1}{3}\{3, 5\} + \frac{1}{3}\{1, 2\}$.

---

## Section 3: Verification & Artifacts

- `scratch/sqk-lane-delta3-bipartisan/verify_all.py`: Exact integer / `Fraction` verifier checking $D_{15}$, $T_7 + 2\text{ sinks}$, $P_7^+$ FSQK $\le 3/7$ & WLQK $\ge 4/7$, tight $\Delta^+ \le 3$ witnesses, 500 random $\Delta^- \le 3$ checks of Theorem 1.1, and all three $n = 6$ $\alpha(D) \le 2$ witnesses (exit code 0).
- C++17 search and benchmark sources: `probe_delta3.cpp`, `sa_clow_delta3_deep.cpp`, `sa_clow_smooth.cpp`, `probe_delta4_sharp_and_lp.cpp`, `probe_alpha2_bipartisan.cpp`, `inspect_both_targets.cpp`, `probe_clow_and_alpha2_fix.cpp`, `probe_target1_sum_and_target2.cpp`.
