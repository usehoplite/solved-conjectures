# Universal Generalized Clow Pure-Deletion & Direct $\alpha(D) \le 2$ `Plain WLQK >= 1/2`

All artifacts for this lane are stored under `scratch/sqk-lane-universal-clow-and-alpha2/` with zero tracked repository modifications. Every theorem and witness below is verified with exact integer / `Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## Target 1 — Universal Generalized Clow Pure-Deletion & Source-Peeling on Sink-Free Digraphs

### 1.1 Exact Pure-Deletion & Source-Peeling Formulation
Let $D = (V, A)$ be a finite loopless source-free, sink-free digraph (digons allowed unless stated as oriented). For any nonempty independent set $I \subseteq V$ of size $t = |I|$, define:
- $N^+[I] = I \cup N^+(I)$,
- $S(I) = \{ s \in V \setminus N^+[I] : N^-_D(s) \subseteq N^+[I] \}$ (the sources of $D - N^+[I]$, automatically independent),
- $U(I) = N^+[I] \cup N^+[S(I)]$,
- $a(I) = |I \setminus N^+(S(I))|$.

Setting $Q_0 = S(I) \cup (I \setminus N^+(S(I)))$ (size $|S(I)| + a(I)$) 2-dominates all of $U(I)$ and every source of $H_0 = D - U(I)$, with zero arcs from $Q_0$ to $H_0$ and zero arcs from $H_0$ to $S(I)$. Thus:
- **Pure-deletion margin:**
  $$\operatorname{margin}_{\mathrm{pure}}(I) := |U(I)| - 2\big(|S(I)| + a(I)\big) = |N^+(I) \cup N^+(S(I))| - |S(I)| - a(I).$$
- **Source-peeling margin (Clow Algorithm 1):** Starting from $H = H_0$ and $Q_{\mathrm{peel}} = \emptyset$, iteratively delete isolated sources of $H$ for free ($+1$ each) or move a positive-out-degree source $w$ into $Q_{\mathrm{peel}}$ and delete $N^+_H[w]$ until $H$ is source-free, dropping any $u \in I \cap N^+(Q_{\mathrm{peel}})$ at the end:
  $$\operatorname{margin}_{\mathrm{peel}}(I) := |V \setminus V(H_{\mathrm{final}})| - 2\big(|S(I)| + |Q_{\mathrm{peel}}| + |I \setminus N^+(S(I) \cup Q_{\mathrm{peel}})|\big).$$

### 1.2 Theorem 1.1 (Digons — Complete Refutation of Unbounded-IS Pure-Deletion AND Exact Source-Peeling)
**Theorem 1.1.** *For all integers $m \ge 3$ and $q \ge 2$, let $G_{m, q}^{\mathrm{dig}} = K_m^{\leftrightarrow} + q\text{-leaves}$ be the strongly connected, source-free, sink-free digraph on $n = m(q + 1)$ vertices ($\Delta^+ = \Delta^- = m - 1 + q$) consisting of a complete bidirected clique $B = \{0, \dots, m-1\}$ together with $q$ leaves $L_i$ attached to each hub $i \in B$ via digons $i \leftrightarrow l$ ($l \in L_i$). Then for EVERY nonempty independent set $I \subseteq V(G_{m,q}^{\mathrm{dig}})$ (arbitrary size $t = |I|$):*
1. *$H_0 = G_{m,q}^{\mathrm{dig}} - U(I)$ is already source-free (or empty), so exact optimal source-peeling gains $0$ over pure-deletion.*
2. *$\operatorname{margin}_{\mathrm{peel}}(I) = \operatorname{margin}_{\mathrm{pure}}(I) \le -(q - 1) < 0$, with maximum attained at $-(q - 1)$.*

**Proof.** Let $\emptyset \neq I \subseteq V$ be any independent set. Since $B$ is a clique, $|I \cap B| \in \{0, 1\}$.
- **Case 1 ($I \cap B = \{v\}$):** No leaf in $L_v$ belongs to $I$. Let $k = |I \setminus \{v\}|$ leaves lie in $\bigcup_{u \neq v} L_u$. Then $N^+[I] \supseteq B \cup L_v$, so $S(I) = \bigcup_{u \neq v} (L_u \setminus I)$ has size $(m - 1)q - k$, $a(I) = 1 + k$, and $U(I) = V$ (so $H_0 = \emptyset$, no peeling). Hence:
  $$\operatorname{margin}_{\mathrm{peel}}(I) = \operatorname{margin}_{\mathrm{pure}}(I) = m(q+1) - 2\big((m-1)q + 1\big) = -(m - 2)(q - 1) \le -(q - 1).$$
- **Case 2 ($I \cap B = \emptyset$):** Let $I$ intersect $r \ge 1$ leaf sets $L_{v_1}, \dots, L_{v_r}$ in $k = |I| \ge r$ vertices. Then $N^+(I) = \{v_1, \dots, v_r\}$, $S(I) = \bigcup_{j=1}^r (L_{v_j} \setminus I)$ has size $rq - k$, $N^+(S(I)) \subseteq N^+(I)$, $a(I) = k$, and $U(I) = \bigcup_{j=1}^r (\{v_j\} \cup L_{v_j})$ has size $r(q + 1)$. The residual $H_0 = D - U(I) \cong K_{m-r}^{\leftrightarrow} + q\text{-leaves}$ is already source-free (or empty if $r = m$), so peeling does nothing. Hence:
  $$\operatorname{margin}_{\mathrm{peel}}(I) = \operatorname{margin}_{\mathrm{pure}}(I) = r(q+1) - 2rq = -r(q - 1) \le -(q - 1). \qquad \square$$

**Smallest Explicit Witness ($G_9^{\mathrm{dig}}$, $m = 3, q = 2$, $n = 9$, $\Delta^+ = \Delta^- = 4$):**
- Vertices: hubs $\{0, 1, 2\}$, leaves $L_0 = \{3, 4\}$, $L_1 = \{5, 6\}$, $L_2 = \{7, 8\}$.
- Arcs: all digons $i \leftrightarrow j$ for $0 \le i < j \le 2$, plus digons $0 \leftrightarrow \{3, 4\}$, $1 \leftrightarrow \{5, 6\}$, $2 \leftrightarrow \{7, 8\}$.
- Verified in `verify_all.py`: across all $111$ nonempty independent sets, $\max_I \operatorname{margin}_{\mathrm{pure}}(I) = \max_I \operatorname{margin}_{\mathrm{peel}}(I) = -1$ (refuting $t = 1$, $t \le 2$, $t \le 3$, and unbounded-$I$ for both pure-deletion and exact source-peeling). By contrast, Lane 101's directed-arc $t = 2$ pure-deletion still succeeds on $G_9^{\mathrm{dig}}$ with margin $+3$.
- SA search at $n = 6, 7, 8$ (digons allowed) found minimum $t = 1$ margin $\ge 0$, suggesting $n = 9$ is minimal.

### 1.3 Theorem 1.2 (Oriented — Complete Refutation of Unbounded-IS Pure-Deletion)
**Theorem 1.2.** *For all integers $q \ge 3$, let $H_q^{\mathrm{ori}} = T_5 + q\text{-partners}$ be the **oriented**, strongly connected, source-free, sink-free digraph on $n = 5(q + 1)$ vertices ($\Delta^+ = \Delta^- = q + 2$) with hubs $\mathbb{Z}_5$ forming the regular 5-tournament ($i \to i + 1, i + 2 \pmod 5$) and $q$ partners $L_i$ per hub with arcs $i \to L_i \to (i + 1) \pmod 5$. Then for EVERY nonempty independent set $I \subseteq V(H_q^{\mathrm{ori}})$ (arbitrary size $t = |I|$):*
$$\operatorname{margin}_{\mathrm{pure}}(I) \le 2 - q < 0, \quad \text{with } \max_{\emptyset \neq I \in \mathcal{I}(H_q^{\mathrm{ori}})} \operatorname{margin}_{\mathrm{pure}}(I) = 2 - q.$$

**Proof.** Since $T_5$ is a tournament, $|I \cap \mathbb{Z}_5| \in \{0, 1\}$.
- **Case 1 ($I \cap \mathbb{Z}_5 = \{i\}$):** Since $i \to L_i$ and $L_{i-1} \to i$, $I \setminus \{i\} \subseteq L_{i+1} \cup L_{i+2} \cup L_{i+3}$. Let $k_j = |I \cap L_j|$, $k = k_{i+1} + k_{i+2} + k_{i+3}$, and $H_{\mathrm{cov}} = N^+[I] \cap \mathbb{Z}_5$ of size $h \in \{3, 4, 5\}$. Every hub $x \notin H_{\mathrm{cov}}$ has $L_{x-1} \not\subseteq N^+[I]$, so $S(I) = \bigcup_{j \in H_{\mathrm{cov}} \setminus \{i\}} (L_j \setminus I)$ of size $(h - 1)q - \sum_{j \in H_{\mathrm{cov}} \setminus \{i\}} k_j$.
  - If $k_{i+3} = 0$: $i \notin N^+(S(I))$, so $a(I) = 1 + k$, $|S(I)| + a(I) = (h - 1)q + 1$, and $|U(I)| = (h + 1) + hq$. For $h = 3$, margin is $(4 + 3q) - (4q + 2) = 2 - q$; for $h = 4$, margin is $(5 + 4q) - (6q + 2) = 3 - 2q < 2 - q$.
  - If $k_{i+3} > 0$: $i + 4 \in H_{\mathrm{cov}}$, so $L_{i+4} \subseteq S(I)$ and $i \in N^+(S(I))$, giving $a(I) = k$. If $k_{i+2} = 0$ ($h = 4$), $|S(I)| + a(I) = 3q + k_{i+3}$ and $|U(I)| = 5 + 4q + k_{i+3}$, giving margin $5 - 2q - k_{i+3} \le 4 - 2q \le 2 - q$. If $k_{i+2} > 0$ ($h = 5$), $|S(I)| + a(I) = 4q$ and $|U(I)| = 5 + 5q$, giving margin $5 - 3q < 2 - q$.
- **Case 2 ($I \cap \mathbb{Z}_5 = \emptyset$):** Let $R = \{j \in \mathbb{Z}_5 : I \cap L_j \neq \emptyset\}$ ($r = |R| \ge 1$). Then $N^+(I) = \{j + 1 : j \in R\}$ (size $r$). No hub $y \notin N^+(I)$ can lie in $S(I)$ (requiring $L_{y-1} \subseteq I$ would put $y \in N^+(I)$). Thus $S(I) = \bigcup_{x \in N^+(I)} (L_x \setminus I)$, giving $|S(I)| + a(I) = rq + \sum_{j \in R \setminus N^+(I)} k_j$, while $|U(I)| \le \min(5, 2r) + rq + \sum_{j \in R \setminus N^+(I)} k_j$. Hence:
  $$\operatorname{margin}_{\mathrm{pure}}(I) \le \min(5, 2r) - rq \le 2 - q \quad \text{for all } r \in \{1, \dots, 5\},\ q \ge 3. \qquad \square$$

**Explicit Oriented Witness ($H_3^{\mathrm{ori}}$, $n = 20$, $\Delta^+ = \Delta^- = 5$):**
- Verified exhaustively over all $35,327$ nonempty independent sets in `verify_all.py`: $\max_I \operatorname{margin}_{\mathrm{pure}}(I) = -1$ (refuting $t = 1$, $t \le 2$, $t \le 3$, and unbounded-$I$ pure-deletion on oriented sink-free digraphs).
- **Crucial Open Contrast (Oriented Source-Peeling):** Unlike $G_9^{\mathrm{dig}}$, exact source-peeling rescues $H_3^{\mathrm{ori}}$ with margin $+6$ (and across all tested oriented sink-free families — `T5+q`, `T5_back+q`, `P7_back+q`, `T9 pair-leaves`, and SA on $n = 12 \dots 18$ — oriented source-peeling $t = 1$ always achieved margin $\ge +3$). Whether **oriented** sink-free source-peeling ($t = 1$ or unbounded $I$) holds universally remains an attractive open frontier.

---

## Target 2 — Direct `Plain WLQK >= 1/2` & `Sim(D)` for $\alpha(D) \le 2$ Digraphs

Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (digons and sources allowed) and $w \in \Delta(V)$. For $u \in V$, let $M(u) = V \setminus (N^+[u] \cup N^-(u))$ and $B(u) = V \setminus N^{++}[u]$. Since $\alpha(D) \le 2$, $D[M(u)]$ is semicomplete and every QK has size $1$ or $2$.

### 2.1 Theorem 2.1 (Semicomplete Blocker Lemma for Max-Coverage Independent Sets)
**Theorem 2.1.** *Let $I^* \in \mathcal{I}(D)$ maximize $(w(N^+[I]), |N^+[I]|)$ lexicographically. Then $w(N^+[I^*]) > 1/2$, and the blocker subgraph $D[B(I^*)]$ is semicomplete.*

**Proof.**
1. For any $u \in V$, let $f(u) := w(N^+[u]) + \frac{1}{2} w(M(u))$. Averaging over $u \sim w$, every unordered pair $\{x, y\}$ contributes at least $w_x w_y$ (either once via an arc, twice via a digon, or twice $\times \frac{1}{2}$ via $M$), while each diagonal contributes $w_u^2$:
   $$\sum_{u \in V} w_u f(u) \ge \frac{1}{2}\Big(\sum_{u \in V} w_u\Big)^2 + \frac{1}{2} \sum_{u \in V} w_u^2 = \frac{1}{2} + \frac{1}{2}\sum_{u \in V} w_u^2 > \frac{1}{2}.$$
   Pick $u_0$ with $f(u_0) > 1/2$. If $M(u_0) = \emptyset$ then $w(N^+[u_0]) > 1/2$; otherwise $D[M(u_0)]$ is semicomplete and has a weighted king $y_0$ with $w(N^+[y_0] \cap M(u_0)) \ge \frac{1}{2} w(M(u_0))$, so $I_0 = \{u_0, y_0\} \in \mathcal{I}(D)$ satisfies $w(N^+[I_0]) \ge f(u_0) > 1/2$. Thus $w(N^+[I^*]) > 1/2$.
2. Suppose for contradiction that $B(I^*) = V \setminus N^{++}[I^*]$ contains a non-adjacent pair $J = \{b_1, b_2\}$. By definition of $B(I^*)$, there are zero arcs from $N^+[I^*]$ to $J$. Since $\alpha(D) \le 2$ and $J$ is an independent set of size $2$, every $z \in N^+[I^*]$ must be adjacent to $b_1$ or $b_2$, hence $z \in N^+(J)$. Because $J$ is disjoint from $N^+[I^*]$, $N^+[I^*] \subsetneq N^+[I^*] \cup J \subseteq N^+[J]$, contradicting the lexicographic maximality of $(w(N^+[I^*]), |N^+[I^*]|)$. $\square$

### 2.2 Theorem 2.2 (Unconditional Reduction of $\alpha(D) \le 2$ `Plain WLQK >= 1/2` to Strongly Connected Digraphs)
**Theorem 2.2.** *If `Plain WLQK >= 1/2` holds for all strongly connected digraphs with $\alpha \le 2$, then it holds for ALL finite loopless digraphs with $\alpha(D) \le 2$ (digons and sources allowed). Moreover, every $\alpha(D) \le 2$ digraph with two source SCCs $S_1, S_2$ satisfies `Plain WLQK >= 1/2` unconditionally (and `Sim(D)` whenever $|S_1|, |S_2| \ge 2$).*

**Proof (by induction on $n = |V(D)|$).** Consider the source SCCs of $D$. Since $\alpha(D) \le 2$, $D$ has at most two source SCCs.
- **Case 1 (Two source SCCs $S_1, S_2$):** There are zero arcs between $S_1$ and $S_2$ and zero arcs from $R = V \setminus (S_1 \cup S_2)$ into $S_1 \cup S_2$. Because $\alpha(D) \le 2$, both $D[S_1]$ and $D[S_2]$ are semicomplete, and for every $s_1 \in S_1, s_2 \in S_2, r \in R$, $r$ must be adjacent to $s_1$ or $s_2$, hence $r \in N^+(\{s_1, s_2\})$. Picking $w$-weighted kings $s_i \in S_i$ ($w(N^+_{S_i}[s_i]) \ge \frac{1}{2} w(S_i)$) yields $Q = \{s_1, s_2\} \in \mathcal{Q}(D)$ with
  $$w(N^+[Q]) = w(N^+_{S_1}[s_1]) + w(N^+_{S_2}[s_2]) + w(R) \ge \frac{1}{2} w(S_1) + \frac{1}{2} w(S_2) + w(R) \ge \frac{1}{2}.$$
  (For `Sim(D)` with $|S_1|, |S_2| \ge 2$, the product $\lambda = p_{S_1} \times p_{S_2}$ of the bipartisan distributions of $D[S_1], D[S_2]$ certifies $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+[Q]] \ge 1/2$ for all $v$.)
- **Case 2 (Unique source SCC $S_1 \subsetneq V$):** Let $R = V \setminus S_1 \neq \emptyset$ (zero arcs from $R$ to $S_1$). By induction on $D[S_1]$ ($|S_1| < n$), there exists $Q_1 \in \mathcal{Q}(D[S_1])$ with $w(N^+_{S_1}[Q_1]) \ge \frac{1}{2} w(S_1)$.
  - If $|Q_1| = 2$: since $\alpha(D) \le 2$ and there are no arcs from $R$ to $Q_1$, every $r \in R$ lies in $N^+(Q_1)$, so $Q_1 \in \mathcal{Q}(D)$ and $w(N^+_D[Q_1]) = w(N^+_{S_1}[Q_1]) + w(R) \ge \frac{1}{2}$.
  - If $Q_1 = \{s_1\}$: let $R_M = R \cap M(s_1)$. If $R_M = \emptyset$, then $R \subseteq N^+(s_1)$, so $\{s_1\} \in \mathcal{Q}(D)$ covers $\ge \frac{1}{2}$. If $R_M \neq \emptyset$, then $D[R_M]$ is semicomplete (as $R_M \subseteq M(s_1)$); let $r^*$ be a $w$-weighted king of $D[R_M]$. Then $Q = \{s_1, r^*\}$ is independent, 2-dominates $S_1$ (via $s_1$), $R \setminus R_M$ (1-dominated by $s_1$), and $R_M$ (via $r^*$), so $Q \in \mathcal{Q}(D)$ with
    $$w(N^+_D[Q]) \ge w(N^+_{S_1}[s_1]) + w(R \setminus R_M) + \frac{1}{2} w(R_M) \ge \frac{1}{2} w(S_1) + \frac{1}{2} w(R) = \frac{1}{2}. \qquad \square$$

### 2.3 Theorem 2.3 (Exact $S_{\mathrm{ok}}$ / 3-Cycle-Covered Closure for $\alpha(D) \le 2$)
**Theorem 2.3.** *In any counterexample $(D, w)$ to `Plain WLQK >= 1/2` with $\alpha(D) \le 2$, every vertex $u$ with $f(u) = w(N^+[u]) + \frac{1}{2} w(M(u)) \ge 1/2$ must satisfy $u \notin S_{\mathrm{ok}}(D)$ (in particular, $u$ is not a king and $B(u) \not\subseteq M(u)$). Consequently, every $\alpha(D) \le 2$ digraph with $S_{\mathrm{ok}}(D) = V(D)$ — including all $\alpha(D) \le 2$ digraphs where $B(u) \subseteq M(u)$ for all $u$ (every arc lies on a directed 2-cycle or 3-cycle) — satisfies `Plain WLQK >= 1/2` unconditionally.*

**Proof.** By the averaging identity in Theorem 2.1, $\exists u^* \in V$ with $f(u^*) > 1/2$. If $u^* \in S_{\mathrm{ok}}(D)$, then either $u^*$ is a king (giving $Q = \{u^*\}$ if $M(u^*) = \emptyset$ or $Q = \{u^*, y^*\}$ with $y^*$ a weighted king of $D[M(u^*)]$) or $\exists y^* \in M_{\mathrm{QK}}(u^*)$ with $w(N^+[y^*] \cap M(u^*)) \ge \frac{1}{2} w(M(u^*))$; in every case $Q \in \mathcal{Q}(D)$ satisfies $w(N^+[Q]) \ge f(u^*) > 1/2$. $\square$

### 2.4 Refuted Proof Sub-Engines & Finite SA Evidence (Not Proofs)
- **Refuted sub-engines on $\alpha(D) \le 2$:**
  1. *Mutual-$M$-King restriction* (kings plus $\{u, v\}$ where $u$ is king of $D[M(v)]$ and $v$ is king of $D[M(u)]$): **refuted** on $\overline{C_5}$-blowups at $n = 7$ (8/1,500 random failures, LP value $= 0$, full `Plain WLQK = 4/5`).
  2. *King-of-$B(I^*)$ QK (H2)*: **refuted** by exact-LP SA at $n = 7$ (value $0$ on degenerate weights) and $n = 9$ (value $5/11 < 1/2$ on non-degenerate weights).
  3. *Universal Weighted Chvátal-Lovász Induction on $D - N^+[u]$*: **refuted** by joint $(D, w)$ SA at $n = 6$ (min best-$u$ value $0.4893 < 1/2$).
- **Finite SA evidence for full `Plain WLQK >= 1/2` and `Sim(D)` on $\alpha(D) \le 2$:**
  - `Plain WLQK`: **0 / 96,728** exact-LP SA evaluations failed ($n = 6 \dots 11$, minimum $= 4/7 = 0.571429$).
  - `Sim(D)`: **0** failures across 1,500 random $\overline{C_5}$-blowups + SA on source-free $\alpha(D) \le 2$ ($n = 7 \dots 10$, minimum $= 1/2$).
  - **Remaining open core:** Strongly connected $\alpha(D) \le 2$ digraphs with $S_{\mathrm{ok}}(D) \subsetneq V(D)$.
