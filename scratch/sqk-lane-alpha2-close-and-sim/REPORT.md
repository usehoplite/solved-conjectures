# Lane 117 Report: Complete $k$-Partite ($k \le 6$) 2-Disjoint-QK $N^+$-Cover, $\alpha(D) \le 2$ `Plain WLQK >= 1/2` Closures, and 5/6-Colorable `Sim(D)`

All artifacts live under `scratch/sqk-lane-alpha2-close-and-sim/` with zero tracked repository file modifications. Every theorem, sharpness witness, and exact LP certificate is verified in exact integer/`Fraction` arithmetic by `verify_all.py` (exit code 0).

---

## Summary of Results

### Proved Unconditional Theorems (Arbitrary Digons & Arbitrary Sinks Allowed)

1. **Theorem 1 (Complete $k$-Partite 2-Disjoint-QK $N^+$-Cover for $k \le 6$, Sharp at $k = 7$):**
   Every finite loopless **source-free complete $k$-partite digraph** $D$ with $k \le 6$ (arbitrary digons and arbitrary sinks allowed) admits **two disjoint quasi-kernels** $Q_1, Q_2 \in \mathcal{Q}(D)$ with $N^+[Q_1] \cup N^+[Q_2] = V(D)$ (hence `Sim(D)` and Arbitrary-Sink Integral SQK). Sharp at $k = 7$ via the Paley tournament $P_7$.
   - **Theorem 1B (Arbitrary-$k$ Source-Quotient Closure):** For **all $k \ge 2$**, whenever the quotient semicomplete digraph $T(D)$ on the parts has a source $s$, $D$ admits two disjoint quasi-kernels $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V(D)$ (either $\{C_s, C_j\}$ for some $j \neq s$, or $\{Q_1, C_s \setminus Q_1\}$ for any inclusion-minimal QK $Q_1 \subseteq C_s$).
2. **Theorem 2 ($\alpha(D) \le 2$ Dominating-$M(u)$ / $(K_1 \cup \vec{C}_3)$-Free / $\Delta(\overline{D}) \le 2$ Closure):**
   For any $\alpha(D) \le 2$ digraph $D$ (arbitrary digons & sources/sinks) and any vertex $u \in V(D)$ whose semicomplete non-neighborhood $D[M(u)]$ has a dominating vertex $v^* \in M(u)$ ($N^+[v^*] \supseteq M(u)$), **either $u \in S_{\mathrm{ok}}(D)$ or $u$ is $B$-covered**.
   - **Corollary 2.1 ($\Delta(\overline{D}) \le 2$):** Every $\alpha(D) \le 2$ digraph whose non-edge graph has maximum degree $\le 2$ (equivalently, $\overline{D}$ is a disjoint union of paths and cycles of length $\ge 4$) reduces via exhaustive $B$-covered deletion to $S_{\mathrm{ok}}(D^*) = V(D^*)$, and hence satisfies **`Plain WLQK >= 1/2`**, **`Sim(D)`** (when source-free), and **Arbitrary-Sink Integral SQK** unconditionally.
   - **Corollary 2.2 ($(K_1 \cup \vec{C}_3)$-Free $\alpha(D) \le 2$):** Every $\alpha(D) \le 2$ digraph containing no induced $K_1 \cup \vec{C}_3$ (equivalently, $D[M(u)]$ has no directed 3-cycle for all $u$) reduces via exhaustive $B$-covered deletion to $S_{\mathrm{ok}}(D^*) = V(D^*)$, and hence satisfies **`Plain WLQK >= 1/2`**, **`Sim(D)`**, and **Arbitrary-Sink Integral SQK** unconditionally.
   - **Sharpness ($W_7^{\mathrm{sharp}}$):** At $\Delta(\overline{D}) = 3$ with $M(0) = \vec{C}_3$, an explicit 7-vertex oriented co-bipartite digraph has $u = 0$ non-$B$-covered and $M_{\mathrm{QK}}(0) = \emptyset$ ($0 \notin S_{\mathrm{ok}}$), while full `Plain WLQK = 2/3 >= 1/2`.
3. **Theorem 3 (Bipartisan Support Closure for $\alpha(D) \le 2$):**
   For any $\alpha(D) \le 2$ digraph $D$ and any optimal strategy $p^* \in \Delta(V)$ of the skew-symmetric game $M_{u,v} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$, if $\operatorname{supp}(p^*) \subseteq S_{\mathrm{ok}}(D)$, then $\mu = \sum_{u \in \operatorname{supp}(p^*)} p^*(u) \mu_u$ is an explicit weight-independent `Plain WLQK >= 1/2` distribution on $\mathcal{Q}(D)$ (strictly extending Lane 113 Thm 2.3, as witnessed by $W_7^{\mathrm{sharp}}$ where $S_{\mathrm{ok}} \subsetneq V$ yet $\operatorname{supp}(p^*) = \{1, 2, 3\} \subseteq S_{\mathrm{ok}}$).
4. **Theorem 4 (Exact Equivalence `Plain WLQK >= 1/2` $\iff$ `Sim(D)` for ALL Source-Free $\alpha(D) \le 2$ Digraphs):**
   For every source-free $\alpha(D) \le 2$ digraph $D$ (including $n = 2, 3$), `Plain WLQK >= 1/2` implies `Sim(D)` (and hence Arbitrary-Sink Integral SQK via Lane 111 Thm 2.2).

### Finite Search Evidence (Not Proof)

- **Full $\alpha(D) \le 2$ `Plain WLQK >= 1/2`:** **0 / 233,346** exact-LP SA counterexamples across three independent campaigns:
  - `sa_alpha2_wlqk.cpp` ($n = 7 \dots 14$, strongly connected, oriented & digons, co-bipartite & general): **110,274** evals, 0 CEs; new non-tournament minimum **`9/16 = 0.5625`** at $n = 10$ (strictly below Lane 113's `4/7`, certified in exact `Fraction` primal/dual arithmetic).
  - `sa_alpha2_tourney_seed.cpp` ($n = 7, 9, 11, 13$, seeded from regular tournaments $T_n$ & Paley $P_7, P_{11}$): **78,946** evals, 0 CEs; every non-tournament $\alpha = 2$ digraph stayed strictly above the regular tournament value $\frac{n+1}{2n}$.
  - `sa_alpha2_qkfree.cpp` ($n = 8, 10, 12, 14$, adversarially targeting QK-free vertices & $B$-covered-irreducibility): **44,126** evals, 0 CEs (`min = 4/7`).
- **Heavy-vertex invariant `HA`** ($\exists u$ with $f(u) \ge 1/2$ and $\Phi_w(u) \ge 1/2$): **0 / 328,576** SA failures (`sa_alpha2_deep.cpp`, $n = 7 \dots 12$, `min = 0.5957`).
- **Co-bipartite King-Pair sub-family (Refuted):** Restricting QKs of $V = K_1 \sqcup K_2$ to global kings plus $\{k_1, k_2\}$ (kings of $K_1, K_2$) fails (`537 / 12,000` failures, `min = 0` in `probe_cobip_kingpairs.cpp`).
- **Complete $k$-Partite ($k = 2 \dots 6$) Constructive Stress Test:** **38,883 / 38,883** random + **65,624 / 65,624** forced source-in-$T(D)$ instances passed with **0 failures**.
- **5-Colorable & 6-Colorable `Sim(D)` SA:** **0 / 20,197** failures for 5-colorable ($n = 7 \dots 11$, `min_sim = 5/8 = 0.625`) and **0 / 21,368** failures for 6-colorable ($n = 7 \dots 11$, `min_sim = 3/5 = 0.600`).

---

## Complete Proofs

### Proof of Theorem 1 & Theorem 1B (Complete $k$-Partite 2-Disjoint-QK $N^+$-Cover)

Let $D = (V, A)$ be a finite loopless source-free complete $k$-partite digraph with nonempty parts $C_1, \dots, C_k$ (digons and sinks allowed). Define the quotient digraph $T = T(D)$ on $\{1, \dots, k\}$ by
$$i \to_T j \iff C_j \subseteq N^+_D(C_i).$$

**Lemma 1.1 ($T$ is semicomplete).** For any $i \neq j$, if $i \not\to_T j$, then there exists $y \in C_j \setminus N^+_D(C_i)$. Because every pair in $C_i \times C_j$ is adjacent in $D$, $y \to_D x$ for all $x \in C_i$, so $C_i \subseteq N^+_D(y) \subseteq N^+_D(C_j)$, giving $j \to_T i$. $\square$

**Lemma 1.2 (King lifting).** If $i$ is a king of $T$, then $C_i$ is a quasi-kernel of $D$.
*Proof.* $C_i$ is independent. Take any $v \in C_\ell$: if $\ell = i$, $v \in C_i$; if $i \to_T \ell$, $v \in C_\ell \subseteq N^+_D(C_i)$; if $i \to_T m \to_T \ell$, then $v \in C_\ell \subseteq N^+_D(C_m)$ gives $w \in C_m$ with $w \to_D v$, and $w \in C_m \subseteq N^+_D(C_i)$ gives $u \in C_i$ with $u \to_D w$, so $v \in N^{++}_D(C_i)$. $\square$

**Case 1: $T$ is source-free (requires $k \le 6$).**
Let $S \subseteq V(T)$ be the unique source SCC of the semicomplete digraph $T$. Since $T$ is source-free, $|S| \ge 2$ (digons allow $|S| = 2$). Every $i \in S$ dominates $V(T) \setminus S$, so any king of $T[S]$ is a king of $T$ and $N^+_T[i] \supseteq V(T) \setminus S$. It suffices to find two distinct kings $u, v$ of $T[S]$ with $N^+_S[u] \cup N^+_S[v] = S$.

Pick $u \in S$ maximizing $d^+_S(u)$. Then $u$ is a king of $T[S]$ (any $w \in S \setminus N^{++}_S[u]$ beats $u$ and all of $N^+_S(u)$, contradicting maximality of $d^+_S(u)$). Since $\sum_{x \in S} d^+_S(x) \ge \binom{|S|}{2}$, we have $d^+_S(u) \ge \lceil (|S|-1)/2 \rceil$. Let $R := S \setminus N^+_S[u]$; since $|S| \le 6$, $|R| = |S| - 1 - d^+_S(u) \le \lfloor (|S|-1)/2 \rfloor \le 2$.
- **Subcase 1a ($|R| = 0$):** Since $|S| \ge 2$ and $T[S]$ is strongly connected, $u$ has an in-neighbor $w \in S$. A king $v$ of $T[S] - N^+_S[w]$ satisfies $v \neq u$ (as $u \in N^+_S[w]$) and $v \to_T w$ (as $T[S]$ is semicomplete and $v \notin N^+_S[w]$), so $v$ is a second king of $T[S]$ and $N^+_S[u] \cup N^+_S[v] = S$.
- **Subcase 1b ($|R| = 1$, say $R = \{x\}$):** Set $Z := N^-_S[x] \ni x$. Note $u \notin Z$ since $x \notin N^+_S[u]$. Let $v$ be a king of the semicomplete digraph $T[Z]$. Then $v \neq u$, $x \in N^+_S[v]$, and $v$ 2-dominates $Z$ (inside $T[Z]$) as well as $N^+_S(x)$ (directly if $v = x$, or via $v \to_T x \to_T N^+_S(x)$). Since $S = Z \cup N^+_S(x)$, $v$ is a king of $T[S]$ with $N^+_S[u] \cup N^+_S[v] = S$.
- **Subcase 1c ($|R| = 2$, say $R = \{x, y\}$ with $x \to_T y$):** If $x$ is a king of $T[S]$, take $v = x$. Otherwise, there exists $z \in S \setminus N^{++}_S[x]$; since $T[S]$ is semicomplete, $z \to_T x$ and $z \to_T w$ for all $w \in N^+_S(x) \ni y$. Thus $Z := N^-_S(x) \cap N^-_S(y)$ is nonempty ($z \in Z$) and $u \notin Z$. Let $v$ be a king of $T[Z]$. Then $v \neq u$, $v \to_T x, y$ (so $R \subseteq N^+_S(v)$), and $v$ 2-dominates $Z$ (inside $T[Z]$) plus $\{x, y\} \cup N^+_S(x) \cup N^+_S(y)$ (via $v \to_T x, y$). Every $w \in S \setminus (\{x, y\} \cup N^+_S(x) \cup N^+_S(y))$ satisfies $x \not\to_T w$ and $y \not\to_T w$, hence $w \to_T x, y$, so $w \in Z$. Thus $v$ is a king of $T[S]$ with $N^+_S[u] \cup N^+_S[v] = S$.

By Lemma 1.2, $Q_1 = C_u$ and $Q_2 = C_v$ are disjoint QKs of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$.

**Case 2: $T$ has a source $s$ (holds for ALL $k \ge 2$, proving Theorem 1B).**
Then $s \to_T j$ for all $j \neq s$, so $N^+_D[C_s] = V(D)$ and $C_s \in \mathcal{Q}(D)$. Let $B := V(D) \setminus C_s$.
- **Subcase 2a:** Some $C_j$ ($j \neq s$) is a QK of $D$. Then $Q_1 = C_s, Q_2 = C_j$ work immediately.
- **Subcase 2b:** No $C_j$ ($j \neq s$) is a QK of $D$. Since every nonempty independent set of $D$ lies in a single part, every QK of $D$ is a subset of $C_s$. First, for **every** $w \in B$, applying Chvátal–Lovász to $D - N^+_D[w]$ gives a QK $Q'$ of $D - N^+_D[w]$; if $Q' \not\to_D w$, then $Q' \cup \{w\} \in \mathcal{Q}(D)$ contains $w \notin C_s$, impossible. Hence $Q' \to_D w$, so $Q' \in \mathcal{Q}(D)$ with $Q' \subseteq C_s \setminus N^+_D(w)$, whence **$C_s \setminus N^+_D(w) \in \mathcal{Q}(D)$ for every $w \in B$**.

  Let $Q_1 \subseteq C_s$ be an inclusion-minimal QK of $D$, and set $Q_2 := C_s \setminus Q_1$. Picking any $x \in Q_1$ and any $w \in N^-_D(x) \subseteq B$ (as $D$ is source-free) shows $C_s \setminus N^+_D(w) \subseteq C_s \setminus \{x\}$ is a QK, so $Q_1 \neq C_s$ and $Q_2 \neq \emptyset$. Suppose for contradiction that $U := V(D) \setminus N^{++}_D[Q_2] \neq \emptyset$.
  - If $x \in U \cap C_s$, then $x \in Q_1$; pick $w \in N^-_D(x) \subseteq B$. Since $x \notin N^{++}_D[Q_2]$, $w \notin N^+_D(Q_2)$, so $w \to_D y$ for all $y \in Q_2$. Hence $Q_2 \cup \{x\} \subseteq N^+_D(w) \cap C_s$, so $C_s \setminus N^+_D(w) \subseteq Q_1 \setminus \{x\} \subsetneq Q_1$, contradicting inclusion-minimality of $Q_1$.
  - Therefore $U \subseteq B$. For any $v \in U$ (say $v \in C_j$, $j \neq s$), we have $v \to_D y$ for all $y \in Q_2$ and $v \to_D w$ for all $w \in N^+_D(Q_2) \setminus C_j$ (as $v \notin N^{++}_D[Q_2]$). Thus every $z \in V(D) \setminus (U \cup C_j) \subseteq N^{++}_D[Q_2]$ is either in $Q_2 \cup (N^+_D(Q_2) \setminus C_j)$ (1-dominated by $v$) or has an in-neighbor $w \in N^+_D(Q_2)$ (giving $z \in N^+_D(C_j)$ if $w \in C_j$, or $v \to_D w \to_D z$ if $w \notin C_j$). So $C_j$ 2-dominates $V(D) \setminus U$.
  - Finally, let $Q_U \subseteq C_{j^*} \cap U$ ($j^* \neq s$) be a QK of $D[U]$; picking any $v^* \in Q_U$, $C_{j^*}$ 2-dominates both $U$ and $V(D) \setminus U$, so $C_{j^*} \in \mathcal{Q}(D)$, contradicting Subcase 2b!

  Hence $Q_1, Q_2$ are disjoint QKs of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = N^+_D[C_s] = V(D)$. $\blacksquare$

---

### Proof of Theorem 2, Corollaries 2.1–2.2, Theorem 3, and Theorem 4 ($\alpha(D) \le 2$)

**Proof of Theorem 2.** Let $D$ have $\alpha(D) \le 2$ and suppose $D[M(u)]$ has a dominating vertex $v^* \in M(u)$ ($M(u) \subseteq N^+_D[v^*]$).
- If $v^* \in M_{\mathrm{QK}}(u)$, then $\{u, v^*\} \in \mathcal{Q}(D)$ covers 100% of $M(u)$ ($\ge 1/2$), so $u \in S_{\mathrm{ok}}(D)$.
- If $v^* \notin M_{\mathrm{QK}}(u)$, then there exists $b \in B(u) \cap B(v^*)$. Since $b \notin N^{++}_D[v^*]$ and $M(u) \subseteq N^+_D[v^*]$, no vertex $x \in M(u)$ can satisfy $x = b$ or $x \to_D b$ (else $v^* \to_D x \to_D b$ or $v^* \to_D b$ gives $b \in N^{++}_D[v^*]$). Hence $N^-_D[b] \cap M(u) = \emptyset$, so $u$ is $B$-covered by $b$. $\square$

**Proof of Corollaries 2.1 and 2.2.** Both $\Delta(\overline{D}) \le 2$ (with $\alpha(D) \le 2$) and being $(K_1 \cup \vec{C}_3)$-free (with $\alpha(D) \le 2$) are hereditary under vertex deletion, hence preserved by exhaustive $B$-covered deletion (Lane 107 Thm 1.2). For every vertex $u$, $D[M(u)]$ is semicomplete: if $|M(u)| \le 2$ or $D[M(u)]$ has no directed 3-cycle, its unique source SCC $S$ has $|S| \le 2$ (since any strongly connected semicomplete digraph of order $\ge 3$ contains a directed 3-cycle), so every vertex of $S$ dominates $M(u)$. By Theorem 2, the $B$-covered-reduced core $D^*$ satisfies $S_{\mathrm{ok}}(D^*) = V(D^*)$, closing `Plain WLQK >= 1/2` via Lane 113 Thm 2.3 and lifting back to $D$ via Lane 107 Thm 1.2. $\square$

**Proof of Theorem 3 (Bipartisan Support Closure).** Let $M_{u,v} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$. Since $M^T = -M$, von Neumann's minimax theorem yields $p^* \in \Delta(V)$ with $\sum_u p^*(u) M_{u,v} \ge 0$ for all $v \in V$. For every $u, v \in V$,
$$\mathbf{1}_{v \in N^+[u]} + \frac{1}{2} \mathbf{1}_{v \in M(u)} = \frac{1}{2} + \frac{1}{2} M_{u,v} + \frac{1}{2} \mathbf{1}_{v = u} + \frac{1}{2} \mathbf{1}_{u \leftrightarrow v}.$$
If $\operatorname{supp}(p^*) \subseteq S_{\mathrm{ok}}(D)$, each $u \in \operatorname{supp}(p^*)$ has a distribution $\mu_u \in \Delta(\mathcal{Q}(D))$ covering $N^+[u]$ with probability $1$ and every $v \in M(u)$ with probability $\ge 1/2$. Setting $\mu := \sum_{u \in \operatorname{supp}(p^*)} p^*(u) \mu_u$ gives, for every $v \in V$,
$$\Pr_{Q \sim \mu}[v \in N^+[Q]] \ge \sum_{u \in V} p^*(u) \Big(\mathbf{1}_{v \in N^+[u]} + \frac{1}{2}\mathbf{1}_{v \in M(u)}\Big) = \frac{1}{2} + \frac{1}{2}\sum_u p^*(u) M_{u,v} + \frac{1}{2} p^*(v) + \frac{1}{2}\sum_{u \leftrightarrow v} p^*(u) \ge \frac{1}{2}. \quad \square$$

**Proof of Theorem 4 (`Plain WLQK >= 1/2` $\iff$ `Sim(D)` for source-free $\alpha(D) \le 2$).** For $n \ge 4$, every $Q \in \mathcal{Q}(D)$ has $|Q| \le \alpha(D) \le 2 \le n/2$, so any `Plain WLQK >= 1/2` distribution $\mu$ automatically has $\mathbb{E}_\mu[|Q|] \le n/2$. For $n = 2$, source-freeness forces $K_2^{\leftrightarrow}$, where $\frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{1\}}$ achieves coverage $1$ and $\mathbb{E}[|Q|] = 1 = n/2$. For $n = 3$, if $\alpha = 1$ then every QK has size $1 \le 3/2$; if $\alpha = 2$ with non-edge $\{a, b\}$, source-freeness forces $c \to a, c \to b$ and WLOG $a \to c$, so $\delta_{\{c\}}$ achieves coverage $1$ and $\mathbb{E}[|Q|] = 1 < 3/2$. $\square$

---

## Explicit Witnesses & Exact Extremizer

1. **$W_7^{\mathrm{sharp}}$ ($n = 7$, oriented, co-bipartite, $\alpha = 2$, $\Delta(\overline{D}) = 3$):**
   Arcs: $1 \to 2 \to 3 \to 1$, $\{1,2,3\} \to 0$, $4 \to 5 \to 6 \to 4$, $4 \to 1, 5 \to 2, 6 \to 3$, $1 \to \{5,6\}, 2 \to \{6,4\}, 3 \to \{4,5\}$.
   At $u = 0$: $M(0) = \{4, 5, 6\} \cong \vec{C}_3$, $B(0) = \{1,2,3,4,5,6\}$, $N^-[b] \cap M(0) \neq \emptyset$ for all $b \in B(0)$ (non-$B$-covered at $0$), $M_{\mathrm{QK}}(0) = \emptyset$ ($0 \notin S_{\mathrm{ok}}$). Yet $p^* = (0, \frac{1}{3}, \frac{1}{3}, \frac{1}{3}, 0, 0, 0)$ has $\operatorname{supp}(p^*) = \{1,2,3\} \subseteq S_{\mathrm{ok}}$ (Theorem 3), and exact `Plain WLQK = 2/3`.
2. **$n = 10$ Oriented SC $\alpha = 2$ Extremizer (`Plain WLQK = 9/16`):**
   Out-lists: `0:[3,4,5,8], 1:[0,2], 2:[0,3,9], 3:[1,4,6,7,9], 4:[1,2,6,7,9], 5:[1,2,3,4,9], 6:[0,1,2,5,8], 7:[0,2,5,6], 8:[1,2,3,4,5,7], 9:[0,1,6,7,8]`.
   Exact dual $w^* = (3, 0, 2, 2, 2, 1, 2, 1, 1, 2)/16$; exact primal $x^*$ on 9 QKs (`{0}`: 1/8, `{2}`: 1/16, `{3}`: 1/8, `{4}`: 1/8, `{5}`: 1/16, `{6}`: 1/8, `{8}`: 1/16, `{9}`: 3/16, `{1,7}`: 1/16).
3. **6-Vertex $\mathbb{Z}_3$-Symmetric Case-2b Witness ($k = 4$, $n = 6$):**
   Parts $C_0 = \{0,1,2\}, C_1 = \{3\}, C_2 = \{4\}, C_3 = \{5\}$; arcs $3 \to 4 \to 5 \to 3$, $3 \to 0, 4 \to 1, 5 \to 2$, and all remaining arcs from $C_0$ to $\{3,4,5\}$. No $C_j$ ($j \ge 1$) is a QK, yet $Q_1 = \{0\}, Q_2 = \{1, 2\}$ is a valid 2-Disjoint-QK $N^+$-Cover.
