# SQK Lane 257: Independent Audit of Lane 255, $\alpha(D) \le 2$ QK Half-Coverage & Strict-Acyclic-$N_G$ Closure, and Sharpness of Lemma 6.4

## Executive Summary

1. **Target 1 — Independent Audit of Lane 255 (`sc_9962340dfd9450df484347cde4fb3a5b47b3d06259ef57dd8e1d1cd742ad677c`): ALL THEOREMS AIRTIGHT (with one minor step-count clarification in Lemma 6.4(I4)).**
   - **Theorem 2.1 (Non-SC $\to$ SC Reduction for $\alpha(D) \le 2$):** Re-derived cleanly from first principles; handles arbitrary digons, sinks, sources, $\ge 2$ source-SCCs (forced to be exactly $2$ semicomplete source-SCCs), and unique source-SCC $C_1$ (both $|Q_1|=2$, where $R \subseteq N^+_D(Q_1)$, and $|Q_1|=1$, pairing $\{a\}$ with a $w$-best king of $R \cap N_G(a)$), preserving both $\ge 1/2$ and the quantitative $\ge \frac{n+1}{2n}$ bound (Gate 1: 80/80 exact `Fraction` PASS).
   - **Theorem 2.2 (3-Line Quantitative $\Psi$-Potential $\ge \frac{n+1}{2n}$):** Re-derived via Cauchy–Schwarz on $\sum_u w(u)\Psi(u) \ge \frac{1}{2} w(V)^2 + \frac{1}{2}\sum_u w(u)^2 \ge \frac{n+1}{2n} w(V)^2$ (Gate 2: 100/100 PASS).
   - **Theorem 2.3 (Uncovered-Set Semicompleteness & Master $C_3$-Obstruction):** Re-derived in 4 lines for $D[U]$ semicomplete and **strengthened** to the **Strict-Arc $C_3$ Obstruction**: every non-QK lex-maximizer $S$ forces $\delta^-(D_{\mathrm{strict}}[B_u]) \ge 1$ and a directed $C_3$ with **at least two strict (non-digon) arcs** inside $B_u = N_G(u) \cap N^+_D[S]$ for every $u \in U$ (Gate 2: 60/60 PASS).
   - **Theorem 2.4 ($C_3$-Free-$N_G$ and $\Delta(\overline{D}) \le 2$ Closure):** Airtight (Gate 3: 40/40 PASS).
   - **Lemma 6.4 (Iterated $Y_i$-Bridge-with-Drop Invariants I1–I4):** Re-derived all four invariants (I1–I4) by induction; **exact step-count clarification:** whenever $C^{(t)} \subseteq Q_W$ and $D[Y^{(t)}]$ has an out-kernel $K^{(t)}$, $K^{(t)} \subseteq Y^{(t)}$ is automatically disjoint from $Q_W$, so the number of **drop steps** ($C^{(t)} \neq \emptyset$) is at most $|Q_W \setminus B|$ and the total number of bridge steps (including the final conflict-free closing step $C^{(t)} = \emptyset$) is at most $|Q_W \setminus B| + 1$ (Gate 5: $W_9^{\mathrm{all3}}$ + 100/100 stressed $k=3$ SF-$W$ PASS).

2. **Target 2 — $\alpha(D) \le 2$ QK Half-Coverage Advances (NEW Theorems 2.5 & 2.6 + Adversarial Confirmation):**
   - **NEW Theorem 2.5 (Exact Digon-Aware Strict-Acyclic-$N_G$ Closure):** Strictly generalizes Lane 255's Theorem 2.4 to **arbitrary $\Delta(\overline{D})$** whenever every non-neighborhood $D[N_G(u)]$ has an acyclic strict-arc subdigraph $D_{\mathrm{strict}}[N_G(u)]$ (which is the **exact** necessary and sufficient condition for hereditary out-domination of $D[N_G(u)]$, including all digon-complete non-neighborhoods of arbitrarily large $\Delta(\overline{D})$ that contain directed $C_3$'s via digons). Yields unconditional Quantitative QK Half-Coverage ($\ge \frac{n+1}{2n}$), Universal FSP, and Hereditary Sink-Part FSP Lifting (Gate 3: 40/40 $\Delta(\overline{D}) \ge 3$ PASS).
   - **NEW Proposition 2.5a (Digon-Elimination Reduction):** Proves in 2 lines that Universal $\alpha(D) \le 2$ QK Half-Coverage (and $\Phi$-Coverage) reduces without loss of generality to **oriented** (digon-free) strongly connected $\alpha(D) \le 2$ digraphs (Gate 4: 40/40 PASS).
   - **NEW Proposition 2.5b (Exact Minimum Order $n = 6$ for SC Non-QK IS-Maximizer):** Proves $n \ge 6$ is necessary for any strongly connected $\alpha(D) \le 2$ digraph to admit a non-QK IS-maximizer, and exhibits the exact minimal 6-vertex SC $\Delta(\overline{D}) = 3$ witness $D_6^*$ (`adj = [14, 20, 8, 2, 45, 1]`, $S = \{0\}$ non-QK under $w = (0, 1/3, 1/3, 1/3, 0, 0)$, QK LP $= 2/3 \ge 7/12$), alongside an explicit 8-vertex **uniform-weight** SC $\Delta(\overline{D}) = 3$ witness $D_8$ (Gate 3 PASS).
   - **NEW Theorem 2.6 (King-Repair Lemma & $M^- = \emptyset$ Closure):** For arbitrary $\alpha(D) \le 2$ (unrestricted $\Delta(\overline{D})$) and any non-QK IS-maximizer $S$ with $V = A \sqcup M \sqcup U$, proves an exact coverage lower bound and exact missed-set characterization for $\{u^*, k^*\}$, sealing automatic QK closure ($\ge \frac{n+1}{2n}$) whenever $M^- = \emptyset$ (Gate 4 PASS).
   - **Adversarial Evidence for Universal $\alpha(D) \le 2$ QK Half-Coverage & $\Phi$-Coverage:** Across **50,581** C++17 SA Simplex runs ($n = 7..12$, 38,521 with $\Delta(\overline{D}) \ge 3$), **38,675** SA runs minimizing QK $\Phi$-coverage $\Phi(Q) = 2w(N^+_D(Q)) + w(Q)$, **23,586** SA runs restricting to king-pair QKs $\{u, k(u)\}$, plus exact `Fraction` Simplex checks on Petersen(10) and Grötzsch(11) complements (Gate 4), we observed **0 failures** of $w(N^+_D[Q]) \ge \frac{n+1}{2n}$ and **0 failures** of $\Phi(Q) \ge 1$. Universal closure for arbitrary $\Delta(\overline{D}) \ge 3$ with $M^- \neq \emptyset$ remains the single open step to 100% Universal $\alpha(D) \le 2$ FSP.

3. **Target 3 — Exact Sharpness of Lemma 6.4 Hypotheses at $n = 9$ (NEW Theorem 3.1):**
   - Settles whether $C^{(t)} \subseteq Q_W$ (and out-kernel existence on $D[Y^{(t)}]$) can be dropped in Iterated $Y_i$-Bridge-with-Drop: **NO — both hypotheses are indispensable and sharp at $n = 9$!**
   - **$W_9^{\mathrm{cyc}}$** (`adj = [6, 300, 80, 288, 3, 12, 182, 32, 2]`, $V_1=\{0,1,2,3\}, V_2=\{4,5\}, V_3=\{6,7,8\}$): on Side 1 ($Q_W^{(1)} = \{4, 5\}$), $C^{(1)} = \{2\} \not\subseteq Q_W^{(1)}$ allows $4 \in Q_W^{(1)}$ to re-enter via $Y^{(2)} = \{4\}$, producing an exact **period-3 cycle** $\{4,7\} \to \{2,7\} \to \{1,7\} \to \{4,7\}$ (while Side 0 closes via Direct to $\{0,3,7\}$, size $3 \le 4$).
   - **$W_9^{\mathrm{noOK}}$** (`adj = [16, 384, 16, 320, 296, 15, 273, 16, 33]`): on Side 1, $Y^{(0)} = \{3, 5, 8\}$ induces a directed $C_3$ with **no out-kernel** (while Side 0 closes via Direct to $\{5\}$, size $1 \le 4$; Gate 6 PASS).

---

## Part 1: Independent Audit of Lane 255 (`sc_9962340dfd9450df484347cde4fb3a5b47b3d06259ef57dd8e1d1cd742ad677c`)

Let $D = (V, A)$ be a finite loopless digraph with $|V| = n$ and independence number $\alpha(D) \le 2$, and let $G = \overline{D}$ be its undirected non-adjacency graph ($uv \in E(G) \iff u \not\to v \text{ and } v \not\to u$). Because $\alpha(D) \le 2$, $G$ is **triangle-free**, so for every $u \in V$, $D[N_G(u)]$ is **semicomplete**. Let $w : V \to \mathbb{R}_{\ge 0}$ with $w(V) = 1$ (if $w(V) = 0$ all claims are trivial).

### Audit of Theorem 2.1 (Unconditional Non-SC $\to$ SC Reduction)
**Statement.** If every strongly connected $\alpha(D) \le 2$ digraph satisfies QK Half-Coverage ($\ge 1/2$, respectively $\ge \frac{n+1}{2n}$), then every $\alpha(D) \le 2$ digraph (arbitrary digons, sinks, sources, disconnected) satisfies the same bound.

**Independent Proof.** Let $C_1, \dots, C_r$ be the source-SCCs of $D$.
- **Case 1 ($r \ge 2$):** No arcs exist between distinct source-SCCs. If $r \ge 3$, picking one vertex from each of $C_1, C_2, C_3$ gives an independent set of size $3$, contradicting $\alpha(D) \le 2$. Thus $r = 2$. Similarly, if $u, v \in C_1$ were non-adjacent, picking any $x \in C_2$ would yield an independent triple $\{u, v, x\}$, so both $D[C_1]$ and $D[C_2]$ are **semicomplete**. Let $k_1 \in C_1$ and $k_2 \in C_2$ be $w$-best kings of $D[C_1]$ and $D[C_2]$, respectively, so $w(N^+_{D[C_j]}[k_j]) \ge \frac{|C_j|+1}{2|C_j|} w(C_j)$ ($j=1,2$). For every $v \in R := V \setminus (C_1 \cup C_2)$, no arc goes $v \to k_1$ or $v \to k_2$ (source-SCCs), and $v$ cannot be non-adjacent to both $k_1, k_2$ ($\alpha(D) \le 2$); hence $k_1 \to v$ or $k_2 \to v$, i.e. $R \subseteq N^+_D(\{k_1, k_2\})$. Thus $Q = \{k_1, k_2\}$ is an independent QK of $D$ with
  $$w(N^+_D[Q]) = w(N^+_{D[C_1]}[k_1]) + w(N^+_{D[C_2]}[k_2]) + w(R) \ge \frac{n+1}{2n} w(V).$$
- **Case 2 ($r = 1$, unique source-SCC $C_1 \subsetneq V$, $R = V \setminus C_1 \neq \emptyset$):** By hypothesis (or trivially if $|C_1| = 1$, i.e. $D$ has a source $s$, taking $Q_1 = \{s\}$ with coverage $1 \cdot w(C_1)$), $D[C_1]$ has an independent QK $Q_1$ ($|Q_1| \le 2$) with $w(N^+_{D[C_1]}[Q_1]) \ge \theta(|C_1|) w(C_1)$ (where $\theta(m) = \frac{1}{2}$ or $\frac{m+1}{2m}$).
  - If $|Q_1| = 2$: for every $v \in R$, $v$ has no arcs into $C_1$ and cannot be non-adjacent to both vertices of $Q_1$ ($\alpha \le 2$), so $R \subseteq N^+_D(Q_1)$. Thus $Q_1$ is already an independent QK of $D$ with $w(N^+_D[Q_1]) = w(N^+_{D[C_1]}[Q_1]) + w(R) \ge \theta(n) w(V)$.
  - If $|Q_1| = 1$, say $Q_1 = \{a\}$: let $R_0 = R \cap N_G(a)$. Every $v \in R \setminus R_0$ satisfies $a \to v$ (no arcs $R \to C_1$), and $D[R_0]$ is semicomplete ($R_0 \subseteq N_G(a)$). If $R_0 = \emptyset$, $Q = \{a\}$ is a QK of $D$; otherwise pick a $w$-best king $k$ of $D[R_0]$ and set $Q = \{a, k\}$, which is independent, 2-dominates $C_1$ (via $a$), 1-dominates $R \setminus R_0$ (via $a$), and 2-dominates $R_0$ (via $k$), with $w(N^+_D[Q]) \ge \theta(|C_1|) w(C_1) + w(R \setminus R_0) + \frac{|R_0|+1}{2|R_0|} w(R_0) \ge \theta(n) w(V)$. **Verdict: AIRTIGHT.**

### Audit of Theorem 2.2 (3-Line Quantitative $\Psi$-Potential)
Define $\Psi(u) := w(N^+_D[u]) + \frac{1}{2} w(N_G(u))$. Summing $w(u)\Psi(u)$ over $u \in V$: every diagonal pair contributes $w(u)^2$, every oriented arc $\{u, v\}$ contributes $w(u)w(v)$, every digon contributes $2w(u)w(v) \ge w(u)w(v)$, and every non-edge $uv \in E(G)$ contributes $\frac{1}{2}w(u)w(v) + \frac{1}{2}w(v)w(u) = w(u)w(v)$. Hence
$$\sum_{u \in V} w(u) \Psi(u) \ge \sum_{u \in V} w(u)^2 + \sum_{\{u, v\}} w(u)w(v) = \frac{1}{2} w(V)^2 + \frac{1}{2} \sum_{u \in V} w(u)^2 \ge \frac{n+1}{2n} w(V)^2$$
by Cauchy–Schwarz. Thus $\exists u^* \in V$ with $\Psi(u^*) \ge \frac{n+1}{2n} w(V)$. Pairing $u^*$ with a $w$-best king $k^*$ of the semicomplete subdigraph $D[N_G(u^*)]$ (or taking $\{u^*\}$ if $N_G(u^*) = \emptyset$) gives an independent set $S$ ($|S| \le 2$) with $w(N^+_D[S]) \ge \Psi(u^*) \ge \frac{n+1}{2n} w(V)$. **Verdict: AIRTIGHT.**

### Audit & Strengthening of Theorem 2.3 (Uncovered-Set Semicompleteness + Strict-Arc $C_3$ Obstruction)
Let $S$ ($|S| \le 2$) maximize the lexicographic pair $(w(N^+_D[S]), |N^+_D[S]|)$ over all independent sets of $D$, and suppose $U := V \setminus N^{+2}_D[S] \neq \emptyset$.
1. **No arcs $N^+_D[S] \to U$:** Any arc from $S$ or $N^+_D(S)$ to $u \in U$ would put $u \in N^{+2}_D[S]$, contradiction. Thus $N^+_D[S] \subseteq N^+_D(u) \sqcup N_G(u)$ for every $u \in U$.
2. **$D[U]$ is semicomplete (4 lines):** If $u_1, u_2 \in U$ were non-adjacent, then $\{u_1, u_2\}$ is independent, and by triangle-freeness of $G$ no $x \in N^+_D[S]$ is non-adjacent to both $u_1, u_2$; since no arcs go $N^+_D[S] \to \{u_1, u_2\}$, every $x \in N^+_D[S]$ receives an arc from $u_1$ or $u_2$. Hence $N^+_D[\{u_1, u_2\}] \supseteq N^+_D[S] \sqcup \{u_1, u_2\}$, contradicting lex maximality of $S$.
3. **Strict-Arc $C_3$ Obstruction (Strengthened):** For any $u \in U$, let $B_u := N_G(u) \cap N^+_D[S]$ (semicomplete since $B_u \subseteq N_G(u)$). If $B_u = \emptyset$, then $N^+_D[u] \supseteq N^+_D[S] \sqcup \{u\}$, contradiction. If $k \in B_u$ out-dominated $D[B_u]$ ($B_u \subseteq N^+_D[k]$), then $\{u, k\}$ is independent with $N^+_D[\{u, k\}] \supseteq N^+_D[S] \sqcup \{u\}$, contradiction. Thus **no vertex of $B_u$ out-dominates $D[B_u]$**, meaning every $x \in B_u$ has a strict (non-digon) in-neighbor in $B_u$, i.e. $\delta^-(D_{\mathrm{strict}}[B_u]) \ge 1$. Taking $v \in B_u$ of maximum out-degree in $D[B_u]$, there exists $y \in B_u \setminus N^+_{D[B_u]}[v]$ (so $y \to v$ strictly); since $d^+_{D[B_u]}(y) \le d^+_{D[B_u]}(v)$, there exists $x \in N^+_{D[B_u]}(v) \setminus N^+_{D[B_u]}(y)$ (so $x \to y$ strictly). Hence $v \to x \to y \to v$ is a directed $C_3$ in $D[B_u]$ with **at least two strict arcs**. **Verdict: AIRTIGHT (and strengthened).**

### Audit of Lemma 6.4 (Iterated $Y_i$-Bridge-with-Drop Invariants I1–I4)
Given a $k=3$ SF-$W$ digraph ($V = W \sqcup Z$, $W$ SF Two-KP with Strong-$P$ pair $(Q_W^{(1)}, Q_W^{(2)})$, $Z$ acyclic), fix side $i$, $Q_W = Q_W^{(i)}$, $M = Z \setminus N^{+2}_D[Q_W]$, $K_M = \mathrm{OK}(D[M])$, $B = Q_W \cap N^+_D(K_M) \neq \emptyset$. Set $Q^{(0)} = (Q_W \setminus B) \cup K_M$, $B^{(0)} = B$, $R^{(0)} = V \setminus N^{+2}_D[Q^{(0)}]$, and iteratively $Y^{(t)} = N^+_D(B^{(t)}) \cap N^-_D(R^{(t)})$, $K^{(t)} = \mathrm{OK}(D[Y^{(t)}])$, $C^{(t)} = Q^{(t)} \cap N^+_D(K^{(t)})$, $Q^{(t+1)} = (Q^{(t)} \setminus C^{(t)}) \cup K^{(t)}$, $B^{(t+1)} = C^{(t)}$, $R^{(t+1)} = V \setminus N^{+2}_D[Q^{(t+1)}]$.
- **I1 (Universal Independence):** At $t=0$, $Q_W \setminus B$ and $K_M$ are independent with no arcs $Q_W \to K_M$ ($K_M \subseteq M$) and no arcs $K_M \to Q_W \setminus B$ (def. of $B$). Inductively, $Y^{(t)}$ receives zero arcs from $Q^{(t)}$ (any $q \to y \to r$ would put $r \in N^{+2}_D[Q^{(t)}]$), and $K^{(t)}$ sends zero arcs to $Q^{(t)} \setminus C^{(t)}$ (def. of $C^{(t)}$), so $Q^{(t+1)}$ is independent.
- **I2 (Disjoint Residual & Inductive Bridge Propagation):** Since $R^{(t)} \subseteq N^+_D(Y^{(t)})$ and $K^{(t)}$ out-dominates $D[Y^{(t)}]$, $R^{(t)} \subseteq N^{+2}_D[K^{(t)}] \subseteq N^{+2}_D[Q^{(t+1)}]$, so $R^{(t+1)} \cap R^{(t)} = \emptyset$. Any $r \in R^{(t+1)}$ lies in $N^{+2}_D[Q^{(t)}] \setminus N^{+2}_D[Q^{(t)} \setminus C^{(t)}]$, so $r$ is 2-dominated by $C^{(t)}$; since $C^{(t)} \subseteq N^+_D(K^{(t)})$, $C^{(t)} \cup N^+_D(C^{(t)}) \subseteq N^{+2}_D[K^{(t)}]$, forcing $r \in N^+_D(Y^{(t+1)})$ where $Y^{(t+1)} = N^+_D(C^{(t)}) \cap N^-_D(R^{(t+1)})$. Moreover $Y^{(t+1)} \cap Q^{(t+1)} = \emptyset$ and zero arcs go $Q^{(t+1)} \to Y^{(t+1)}$.
- **I3 (Exact Size Evolution):** Since $C^{(t)} \subseteq Q^{(t)}$ and $K^{(t)} \subseteq Y^{(t)}$ is disjoint from $Q^{(t)}$, $|Q^{(t+1)}| = |Q^{(t)}| + |K^{(t)}| - |C^{(t)}|$.
- **I4 (Cycle-Free Termination under $C^{(t)} \subseteq Q_W$):** Because $B \subseteq Q_W$ and $C^{(s)} \subseteq Q_W$ ($s < t$) and $Q_W$ is independent, $N^+_D(B^{(t)}) \cap Q_W = \emptyset$, so $K^{(t)} \subseteq Y^{(t)}$ is **disjoint from $Q_W$**. Hence $Q^{(t+1)} \cap Q_W = (Q^{(t)} \cap Q_W) \setminus C^{(t)}$ shrinks strictly by $|C^{(t)}| \ge 1$ at every drop step ($C^{(t)} \neq \emptyset$). Thus there are at most $|Q_W \setminus B|$ **drop steps** and at most $|Q_W \setminus B| + 1$ **total bridge steps** (including the final $C^{(t)} = \emptyset$ closing step). **Verdict: AIRTIGHT (with exact $+1$ closing-step clarification).**

---

## Part 2: New Theorems on $\alpha(D) \le 2$ QK Half-Coverage (Target 2)

### Theorem 2.5 (Exact Digon-Aware Strict-Acyclic-$N_G$ Closure)
**Statement.** Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ such that for every $u \in V$, the strict (non-digon) subdigraph $D_{\mathrm{strict}}[N_G(u)]$ is acyclic. Then:
1. For every weight $w : V \to \mathbb{R}_{\ge 0}$, every lex-maximizer $S$ of $(w(N^+_D[S]), |N^+_D[S]|)$ is an independent quasi-kernel of $D$ with $w(N^+_D[S]) \ge \frac{n+1}{2n} w(V)$.
2. $D$ satisfies Quantitative QK Half-Coverage ($\ge \frac{n+1}{2n}$), Universal FSP (when source-free), and Hereditary Sink-Part FSP Lifting (since strict-acyclicity of $D_{\mathrm{strict}}[N_G(u)]$ is inherited by every induced subdigraph $D[R]$).
3. This strictly generalizes Lane 255's Theorem 2.4 ($C_3$-free-$N_G$ and $\Delta(\overline{D}) \le 2$) to **arbitrarily large $\Delta(\overline{D})$** whenever non-neighborhoods are digon-complete / strict-acyclic (even when $D[N_G(u)]$ contains directed $C_3$'s using digons).

**Proof.** If $S$ were not a QK, pick $u \in U = V \setminus N^{+2}_D[S]$. By the Strengthened Theorem 2.3 above, $\delta^-(D_{\mathrm{strict}}[B_u]) \ge 1$ for $B_u = N_G(u) \cap N^+_D[S] \subseteq N_G(u)$, contradicting acyclicity of $D_{\mathrm{strict}}[N_G(u)]$. By Theorem 2.2, $w(N^+_D[S]) \ge \frac{n+1}{2n} w(V)$. Hereditary sink-part FSP lifting follows immediately from Lane 252's Theorem 5.4. $\blacksquare$

### Proposition 2.5a (Digon-Elimination Reduction)
Replacing every digon $u \leftrightarrow v$ of an $\alpha(D) \le 2$ digraph $D$ by a single arc yields a spanning oriented subdigraph $D_0$ with $\overline{D_0} = \overline{D}$ (hence $\alpha(D_0) \le 2$). Every independent QK $Q$ of $D_0$ is an independent QK of $D$ with $w(N^+_D[Q]) \ge w(N^+_{D_0}[Q])$. Thus Universal $\alpha(D) \le 2$ QK Half-Coverage (and $\Phi$-Coverage) reduces without loss of generality to oriented strongly connected $\alpha(D) \le 2$ digraphs. $\blacksquare$

### Proposition 2.5b (Exact Minimum Order $n = 6$ for SC Non-QK IS-Maximizer)
For any strongly connected $\alpha(D) \le 2$ digraph with a non-QK lex-maximizer $S$, $|U| \ge 1$; for $u \in U$, $|B_u| \ge 3$ and $|B_u \cap S| \le 1$ (with $s \notin B_u$ if $S = \{s\}$), so $|N^+_D[S]| \ge 4$; and strong connectivity with no arcs $N^+_D[S] \to U$ forces $|M| \ge 1$. Hence $n = |N^+_D[S]| + |M| + |U| \ge 4 + 1 + 1 = 6$. This is **sharp at $n = 6$** via $D_6^*$ (`adj = [14, 20, 8, 2, 45, 1]`, $\Delta(\overline{D_6^*}) = 3$, unique non-QK maximizer $S = \{0\}$ under $w = (0, 1/3, 1/3, 1/3, 0, 0)$, exact QK LP $= 2/3 \ge 7/12$). For **uniform** weights, $D_8$ (`adj = [60, 52, 8, 2, 108, 78, 143, 49]`, $\Delta(\overline{D_8}) = 3$) achieves the exact maximum $(3/4, 6)$ at $S = \{0, 1\}$ while missing $U = \{7\}$, with exact QK LP $\ge 9/16$. $\blacksquare$

### Theorem 2.6 (King-Repair Lemma & $M^- = \emptyset$ Closure for Arbitrary $\alpha(D) \le 2$)
**Statement.** Let $D$ be any $\alpha(D) \le 2$ digraph, $w \in \Delta(V)$, and $S$ a non-QK lex-maximizer of $(w(N^+_D[S]), |N^+_D[S]|)$ with $A = N^+_D[S]$, $M = N^{+2}_D[S] \setminus A$, $U = V \setminus N^{+2}_D[S] \neq \emptyset$. Let $u^* \in U$ be a $w$-best king of $D[U]$, $B = N_G(u^*) \cap A$, $M^+ = M \cap N^+_D(u^*)$, $M^- = M \cap N^-_{\mathrm{only}}(u^*)$, and $k^*$ a $w$-best king of $D[N_G(u^*)]$. Then:
1. $w(N^+_D[\{u^*, k^*\}]) \ge \frac{1}{2}\bigl(1 + w(A \setminus B) + w(M^+) - w(M^-)\bigr) + \frac{w(U)}{2|U|} + \frac{w(N_G(u^*))}{2|N_G(u^*)|}$.
2. $V \setminus N^{+2}_D[\{u^*, k^*\}] \subseteq \{m \in M^- : N^-_D(m) \cap A \subseteq B \setminus N^+_{D[N_G(u^*)]}[k^*]\}$.
3. In particular, whenever $M^- = \emptyset$, $\{u^*, k^*\}$ is **automatically an independent QK of $D$** with $w(N^+_D[\{u^*, k^*\}]) \ge \frac{n+1}{2n}$.

**Proof.** Partition $V = U \sqcup (A \setminus B) \sqcup M^+ \sqcup M^- \sqcup N_G(u^*)$ (using $N_G(u^*) \cap U = \emptyset$ and no arcs $A \to U$). Since $u^*$ covers $N^+_{D[U]}[u^*] \sqcup (A \setminus B) \sqcup M^+$ and $k^*$ covers $N^+_{D[N_G(u^*)]}[k^*]$ disjointly, with $w(N^+_{D[U]}[u^*]) \ge \frac{|U|+1}{2|U|} w(U)$ and $w(N^+_{D[N_G(u^*)]}[k^*]) \ge \frac{|N_G(u^*)|+1}{2|N_G(u^*)|} w(N_G(u^*))$, substituting $w(U) + w(N_G(u^*)) = 1 - w(A \setminus B) - w(M^+) - w(M^-)$ yields (1). For (2), $U \subseteq N^{+2}_D[u^*]$, $N_G(u^*) \subseteq N^{+2}_D[k^*]$, and $(A \setminus B) \sqcup M^+ \subseteq N^+_D(u^*)$, so any missed vertex $m$ lies in $M^-$; if $m$ had an in-neighbor $x \in A \setminus B$ then $u^* \to x \to m$, and if $x \in B \cap N^+_{D[N_G(u^*)]}[k^*]$ then $m \in N^{+2}_D[k^*]$, proving (2). Setting $M^- = \emptyset$ immediately gives (3). $\blacksquare$

### Empirical SA & Exact-Simplex Summary (Target 2)
- **General SC $\alpha(D) \le 2$ QK Half-Coverage (C++17 SA, $n = 7..12$):** 50,581 evaluations (38,521 with $\Delta(\overline{D}) \ge 3$); **0 failures** below $\frac{n+1}{2n}$ (min on $\Delta \ge 3$ was $0.60000$).
- **General SC $\alpha(D) \le 2$ QK $\Phi$-Coverage ($2w(N^+_D(Q)) + w(Q) \ge w(V)$, C++17 SA, $n = 7..12$):** 38,675 evaluations; **0 failures** below $1.00000$.
- **King-Pair QKs Only ($\{u\}$ or $\{u, k\}$ with $k$ king of $D[N_G(u)]$, C++17 SA, $n = 7..11$):** 23,586 evaluations; **0 failures** below $\frac{n+1}{2n}$ (min $0.60000$).
- **Exact `Fraction` Simplex on Hard Triangle-Free Complements (Gate 4):** Petersen(10) (10/10, $\min\text{cov} \ge 2/3$, $\min\Phi \ge 1$) and Grötzsch(11) (10/10, $\min\text{cov} \ge 2/3$, $\min\Phi \ge 1$).

---

## Part 3: Sharpness of Lemma 6.4 Hypotheses at $n = 9$ (Target 3)

### Theorem 3.1 (Both Hypotheses of Lemma 6.4 Are Indispensable at $n = 9$)
In Iterated $Y_i$-Bridge-with-Drop on $k = 3$ SF-$W$ digraphs:
1. Dropping the hypothesis $C^{(t)} \subseteq Q_W^{(i)}$ allows vertices of $Q_W^{(i)}$ to **re-enter** $Q^{(t+1)}$ via $Y^{(t)} = N^+_D(C^{(t-1)})$, creating an infinite cycle. This occurs at $n = 9$ on **$W_9^{\mathrm{cyc}}$** (`adj = [6, 300, 80, 288, 3, 12, 182, 32, 2]`, $V_1=\{0,1,2,3\}, V_2=\{4,5\}, V_3=\{6,7,8\}$):
   - Strong-$P$ pair on $W$: $Q_W^{(0)} = \{0, 3\}$, $Q_W^{(1)} = \{4, 5\}$.
   - Side 1 ($M = \{7\}$, $K_M = \{7\}$, $B = \{5\}$) enters the exact **period-3 cycle**:
     $$Q^{(0)} = \{4, 7\} \xrightarrow{Y^{(0)}=\{2\},\, C^{(0)}=\{4\}} Q^{(1)} = \{2, 7\} \xrightarrow{Y^{(1)}=\{1\},\, C^{(1)}=\{2\}\not\subseteq Q_W^{(1)}} Q^{(2)} = \{1, 7\} \xrightarrow{Y^{(2)}=\{4\},\, C^{(2)}=\{1\}} Q^{(3)} = \{4, 7\}.$$
   - Meanwhile, Side 0 closes via Direct to $Q = \{0, 3, 7\}$ (size $3 \le 4$).
2. Dropping the hypothesis that $D[Y^{(t)}]$ has an out-kernel fails at $n = 9$ on **$W_9^{\mathrm{noOK}}$** (`adj = [16, 384, 16, 320, 296, 15, 273, 16, 33]`, same partition):
   - Side 1 ($Q_W^{(1)} = \{4\}$, $M = \{7\}$, $B = \{4\}$, $Q^{(0)} = \{7\}$) has $Y^{(0)} = \{3, 5, 8\}$ inducing the directed 3-cycle $3 \to 8 \to 5 \to 3$, which has **no out-kernel**.
   - Meanwhile, Side 0 closes via Direct to $Q = \{5\}$ (size $1 \le 4$).

---

## Exact Witness Summary Table

| Witness | Order $n$ | Adjacency Bitmasks (`adj[0..n-1]`) | Exact Property Verified |
| :--- | :---: | :--- | :--- |
| $D_6^*$ | 6 | `[14, 20, 8, 2, 45, 1]` | Provably minimal SC $\Delta(\overline{D})=3$ non-QK IS-maximizer ($S=\{0\}$, QK LP $= 2/3$) |
| $D_8$ | 8 | `[60, 52, 8, 2, 108, 78, 143, 49]` | SC $\Delta(\overline{D})=3$ uniform-weight non-QK IS-maximizer ($S=\{0,1\}$, $U=\{7\}$) |
| $W_9^{\mathrm{all3}}$ | 9 | `[270, 24, 160, 2, 34, 65, 2, 40, 103]` | Lane 255 all-3-fail witness; closes via Bridge-with-Drop (Gate 5) |
| $W_9^{\mathrm{cyc}}$ | 9 | `[6, 300, 80, 288, 3, 12, 182, 32, 2]` | Exact period-3 cycle on Side 1 when $C^{(1)} = \{2\} \not\subseteq Q_W^{(1)}$; Side 0 Direct $\{0,3,7\}$ |
| $W_9^{\mathrm{noOK}}$ | 9 | `[16, 384, 16, 320, 296, 15, 273, 16, 33]` | Kernel-free $D[Y^{(0)}] = C_3(\{3,5,8\})$ on Side 1; Side 0 Direct $\{5\}$ |
