# SQK Breakthrough Report: Minimum-Order Cut/Connectivity/Out-Expansion Exclusions & Direct 2-KP+1v / 5-Colorable SQK & Full FSQK

All theorems below are **unconditional** for finite loopless digraphs (**digons allowed**) and constructively verified with exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (all 3 suites pass, exit 0) plus C++17 benchmarks/SA probes (`probe_quick.cpp`, `probe_p1c_and_cuts.cpp`, `sa_cut_types.cpp`, `probe_both_targets.cpp`, `probe_4col1_direct.cpp`, `probe_thm21_22.cpp`, `test_thm23_24.cpp`).

---

## Target 1 — Minimum-Order SQK Counterexample Cut, Connectivity, Bridge, SCC, & Out-Expansion Exclusions

Let $D$ be a minimum-order source-free Integral SQK counterexample of order $n$ (so $\gamma_{\mathrm{QK}}(H) \le \lfloor |V(H)|/2 \rfloor$ for all source-free $H$ of order $< n$, while $\gamma_{\mathrm{QK}}(D) > \lfloor n/2 \rfloor$).

### Theorem 1.1 (Covered-Source Completion Lemma, exact & self-contained)
Assuming Full Integral SQK holds for all source-free digraphs of order $\le r$, every digraph $R$ of order $r$ (digons and sources allowed) admits an independent set $Q_R \subseteq V(R)$ with $|Q_R| \le \lfloor r/2 \rfloor$ that 2-dominates $V(R) \setminus \mathrm{Src}(R)$ in $R$.

*Proof (induction on $r$):* If $\mathrm{Src}(R) = \emptyset$, apply SQK($r$). Otherwise pick $s \in \mathrm{Src}(R)$. If $d^+_R(s) = 0$, recurse on $R - s$ (order $r - 1$, $\mathrm{Src}(R - s) = \mathrm{Src}(R) \setminus \{s\}$). If $d^+_R(s) \ge 1$, recurse on $R' = R - N^+_R[s]$ (order $\le r - 2$) to obtain $Q'$ of size $\le \lfloor (r-2)/2 \rfloor = \lfloor r/2 \rfloor - 1$, and set $Q_R = \{s\} \cup Q'$. Every $u \in \mathrm{Src}(R') \setminus \mathrm{Src}(R)$ has an in-neighbor in $N^+_R(s)$, hence is 2-dominated by $s$. $\square$

### Theorem 1.2 (Source-Free Directed-Cut Exclusion — BOTH Integral SQK & Full FSQK $\le 1/2$)
Neither a minimum-order Integral SQK counterexample nor a minimum-order Full FSQK ($\le 1/2$) counterexample $D$ admits a directed cut $(X, Y)$ ($X, Y \neq \emptyset$, zero arcs $Y \to X$) such that $D[Y]$ is source-free.

*Proof:* For Integral SQK, take $Q_X \in \mathcal{Q}(D[X])$ with $|Q_X| \le \lfloor |X|/2 \rfloor$, set $R = D[Y \setminus N^+_D(Q_X)]$ (every source of $R$ lies in $N^{++}_D(Q_X)$ because $D[Y]$ is source-free), and apply Theorem 1.1 to get $Q_R$ with $|Q_R| \le \lfloor |V(R)|/2 \rfloor \le \lfloor |Y|/2 \rfloor$; then $Q_X \cup Q_R \in \mathcal{Q}(D)$ has size $\le \lfloor n/2 \rfloor$. For Full FSQK ($\le 1/2$), replace Theorem 1.1 by **Theorem 2.4** (Weighted Covered-Source Completion below), giving $w(Q_X \cup Q_R) \le \frac{1}{2} w(X) + \frac{1}{2} w(Y) = \frac{1}{2}$. $\square$

*Corollaries:*
- No proper sink SCC of size $\ge 2$ (for both Integral SQK and Full FSQK $\le 1/2$).
- Every proper out-closed set $Y \subsetneq V(D)$ contains a sink of $D$.

### Theorem 1.3 (Even-Order Strong Connectivity)
Every even-order minimum-order Integral SQK counterexample $D$ has zero sinks (3-line deletion of a sink $z$: $Q' \in \mathcal{Q}(D - z)$ of size $\le n/2 - 1$ either 2-dominates $z$ or lifts to $Q' \cup \{z\}$ of size $\le n/2$) and therefore has no proper sink SCC of any size — hence **$D$ is strongly connected**.

### Theorem 1.4 (Odd-Order Sink Exclusion via Two Disjoint QKs)
If an odd-order minimum-order Integral SQK counterexample $D$ ($n = 2k + 1$) has a sink $z$, then $D - z$ is a source-free digraph of even order $2k$ with $\gamma_{\mathrm{QK}}(D - z) = k$, **$D - z$ has no pair of disjoint QKs** (ruling out 2-KP, cograph, QT, $\alpha \le 3$, and unblocked/LIK cores), and every QK of $D - z$ of size $k$ has $N^-_D(z)$ at exact distance 2.

*Proof:* If $Q_1, Q_2 \in \mathcal{Q}(D - z)$ are disjoint, then $|Q_1| + |Q_2| \le 2k$. If $\min(|Q_1|, |Q_2|) \le k - 1$, say $|Q_1| \le k - 1$, then $Q_1$ or $Q_1 \cup \{z\}$ is a QK of $D$ of size $\le k$. If $|Q_1| = |Q_2| = k$, then $Q_1 \sqcup Q_2 = V(D - z)$, so any $u \in N^-_D(z)$ lies in $Q_1$ or $Q_2$, which 1-dominates $z$ and has size $k$. $\square$

### Theorem 1.5 (Complete Bridge / 2-Edge-Connectivity Exclusion — ALL $n$, Directed & Digon Bridges)
In any minimum-order Integral SQK counterexample $D$ (even or odd $n$, digons allowed), **every bridge of the underlying undirected graph $U(D)$ must be a pendant sink arc $u \to z$ ($d^-(z) = 1, d^+(z) = 0$)**. No digon bridge and no non-pendant directed bridge can exist.

*Corollaries:*
- **Every even-order minimum SQK counterexample is both strongly connected and 2-edge-connected in $U(D)$.**
- Every odd-order minimum SQK counterexample is 2-edge-connected after deleting its pendant sinks.

*Proof:* Let $e$ be a bridge between $X \ni u$ and $Y \ni v$ with $|X| \ge 2, |Y| \ge 2$ (pendant digon $|X|=1$ is excluded by Theorem 1.6(b)).
1. *Both $D[X], D[Y]$ source-free (digon bridge $u \leftrightarrow v$):* Take $Q_X \in \mathcal{Q}(D[X]), Q_Y \in \mathcal{Q}(D[Y])$ of sizes $\le \lfloor |X|/2 \rfloor, \lfloor |Y|/2 \rfloor$. If $\{u, v\} \not\subseteq Q_X \cup Q_Y$, $Q_X \cup Q_Y \in \mathcal{Q}(D)$ has size $\le \lfloor n/2 \rfloor$. If $u \in Q_X$ and $v \in Q_Y$, $u$ 1-dominates $v$ and 2-dominates $N^+_{D[Y]}(v) \supseteq \mathrm{Src}(D[Y \setminus \{v\}])$, so $Q_X \cup \mathrm{CSC}(D[Y \setminus \{v\}])$ has size $\le \lfloor |X|/2 \rfloor + \lfloor (|Y|-1)/2 \rfloor \le \lfloor (n-1)/2 \rfloor$.
2. *$D[X]$ source-free, $v$ unique source of $D[Y]$ (directed $u \to v$ or digon $u \leftrightarrow v$):* Since $|Y| \ge 2$, $d^+_{D[Y]}(v) \ge 1$. Take $Q_X \in \mathcal{Q}(D[X])$ of size $\le \lfloor |X|/2 \rfloor$. If $u \in Q_X$, $Q_X \cup \mathrm{CSC}(D[Y \setminus \{v\}])$ has size $\le \lfloor (n-1)/2 \rfloor$. If $u \notin Q_X$, $Q_Y = \{v\} \cup \mathrm{CSC}(D[Y \setminus N^+_{D[Y]}[v]])$ has size $\le 1 + \lfloor (|Y|-2)/2 \rfloor = \lfloor |Y|/2 \rfloor$ and has zero arcs to/from $Q_X$, so $Q_X \cup Q_Y \in \mathcal{Q}(D)$ has size $\le \lfloor n/2 \rfloor$.
3. *Both $u$ source of $D[X]$ and $v$ source of $D[Y]$ (digon bridge $u \leftrightarrow v$):* Since $|X|, |Y| \ge 2$, $d^+_{D[X]}(u) \ge 1$. Take $Q = \{u\} \cup \mathrm{CSC}(D[X \setminus N^+_{D[X]}[u]]) \cup \mathrm{CSC}(D[Y \setminus \{v\}])$, of size $\le 1 + (\lfloor |X|/2 \rfloor - 1) + \lfloor (|Y|-1)/2 \rfloor \le \lfloor (n-1)/2 \rfloor$. $\square$

### Theorem 1.6 (1-Vertex Cut Structural Exclusions & Exact QK-Type Obstruction)
At any articulation point $v$ of $U(D)$ splitting $D - v = A \sqcup B$ ($a = |A|, b = |B|$, WLOG $A^- = N^-_D(v) \cap A \neq \emptyset$):
1. **Bilateral Out-Arcs:** Both $A^+ = N^+_D(v) \cap A$ and $B^+ = N^+_D(v) \cap B$ are **nonempty** (for all parities of $a, b$).
2. **Side-Size Lower Bounds:** $|A| \ge 2$; and whenever $B^- \neq \emptyset$ (automatic for strongly connected / even-order $D$), **$|A| \ge 3$ and $|B| \ge 3$**.
3. **Exact Even-Order Surviving Obstruction:** For even $n$ ($A^-, A^+, B^-, B^+ \neq \emptyset$, $a, b \ge 3$), $v$ can survive **only if** (up to swapping $A, B$) every QK of $D[A \cup \{v\}]$ of size $\le \lfloor (a+1)/2 \rfloor$ contains $v$ (Type 0) AND every QK of $D[B \cup \{v\}]$ of size $\le \lfloor (b+1)/2 \rfloor$ has $v$ at distance 2 and hits $B^+$ (Type 2-hit); moreover, via the sink-attachment gadget $D[B \cup \{v\}] \cup \{u\}$ ($v \to u$, order $b + 2 \le n - 1$), $D[B \cup \{v\}]$ must have a Type 2-hit QK of size $\le \lfloor b/2 \rfloor$.
   - *Computational evidence:* Exhaustive enumeration over all 2,428 source-free digraphs of order $m = 3, 4$ plus random sampling (112,071 pairs) and targeted SA ($m = 5 \dots 15$) found **0** source-free digraphs with only Type 0 or only Type 2 small QKs.

### Theorem 1.7 (Universal Out-Expansion & Degree Lower Bounds for Minimum SQK Counterexamples)
In every minimum-order Integral SQK counterexample $D$, for every non-sink vertex $r \in V(D)$ with $Y' = V(D) \setminus N^+_D[r]$ and $S(r) = \mathrm{Src}(D[Y'])$:
- If $N^+_{D[Y']}(S(r)) = \emptyset$, then $|S(r)| \ge d^+_D(r) + 2$;
- If $N^+_{D[Y']}(S(r)) \neq \emptyset$, then $|S(r)| - |N^+_{D[Y']}(S(r))| \ge d^+_D(r)$ (hence $|S(r)| \ge d^+_D(r) + 1$).

*Immediate Corollaries:*
1. **$d^+_D(r) \le \frac{n - 2}{2}$** for every $r \in V(D)$ (since $\{r\}, N^+_D(r), S(r)$ are pairwise disjoint).
2. **$\{v \in V(D) : d^+_D(v) = 1\}$ is an independent set** (if $r \to u$ and $d^+(r) = 1$, then $d^+(u) \ge |S(r)| \ge 2$).
3. **$\delta^+(D) \ge \delta^-(D)$** for every even-order minimum SQK counterexample (every $x \in S(r)$ has $\delta^-(D) \le d^-(x) \le |N^+(r)| = d^+(r)$).

---

## Target 2 — Direct 2-KP + 1 Vertex (4-Colorable + 1v) & 5-Colorable SQK & Full FSQK ($\le 1/2$)

### Theorem 2.1 (Universal OKP-Kernel + Arbitrary-QK Lift Lemma, 6 lines)
For any digraph $D$ with $V(D) = A \sqcup Y$ where $D[A]$ has an out-kernel $K_A$ and $Y' = Y \setminus N^+_D(K_A)$, every $Q_{Y'} \in \mathcal{Q}(D[Y'])$ lifts to $Q = (K_A \setminus N^+_D(Q_{Y'})) \cup Q_{Y'} \in \mathcal{Q}(D)$.

### Theorem 2.2 (5-Colorable Color-Complement Full FSQK $\le 1/2$ & Integral SQK, 10 lines)
Let $D$ be a source-free 5-colorable digraph with proper 5-coloring $V(D) = C_1 \sqcup \dots \sqcup C_5$ (digons allowed). For any $w \in \Delta(V(D))$,
$$\sum_{i=1}^5 \bigl(w(N^+_D(C_i)) - w(C_i)\bigr) = \sum_{v \in V(D)} w(v)\bigl(c^-(v) - 1\bigr) \ge 0,$$
so some color class $C_i$ satisfies $w(N^+_D(C_i)) \ge w(C_i)$. Consequently:
- If $D - N^+_D[C_i]$ is source-free for all $i \in \{1..5\}$, then **Full FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$)** holds unconditionally (lifting a 2-KP FSQK solution from $D - N^+_D[C_i]$ via Theorem 2.1 gives $w(Q) \le w(C_i) + \frac{1}{2}(1 - w(C_i) - w(N^+_D(C_i))) \le 1/2$).
- If $D - N^+_D[C_i]$ is source-free for some $i$ with $|N^+_D(C_i)| \ge |C_i|$, then **Full Integral SQK ($2|Q| \le |V|$)** holds unconditionally (closing **58%–100%** of random 5-colorable digraphs at $n = 15$ and **76.7%** of oriented $K_{3^5}$).

### Theorem 2.3 (Generalized 2-KP + 1 Vertex Integral SQK — Out-Expansion Closure)
Let $D$ be a source-free **2-KP + 1 vertex** digraph ($V(D) = A_1 \sqcup A_2 \sqcup \{r\}$, $D[A_1], D[A_2]$ OKP — including ALL 4-colorable + 1v, 3-colorable + 1v, 2-acyclic + 1v, planar + 1v; digons allowed), $Y' = V(D) \setminus N^+_D[r]$, $S = \mathrm{Src}(D[Y'])$. If either $d^+_D(r) = 0$, or ($N^+_{D[Y']}(S) = \emptyset$ and $|S| \le d^+_D(r) + 1$), or ($N^+_{D[Y']}(S) \neq \emptyset$ and $|S| - |N^+_{D[Y']}(S)| \le d^+_D(r) - 1$) — in particular whenever $|S| \le d^+_D(r)$ — then **Full Integral SQK ($2|Q| \le |V|$) holds unconditionally**.
- *Benchmark ($n = 15$, random 4-col+1v across $p \in \{0.15, 0.25, 0.40, 0.55, 0.70\}$):* Closes **6,684 / 6,686 (99.97%)** of all source-free instances.
- When $S = \emptyset$ ($D - N^+_D[r]$ source-free), every IS-supported weight with $r \notin Q_0$ (as well as $w(r) \ge 1/2$) satisfies $\min_{Q \in \mathcal{Q}(D)} w(Q) \le 1/2$; and if any Disjoint PC $(Q_1, Q_2)$ of $D - N^+_D[r]$ intersects $N^-_D(r)$, $D$ has **Two Disjoint QKs** (hence Full FSQK $\le 1/2$).

### Theorem 2.4 (Weighted Covered-Source Completion Lemma, 15 lines)
For any hereditary class $\mathcal{C}$ satisfying Full FSQK ($\le 1/2$) on source-free digraphs (in particular 2-KP, cographs, QT, unblocked, $\alpha \le 3$), every $R \in \mathcal{C}$ (arbitrary sources and digons) and every $w: V(R) \to \mathbb{R}_{\ge 0}$ admits an independent set $Q_R \subseteq V(R)$ 2-dominating $V(R) \setminus \mathrm{Src}(R)$ with $w(Q_R) \le \frac{1}{2} w(V(R))$.

*Proof (induction on $|V(R)|$):* If $\mathrm{Src}(R) = \emptyset$, apply Full FSQK. Pick $s \in \mathrm{Src}(R)$. If $w(s) \le w(N^+_R(s))$, put $s \in Q_R$ and recurse on $R - N^+_R[s]$. If $w(s) > w(N^+_R(s))$, let $T = \mathrm{Src}(R - s) \setminus \mathrm{Src}(R) \subseteq N^+_R(s)$ (an independent set with $w(T) < w(s)$), put $T \subseteq Q_R$, and recurse on $(R - s) - N^+_{R-s}[T]$. $\square$

### Sharp Obstruction (Refutation of Naive Prescribed-1-Cover IS-FSQK on 2-KP at $n = 4$)
The 4-vertex oriented source-free 3-colorable (2-KP) digraph $H_4$ with arcs `0->3, 1->0, 2->1, 3->1, 3->2` has QKs 1-covering $u = 0$ equal to `{0}` and `{0, 2}`. For $S = \{0\}, w(0) = 1$, every QK 1-covering $0$ has $w(Q) = 1 > 1/2$, showing that any complete Full FSQK proof for 2-KP + 1 vertex must incorporate QKs containing $r$ when $N^-_D(r) \subseteq Q_0$.
