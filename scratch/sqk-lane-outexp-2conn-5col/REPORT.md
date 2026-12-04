# Lane 88 Report: Out-Expansion Double-Counting & Feasibility, Universal IS-Out-Expansion (2-KP+1v & 5-Colorable), and Settling Vertex-Avoidance SQK vs `T01-SQK`

All results below apply to finite loopless digraphs (digons allowed unless explicitly restricted to **oriented** / digon-free digraphs). Zero tracked repository files were modified; all proofs, C++17 search sources, and the exact integer/`Fraction` verifier `verify_all.py` live under `scratch/sqk-lane-outexp-2conn-5col/`.

---

## Summary of Main Results

| Target | Status | Sharp Result |
|---|---|---|
| **1.1 Out-Expansion Double-Counting** | **PROVED (unconditional, digons allowed)** | Every sink-free min-order SQK counterexample satisfies **strict** $\Delta^-(D) > \bar{d} + 1$ (excluding all $\Delta^- \le \bar{d}+1$, in-regular, and $d$-regular digraphs), plus exact 2-walk/covariance bound $\mathrm{Cov}(d^-, d^+) \ge \delta^-(\bar{d}+1) - \bar{d}^2 + (2\cdot\mathrm{digons} + \mathrm{trans\_tri})/n$ (forcing $\delta^- \le \bar{d}-1$ for out-regular and $\mathrm{Var}(d^-) \ge \delta^-(\bar{d}+1)-\bar{d}^2$ for Eulerian). |
| **1.2 Oriented & Sharp Thm 1.7 Feasibility** | **SETTLED (FEASIBLE — explicit witnesses + infinite family)** | Single-vertex out-expansion (even Sharp Thm 1.7) **cannot** by itself refute oriented even-order SQK counterexamples: (a) $O_{13}$ ($n=13$, oriented, SC, no 1-v QK) satisfies $\lvert S(r)\rvert \ge d^+(r)+1$; (b) $W_{12}$ ($n=12$, digons, SC) satisfies $\lvert S(r)\rvert-\lvert T(r)\rvert \ge d^+(r)+1$; (c) the infinite oriented SC no-1-v-QK family $O(T_{2k+1}, m)$ yields $O(T_5, 4)$ ($n=25$, $\lvert S\rvert-\lvert T\rvert \ge d^+$), $O(T_5, 5)$ ($n=30$, $\lvert S\rvert-\lvert T\rvert \ge d^+ + 1$), and $O(T_5, 7)$ ($n=40$, $\lvert S\rvert-\lvert T\rvert \ge d^+ + 3$). |
| **1.3 Universal IS-Out-Expansion (2-KP+1v & 5-Col)** | **PROVED (unconditional, digons allowed) + sharp obstructions** | For any nonempty IS $I$ whose residual $Y'_I = R_I - (S(I)\cup T(I))$ satisfies Covered-Source Completion (automatic in any min-order CE, or when $Y'_I$ is 2-KP), $D$ admits a QK of size $\le \lfloor (n + \lvert I\rvert - 2\lvert I_S\rvert - \lvert N^+(I)\rvert + \lvert S(I)\rvert - \lvert T(I)\rvert)/2 \rfloor$. Closes **20,000/20,000 (100%)** random balanced 5-colorable ($n=15,20$; 0 SA obstructions) and **99.99%** ($n=16$) / **99.975%** ($n=15$) sparse 4-col+1v; sharply obstructed by unbalanced 5-col $K_4^{\leftrightarrow}+12$ leaves ($n=16$) and sink-free oriented 4-col+1v $F_9$ ($n=9$). |
| **2. Vertex-Avoidance SQK & `T01-SQK` (2-Connectivity)** | **VA-SQK REFUTED ($m \ge 7$); `T01-SQK` 0 CEs + partial proofs** | **Vertex-Avoidance SQK is FALSE** for ALL $m \ge 7$ (odd and even, even SC oriented) via the explicit family $H_m$ ($v=2$: $\{2\}$ is a 1-v QK, every QK avoiding $2$ has size $\ge m-3 > \lfloor m/2 \rfloor$; 0 CEs for $m \le 6$). Conversely, **`T01-SQK`** (no `Only-Type-2` digraphs, which alone implies unconditional 2-vertex-connectivity of min-order SQK CEs) has **0 CEs** across exhaustive $m=4$ (2,401 sf digraphs), 31,000 random ($m=5\dots 12$), and 1.44M smooth-gradient SA mutations ($m=5\dots 12$), with partial proofs via IS-Out-Expansion, even-order sinks, and the clone gadget $H^*$. |

---

## Part 1 — Out-Expansion Double-Counting Exclusions (Target 1.1)

Let $D = (V, A)$ be a finite loopless source-free sink-free digraph of order $n$ with average degree $\bar{d} = |A|/n$. For each $r \in V$, let $R_r = D - N^+_D[r]$, $S(r) = \mathrm{Src}(R_r)$, and $T(r) = N^+_{R_r}(S(r))$. Notice that $s \in S(r)$ if and only if $s \notin N^+_D[r]$ and $N^-_D(s) \subseteq N^+_D(r)$ (since $s \notin N^+_D[r]$ already forces $r \notin N^-_D(s)$). Define the dual set
$$R(s) = \{r \in V : s \in S(r)\} = \{r \in V \setminus (N^-_D(s) \cup \{s\}) : N^-_D(s) \subseteq N^+_D(r)\}.$$

### Theorem 1.1 (Strict Max In-Degree Exclusion)
Let $D$ be a sink-free minimum-order Integral SQK counterexample of order $n$ (in particular, any even-order minimum-order SQK counterexample by Lane 87 Thm 1.3). Then:
$$\Delta^-(D) \ge \bar{d} + 1 + \frac{\delta^+(D)\,(\Delta^-(D) - \delta^-(D))}{n} > \bar{d} + 1.$$
In particular, no sink-free digraph with $\Delta^-(D) \le \bar{d} + 1$ (including all in-regular and all $d$-regular sink-free digraphs) can be a minimum-order Integral SQK counterexample.

**Proof.** By Lane 87 Thm 1.7, $|S(r)| \ge d^+_D(r) + 1$ for every $r \in V$. Summing over $r \in V$ gives
$$\sum_{s \in V} |R(s)| = \sum_{r \in V} |S(r)| \ge \sum_{r \in V} (d^+_D(r) + 1) = |A| + n = n(\bar{d} + 1).$$
On the other hand, for every $s \in V$ and every $u \in N^-_D(s)$, every $r \in R(s)$ satisfies $r \to u$, so $R(s) \subseteq N^-_D(u)$, whence $|R(s)| \le \min_{u \in N^-_D(s)} d^-_D(u)$. Let $u_{\min} \in V$ achieve $d^-_D(u_{\min}) = \delta^-(D)$. Since $D$ is sink-free, $d^+_D(u_{\min}) \ge \delta^+(D) \ge 1$. For every $s \in N^+_D(u_{\min})$, we have $u_{\min} \in N^-_D(s)$ and therefore $|R(s)| \le \delta^-(D)$; for all other $n - d^+_D(u_{\min})$ vertices $s$, $|R(s)| \le \Delta^-(D)$. Summing over $s \in V$:
$$n(\bar{d} + 1) \le \sum_{s \in V} |R(s)| \le d^+_D(u_{\min})\,\delta^-(D) + (n - d^+_D(u_{\min}))\,\Delta^-(D) = n\Delta^-(D) - d^+_D(u_{\min})(\Delta^-(D) - \delta^-(D)).$$
Dividing by $n$ and using $d^+_D(u_{\min}) \ge \delta^+(D) \ge 1$ yields the stated inequality. If $\Delta^-(D) = \delta^-(D)$ (in-regular), then $\Delta^-(D) = \bar{d}$, contradicting $\Delta^-(D) \ge \bar{d} + 1$; hence $\Delta^-(D) > \delta^-(D)$, making the inequality strictly $> \bar{d} + 1$. $\square$

### Theorem 1.2 (2-Walk / Degree-Covariance Exclusion)
For every sink-free minimum-order Integral SQK counterexample $D$ of order $n$:
$$\delta^-(D)(|A| + n) \le \sum_{s \in V} d^-_D(s)|R(s)| \le \sum_{u \in V} d^-_D(u) d^+_D(u) - 2\,\mathrm{digons}(D) - \mathrm{trans\_tri}(D),$$
where $\mathrm{digons}(D) = |\{\{u,v\} : u \leftrightarrow v\}|$ and $\mathrm{trans\_tri}(D) = |\{(r,u,s) : r \to u \to s,\, r \to s,\, r \neq s\}|$. Dividing by $n$:
$$\mathrm{Cov}(d^-, d^+) \ge \delta^-(D)(\bar{d} + 1) - \bar{d}^2 + \frac{2\,\mathrm{digons}(D) + \mathrm{trans\_tri}(D)}{n}.$$

**Proof.** Every pair $(r, s)$ with $r \in R(s)$ and every $u \in N^-_D(s)$ yields a distinct directed 2-walk $(r, u, s)$ with $r \to u \to s$, $r \neq s$ (not a closed 2-walk from a digon), and $r \not\to s$ (not a transitive triangle). Since there are $d^-_D(s)$ choices of $u$ for each $(r, s)$ with $r \in R(s)$, the total number of such triples is $\sum_{s \in V} d^-_D(s)|R(s)|$, which is bounded above by the total number of 2-walks $\sum_{u \in V} d^-_D(u)d^+_D(u)$ minus the $2\,\mathrm{digons}(D)$ closed 2-walks and minus the $\mathrm{trans\_tri}(D)$ transitive-triangle 2-walks (which are disjoint since $r \neq s$ in a transitive triangle). Lower-bounding $d^-_D(s) \ge \delta^-(D)$ and applying $\sum_s |R(s)| \ge |A| + n$ gives the result. $\square$

**Immediate Corollaries of Theorem 1.2:**
1. **Out-regular digraphs ($d^+ \equiv \bar{d}$):** $\mathrm{Cov}(d^-, d^+) = 0$, so $\delta^-(D) \le \lfloor \bar{d}^2 / (\bar{d}+1) \rfloor = \bar{d} - 1$.
2. **Eulerian / balanced digraphs ($d^- \equiv d^+$):** $\mathrm{Var}(d^-) \ge \delta^-(D)(\bar{d}+1) - \bar{d}^2 + (2\,\mathrm{digons}(D) + \mathrm{trans\_tri}(D))/n$.
3. **General Cauchy-Schwarz bound:** $\sqrt{(\bar{d}^2 + \mathrm{Var}(d^-))(\bar{d}^2 + \mathrm{Var}(d^+))} \ge \delta^-(D)(\bar{d}+1)$.

### Theorem 1.3 (Sharp Per-Vertex $R(s)$ & Even-$n$ Sum Bound)
For any source-free digraph $D$ and any $s \in V$, since $R(s) \subseteq \bigcap_{u \in N^-_D(s)} (N^-_D(u) \setminus (N^-_D(s) \cup \{s\}))$, we have
$$|R(s)| \le \min_{u \in N^-_D(s)} \bigl(d^-_D(u) - |N^-_D(u) \cap N^-_D(s)| - \mathbf{1}_{s \to u}\bigr).$$
Moreover, for any even-order minimum-order Integral SQK counterexample $D$, Sharp Thm 1.7 ($|S(r)| - |T(r)| \ge d^+_D(r) + 1$, proved as Corollary 3.2 below for $|I|=1$) gives $\sum_{s \in V} |R(s)| \ge |A| + n + \sum_{r \in V} |T(r)|$.

---

## Part 2 — Settling Oriented & Sharp Thm 1.7 Feasibility (Target 1.2)

We settle Target 1.2 decisively: **both** $|S(r)| \ge d^+(r) + 1$ **and** the sharpest version $|S(r)| - |T(r)| \ge d^+(r) + c$ (for arbitrarily large $c > 0$) are feasible for **oriented (digon-free), strongly connected, sink-free, source-free digraphs with NO 1-vertex QK**.

1. **Smallest Oriented $|S(r)| \ge d^+(r) + 1$ Witness Found ($O_{13}$, $n=13$, 24 arcs, SC, oriented, no 1-v QK):**
   `0->{3,4}`, `1->{6}`, `2->{6,8}`, `3->{2,6,9,11}`, `4->{6}`, `5->{3,10}`, `6->{0,5,7}`, `7->{3,12}`, `8->{6}`, `9->{1,6}`, `10->{6}`, `11->{1,6}`, `12->{6}`. (SA up to 60 restarts $\times$ 25k steps found `bestE = 1` at $n = 12$.)
2. **Digon Sharp Thm 1.7 Witness ($W_{12}$, $n=12$, 35 arcs, SC):**
   Bidirected $K_4$ on hubs $\{1, 3, 10, 11\}$ plus 8 leaves (2 per hub, each pointing to 3 or 4 hubs). Satisfies $|S(r)| - |T(r)| \ge d^+(r) + 1$ for all 12 vertices (exact arcs in `verify_all.py`).
3. **Theorem 2.1 (Infinite Oriented SC No-1-v-QK Family for Sharp Thm 1.7 — $O(T_{2k+1}, m)$):**
   Let $H = T_{2k+1}$ ($k \ge 2$) be a regular tournament on $2k+1$ vertices (so $d^+_H(h) = d^-_H(h) = k$ for all $h \in H$). For each $h \in H$, attach $m \ge 2$ private leaves $L(h)$ with arcs $h \to \ell$ and $\ell \to h'$ for all $h' \in H \setminus \{h\}$. Total order $n = (2k+1)(m+1)$.
   - **Oriented, SC, sink-free, source-free:** $H$ is a tournament, leaves have in-arcs only from $h$ and out-arcs only to $H \setminus \{h\}$, so zero digons.
   - **No 1-vertex QK:** From any hub $h$, leaves in $L(h')$ for $h' \in N^-_H(h)$ are at distance 3; from any leaf $\ell \in L(h_0)$, other leaves in $L(h_0) \setminus \{\ell\}$ are at distance 3.
   - **Exact $|S(r)| - |T(r)|$:**
     - For a hub $h \in H$: $d^+(h) = k + m$, $S(h) = \bigcup_{h' \in N^+_H(h)} L(h')$ ($|S(h)| = km$), $T(h) = N^-_H(h)$ ($|T(h)| = k$). Thus $|S(h)| - |T(h)| = k(m - 1)$, giving excess $(|S(h)| - |T(h)|) - d^+(h) = (k-1)m - 2k$.
     - For a leaf $\ell \in L(h_0)$: $d^+(\ell) = 2k$, $S(\ell) = \bigcup_{h' \neq h_0} L(h')$ ($|S(\ell)| = 2km$), $T(\ell) = \{h_0\}$ ($|T(\ell)| = 1$). Thus $|S(\ell)| - |T(\ell)| = 2km - 1$.
   - **Explicit small instances (verified in `verify_all.py`):**
     - $O(T_5, 4)$ ($n = 25$): $|S(r)| - |T(r)| \ge d^+(r)$ for all 25 vertices.
     - $O(T_5, 5)$ ($n = 30$): $|S(r)| - |T(r)| \ge d^+(r) + 1$ for all 30 vertices (even-$n$ Sharp Thm 1.7!).
     - $O(T_5, 7)$ ($n = 40$): $|S(r)| - |T(r)| \ge d^+(r) + 3$ for all 40 vertices (beats even the $S(r) \cap N^-(r) \neq \emptyset$ sharp bound!).
   - This explains why SA up to $n = 24$ saw `bestE >= 3` for oriented $|S|-|T| \ge d^+$: the $T_5$-family threshold is $n = 25$ / $n = 30$.

---

## Part 3 — Universal Independent-Set Out-Expansion Theorem (Target 1.3)

### Theorem 3.1 (Universal IS-Out-Expansion Lift)
Let $D$ be a finite loopless source-free digraph of order $n$ (digons allowed), and let $I \subseteq V(D)$ be any nonempty independent set. Define:
- $R_I = D - N^+_D[I]$, $S(I) = \mathrm{Src}(R_I)$, $T(I) = N^+_{R_I}(S(I))$, $Y'_I = R_I - (S(I) \cup T(I))$;
- $I_S = \{x \in I : N^-_D(x) \cap S(I) \neq \emptyset\}$.

Suppose $D[Y'_I]$ admits a Covered-Source Completion $Q_Y$ of size $\le \lfloor |Y'_I|/2 \rfloor$ (automatic whenever $D$ is a minimum-order Integral SQK counterexample, OR unconditionally whenever $D[Y'_I]$ belongs to a hereditary Full-FSQK $\le 1/2$ class such as 2-KP, cographs, QT, unblocked, or $\alpha \le 3$ by Lane 87 Thm 2.4). Then $D$ admits a quasi-kernel $Q$ of size
$$|Q| \le |I \setminus I_S| + |S(I)| + \left\lfloor \frac{|Y'_I|}{2} \right\rfloor = \left\lfloor \frac{n + |I| - 2|I_S| - |N^+_D(I)| + |S(I)| - |T(I)|}{2} \right\rfloor.$$

**Proof.** Let $Q_0 = S(I) \cup Q_Y \subseteq V(R_I)$. Since $S(I) = \mathrm{Src}(R_I)$, $S(I)$ is independent and receives no arcs from $Y'_I$; since $T(I) = N^+_{R_I}(S(I))$, $S(I)$ sends no arcs to $Y'_I$. Hence $Q_0$ is independent. Moreover, $Q_0$ 2-dominates all of $R_I$: $S(I) \subseteq Q_0$, $T(I)$ is 1-dominated by $S(I)$, every source of $D[Y'_I]$ has an in-neighbor in $T(I)$ (so is 2-dominated by $S(I)$), and every non-source of $D[Y'_I]$ is 2-dominated by $Q_Y$.

Now let $I_{\mathrm{cov}} = I \cap N^+_D(Q_0) \supseteq I_S$ and $I_{\mathrm{rem}} = I \setminus I_{\mathrm{cov}}$. Set $Q = Q_0 \cup I_{\mathrm{rem}}$.
- **Independence:** $Q_0$ and $I_{\mathrm{rem}}$ are independent; $I_{\mathrm{rem}}$ sends no arcs to $Q_0 \subseteq V(R_I) = V(D) \setminus N^+_D[I]$; and $Q_0$ sends no arcs to $I_{\mathrm{rem}} = I \setminus N^+_D(Q_0)$.
- **2-Domination:** $R_I$ is 2-dominated by $Q_0$; each $x \in I_{\mathrm{rem}}$ is in $Q$ (1-dominating $N^+_D(x)$); each $x \in I_{\mathrm{cov}}$ is 1-dominated by $Q_0$ (2-dominating $N^+_D(x)$). Thus $Q$ is a QK of $D$.
- **Size:** $|I_{\mathrm{rem}}| \le |I \setminus I_S| = |I| - |I_S|$, and $|Y'_I| = n - |I| - |N^+_D(I)| - |S(I)| - |T(I)|$, yielding the stated floor bound. $\square$

### Corollaries & Benchmarks
1. **Corollary 3.2 (Min-Order SQK Counterexample IS-Expansion):** Every nonempty IS $I$ in a minimum-order Integral SQK counterexample $D$ satisfies
   $$|S(I)| - |T(I)| \ge |N^+_D(I)| - |I| + 2|I_S| + (2 - (n \bmod 2)).$$
   (Setting $I = \{r\}$ recovers Sharp Thm 1.7: $|S(r)| - |T(r)| \ge d^+_D(r) + 1$ for even $n$, $\ge d^+_D(r)$ for odd $n$, and $+2$ more when $S(r) \cap N^-_D(r) \neq \emptyset$.)
2. **Corollary 3.3 (5-Colorable Integral SQK):** For any 5-colorable source-free digraph $D = C_1 \sqcup \dots \sqcup C_5$, each $R_{C_i} \subseteq D - C_i$ is 4-colorable (2-KP). Hence $D$ satisfies Integral SQK whenever **at least one** color class $C_i$ has $|S(C_i)| - |T(C_i)| \le |N^+_D(C_i)| - |C_i| + 2|C_{i,S}| + (1 - (n \bmod 2))$ (in particular, whenever any $C_i$ has $|N^+_D(C_i)| + |T(C_i)| \ge \lfloor n/2 \rfloor$).
   - **Benchmark:** Closes **20,000 / 20,000 (100.00%)** random balanced 5-colorable digraphs at $n = 15, 20$ (compared to 49.3% / 40.9% for Lane 87's $S(C_i) = \emptyset$), with **0 obstructions** in SA on balanced 5-colorings ($n = 10, 12, 15, 16, 20$).
   - **Sharp Unbalanced Obstruction:** $K_4^{\leftrightarrow} + 12$ leaves ($n = 16$, color sizes $1,1,1,1,12$) has `qbound(C_i) >= 9 > 8` for all 5 color classes.
3. **Corollary 3.4 (2-KP + 1 Vertex Integral SQK):** For any 2-KP + 1v source-free digraph $D = A_1 \sqcup A_2 \sqcup \{r\}$, every IS $I \ni r$ has $Y'_I \subseteq D - r$ 2-KP. Hence $D$ satisfies Integral SQK whenever **any** IS $I \ni r$ satisfies the bound of Theorem 3.1.
   - **Benchmark:** At sparse densities $p \in [0.08, 0.50]$, closes **9,999 / 10,000 (99.99%)** at $n = 16$ (2-IS) and **19,995 / 20,000 (99.975%)** at $n = 15$ (3-IS), where Lane 87's $|S(r)| \le d^+(r)$ closed 94.0%.
   - **Sharp Sink-Free Obstruction ($F_9$, $n = 9$, oriented 4-col+1v):** `0->1`, `1->{2,3,4,6,7,8}`, `2->{0,5}`, `{3,4,5,6,7,8}->{0}`. Here $r=0$ is adjacent to all other vertices, so $\{0\}$ is the unique IS containing $0$, and `qbound({0}) = 6 > 4 = floor(9/2)`.

---

## Part 4 — Settling Vertex-Avoidance SQK & `T01-SQK` / 2-Vertex-Connectivity (Target 2)

Recall Lane 87 Thm 1.6: an even-order minimum-order SQK counterexample $D$ with a cut-vertex $v$ ($D - v = A \sqcup B$) must have one side $H_A = D[A \cup \{v\}]$ be **Type-0-only** (every small QK contains $v$, i.e. **Vertex-Avoidance SQK fails**) and the other side $H_B = D[B \cup \{v\}]$ be **Type-2-only** (every small QK has $\mathrm{dist}(Q, v) = 2$, i.e. **`T01-SQK` fails**).

### Theorem 4.1 (Refutation of Vertex-Avoidance SQK for ALL $m \ge 7$)
For every integer $m \ge 7$ (both odd and even), there exists a finite, loopless, **oriented (digon-free), strongly connected, sink-free, source-free** digraph $H_m$ of order $m$ with a vertex $v = 2$ such that:
1. $\{2\}$ is a 1-vertex QK of $H_m$ (Type 0);
2. Every QK $Q$ of $H_m$ with $2 \notin Q$ satisfies $|Q| \ge m - 3 > \lfloor m/2 \rfloor$.

**Construction & Proof.** Let $V(H_m) = \{0, 1, \dots, m-1\}$ and $L = \{0, 4, 5, \dots, m-1\}$ ($|L| = m - 3$). Arcs:
- $2 \to x$ and $x \to 3$ for all $x \in L$;
- $3 \to 2$, $1 \to 3$, $4 \to 1$, $5 \to 1$.

Clearly $H_m$ is oriented, sink-free, source-free, and strongly connected ($2 \to 4 \to 1 \to 3 \to 2$ and $2 \to x \to 3$). Since $2 \to L \to 3$ and $2 \to 4 \to 1$, $\{2\}$ is a 1-vertex QK. Now let $Q$ be any QK of $H_m$ with $2 \notin Q$:
- **Case 1 ($3 \in Q$):** Every vertex in $\{0, 1, 2, 4, \dots, m-1\} = V(H_m) \setminus \{3\}$ is adjacent to $3$, so $Q = \{3\}$. However, $\mathrm{dist}(3, 1) = 3$ ($3 \to 2 \to 4 \to 1$), contradiction!
- **Case 2 ($3 \notin Q$):** Since $2, 3 \notin Q$, for every $x \in L$ we have $N^-(x) = \{2\}$ and $N^-(2) = \{3\}$, so no vertex in $Q \setminus \{x\}$ can 2-dominate $x$. Thus $L \subseteq Q$, giving $|Q| \ge |L| = m - 3 > \lfloor m/2 \rfloor$ for all $m \ge 7$. $\square$

*(Sharpness: Exhaustive search over all 2,401 source-free digraphs on $m = 4$, plus 20,000 random and 240,000 smooth-gradient SA steps each on $m = 5, 6$, found **0** counterexamples for $m \le 6$.)*

### Status of `T01-SQK` (No Type-2-Only Digraphs)
Because Vertex-Avoidance SQK is FALSE for all $m \ge 7$, proving unconditional 2-vertex-connectivity via Lane 87 Thm 1.6 reduces sharply to **`T01-SQK`**: *every source-free digraph $H$ of order $m \ge 2$ and every $v \in V(H)$ admits a QK $Q$ of size $\le \lfloor m/2 \rfloor$ with $v \in Q \cup N^+_H(Q)$.*

- **Empirical Evidence (0 Counterexamples):**
  - Exhaustive $m = 4$ (all 2,401 source-free digraphs): **0 CEs**.
  - Random $m = 5 \dots 12$ (31,000 source-free digraphs): **0 CEs**.
  - Smooth-gradient SA minimizing `#good_seeds` in $\{v\} \cup N^-_H(v)$ across $m = 5 \dots 12$ (60 restarts $\times$ 3,000 steps per $m$, 1.44M mutations): **0 CEs** (`min_good_seeds = 1` at every $m$).
- **Proved Partial `T01-SQK` Reductions (assuming SQK($< m$) or SQK($m+1$)):**
  1. **Out-Expansion `T01-SQK`:** Applying Theorem 3.1 with $I = \{v\}$ always produces a **Type-0 or Type-1** QK of $H$ at $v$ ($Q_0$ if $Q_0 \cap N^-_H(v) \neq \emptyset$, else $Q_0 \cup \{v\}$). Thus `T01-SQK` holds whenever $|S_H(v)| - |T_H(v)| \le d^+_H(v) - (m \bmod 2) + 2\cdot\mathbf{1}_{S_H(v) \cap N^-_H(v) \neq \emptyset}$.
  2. **Even-Order Sink `T01-SQK`:** If $m = 2k$ is even and $d^+_H(v) = 0$, then $H - v$ is source-free of order $2k - 1$; any QK $Q'$ of $H - v$ of size $\le k - 1$ is either Type 1 (if $Q' \cap N^-_H(v) \neq \emptyset$) or extends to Type 0 $Q' \cup \{v\}$ of size $\le k$.
  3. **Even-Order Clone-Gadget Reduction ($H^*$):** For even $m = 2k$, form $H^* = H \cup \{z\}$ with $N^-_{H^*}(z) = \{v\}$ and $N^+_{H^*}(z) = N^+_H(v)$. Assuming SQK($m + 1$), any QK $Q^*$ of $H^*$ of size $\le k$:
     - If $z \notin Q^*$: $Q^*$ is a Type-0 or Type-1 QK of $H$ of size $\le k$.
     - If $z \in Q^*$ and $Q^* \cap N^-_H(v) = \emptyset$: $(Q^* \setminus \{z\}) \cup \{v\}$ is a Type-0 QK of $H$ of size $\le k$.
     - Only **Case 2b** ($z \in Q^*$ and $Q^* \cap N^-_H(v) \neq \emptyset$, where $Q^* \setminus \{z\}$ misses vertices of $N^+_H(N^+_H(v))$ previously 2-dominated only via $z$) remains open.

---

## Verification Receipts

- `python3 scratch/sqk-lane-outexp-2conn-5col/verify_all.py`: **PASSED (exit code 0)** — exact integer/`Fraction` verification of all 3 suites (double-counting bounds, $O_{13}$, $W_{12}$, $O(T_5, 4/5/7)$, $O(T_7, 4)$, 100 exact IS-Out-Expansion lifts, $K_4^{\leftrightarrow}+12$ leaves, $F_9$, $H_7 \dots H_{11}$, and 50 Clone-Gadget $H^*$ checks).
- C++17 search sources saved under `scratch/sqk-lane-outexp-2conn-5col/`: `probe_outexp.cpp`, `probe_target2_va.cpp`, `probe_deep_both.cpp`, `inspect_witnesses.cpp`, `probe_is_outexp_and_t01.cpp`, `probe_tail_and_t01.cpp`, `attack_t01_and_n13.cpp`, `check_min_va_and_n9.cpp`.
