# SQK Lane 201: Independent Audit of Lane 199, Semicomplete-$B$ / $K_2+K_1$ Closures, and $\Delta^- \le 2$ Strong P / `Gen-5050`

**Directory:** `scratch/sqk-lane-audit-l199-semicomp-b-k2k1-and-din2-gen5050/`  
**Verifier:** `verify_all.py` (5/5 exact integer/`Fraction` suites PASS, exit 0) + C++17 certificates `exh_n6_din2.cpp` and `probe_din2_sa.cpp`.  
**Scope:** Zero tracked repository or Lean files modified.

---

## Executive Summary

| Target | Item | Verdict / Outcome | Exact Evidence |
| :--- | :--- | :--- | :--- |
| **1.1** | L199 Thm 3.2A (King-of-$N^-_T(y)$ Lemma) | **PARTIAL — 2 structural catches + unconditional Dichotomy repair (Thm 3.2A')** | `D6` ($n=6$, SC, ori, $T=\emptyset$, 0 $v^*$-avoiding QKs covering $S$) & `CatchB_8v_exactUb` ($n=8$, SC, $v^* \not\sim S$, $U(b)=\{v^*\}$ exact, $U(4)=\{5\}$, 0 $v^*$-avoiding QKs covering $S$); 150/150 random+digon pass Thm 3.2A' & exact JSS $t^* \ge 1/2$ |
| **1.2** | L199 Thm 3.2B ($S_2$ residual bound) | **VERIFIED + sharpened via $B_1 \sqcup B_0$ decomposition** | $p(S_2) > \frac{2}{3}W \implies \frac{p(S_2)p(K)}{4W} < \frac{W}{18}$; Disjoint-QK $q$-cancellation $p(N^+[Q_1])+p(N^+[Q_2]) < W$ |
| **1.3** | L199 Thm 3.1 ($K_2+K_1$ SoS) & Mutual-In-Covered Digons (`Gen-5050`) | **AIRTIGHT** (+ explicit $A(0) \subseteq N^+(z_1)$ scope note on Thm 3.1) | Exact 50/50 pushforward verified on 8v digon+sink+non-SC residual; exact SoS identity on `W7_K2K1_15_31` |
| **2.1** | Semicomplete-$B$ $\alpha(D) \le 2$ Closure | **NEW Thm 2.1 (Zero-$B_0$ Closure) + $B_0 \cap S_2$ Monotonicity Lemma** | Seals all $B_0=\emptyset$ ($v^* \notin P$) for arbitrary $|B| \ge 1$, arbitrary $p(S_2)$, arbitrary digons/sinks; `Disjoint-U S2` $t^*=2/3$; 60/60 random+digon (1,119 monotonicity checks) pass |
| **2.2** | $K_2+K_1$ ($|V \setminus K(D)| = 3$) Closure | **NEW Thm 2.2 (Pairwise-Disjoint-$U$ / Single-Overlap-Empty + Subcase B $z_2 \not\sim 0$)** | Seals $U(0)\cap U(1)=\emptyset$, $U(0)\cap U(2)=\emptyset$, and $\exists z_2 \in U(0)\cap U(2) \cap K$ with $z_2 \not\sim 0$ ($A(0)=\emptyset$); 151/151 real $K_2+K_1$ pass (20 pairwise-disjoint-$U$ have $\min t^*=2/3$) |
| **3** | $\Delta^- \le 2$ SC `Gen-5050` / `Strong P` | **NEW Thms 3.1–3.3 + Exhaustive $n \le 6$ Certification (11.4M digraphs, 0 Strong P escapers)** | Proved Sink-Deletion for Strong P, Universal Strong P for ALL $\Delta^-=1$ SF & odd-cycle-free SF; exhaustive $n=3$ (27), $n=4$ (1,296), $n=5$ (100,000), $n=6$ (1,518,750 sym-broken = 11,390,625 SF, 460,923 SC): **0 Strong P escapers**; 324/324 circulants ($n\le 14$), De Bruijn $B(2,3), B(2,4)$, Kautz $K(2,2), K(2,3)$, SA ($n \le 12$): **0 escapers** |

---

## 1. Target 1: Independent Audit of Lane 199

### 1.1 Audit of Theorem 3.2A (King-of-$N^-_T(y)$ Lemma) — PARTIAL WITH TWO CATCHES & REPAIR

**Audited Claim (L199 Thm 3.2A):** In any finite loopless source-free $\alpha(D) \le 2$ digraph with semicomplete $B = V \setminus K(D)$, nonempty $S \subseteq B$, and common uncovered vertex $v^* \in \bigcap_{b \in S} U(b)$, there exists a $v^*$-avoiding QK $Q$ ($|Q| \le 2$) with $S \subseteq N^+[Q]$.

**Verdict: PARTIAL — TWO GENUINE STRUCTURAL CATCHES.**

1. **Catch #1 (`D6`, $n = 6$, strongly connected, oriented, $\alpha(D_6) = 2$):**
   - Arcs: $(0,1),(1,2),(2,0),(5,0),(5,1),(5,2),(5,3),(4,5),(3,4),(0,3),(1,3),(2,3)$.
   - $K(D_6) = \{4, 5\}$, $B = \{0, 1, 2, 3\}$ is a tournament, $S = \{0, 1, 2\}$, $v^* = 5$, and $U(b) = \{5\}$ for all $b \in S$.
   - $N^-(v^*) = \{4\} \subseteq K(D_6)$ with $4$ non-adjacent to $S$, so $T := \{t \in V \setminus \{v^*\} : S \subseteq N^+[t]\} = \emptyset$.
   - All QKs are $\{(4,),(5,),(0,4),(1,4),(2,4)\}$: **0 $v^*$-avoiding QKs 1-cover $S$** (exact JSS $t^* = 1/2$).

2. **Catch #2 (`CatchB_8v_exactUb`, $n = 8$, strongly connected, $\alpha(D_8) = 2$, $v^*$ non-adjacent to $S$, and $U(b) = \{v^*\}$ EXACTLY for all $b \in S$):**
   - Arcs: $(0,1),(1,2),(2,0),(3,0),(3,1),(3,2),(3,6),(4,3),(4,0),(4,1),(4,2),(5,4),(5,3),(6,5),(6,3),(0,7),(1,7),(2,7),(7,3),(7,4),(7,5),(6,7),(5,7)$.
   - $K(D_8) = \{5, 6, 7\}$, $B = \{0, 1, 2, 3, 4\}$ is a tournament, $S = \{0, 1, 2\}$, $v^* = 6$ is non-adjacent to $S$, and $U(b) = \{6\}$ for all $b \in S$.
   - Here $T = \{3, 4\} \subseteq B$, $y = 3 \in N^-(v^*) \cap T$, $N^-_T(3) = \{4\}$, so the unique king of $N^-_T(y)$ is $u = 4$.
   - **Root cause of the gap:** Lane 199's proof asserted $U(u) \setminus \{v^*\} \subseteq T$. This holds for $w \in U(u) \cap B$ (by semicompleteness of $B$), **but fails for $w \in U(u) \cap K(D)$ non-adjacent to $S$ with $w \to u$!** In `CatchB_8v_exactUb`, $U(4) = \{5\}$ with $5 \in K(D_8) \setminus T$ and $5 \to 4$.
   - All QKs are $\{(5,),(6,),(7,),(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(4,6)\}$: **0 $v^*$-avoiding QKs 1-cover $S$** (exact JSS $t^* = 1/2$).

**Unconditional Repair — Theorem 3.2A' (Repaired Common-$v^*$ Semicomplete-$B$ Dichotomy):**  
*Let $D = (V, A)$ be a finite loopless source-free digraph with $\alpha(D) \le 2$, semicomplete $B = V \setminus K(D)$, nonempty $S \subseteq B$, and $v^* \in \bigcap_{b \in S} U(b)$ (arbitrary $|B| \ge 1$, arbitrary $U(b) \supseteq \{v^*\}$, arbitrary digons/sinks). Then at least one of the following holds:*
- **(Outcome I)** *There exists a $v^*$-avoiding QK $Q \in \mathcal{Q}(D)$ with $|Q| \le 2$ and $S \subseteq N^+[Q]$; or*
- **(Outcome II)** *There exists a $v^*$-avoiding king $w \in K(D) \setminus \{v^*\}$ with NO arcs from $S$ to $w$ (so every $b \in S$ satisfies either $w \to b$ or $\{w, b\} \in \mathcal{Q}(D)$).*

*Proof.* Let $T := \{t \in V \setminus \{v^*\} : S \subseteq N^+[t]\}$.
- If $N^-(v^*) \cap K(D) \ne \emptyset$, pick $y \in N^-(v^*) \cap K(D)$. Since $v^* \in U(b)$ for all $b \in S$, no $b \in S$ has an arc $b \to y$. Thus $y \in K(D) \setminus \{v^*\}$ gives Outcome II (and Outcome I if $y \in T$).
- Otherwise $N^-(v^*) \subseteq B$. Since $D$ is source-free, pick $y \in N^-(v^*) \subseteq B$. For every $b \in S \subseteq B$, $b \ne y$ (as $y \to v^*$ and $b \not\to v^*$) and $b \not\to y$ (as $v^* \in U(b)$), so semicompleteness of $B$ forces $y \to b$; hence $y \in T$.
- If $T \cap K(D) \ne \emptyset$, any $t \in T \cap K(D)$ yields Outcome I with $Q = \{t\}$.
- Otherwise $T \subseteq B$, so $D[T]$ is semicomplete. Set $u := y$ if $N^-_T(y) = \emptyset$, and otherwise let $u$ be a king of the nonempty finite semicomplete digraph $D[N^-_T(y)]$. Then: (i) $u$ is a king of $D[T]$ (every $t \in T \setminus (N^-_T(y) \cup \{y\})$ satisfies $y \to t$ by semicompleteness of $D[T]$, so $u$ 2-reaches $t$ via $y$); and (ii) $u$ 2-reaches $v^*$ via $y \to v^*$. Hence $U(u) \subseteq V \setminus (T \cup \{v^*\})$.
- Since $u \in T \subseteq B$, pick any $w \in U(u) \subseteq V \setminus (T \cup \{v^*\})$. Because $w \notin T$, some $b_0 \in S$ has $w \notin N^-[b_0]$ (i.e., $w \ne b_0$ and $w \not\to b_0$). Because $u \in T$ ($S \subseteq N^+[u]$) and $w \in U(u)$, NO vertex $b \in S$ has an arc $b \to w$. In particular, $w \not\sim b_0$, so semicompleteness of $B$ forces $w \in K(D) \setminus \{v^*\}$. If $w \not\sim u$, then $Q = \{u, w\}$ satisfies Outcome I; if $w \to u$, then $w$ satisfies Outcome II. $\square$

Verified constructively on `Witness1_NoQy` (Outcome I: `(4,)`), `D6` (Outcome II: `w=4`), `CatchB_8v_exactUb` (Outcome II: `w=5`), and 150/150 random+digon common-$v^*$ semicomplete-$B$ digraphs (0 failures, all exact JSS $t^* \ge 1/2$).

### 1.2 Audit of Theorem 3.2B, Theorem 3.1, and Mutual-In-Covered Digons

- **Mutual-In-Covered Digons (`Gen-5050`):** **100% airtight.** Given $u \leftrightarrow v$ with $N^-(u) \subseteq N^+[v]$, $N^-(v) \subseteq N^+[u]$, and $H := V \setminus (N^+[u] \cup N^+[v])$ source-free, setting $A_1 = \{u\}, A_2 = \{v\}, H_1 = H_2 = H$ satisfies all five `Gen-5050` axioms (including $H \subseteq V \setminus N[u]$ because $N^-(u) \subseteq N^+[v] \subseteq V \setminus H$, and $V \setminus H \subseteq N^+[u] \cup N^{++}(u)$ via $u \to v$). Verified constructively in exact `Fraction` arithmetic on an 8-vertex digon + sink + non-SC residual digraph.
- **Theorem 3.1 ($K_2+K_1$ Subcase A/A' SoS Cancellation):** **Airtight** (with the explicit scope note that when $A(0) := K_P \setminus N[0] \ne \emptyset$, $\{z_1, 0\}$ covers $N^+_P[0] \sqcup \{1,2\} \sqcup (A(0) \cap N^+(z_1))$, so exact cancellation holds whenever $A(0) \subseteq N^+(z_1)$, in particular whenever $A(0) = \emptyset$ as in `W7_K2K1_15_31`).
- **Theorem 3.2B ($S_2$ Residual Bound):** The Disjoint-QK $q$-cancellation $p(N^+[Q_1]) + p(N^+[Q_2]) < W$ and residual bound $p(S_2) > \frac{2}{3}W \implies \frac{p(S_2)p(K)}{4W} < \frac{W}{18}$ are verified in exact `Fraction` arithmetic.

---

## 2. Target 2: Semicomplete-$B$ & $K_2+K_1$ ($\alpha(D) \le 2$) Closures

### 2.1 New Theorem 2.1 (Zero-$B_0$ Semicomplete-$B$ Closure) & $B_0 \cap S_2$ Monotonicity

In a Farkas counterexample $(p, q)$ to $\mathrm{JointStrongSim}(D)$ ($\Phi(Q) := p(N^+[Q]) - q(Q) < \frac{W - \delta}{2}$ for all $Q \in \mathcal{Q}(D)$, $W = p(V) > 0$, $\delta = q(V) \ge 0$) with unique heavy king $v^* \in K(D)$ ($q(v^*) > \frac{\delta}{2}$), partition $B_P = B_1 \sqcup B_0$ where:
- $B_1 := \{b \in B_P : \exists z_b \in K(D) \setminus \{v^*\} \text{ with } z_b \not\sim b\}$ (every $b \in B_1$ lies in a $v^*$-avoiding QK $\{b, z_b\}$),
- $B_0 := \{b \in B_P : K(D) \setminus \{v^*\} \subseteq N[b]\}$ (every $b \in B_0$ satisfies $V \setminus N[b] \subseteq \{v^*\}$).

**Theorem 2.1 (Zero-$B_0$ Semicomplete-$B$ Closure).** *If $B_0 = \emptyset$ and $v^* \notin P$, then no Farkas counterexample exists — for arbitrary $|B| \ge 1$, arbitrary $p(S_2) \in [0, W]$, arbitrary digons, and arbitrary sinks.*

*Proof.* Every $v^*$-avoiding QK $Q$ satisfies $q(Q) \le \delta - q(v^*) < \frac{\delta}{2}$, hence $p(N^+[Q]) < \frac{W}{2}$. For every $v \in P = K_P \cup B_1$, let $A(v) := P \setminus N[v]$. Since $\alpha(D) \le 2$, $D[A(v)]$ is semicomplete. If $A(v) \ne \emptyset$, every $u \in A(v)$ forms a $v^*$-avoiding QK $\{v, u\}$ (when $v \in K_P$, $v \in K(D)$; when $v \in B_1$, semicompleteness of $B$ forces $A(v) \subseteq K_P$), so semicomplete averaging on $(A(v), p)$ yields $u \in A(v)$ with $p(N^+_P[v]) + \frac{1}{2} p(A(v)) \le p(N^+_P[\{v, u\}]) < \frac{W}{2}$. If $A(v) = \emptyset$, either $\{v\}$ (for $v \in K_P$) or $\{v, z_v\}$ (for $v \in B_1$) is a $v^*$-avoiding QK, giving $p(N^+_P[v]) < \frac{W}{2}$. Summing $p(v)\big(p(N^+_P[v]) + \frac{1}{2}p(A(v))\big) < p(v)\frac{W}{2}$ over all $v \in P$ yields $\frac{1}{2}W^2 + \frac{1}{2}\sum_{v \in P} p(v)^2 < \frac{1}{2}W^2$, contradiction. $\square$

**Lemma 2.1 ($B_0 \cap S_2$ Monotone Out-Neighborhood).** *For every $b \in B_0 \cap S_2$ (so $v^* \notin U(b)$) and every $z \in U(b)$, we have $z \ne v^*$ and $N^+[b] \cap B_0 \subseteq N^+(z) \cap B_0$.*

*Proof.* Since $b \in S_2$, $z \ne v^*$. For any $x \in N^+[b] \cap B_0$, since $x \in B_0$ and $z \ne v^*$, $x$ and $z$ are adjacent; since $z \in U(b)$, $x \not\to z$; hence $z \to x$. $\square$

In particular, a vertex $b^* \in B_0 \cap S_2$ maximizing $|N^+[b] \cap B_0|$ satisfies $U(b^*) \cap B_0 = \emptyset$, and any $z \in U(b^*) \cap K(D)$ is a $v^*$-avoiding king 1-covering $N^+[b^*] \cap B_0$. Verified on `Disjoint-U S2` ($t^* = 2/3$) and 60/60 random+digon semicomplete-$B$ digraphs (1,119 monotonicity assertions, 0 failures, all exact JSS $t^* \ge 1/2$).

### 2.2 New Theorem 2.2 ($K_2+K_1$ Pairwise-Disjoint-$U$ & Subcase B Closure)

For $B = V \setminus K(D) = \{0, 1, 2\}$ inducing $K_2 + K_1$ ($1 \to 2$, non-edges $\{0, 1\}, \{0, 2\}$):
1. **Exact QK Equivalence:** $\{0, 1\} \in \mathcal{Q}(D) \iff U(0) \cap U(1) = \emptyset$, and $\{0, 2\} \in \mathcal{Q}(D) \iff U(0) \cap U(2) = \emptyset$. Thus whenever $U(0) \cap U(1) = \emptyset$ OR $U(0) \cap U(2) = \emptyset$ (in particular, **100% of pairwise-disjoint-$U$ instances**), at most 1 non-adjacent pair in $P$ is forbidden, reducing directly to Lane 196's 1-Forbidden-Pair SoS!
2. **New Subcase B ($z_2 \not\sim 0$):** When both $U(0) \cap U(1) \ne \emptyset$ and $U(0) \cap U(2) \ne \emptyset$, if there exists $z_2 \in U(0) \cap U(2) \cap K(D)$ with $z_2 \not\sim 0$, then $\alpha(D) \le 2$ forces $z_2$ adjacent to $2$, and $z_2 \in U(2)$ forces $z_2 \to 2$. Thus $\{z_2, 0\} \in \mathcal{Q}(D)$ covers $N^+_P[0] \sqcup \{2\}$, cancelling $-p(0)p(2)$ in the 2-Forbidden-Pair SoS (when $A(0) \subseteq N^+(z_2)$) and leaving $\frac{1}{2}(p(0) - p(1))^2 + \frac{1}{2}p(2)^2 \ge 0$!
3. **Universal $B$-Covering QK $Q^*$:** Moreover, any $z_1 \in U(0) \cap U(1) \subseteq K(D)$ ALWAYS yields a single QK $Q^* \in \{\{z_1\}, \{z_1, 0\}, \{z_1, 1\}, \{z_1, 2\}\}$ 1-covering all three vertices $\{0, 1, 2\} = B$, forcing $p(0) + p(1) + p(2) < \frac{W}{2}$ at $\delta = 0$ (immediately killing `W7_K2K1_15_31` where $p(B) = 21/31 > 1/2$).

Verified across 151 real $\alpha \le 2$ $K_2+K_1$ digraphs (all exact JSS $t^* \ge 1/2$; 20 pairwise-disjoint-$U$ instances have $\min t^* = 2/3$).

---

## 3. Target 3: Strong P & `Gen-5050` for $\Delta^- \le 2$ Digraphs

### 3.1 Surprising Discovery: Strong P (Not Just `Gen-5050`) Has 0 Escapers Across All Tested $\Delta^- \le 2$ Digraphs

Recall that **Strong P** (existence of two disjoint independent QKs $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V$) is the $H_1 = H_2 = \emptyset$ special case of `Gen-5050` and immediately implies $\mathrm{JointStrongSim}(D)$.

| Test Family ($\Delta^- \le 2$, oriented + digons) | Count Checked | Strong P Escapers | `Gen-5050` Escapers |
| :--- | ---: | ---: | ---: |
| Exhaustive ALL source-free $n = 3$ | 27 (18 SC) | **0** | **0** |
| Exhaustive ALL source-free $n = 4$ | 1,296 (651 SC) | **0** | **0** |
| Exhaustive ALL source-free $n = 5$ | 100,000 (39,780 SC) | **0** | **0** |
| Exhaustive ALL source-free $n = 6$ (sym-broken reps) | 1,518,750 (= 11,390,625 SF; 460,923 SC) | **0** | **0** |
| ALL 2-regular SC circulants $C_n(a, b)$ ($n = 4 \dots 14$) | 324 | **0** | **0** |
| De Bruijn $B(2,3), B(2,4)$ ($n=8,16$) & Kautz $K(2,2), K(2,3)$ ($n=6,12$) | 4 | **0** | **0** |
| Random + adversarial SA 2-in-regular SC ($n = 6 \dots 12$) | 18,300+ (min Strong P pairs: $3 \to 67$) | **0** | **0** |

### 3.2 Proved Structural Theorems for Strong P (Hence `Gen-5050` & `JointStrongSim`)

**Theorem 3.1 (Universal Sink-Deletion Reduction for Strong P — Arbitrary $\Delta^-$).**  
*Let $D$ be any finite loopless source-free digraph with a sink $z$ ($d^+(z) = 0$). If $D - z$ satisfies Strong P, then $D$ satisfies Strong P.*

*Proof.* Let $(Q_1, Q_2)$ be a Strong P pair of $D - z$. Since $D$ is source-free, $N^-(z) \ne \emptyset$ and $N^-(z) \subseteq N^+[Q_1] \cup N^+[Q_2]$.
- If $N^-(z)$ meets $Q_1$: $z \in N^+(Q_1)$. If $N^-(z)$ meets $N^+[Q_2]$, then $z \in N^+[Q_2] \cup N^{++}(Q_2)$ and $(Q_1, Q_2)$ already works; otherwise $N^-(z) \cap Q_2 = \emptyset$, and since $z$ is a sink, $(Q_1, Q_2 \cup \{z\})$ is a Strong P pair of $D$.
- Symmetrically if $N^-(z)$ meets $Q_2$.
- If $N^-(z) \cap (Q_1 \cup Q_2) = \emptyset$: every $p \in N^-(z)$ lies in $N^+(Q_1) \cup N^+(Q_2)$. If $N^-(z)$ meets $N^+(Q_1)$, then $Q_1$ 2-reaches $z$ and $(Q_1, Q_2 \cup \{z\})$ is a Strong P pair of $D$; otherwise $N^-(z) \subseteq N^+(Q_2)$ and $(Q_1 \cup \{z\}, Q_2)$ is a Strong P pair of $D$. $\square$

**Theorem 3.2 (Universal Strong P for ALL $\Delta^- = 1$ Source-Free Digraphs).**  
*Every finite loopless source-free digraph $D$ with $\Delta^-(D) = 1$ (arbitrary sinks, disconnected, arbitrary cycle lengths $k \ge 2$) satisfies Strong P, hence `Gen-5050` and `JointStrongSim`.*

*Proof.* Repeatedly delete sinks via Theorem 3.1 until $D$ is sink-free; every remaining component is a directed cycle $C_k$ ($k \ge 2$), on which $Q_1 = \{0, 2, \dots, 2\lfloor(k-2)/2\rfloor\}$ and $Q_2 = \{1, 3, \dots, 2\lfloor(k-1)/2\rfloor - (k \bmod 2)\}$ (specifically $\{0,2,\dots,k-2\}$ & $\{1,3,\dots,k-1\}$ for even $k$; $\{0,2,\dots,k-3\}$ & $\{1,3,\dots,k-2\}$ for odd $k \ge 3$) form an explicit Strong P pair. $\square$

**Theorem 3.3 (Universal Strong P for Odd-Cycle-Free Source-Free Digraphs — Arbitrary $\Delta^-$).**  
*Every finite loopless source-free digraph $D$ with no odd directed cycles satisfies Strong P.*

*Proof.* By Richardson's Theorem, $D$ has a kernel $K_1$ ($N^+[K_1] = V$), and $D - K_1$ is odd-cycle-free so it has a kernel $K_2$ ($V \setminus K_1 \subseteq N^+[K_2]$). Since $D$ is source-free and $K_1$ is independent, every $q \in K_1$ has an in-neighbor in $V \setminus K_1 \subseteq N^+[K_2]$, so $K_2$ 2-reaches $K_1$ and $(K_1, K_2)$ is a Strong P pair of $D$. $\square$

**Structural Observation ($\Delta^- \le 2$ Residual In-Degree Drop):** For any QK $Q_1$ of any $\Delta^- \le 2$ digraph $D$, the uncovered set $U := V \setminus N^+[Q_1]$ satisfies $\Delta^-(D[U]) \le 1$ (every $u \in U$ has an in-neighbor in $N^+(Q_1)$). Proving universal Strong P for general 2-in-regular SC digraphs with odd cycles remains an attractive next target, backed by 0 escapers across all 11.4M $n \le 6$ digraphs and 18,600+ larger instances.
