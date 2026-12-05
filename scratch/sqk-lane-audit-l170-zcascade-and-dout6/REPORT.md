# SQK Lane 173: Independent Audit of Lane 170 ($Z^*$-Cascade Catch & Repair) and New $Z^*$-Free Closures for Oriented $\Delta^+(D) \le 6$

**Workspace directory:** `scratch/sqk-lane-audit-l170-zcascade-and-dout6/` (zero tracked repository or Lean files modified).  
**Verification script:** `python3 scratch/sqk-lane-audit-l170-zcascade-and-dout6/verify_all.py` (4/4 exact integer/`Fraction` suites, exit 0).  
**C++17 SA script:** `scratch/sqk-lane-audit-l170-zcascade-and-dout6/sa_even_d6_thm3b.cpp` (bounded `timeout 30s`, exploratory only).

---

## Executive Summary

| Target | Result | Status |
| :--- | :--- | :--- |
| **Target 1: Audit of Lane 170 (`sc_bf5fb280ade1ea7e604692ab14e297ba9aaf3d00c5d46921e74d2a2c5efd6d27`)** | **CATCH in Theorem 2.A (Unpatched $Z^*$-Cascade)** — missing $+|I_{\mathrm{bad}}|$ term when $z \in Z^*$ has a single out-neighbor $y(z)$ in $R^{(1)}$ that becomes an uncovered isolated source in $R^{(2)} = R^{(1)} - Z^*$. Explicit oriented SF counterexamples at even $n \in \{16, 26\}$ and odd $n \in \{17, 22\}$. **Proved Exact Repaired $Z^*$-Cascade (Theorem A).** Cor 2.A1 ($\ell(w) \ge 10$), Cor 2.A2 part 1 ($|S_{\mathrm{init}}| \ge 8$), and Thm 3.A / Cor 3.A1 (odd $\ell(w) \ge 6$) are **unproved** by Lane 170's argument; Cor 2.A2 part 2 ($W_1 = \emptyset \implies \delta^+ \ge 3$ for even $\Delta^+ \le 8$) and Thm 2.B (2-type hub-leaf) are **100% airtight** without $Z^*$-Cascade. | **Audited & Repaired** |
| **Target 2: Even-$n$ Oriented $\Delta^+(D) \le 6$ (Zero SF Assumption)** | **Proved New Theorem B ($Z^*$-Free $d^+(v)=2$):** every $d^+(v)=2$ vertex in even-$n$ oriented $\Delta^+ \le 7$ has $|U(v)| \ge 2$ and $|S_{\mathrm{init}}(v)| \ge 7$; at $\Delta^+ \le 6$, $r_1, r_2 \ge 1 \implies a+c \le 5, b+c \le 5, a,b \ge 2, c \le 3, 2 \le |U(v)| \le 5-c$. **Proved New Theorem C (Universal Disjoint-Leaf Expansion & Core Penalty)** and **New Theorem D (Full Arbitrary-Depth Leaf-Driven Even-$n$ Oriented $\Delta^+ \le 6$ Impossibility)**, strictly generalizing Lane 170 Thm 2.B to arbitrary leaves-of-leaves of any depth. General mixed $W_1/W_{\ge 2}$ even-$n$ $\Delta^+ \le 6$ remains **OPEN** (0 SA witnesses for Thm 3.B alone, $n=16..48$, best deficit $24..243$). | **Proved (Theorems B, C, D); General OPEN** |
| **Target 3: Odd-$n$ Oriented SF $\Delta^+(D) \le 6$** | **Proved New Theorem E ($Z^*$-Free):** every $d^+(v)=1$ vertex has $|U(v)| \ge 1, \ell(w) \ge 4$, and every $d^+(v)=2$ vertex has $|U(v)| \ge 1, |S_{\mathrm{init}}(v)| \ge 5$ (via Thm 3.B + Lane 168 Thm 2.A). Odd-$n$ $\delta^+ \ge 2$ at $\Delta^+ \le 6$ reverts to **OPEN** due to the Thm 2.A catch (0 SA witnesses for Thm 3.B alone at $n=17..31$, best deficit $29..93$). | **Proved (Theorem E); General OPEN** |

---

## 1. Target 1: Independent Audit of Lane 170 (`sc_bf5fb280ade1ea7e604692ab14e297ba9aaf3d00c5d46921e74d2a2c5efd6d27`)

### 1.1 Exact Catch in Lane 170's Theorem 2.A (Unpatched $Z^*$-Cascade)

In Lane 170's Theorem 2.A, for a vertex $v$ in an oriented sink-free hereditary SQK min-CE $D$ of order $n$ and parity $e \in \{0, 1\}$, we form $H_0(v) = D - N^+[v]$, peel $S_{\mathrm{init}}(v)$ first (deleting $S_{\mathrm{init}}(v) \cup U(v)$), and obtain $R^{(1)} = H_0(v) - (S_{\mathrm{init}}(v) \cup U(v))$. For $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 = N^+(s_1) \cap U(v) \neq \emptyset$, let $Z^* := S_{\mathrm{init}}(s_1) \cap V(R^{(1)})$.

Every $z \in Z^*$ is indeed a source of $R^{(1)}$ and is 2-reached by $s_1 \in S_{\mathrm{init}}(v)$ (since $z \notin S_{\mathrm{init}}(v)$ forces $N^-(z) \cap A_1 \neq \emptyset$). However, Lane 170 claimed that peeling $Z^*$ immediately after $S_{\mathrm{init}}(v)$ yields:

```math
2|Q| \le 2|S_{\mathrm{init}}(v)| + |V(R^{(1)})| - |Z^*|,
```

which cancels $|S_{\mathrm{init}}(s_1)|$ and $|U(v)|$ to give $|S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e$.

**Why this step fails:** Suppose a vertex $z \in Z^*$ has **exact out-degree 1 into $R^{(1)}$**, say $N^+(z) \cap V(R^{(1)}) = \{y\}$, where $y$ has $N^-(y) = \{z\}$ and $N^+(y) \cap V(R^{(1)}) = \emptyset$ (for instance, $N^+(y) = \{v\}$).
- If we **drop $z$ from $Q$** and delete $Z^*$ from $R^{(1)}$ to form $R^{(2)} = R^{(1)} - Z^*$, then $y$ becomes an **isolated source of $R^{(2)}$** that is **not 2-reached** by $S_{\mathrm{init}}(v) \cup Q_0^{(2)} \cup Q_R$ (distance from $s_1$ to $y$ is $3$: $s_1 \to a_1 \to z \to y$). Thus $y$ must be added to $Q$ (net $+1$ in $2|Q| - |V(R^{(2)})|$), cancelling the $-1$ saved by dropping $z$.
- If instead we **keep $z \in Q$** and delete $\{z, y\}$, this adds $+2$ to $2|Q|$ while removing only $2$ vertices from $R^{(1)}$ (net $0$, not $-1$).

In either case, the pair $\{z, y\}$ contributes **$0$** rather than **$-1$** to $2|Q| - (2|S_{\mathrm{init}}(v)| + |V(R^{(1)})|)$.

**Explicit oriented, source-free, sink-free counterexamples** (verified in `verify_all.py` Suite 1):

| Parity | $n$ | $\ell(w)$ | $|U(v)|$ | $|Z^*|$ | $|I_{\mathrm{bad}}|$ | Min $2|Q|$ (containing $S_{\mathrm{init}}(v)$) | Lane 170 Claimed Bound | Violation | Repaired Bound |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Even | 16 | 4 | 1 | 3 | 3 | 16 | 13 | $+3$ | 16 (OK) |
| Even | 26 | 8 | 4 | 4 | 4 | 28 | 24 | $+4$ | 28 (OK) |
| Odd | 17 | 4 | 1 | 3 | 3 | 18 | 15 | $+3$ | 18 (OK) |
| Odd | 22 | 5 | 2 | 4 | 4 | 22 | 18 | $+4$ | 22 (OK) |

In each example, $v \to w$, $w$ has $\ell(w)$ leaves $S_{\mathrm{init}}(v)$, $s_1 \in S_{\mathrm{init}}(v)$ points to $U(v)$, $u_0 \in U(v)$ has $|Z^*|$ leaves forming $Z^*$, each $z_i \in Z^*$ has a private leaf $y_i$ with $y_i \to v$, and a directed cycle $C_3$ or $C_4$ forms $R_{\mathrm{sf}}$ with all vertices pointing to $v$ (blocking Case B). Dropping any $z_i$ from $Q$ leaves $y_i$ uncovered.

### 1.2 Theorem A (Exact Repaired $Z^*$-Cascade Inequality — 100% Airtight)

**Theorem A (Repaired Universal $Z^*$-Cascade).** *Let $D$ be any oriented (in fact, any source-free, even with digons and other sinks) hereditary SQK min-CE of order $n$ and parity $e \in \{0, 1\}$, and let $v \in V(D)$ with $d^+(v) \ge 1$ and $U(v) \neq \emptyset$. Fix $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 = N^+(s_1) \cap U(v) \neq \emptyset$, and set $Z^* = S_{\mathrm{init}}(s_1) \cap V(R^{(1)})$. Execute:*
1. *Greedily peel into $Q_{Z,2}$ any $z \in Z^*$ having $\ge 2$ remaining out-neighbors in $R^{(1)}$ (each removes $\ge 3$ vertices at cost $+2$, saving $\ge 1$).*
2. *Delete all remaining $Z_{\mathrm{rem}} \subseteq Z^*$ (each having $\le 1$ remaining out-neighbor) without adding them to $Q$, obtaining $R^{(2)}$.*
3. *Greedily peel $R^{(2)}$ into $(Q_0^{(2)}, I_{\mathrm{iso}}, R_{\mathrm{sf}})$ (preferring non-isolated sources), and let $I_{\mathrm{bad}} \subseteq I_{\mathrm{iso}}$ be the isolated peeled sources not 2-reached by $S_{\mathrm{init}}(v) \cup Q_{Z,2} \cup Q_0^{(2)}$.*

*Then $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}| \le |Z^*|$, and*

```math
|S_{\mathrm{init}}(v)| - |U(v)| - |Z^*| + |I_{\mathrm{bad}}| \ge d^+(v) + 2 + e,
```

*which implies*

```math
|S_{\mathrm{init}}(v)| + c_1 + |I_{\mathrm{bad}}| \ge 2 d^+(s_1) + 3 + 2e,
```

*and for $d^+(v) = 1$ ($N^+(v) = \{w\}$): $\ell(w) + |I_{\mathrm{bad}}| \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e$.*

*Proof.* Every vertex in $Z_{\mathrm{rem}}$ is 2-reached by $s_1 \in S_{\mathrm{init}}(v)$, and every vertex in $Q_{Z,2}$ saves $\ge 1$ relative to $2|Q| - |V(R^{(1)})|$. Each $y \in I_{\mathrm{bad}}$ costs $+1$ when added to $Q$, and since $y$ was not 2-reached by $S_{\mathrm{init}}(v) \cup Q_{Z,2} \cup Q_0^{(2)}$, $y$ must have an in-neighbor in $Z_{\mathrm{rem}}$; since each $z \in Z_{\mathrm{rem}}$ has at most $1$ out-neighbor in $R^{(2)}$, $|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}|$. Combining $2|Q| \le 2|S_{\mathrm{init}}(v)| + |V(R^{(1)})| - |Z^*| + |I_{\mathrm{bad}}|$ with $2|Q| \ge n + 1 + e$ and $|Z^*| \ge |S_{\mathrm{init}}(s_1)| - c_1 - (|U(v)| - |A_1|) - |S_{\mathrm{init}}(s_1) \cap N^+[v]|$ yields the bound. Verified on 295/295 random digraphs (including 122 with digons, 135 with sinks, and 1 random $|I_{\mathrm{bad}}| > 0$ hit) plus all 4 adversarial counterexamples in `verify_all.py` Suite 1. $\square$

### 1.3 Complete Audit Table for Lane 170 Claims

| Lane 170 Claim | Audit Verdict | Current Airtight Status |
| :--- | :--- | :--- |
| Audit of Lane 168 | **100% Airtight** | Confirmed. |
| Theorem 2.A (Unpatched $Z^*$-Cascade) | **CATCH** (missing $+|I_{\mathrm{bad}}|$) | Repaired in Theorem A above. |
| Cor 2.A1 (Even-$n$ $\ell(w) \ge 10$, $\delta^+ \ge 2$ for $\Delta^+ \le 9$) | **Unproved** (depends on unpatched Thm 2.A) | Reverts to Lane 168's airtight $\ell(w) \ge 8$ & $\delta^+ \ge 2$ for even-$n$ oriented $\Delta^+ \le 7$ (still covers $\Delta^+ \le 6$!). |
| Cor 2.A2 Part 1 (Even-$n$ $d^+=2 \implies |U| \ge 2, |S_{\mathrm{init}}| \ge 8$) | **Unproved** as stated ($|S_{\mathrm{init}}| \ge 8$) | **Repaired ($Z^*$-Free)** in Theorem B below to $|U(v)| \ge 2, |S_{\mathrm{init}}(v)| \ge 7$ for all even-$n$ oriented $\Delta^+ \le 7$. |
| Cor 2.A2 Part 2 ($W_1 = \emptyset \implies \delta^+ \ge 3$ for even $\Delta^+ \le 8$) | **100% Airtight** (zero $Z^*$-Cascade) | Proved directly by Sperner on $\{v\} \cup U(v)$: $\binom{1+k}{\lfloor(1+k)/2\rfloor} \in \{1, 2, 3, 6\} < \{5, 6, 7, 8\}$ for $k \le 3$, forcing $|S_{\mathrm{init}}(v)| \ge 9 \implies d^+(w_1) \ge 9$. |
| Theorem 2.B (Even-$n$ 2-type hub-leaf $\Delta^+ \le 6$ impossible) | **100% Airtight** (zero $Z^*$-Cascade) | Strictly generalized to **arbitrary-depth leaf-driven** digraphs in Theorem D below. |
| Thm 3.A & Cor 3.A1 (Odd-$n$ $\ell(w) \ge 6$ & $\delta^+ \ge 2$ at $\Delta^+ \le 6$) | **Unproved** (depends on unpatched Thm 2.A) | Reverts to airtight $\ell(w) \ge 4$ on odd-$n$ oriented SF (Theorem E below adds $d^+=2 \implies |U| \ge 1, |S_{\mathrm{init}}| \ge 5$). |

---

## 2. Target 2: New $Z^*$-Free Theorems for Even-Order Oriented $\Delta^+(D) \le 6$ (Zero Sink-Free Assumption)

Every even-order oriented hereditary SQK min-CE $D$ with $\Delta^+(D) \le 6$ unconditionally satisfies (with zero sink-free assumption and zero $Z^*$-Cascade): $Z(D) = \emptyset$, $2 \le d^+(v) \le 6$ for all $v$ (Lane 168 Cor 3.A), $\Delta^-(D) \ge 9$ (Lane 169 Thm B), $|S_{\mathrm{init}}(v)| \ge d^+(v) + 3 + |U(v)|$ (Lane 168 Thm 3.B), and Even-$n$ Dominated-Twin Exclusion (Lane 169 Lem B1).

### 2.1 Theorem B ($Z^*$-Free $d^+(v) = 2$ Bounds on Even-$n$ Oriented $\Delta^+ \le 7$ and $\Delta^+ \le 6$)

**Theorem B.** *In every even-order oriented hereditary SQK min-CE $D$ with $\Delta^+(D) \le 7$ (zero sink-free assumption), every vertex $v$ with $d^+(v) = 2$ ($N^+(v) = \{w_1, w_2\}$) satisfies:*
1. *$|U(v)| \ge 2$ and $|S_{\mathrm{init}}(v)| \ge 7$.*
2. *If $\Delta^+(D) \le 6$, write $S_{\mathrm{init}}(v) = L_1 \sqcup L_2 \sqcup C_{12}$ according to $N^-(s) \in \{\{w_1\}, \{w_2\}, \{w_1, w_2\}\}$ with sizes $(a, b, c)$, and let $r_i = |N^+(w_i) \setminus (L_i \sqcup C_{12})|$. Then $r_1 \ge 1$ and $r_2 \ge 1$, so $a + c \le 5$, $b + c \le 5$, $a \ge 2$, $b \ge 2$, $c \le 3$, $2 \le |U(v)| \le 5 - c$, and $7 \le |S_{\mathrm{init}}(v)| \le 10 - c$ (exactly 35 feasible $(a, b, c, |U(v)|)$ tuples).*

*Proof.*
1. By Lane 168 Cor 3.A, $\delta^+(D) \ge 2$, and by Cor 3.B, $|U(v)| \ge 1$ and $|S_{\mathrm{init}}(v)| \ge 6$. Suppose $|U(v)| = 1$, say $U(v) = \{u\}$. Since $D$ is oriented and $\delta^+(D) \ge 2$, $N^+(s)$ is a subset of size $\ge 2$ of $\{v, w_2, u\}$ (for $s \in L_1$), $\{v, w_1, u\}$ (for $s \in L_2$), or $\{v, u\}$ (for $s \in C_{12}$). By Even-$n$ Dominated-Twin Exclusion (Lane 169 Lem B1):
   - If $C_{12} \neq \emptyset$, then $|C_{12}| = 1$ with $N^+(s) = \{v, u\}$, forbidding $\{v, u\}$ and $\{v, w_2, u\}$ in $L_1$ (leaving $|L_1| \le 2$) and symmetrically $|L_2| \le 2$, so $|S_{\mathrm{init}}(v)| \le 5 < 6$, contradiction.
   - Hence $C_{12} = \emptyset$ and $|L_1| = |L_2| = 3$, forcing $N^+(L_1) = \{\{v, w_2\}, \{v, u\}, \{w_2, u\}\}$. Pick the unique $s_1 \in L_1$ with $N^+(s_1) = \{v, w_2\}$. Then $d^+(s_1) = 2$, and every $z \in S_{\mathrm{init}}(s_1)$ has $\emptyset \neq N^-(z) \subseteq \{v, w_2\}$: if $v \in N^-(z)$ then $z = w_1$ (at most 1 vertex), and if $N^-(z) = \{w_2\}$ then $z \in L_2$ (size 3). Thus $|S_{\mathrm{init}}(s_1)| \le 1 + 3 = 4 < 6$, contradicting Cor 3.B at $s_1$. Therefore $|U(v)| \ge 2$ and $|S_{\mathrm{init}}(v)| \ge 5 + |U(v)| \ge 7$.
2. If $r_1 = 0$, then $N^+(w_1) = L_1 \sqcup C_{12} \subseteq S_{\mathrm{init}}(v)$. Every $z \in S_{\mathrm{init}}(w_1)$ has $\emptyset \neq N^-(z) \subseteq S_{\mathrm{init}}(v)$, so $z \notin S_{\mathrm{init}}(v)$ (independent set), $z \neq w_1$, and $z \neq w_2$ (since $v \in N^-(w_2) \setminus S_{\mathrm{init}}(v)$). Hence $S_{\mathrm{init}}(w_1) \setminus \{v\} \subseteq U(v)$, giving $|U(v)| \ge |S_{\mathrm{init}}(w_1)| - 1 \ge (a + c + 3) - 1 = a + c + 2$. Substituting into Thm 3.B at $v$ gives $a + b + c \ge 5 + (a + c + 2) = a + c + 7 \implies b \ge 7$, contradicting $b \le d^+(w_2) \le 6$. Thus $r_1 \ge 1$ and symmetrically $r_2 \ge 1$, giving $a + c \le 5, b + c \le 5$, whence $a \ge 7 - (b + c) \ge 2$, $b \ge 2$, and $c \le 10 - (a + b + c) \le 3$. Verified exhaustively in `verify_all.py` Suite 2. $\square$

### 2.2 Theorem C (Universal Disjoint-Leaf Expansion & Core Penalty)

**Theorem C.** *Let $D$ be any oriented hereditary SQK min-CE of parity $e \in \{0, 1\}$ (arbitrary $\Delta^+, \Delta^-$), and let $L(x) = \{z \in V(D) : N^-(z) = \{x\}\}$ ($\ell(x) = |L(x)|$), $L_0 = \{x \in V(D) : \ell(x) = 0\}$, and $\mathrm{Core}(x) = \{z \in S_{\mathrm{init}}(x) : N^-(z) \subseteq L(x)\}$. Then for every $y \in V(D)$ with $d^+(y) \ge 1$:*
1. *(Disjoint-Leaf Expansion):* $|U(y)| \ge \sum_{s \in S_{\mathrm{init}}(y)} \ell(s) - \mathbf{1}_y$, where $\mathbf{1}_y = \mathbf{1}[y \in W_1 \wedge p(y) \in S_{\mathrm{init}}(y)]$, and hence

```math
\sum_{s \in S_{\mathrm{init}}(y)} (1 - \ell(s)) + \mathbf{1}_y \ge d^+(y) + 2 + e.
```

*In particular, $|S_{\mathrm{init}}(y) \cap L_0| + \mathbf{1}[y \in W_1 \wedge p(y) \in S_{\mathrm{init}}(y) \wedge \ell(p(y)) = 1] \ge d^+(y) + 2 + e$.*
2. *(Core Penalty):* $|U(y)| \ge \sum_{x \in N^+(y)} |\mathrm{Core}(x)| - 1$. *In particular, if $x \in N^+(y)$ is a pure hub ($\ell(x) = d^+(x)$), then $|U(y)| \ge |S_{\mathrm{init}}(x)| - 1 \ge \ell(x) + 1 + e + |U(x)|$.*

*Proof.*
1. For each $s \in S_{\mathrm{init}}(y)$ and $z \in L(s)$, $N^-(z) = \{s\}$ with $s \neq y$ implies $z \notin N^+(y)$ and $z \notin S_{\mathrm{init}}(y)$; thus $z \in U(y)$ unless $z = y$. Since the sets $L(s)$ are pairwise disjoint across $s \in S_{\mathrm{init}}(y)$, $|U(y)| \ge \sum_{s \in S_{\mathrm{init}}(y)} \ell(s) - \mathbf{1}_y$. Substituting into $|S_{\mathrm{init}}(y)| - |U(y)| \ge d^+(y) + 2 + e$ gives the inequality. Note that if $\mathbf{1}_y = 1$ and $\ell(p(y)) \ge 2$, then $(1 - \ell(p(y))) + 1 \le 0$, so $\mathbf{1}_y$ contributes $+1$ beyond $|S_{\mathrm{init}}(y) \cap L_0|$ only when $\ell(p(y)) = 1$.
2. For $x \in N^+(y)$, orientation ensures $y \notin L(x)$ and $N^-(L(x)) = \{x\} \subseteq N^+(y)$, so $L(x) \subseteq S_{\mathrm{init}}(y)$. Every $z \in \mathrm{Core}(x)$ has $\emptyset \neq N^-(z) \subseteq L(x) \subseteq S_{\mathrm{init}}(y)$, so $z \notin S_{\mathrm{init}}(y)$ (independent set) and $z \notin N^+(y)$ (since $y \notin L(x)$). The sets $\mathrm{Core}(x)$ are pairwise disjoint across $x \in N^+(y)$ (since $L(x)$ are pairwise disjoint), and at most one contains $y$. Verified on 4,777 vertex instances across 300 random oriented digraphs in `verify_all.py` Suite 3. $\square$

### 2.3 Theorem D (Full Arbitrary-Depth Leaf-Driven Even-$n$ Oriented $\Delta^+(D) \le 6$ Impossibility)

**Theorem D.** *No even-order oriented hereditary SQK min-CE with $\Delta^+(D) \le 6$ can be leaf-driven ($S_{\mathrm{init}}(v) \subseteq W_1$ for all $v \in V(D)$), even with arbitrary leaves-of-leaves of any depth or cyclic leaf-chains.*

*Proof.* Let $\ell_0(x) = |L(x) \cap L_0|$ be the number of leaf-free leaves of $x$, and let $M_0 = \max_{x \in V(D)} \ell_0(x)$, attained at $w^*$. By Theorem C(1), $M_0 \ge 1$. Write $d^+(w^*) = M_0 + r \le 6$, where $R(w^*) = N^+(w^*) \setminus L_0(w^*)$ has size $r$. Since $S_{\mathrm{init}}(w^*) \subseteq W_1$ and $\ell_0(L_0(w^*)) = 0$, Theorem C(1) at $w^*$ gives:

```math
r M_0 + \mathbf{1}^*_{w^*} \ge \sum_{x \in R(w^*)} \ell_0(x) + \mathbf{1}^*_{w^*} \ge M_0 + r + 3,
```

where $\mathbf{1}^*_{w^*} = 1$ only if $w^* \in W_1$, $p(w^*) \in L(x_1)$ for some $x_1 \in R(w^*)$, and $\ell(p(w^*)) = 1$ (so $p(w^*)$'s unique leaf is $w^* \notin L_0$, hence $\ell_0(p(w^*)) = 0$!). Checking all integer pairs $(M_0, r)$ with $M_0 \ge 1, M_0 + r \le 6$ (and for $\mathbf{1}^*_{w^*} = 1$, simultaneously checking Theorem C(1) at $x_1$ with $d^+(x_1) = \ell_0(x_1) + 1 + r_{\mathrm{oth}} \le 6$ and $r_{\mathrm{oth}} M_0 + 1 \ge \ell_0(x_1) + r_{\mathrm{oth}} + 4$) leaves **only two surviving configurations**:
1. **$(M_0, r, \mathbf{1}^*_{w^*}) = (3, 3, 0)$:** Zero slack forces $|U(w^*)| = 0$, $\ell(x_i) = \ell_0(x_i) = 3$ for all $x_1, x_2, x_3 \in R(w^*)$, and $N^+(s) \subseteq \{w^*, x_1, x_2, x_3\} \cup L_0(w^*)$ for all $s \in S_{\mathrm{init}}(w^*)$. For the 3 leaves of $L_0(x_1)$ (which form a size-3 antichain by Lemma 3.1): $(r_H, r_L) = (2, 0)$ violates Theorem B ($6 < 7$); $(2, 1)$ with $w^* \in N^+(s)$ has $|S_{\mathrm{init}}(s) \cap L_0| \le 5 < 6$; $(2, 1)$ without $w^*$ forces $|U(s)| = 0$, leaving $\le 1$ available hub for $L_0(x_2)$ ($|S_{\mathrm{init}}| \le 3 < 5$); $(3, 2)$ has $|S_{\mathrm{init}}(s) \cap L_0| = 7 < 8$. The unique surviving size-3 antichain has all 3 leaves at $(r_H, r_L) = (3, 1)$, giving $|U(s)| \le 1$, contradicted by $x_1 \in N^+(L_0(x_2)) \subseteq U(s)$ together with a leaf of $L_0(w^*) \subseteq S_{\mathrm{init}}(s)$ pointing outside $N^+[s] \cup S_{\mathrm{init}}(s)$ ($|U(s)| \ge 2$).
2. **$(M_0, r, \mathbf{1}^*_{w^*}) = (3, 3, 1)$ with $\ell_0(x_1) = 2, \ell_0(x_2) = \ell_0(x_3) = 3$:** Zero slack at $w^*$ again forces $|U(w^*)| = 0$. Checking all subsets of $\{w^*, x_1, x_3\} \cup L_0(w^*)$ for the 3 leaves of $L_0(x_2)$ (with $\ell_0$-weights $(3, 2, 3)$ and $p(w^*) \in L(x_1)$) again leaves a unique size-3 antichain with all 3 leaves at $(r_H, r_L) = (3, 1)$ and **zero slack** ($|U(s)| = 0$), immediately contradicted by $x_2 \in N^+(L_0(x_3)) \subseteq U(s)$ ($|U(s)| \ge 1$).

Exhaustively verified in `verify_all.py` Suite 3. $\square$

### 2.4 Bounded C++17 SA Search (`sa_even_d6_thm3b.cpp`, Exploratory Only)

Running `timeout 30s /tmp/sa_even_d6_thm3b` (6 restarts $\times$ 40,000 steps per order, searching over oriented digraphs with $2 \le d^+(v) \le 6$ for minimum total Theorem 3.B deficit $\sum_v \max(0, d^+(v) + 2 + e - (|S_{\mathrm{init}}(v)| - |U(v)|))$):

| Parity | $n$ | Best Thm 3.B Deficit | $d^-$ Range | $|W_1|$ |
| :--- | ---: | ---: | :--- | ---: |
| Even ($e=1$) | 16 | 24 | $[1, 12]$ | 12 |
| Even ($e=1$) | 20 | 24 | $[1, 16]$ | 13 |
| Even ($e=1$) | 24 | 49 | $[1, 19]$ | 17 |
| Even ($e=1$) | 28 | 92 | $[1, 16]$ | 18 |
| Even ($e=1$) | 36 | 153 | $[1, 10]$ | 18 |
| Even ($e=1$) | 48 | 243 | $[1, 7]$ | 9 |
| Odd ($e=0$) | 17 | 29 | $[1, 12]$ | 10 |
| Odd ($e=0$) | 21 | 33 | $[1, 17]$ | 13 |
| Odd ($e=0$) | 25 | 39 | $[1, 19]$ | 17 |
| Odd ($e=0$) | 31 | 93 | $[1, 12]$ | 18 |

*Scope note:* Heuristic SA search only; general mixed $W_1/W_{\ge 2}$ even-$n$ oriented $\Delta^+(D) \le 6$ and general odd-$n$ oriented SF $\Delta^+(D) \le 6$ remain **OPEN**.

---

## 3. Target 3: Odd-$n$ Oriented SF $\Delta^+(D) \le 6$ Bounds & Exact `Fraction` Discharging

### 3.1 Theorem E ($Z^*$-Free Odd-$n$ Oriented SF $d^+(v) = 1, 2$ Bounds)

**Theorem E.** *In every odd-order oriented sink-free hereditary SQK min-CE $D$ (arbitrary $\Delta^+, \Delta^-$):*
1. *Every $d^+(v) = 1$ vertex ($N^+(v) = \{w\}$) satisfies $|U(v)| \ge 1$ and $\ell(w) \ge 4$.*
2. *Every $d^+(v) = 2$ vertex ($N^+(v) = \{w_1, w_2\}$) satisfies $|U(v)| \ge 1$ and $|S_{\mathrm{init}}(v)| \ge 5$.*

*Proof.*
1. If $|U(v)| = 0$, every $s \in L(w)$ has $\emptyset \neq N^+(s) \subseteq \{v\}$ (oriented & sink-free), so $d^+(s) = 1$ and $S_{\mathrm{init}}(s) = L(v) \subseteq \{w\}$, giving $|S_{\mathrm{init}}(s)| \le 1 < 3$, contradicting Thm 3.B at $s$. Thus $|U(v)| \ge 1$ and $\ell(w) \ge 3 + |U(v)| \ge 4$.
2. Suppose $d^+(v) = 2$ ($N^+(v) = \{w_1, w_2\}$) and $|U(v)| = 0$. Any $s \in S_{\mathrm{init}}(v)$ with $N^+(s) = \{v\}$ has $|S_{\mathrm{init}}(s)| \le d^+(v) = 2 < 3$, contradicting Thm 3.B. Hence $C_{12} = \emptyset$, every $s \in L_1$ has $w_2 \in N^+(s)$, and every $t \in L_2$ has $w_1 \in N^+(t)$. If $L_2 = \emptyset$, then $L_1 \neq \emptyset$ and any $s \in L_1$ has $S_{\mathrm{init}}(s) \subseteq \{w_1\} \cup L_2 = \{w_1\}$, size $\le 1 < 3$, contradiction. Symmetrically $L_1 \neq \emptyset$. Then $L_1 \cup L_2 \subseteq S_{\mathrm{init}}(v)$ is a nonempty independent set in which every $s \in L_1$ satisfies $N^-(t) = \{w_2\} \subseteq N^+(s)$ for $t \in L_2$ and every $t \in L_2$ satisfies $N^-(s) = \{w_1\} \subseteq N^+(t)$ for $s \in L_1$, contradicting Lane 168 Theorem 2.A (IS Self-Triggering Exclusion). Thus $|U(v)| \ge 1$ and $|S_{\mathrm{init}}(v)| \ge 4 + |U(v)| \ge 5$. $\square$

### 3.2 Exact `Fraction` Global Leaf-Weight Identity & Remaining Frontier

For any source-free oriented digraph $D$, defining $f(w) := \sum_{s \in N^+(w)} \frac{1}{d^-(s)} \in \mathbb{Q}_{\ge 0}$, we have the exact identities $\sum_{w \in V} f(w) = n$ and $\sum_{v \in V} |S_{\mathrm{init}}(v)| \le \sum_{w \in V} d^-(w) f(w)$ (verified in `verify_all.py` Suite 4 on 100/100 digraphs). Because $f(w) \le d^+(w) \le 6$ allows $\sum d^-(w) f(w)$ to exceed $m + (2+e)n$ when high-$d^-$ hubs concentrate $f(w) \approx 6$, closing the remaining mixed $W_1/W_{\ge 2}$ frontier for $\Delta^+(D) \le 6$ requires coupling this global count with the local $|U(v)|$ expansion penalties (Theorem C) for mixed $W_{\ge 2}$ sources.
