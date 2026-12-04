# Lane 142 Report: Independent Audit of Lane 138 Theorems 2.1–2.4 & Sharp Refutation of `Exist-CL`, `Source-SCC(T[B])`, and `King(T[B])` on Strict Weighted Tournaments

All artifacts are saved strictly under `scratch/sqk-lane-audit-l138-and-existcl-king/` with zero modifications to tracked repository files (`git status -s` shows only `?? scratch/`). Every theorem audit, defect witness, repair, and refutation certificate is independently verified with exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## Executive Summary

| Target | Result | Status |
|---|---|---|
| **Target 1 — Lane 138 Lemma 2.0, Thms 2.1–2.3** | All four reductions independently verified across digons, sinks, empty residuals, and all parities. | **PROVED / AIRTIGHT** |
| **Target 1 — Lane 138 Thm 2.4 (1-Cut-Vertex)** | **Defect found** in unconditional $(0,2)$ half-completion (when $d^-_{D_2}(c) \ge 1$) and in one-sided $D_1^+$ even-even $(2,2)$; explicit 7-vertex oriented counterexample $D_2^{\mathrm{gap}}$. **Repaired** even-even $(2,2)$ unconditionally via symmetric $D_1^+, D_2^+$. Conditional 2-vertex-connectedness (given $T_{01}$-SQK for $<n$) is **100% airtight**. | **DEFECT + REPAIR PROVED** |
| **Target 2 — `Exist-CL`, `Source-SCC(T[B])`, `King(T[B])`** | **SHARPLY REFUTED** on strict tournaments (zero digons) with both $w \ge 0$ and strictly positive $w > 0$: explicit 28-vertex witness $T^{\mathrm{ExistCL}}_{28}$ (`37/75 < 1/2`; `194/389 < 1/2` for $w' = 10w+1$) and infinite strict-tournament family converging to $2\sqrt{3} - 3 \approx 0.464102 < 1/2$. | **PROVED (REFUTED)** |

---

## Target 1 — Independent Line-by-Line Audit of Lane 138 Theorems 2.1–2.4 (Direct Integral SQK Min-CE Reductions)

Throughout Target 1, let $D = (V, A)$ ($|V| = n \ge 2$) be a **minimum-$(|V|, |A|)$ counterexample** to Full Integral SQK (arbitrary digons and sinks allowed): every source-free loopless digraph $D'$ with $|V(D')| < n$, or with $|V(D')| = n$ and $|A(D')| < |A(D)|$, admits a quasi-kernel $Q'$ of size $|Q'| \le \lfloor |V(D')|/2 \rfloor$. Note that $D$ is weakly connected (disjoint unions lift via $\lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor \le \lfloor (n_1+n_2)/2 \rfloor$).

### 1.1 Lemma 2.0 (Universal Covered-Source Half-Completion) — **AIRTIGHT**
**Statement:** Assuming Full Integral SQK holds for all source-free digraphs of order $\le m$, every loopless $m$-vertex digraph $H$ (arbitrary digons, sinks, sources, disconnected components, $m \ge 0$) admits an independent set $Q \subseteq V(H)$ of size $|Q| \le \lfloor m/2 \rfloor$ such that $V(H) \setminus \mathrm{Src}(H) \subseteq N^{+,2}_H[Q]$.

**Independent Proof & Scope Note:**
- Base case $\mathrm{Src}(H) = \emptyset$: if $m = 0$, $Q = \emptyset$; if $m \ge 1$, Full Integral SQK gives a QK $Q$ of size $\le \lfloor m/2 \rfloor$.
- Inductive step: pick $s \in \mathrm{Src}(H)$.
  - If $d^+_H(s) = 0$ (isolated vertex), apply induction to $H - s$ (order $m - 1$): $|Q| \le \lfloor (m-1)/2 \rfloor \le \lfloor m/2 \rfloor$, and $V(H) \setminus \mathrm{Src}(H) = V(H-s) \setminus \mathrm{Src}(H-s)$.
  - If $d^+_H(s) \ge 1$, set $H' = H - N^+_H[s]$ (order $m' \le m - 2$). By induction, $H'$ has an independent $Q'$ of size $\le \lfloor m'/2 \rfloor \le \lfloor m/2 \rfloor - 1$ covering $V(H') \setminus \mathrm{Src}(H')$. Set $Q = \{s\} \cup Q'$.
    - *Independence:* No arc $s \to Q'$ (since $Q' \cap N^+_H[s] = \emptyset$) and no arc $Q' \to s$ (since $s \in \mathrm{Src}(H)$).
    - *Coverage:* $N^+_H[s]$ is covered in $\le 1$ step by $s$; every $x \in \mathrm{Src}(H') \setminus \mathrm{Src}(H)$ has an in-neighbor in $N^+_H[s]$, so $x \in N^{+,2}_H[s]$; $V(H') \setminus \mathrm{Src}(H')$ is covered by $Q'$.
    - *Size:* $1 + |Q'| \le \lfloor m/2 \rfloor$.
- **Critical usage invariant:** Because $Q$ *may* include vertices of $\mathrm{Src}(H)$ (and other vertices of $H$), whenever Lemma 2.0 is applied to $H = D - N^+_D[S]$ and lifted as $S \cup Q_H$, one **must** verify $N^-_D(S) \cap V(H) = \emptyset$; otherwise arcs $Q_H \to S$ can destroy independence. (This exact invariant holds in Theorems 2.2 and 2.3 and Case A1 of Theorem 2.4, and **fails** in Lane 138's Case $(0,2)$ of Theorem 2.4.)
- **Verification:** `258/258` cases (empty, isolated, all-sinks, digons, disconnected, even/odd $m$).

### 1.2 Theorem 2.1 (Transitive-Out Arc Deletion) & Corollary 2.1a — **AIRTIGHT**
**Statement:** $D$ has no arc $u \to v$ with $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$. Consequently (Cor 2.1a), $D$ has no distinct $u, v$ with $N^+_D(v) \subseteq N^+_D[u]$ and $N^-_D[u] \subseteq N^-_D[v]$.

**Independent Proof:**
- Delete $u \to v$ to obtain $D' = D - (u \to v)$. Since $d^-_D(v) \ge 2$, $D'$ is source-free with $|V(D')| = n$ and $|A(D')| = |A(D)| - 1$, so $D'$ has a QK $Q'$ of size $\le \lfloor n/2 \rfloor$.
- If $\{u, v\} \not\subseteq Q'$, then $Q = Q'$ remains independent and 2-covering in $D$.
- If $\{u, v\} \subseteq Q'$, set $Q = Q' \setminus \{v\}$. Then $|Q| = |Q'| - 1 < \lfloor n/2 \rfloor$, $Q$ is independent in $D$, and $N^{+,2}_{D'}[v] \subseteq N^{+,2}_D[u]$: $v \in N^+_D(u)$; every $y \in N^+_{D'}(v) = N^+_D(v) \subseteq N^+_D[u]$ has distance $\le 1$ from $u$; every $z \in N^+_{D'}(y)$ has distance $\le 2$ from $u$ (distance 1 if $y = u$, else $u \to y \to z$). Works identically for digons ($v \to u$ forces $\{u, v\} \not\subseteq Q'$) and sinks ($N^+_D(v) = \emptyset \subseteq N^+_D[u]$).
- **Subtlety in Cor 2.1a:** $u \in N^-_D[u] \subseteq N^-_D[v]$ implies $u \to v$. If $d^-_D(v) \ge 2$, Theorem 2.1 applies; if $d^-_D(v) = 1$, then $N^-_D(v) = \{u\}$ and $N^-_D(u) \subseteq \{v\}$, which by source-freeness forces a digon $u \leftrightarrow v$ with $d^-_D(u) = d^-_D(v) = 1$, eliminated by Theorem 2.2 Case 2.
- **Verification:** `400/400` lifts (including `115` sink-$v$ and `185` digon-$uv$ cases).

### 1.3 Theorem 2.2 (Complete Zero-Digons Reduction) — **AIRTIGHT**
**Statement:** $D$ is strictly oriented (zero digons).

**Independent Proof:** Suppose $u \leftrightarrow v$ is a digon in $D$.
- **Case 1 ($\max(d^-_D(u), d^-_D(v)) \ge 2$):** WLOG $d^-_D(v) \ge 2$. Then $D' = D - (u \to v)$ is source-free with $|A(D')| = |A(D)| - 1$, so it has a QK $Q'$ of size $\le \lfloor n/2 \rfloor$. Since $v \to u \in A(D')$, $\{u, v\} \not\subseteq Q'$, so $Q'$ is already a QK of $D$.
- **Case 2 ($d^-_D(u) = d^-_D(v) = 1$):** Here $N^-_D(u) = \{v\} \subseteq N^+_D[u]$. Let $H = D - N^+_D[u]$. Since $\{u, v\} \subseteq N^+_D[u]$, $m = |V(H)| \le n - 2 < n$. Apply Lemma 2.0 to $H$ to obtain independent $Q_H \subseteq V(H)$ of size $|Q_H| \le \lfloor (n-2)/2 \rfloor = \lfloor n/2 \rfloor - 1$ covering $V(H) \setminus \mathrm{Src}(H)$. Set $Q = \{u\} \cup Q_H$.
  - *Independence:* No arc $u \to Q_H$ ($Q_H \cap N^+_D[u] = \emptyset$) and no arc $Q_H \to u$ (since $N^-_D(u) = \{v\} \notin V(H)$).
  - *Coverage:* $N^+_D[u]$ in $\le 1$ step from $u$; every $x \in \mathrm{Src}(H)$ has an in-neighbor in $V(D) \setminus V(H) = N^+_D[u]$ (as $D$ is source-free), so $x \in N^{+,2}_D[u]$; $V(H) \setminus \mathrm{Src}(H)$ by $Q_H$.
  - *Size:* $1 + |Q_H| \le \lfloor n/2 \rfloor$. Works for all parities, empty $H$ ($m = 0 \implies Q = \{u\}$), and arbitrary sinks/sources in $N^+(u), N^+(v)$.
- **Verification:** `80/80` Case 1 + `135/135` Case 2 (including `31` empty-$H$ and `71` sink-in-$N^+$ cases).

### 1.4 Theorem 2.3 (3-Cycle Fan Reduction) — **AIRTIGHT**
**Statement:** Suppose $N^+_D(v) = \{w\}$ and $N^-_D(v) \subseteq N^+_D(w)$ in $D$. Then $D$ cannot exist if (a) $d^-_D(w) = 1$ (any $n$, even or odd), or (b) $d^-_D(w) \ge 2$ and $n$ is even.

**Independent Proof:** Since $D$ is loopless and source-free, $d^-_D(v) \ge 1$, $w \notin N^-_D(v)$ (so $v \notin N^+_D[w]$), and $|N^+_D(w)| \ge 1$.
- **Case (a) $d^-_D(w) = 1$ ($N^-_D(w) = \{v\}$):** Let $H = D - (\{v\} \cup N^+_D[w])$. Since $v, w$ and $N^-_D(v) \subseteq N^+_D(w)$ are deleted, $m = |V(H)| \le n - 3 < n$. Lemma 2.0 gives independent $Q_H \subseteq V(H)$ of size $\le \lfloor (n-3)/2 \rfloor \le \lfloor n/2 \rfloor - 1$ covering $V(H) \setminus \mathrm{Src}(H)$. Set $Q = \{w\} \cup Q_H$.
  - *Independence:* No arc $w \to Q_H$ ($Q_H \cap N^+_D[w] = \emptyset$) and no arc $Q_H \to w$ ($N^-_D(w) = \{v\} \notin V(H)$).
  - *Coverage:* $N^+_D[w]$ in $\le 1$ step from $w$; $v$ in 2 steps via $w \to x \to v$ for any $x \in N^-_D(v) \subseteq N^+_D(w)$; every $y \in \mathrm{Src}(H)$ has an in-neighbor in $\{v\} \cup N^+_D[w]$, which cannot be $v$ (since $N^+_D(v) = \{w\} \notin V(H)$), so it lies in $N^+_D[w]$ and $y \in N^{+,2}_D[w]$; $V(H) \setminus \mathrm{Src}(H)$ by $Q_H$.
  - *Size:* $1 + |Q_H| \le 1 + \lfloor (n-3)/2 \rfloor \le \lfloor n/2 \rfloor$ for all $n$ (both even and odd).
- **Case (b) $d^-_D(w) \ge 2$, $n = 2k$ even:** $D' = D - v$ is source-free (only $w$ loses an in-neighbor, and $d^-_{D'}(w) \ge 1$) of order $2k - 1$, so it has a QK $Q'$ of size $\le \lfloor (2k-1)/2 \rfloor = k - 1$. If $v \in N^{+,2}_D[Q']$, take $Q = Q'$. Otherwise $N^-_D(v) \cap Q' = \emptyset$ and $w \notin Q'$ (else $w \to x \to v$ puts $v \in N^{+,2}_D[Q']$), so $Q = Q' \cup \{v\}$ is independent, 2-covering, and of size $\le k = \lfloor n/2 \rfloor$.
- **Verification:** `80/80` Case (a) and `40/40` Case (b).

### 1.5 Theorem 2.4 (1-Cut-Vertex / 2-Vertex-Connectedness) — **DEFECT FOUND & REPAIRED**
Suppose $D = D_1 \cup_c D_2$ ($V_1 \cap V_2 = \{c\}$, $|V_i| = n_i \ge 2$, $n = n_1 + n_2 - 1$).

#### Confirmed Airtight Parts
1. **Distance-1 ($d_1 = 1$ or $d_2 = 1$):** Apply Lemma 2.0 to $H_2 = D_2 - \{c\}$ (size $n_2 - 1$); $Q = Q_1 \cup Q'_2$ has size $\le \lfloor n_1/2 \rfloor + \lfloor (n_2-1)/2 \rfloor \le \lfloor (n_1+n_2-1)/2 \rfloor$ across all 4 parity pairs.
2. **$(0, d^-_{D_2}(c) = 0)$:** Weak connectivity forces $d^+_{D_2}(c) \ge 1$, so $H_2 = D_2 - N^+_{D_2}[c]$ has size $\le n_2 - 2$; since $d^-_{D_2}(c) = 0$, $Q_1 \cup Q'_2$ has zero arcs $Q'_2 \to c$, is independent, 2-covers $V(D)$, and has size $\le \lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor - 1 \le \lfloor n/2 \rfloor$ across all 4 parity pairs.
3. **$(0, 0)$:** $Q_1 \cup Q_2$ counts $c$ once, giving size $\le \lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor - 1 \le \lfloor n/2 \rfloor$ across all 4 parity pairs.
4. **$(2, 2)$ for $(n_1, n_2) \not\equiv (0, 0) \pmod 2$:** $Q_1 \cup Q_2$ is independent (since $c \notin Q_1 \cup Q_2$) and has size $\le \lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor = \lfloor (n_1+n_2-1)/2 \rfloor$.
5. **Conditional 2-Vertex-Connectedness:** Assuming One-Target $T_{01}$-SQK for all source-free digraphs of order $< n$, every split lands in (1), (2), or (3), so **every min-CE is 2-vertex-connected** (100% airtight).

#### Exact Defect Found in Lane 138 Theorem 2.4
- **Claimed in Lane 138:** Unconditional closure of the **$(0, 2)$ half-completion regime** (with $d^-_{D_2}(c) \ge 1$) via Lemma 2.0 on $H_2 = D_2 - N^+_{D_2}[c]$, and one-sided $D_1^+ = D_1 \cup \{c \to x_1\}$ for even-even $(2, 2)$.
- **Exact 7-Vertex Strictly Oriented Counterexample $D_2^{\mathrm{gap}}$:** On $V(D_2^{\mathrm{gap}}) = \{0\!:\!c,\; 1\!:\!a,\; 2\!:\!b,\; 3\!:\!x,\; 4\!:\!y,\; 5\!:\!z,\; 6\!:\!s\}$ with arcs:
  $$c \to a,b; \quad a \to x,y,z,b,s; \quad s \to b; \quad x \to y \to z \to x; \quad x,y,z \to c.$$
  - $D_2^{\mathrm{gap}}$ is strictly oriented and source-free ($d^-(c) = 3$).
  - $Q_2 = \{a\}$ is a valid QK of size $1 \le \lfloor 7/2 \rfloor$ at distance $2$ to $c$.
  - $H_2 = D_2^{\mathrm{gap}} - N^+_{D_2}[c] = \{s\} \sqcup C_3(\{x,y,z\})$, with $\mathrm{Src}(H_2) = \{s\}$.
  - **All `6/6`** independent sets $Q'_2 \subseteq V(H_2)$ of size $\le \lfloor 4/2 \rfloor = 2$ covering $V(H_2) \setminus \mathrm{Src}(H_2) = \{x, y, z\}$ intersect $\{x, y, z\} = N^-_{D_2}(c)$, so $Q_1 \cup Q'_2$ **violates independence** (arc $Q'_2 \to c \in Q_1$).
  - Moreover, Lemma 2.0's output $Q'_2 = \{x\}$ fails to 2-cover $s \in \mathrm{Src}(H_2)$ in $D_2^{\mathrm{gap}}$ (distance $x \to c \to a \to s$ is $3$), so $Q'_2$ cannot be salvaged as a distance-1 QK of $D_2^{\mathrm{gap}}$ either.
  - Lane 138's one-sided $D_1^+ = D_1 \cup \{c \to x_1\}$ proof of even-even $(2, 2)$ inherits this gap in the branch $(x_1 \notin Q_1^+, c \in Q_1^+)$, which reduces to $(0, 2)$.

#### Proved Repair: Theorem 2.4-Fixed (Unconditional Symmetric Even-Even $(2, 2)$ Closure)
**Theorem 2.4-Fixed:** In the even-even $(2, 2)$ regime ($n_1 = 2k_1, n_2 = 2k_2$, $d_1 = d_2 = 2$ for QKs $Q_1, Q_2$ of sizes $\le k_1, k_2$), the split closes **unconditionally** (without invoking $(0, 2)$ or $T_{01}$-SQK).

**Proof:** Since $d_i = 2$, $D_i$ cannot be a 2-vertex digon, so $n_i \ge 4$, hence $|V(D_i^+)| = n_i + 1 \le n - 2 < n$ for both $i \in \{1, 2\}$, where $D_i^+ = D_i \cup \{c \to x_i\}$ (sink $x_i$ with $N^-_{D_i^+}(x_i) = \{c\}$). By minimality of $D$, each $D_i^+$ has a QK $Q_i^+$ of size $\le \lfloor (2k_i + 1)/2 \rfloor = k_i$.
1. If $x_1 \in Q_1^+$: then $Q'_1 = Q_1^+ \setminus \{x_1\}$ is a QK of $D_1$ (since $x_1$ is a sink) of size $\le k_1 - 1$ with $c \notin Q'_1$ (since $c \to x_1$). Combining with the *original* $Q_2$ ($c \notin Q_2$, $|Q_2| \le k_2$) gives an independent QK $Q'_1 \cup Q_2$ of $D$ of size $\le k_1 + k_2 - 1 = \lfloor n/2 \rfloor$.
2. If $x_2 \in Q_2^+$: symmetrically $Q_1 \cup (Q_2^+ \setminus \{x_2\})$ works.
3. If $x_1 \notin Q_1^+$ and $x_2 \notin Q_2^+$: then $Q_i^+$ 2-covers $x_i$ in $D_i^+$ via $N^-_{D_i^+}(x_i) = \{c\}$, so $\mathrm{dist}_{D_i}(Q_i^+, c) \le 1$ for *both* $i = 1, 2$. This lands in $(0, 0)$ or distance-1, both unconditionally closed for even-even parity. $\square$
- **Verification:** `275/275` genuine even-even $(2, 2)$ lifts verified in `verify_all.py`.

---

## Target 2 — Sharp Refutation of `Exist-CL`, `Source-SCC(T[B])`, and `King(T[B])` on ALL Weighted Strict Tournaments

Recall: for a weighted tournament $(T, w)$ ($w \ge 0$, $W = \sum_v w(v) > 0$), $G = \{u : w(N^+_T[u]) \ge W/2\}$, $B = V(T) \setminus G$, and for each pivot $v \in V(T)$ with $H_v = T - N^+_T[v]$,
$$\mathrm{best\_lift}(v) = \begin{cases} w(N^+_T[v]) & \text{if } V(H_v) = \emptyset, \\ \max_{u \in \mathrm{King}(H_v)} w(N^+_T[u]) & \text{otherwise.} \end{cases}$$
`Exist-CL` asserts $\max_{v \in V(T)} \mathrm{best\_lift}(v) \ge W/2$; `Source-SCC(T[B])` and `King(T[B])` restrict $v$ to $\mathrm{SrcSCC}(T[B])$ and $\mathrm{King}(T[B])$ respectively.

### 2.1 Theorem 3.1 (Sharp Refutation on Strict Tournaments with $w \ge 0$ and $w > 0$) — **PROVED**
**Construction $T^{\mathrm{ExistCL}}(n_x, n_y; a, c, g_0, k_x)$:** For odd $n_x = 2m_x + 1$, $n_y = 2m_y + 1$, $0 \le k_x \le n_y$, and weights $a, c, g_0 > 0$, define a strict tournament on $n = 1 + 2n_x + n_y$ vertices partitioned into $\{g\} \sqcup X \sqcup Y_0 \sqcup Y_1$ ($|X| = n_x$, $|Y_0| = n_y$, $|Y_1| = n_x$):
- **Weights:** $w(g) = g_0$, $w(x) = a$ ($\forall x \in X$), $w(u) = c$ ($\forall u \in Y_0$), $w(y) = 0$ ($\forall y \in Y_1$). Total weight $W = g_0 + n_x a + n_y c$.
- **Internal tournaments:** $X \cong R_{n_x}$, $Y_0 \cong R_{n_y}$, $Y_1 \cong R_{n_x}$ (regular circulant tournaments: $i \to i + 1, \dots, i + m$).
- **Cross-arcs:**
  - $g \to X$, $Y_0 \to g$, $Y_1 \to g$, and $Y_0 \to Y_1$.
  - Between $Y_1 = \{y_0, \dots, y_{n_x-1}\}$ and $X = \{x_0, \dots, x_{n_x-1}\}$: $y_i \to \{x_i\} \cup N^-_X(x_i)$ and $N^+_X(x_i) \to y_i$.
  - Between $X$ and $Y_0$: $x_i \to \{u_{(i k_x + t) \bmod n_y} : 0 \le t < k_x\}$ and all other pairs oriented $Y_0 \to X$ (so every $x \in X$ has out-degree $k_x$ into $Y_0$, and every $u \in Y_0$ has out-degree at most $k_y = \lceil n_x - n_x k_x / n_y \rceil$ into $X$).

**Proof that EVERY pivot $v \in V(T)$ fails whenever the 4 inequalities hold:**
Assume:
1. $g_0 + n_x a \ge W/2 \implies g \in G$.
2. $(m_x + 1)a + k_x c < W/2 \implies X \subseteq B$.
3. $g_0 + (m_y + 1)c + k_y a < W/2 \implies Y_0 \subseteq B$.
4. $g_0 + (m_x + 1)a < W/2 \implies Y_1 \subseteq B$.

Then $G = \{g\}$ and $B = X \cup Y_0 \cup Y_1$ (strictly $< W/2$). Now check every pivot $v \in V(T)$:
- **$v = g$:** $H_g = T - N^+_T[g] = T[Y_0 \cup Y_1] \subseteq B$, so $\mathrm{King}(H_g) \subseteq B$.
- **$v \in Y_0 \cup Y_1$:** Since $v \to g$, we have $g \notin H_v$, so $H_v \subseteq B$ and $\mathrm{King}(H_v) \subseteq B$.
- **$v = x_i \in X$:** Here $g \in H_{x_i}$ (since $g \to x_i$) and $y_i \in H_{x_i}$ (since $y_i \to x_i$). Moreover, $y_i \to g$, and $N^+_{H_{x_i}}(g) = X \cap H_{x_i} = N^-_X(x_i)$ (since $Y_0 \cup Y_1 \to g$). By construction, $y_i \to \{x_i\} \cup N^-_X(x_i)$, so $y_i$ beats both $g$ and every out-neighbor of $g$ in $H_{x_i}$. Hence $g$ cannot reach $y_i$ in $\le 2$ steps in $H_{x_i}$, so $g \notin \mathrm{King}(H_{x_i})$. Since $G = \{g\}$, $\mathrm{King}(H_{x_i}) \cap G = \emptyset$.

Thus **every** pivot $v \in V(T)$ has $\mathrm{best\_lift}(v) \le \max_{b \in B} w(N^+_T[b]) < W/2$. Because all inequalities for $B$ are strict, perturbing to strictly positive integer weights $w' = M w + 1$ for sufficiently large $M$ preserves $G = \{g\}$ and $\mathrm{best\_lift}(v) < W'/2$ for all $v \in V(T)$. $\square$

**Exact Finite Certificates (verified in `verify_all.py` with `fractions.Fraction`):**
- **$T^{\mathrm{ExistCL}}_{28}$** ($n = 28$, $n_x = n_y = 9$, $a = 5, c = 2, g_0 = 12, k_x = 6$; smallest feasible member of the odd-regular $(n_x, n_y)$ family; $|G| = 1$, $|B| = |\mathrm{SrcSCC}(T[B])| = |\mathrm{King}(T[B])| = 27$):
  - At $w \ge 0$ ($W = 75$): `Exist-CL = Source-SCC(T[B]) = King(T[B]) = 37/75` ($0.493333 < 1/2$).
  - At strictly positive $w' = 10w + 1$ ($W' = 778$, $w' > 0$ everywhere): `Exist-CL = Source-SCC(T[B]) = King(T[B]) = 194/389` ($0.498715 < 1/2$).
- **$T^{\mathrm{ExistCL}}_{64}$** ($n = 64$, $n_x = n_y = 21$, $a = 295, c = 108, g_0 = 1547, k_x = 14$):
  - At $w \ge 0$ ($W = 10010$): `Exist-CL = 480/1001` ($0.479520 < 1/2$).
  - At strictly positive $w' = 100w + 1$ ($W' = 1001064$): `Exist-CL = 60005/125133` ($0.479530 < 1/2$).

### 2.2 Theorem 3.2 (Exact Asymptotic Limit $2\sqrt{3} - 3 \approx 0.464102$) — **PROVED**
In the limit $n_x = n_y = 2m + 1 \to \infty$ with normalized weights $g_0 + A + C = 1$ ($A = n_x a/W$, $C = n_y c/W$) and cross-density $\alpha = k_x / n_y \in [0, 1]$, the three coverage ratios of $B$ converge to:
$$r_X = \frac{A}{2} + \alpha C, \qquad r_{Y_0} = g_0 + \frac{C}{2} + (1 - \alpha) A, \qquad r_{Y_1} = g_0 + \frac{A}{2}.$$
Balancing $r_X = r_{Y_0} = r$ via $A r_X + C r_{Y_0} = \frac{(A+C)^2}{2} + g_0 C$ gives $r = \frac{1 - g_0}{2} + \frac{g_0 C}{1 - g_0}$. Equating with $r_{Y_1} = \frac{1 + g_0 - C}{2}$ yields $C = \frac{2 g_0 (1 - g_0)}{1 + g_0}$ and
$$r(g_0) = \frac{1 + 3 g_0^2}{2(1 + g_0)}.$$
Minimizing on $g_0 \in (0, 1)$ gives $3 g_0^2 + 6 g_0 - 1 = 0$, i.e., $g_0 = \frac{2}{\sqrt{3}} - 1 \approx 0.154701$ ($C \approx 0.226497$, $A \approx 0.618802$, $\alpha \approx 0.683013$, $g_0 + A \approx 0.773503 > 1/2$), at which
$$r_{\min} = 3 g_0 = 2\sqrt{3} - 3 \approx 0.464102 < \frac{1}{2}.$$
Thus `Exist-CL`, `Source-SCC(T[B])`, and `King(T[B])` all drop strictly below $0.465$ on strict tournaments with $w > 0$. $\square$

### 2.3 Empirical Search Evidence (Not Proof — Diagnostic Context)
Before discovering the $|G| = 1$ heavy-$B$ construction $T^{\mathrm{ExistCL}}_{28}$, we ran targeted C++17 SA probes (`attack_existcl_king.cpp`, `attack_existcl_v2.cpp`, `attack_free_B.cpp`, `probe_min_succ_kingB.cpp`, `inspect_tight_kingB.cpp`):
- All 8 single-vertex extremal rules on $S = \mathrm{SrcSCC}(T[B])$ / $\mathrm{King}(T[B])$ (`max/min cov`, `max/min out-degree in S or T`) broke at $n = 14$.
- With $w(B) = 0$ (all weight on $G = P_7, P_{11}$) and free $|B| = 7 \dots 21$ (enforcing $|\mathrm{SrcSCC}(T[B])| \ge 7$), `King(T[B])` had `0` failures and `min_succ_kingB = 3` across all runs — explaining why earlier SA missed the counterexample: $T^{\mathrm{ExistCL}}_{28}$ critically places the majority of total weight inside $B$ ($w(B) = 63/75 = 84\%$, with $w(Y_0) > w(g)$ and $w(X) > w(Y_0)$) while keeping $w(Y_1) = 0$ (or tiny positive $\varepsilon$). Whether `Exist-CL` holds under the *restricted* hypothesis $w(B) = 0$ (or uniform unweighted tournaments $w \equiv 1$) remains open.
