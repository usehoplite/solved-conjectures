# SQK Lane 266 — Independent Audit of Lane 262 & Weight-Peeling / $\alpha(D) \le 2$ Advances

**Scope:** Self-contained independent audit of SQK Lane 262 (`thr_48707ccc24ab4818bb9723bcc10946d6`, Theorems 2.9–2.11 and Theorem 2.8 precision note), followed by new unconditional weight-peeling theorems (Theorems 2.12–2.14), a structural $\Delta(\overline{D}) \le 3$ rescue theorem (Theorem 2.15), and exact rational analysis of weighted king-pair repair (`repair_qw`) for $\alpha(D) \le 2$.

All computational checks are verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (7/7 gates PASS, exit code 0).

---

## Part I — Independent Audit of Lane 262 (`thr_48707ccc24ab4818bb9723bcc10946d6`)

### 1. Audit of Theorem 2.9 (`G_8^{noKR}`): PASS (Airtight)

**Witness:** $n = 8$, bitmask adjacency `adj = [16, 68, 136, 34, 14, 87, 157, 59]`.

| Property | Independently Verified Value |
| :--- | :--- |
| Oriented & strongly connected | `True`, `True` |
| Complement $\overline{D}$ | `comp = [14, 1, 1, 1, 0, 0, 0, 0]` ($K_{1,3}$ centered at $0$ with leaves $\{1, 2, 3\}$) |
| $\alpha(D)$, $\Delta(\overline{D})$ | $\alpha(D) = 2$, $\Delta(\overline{D}) = 3$ |
| Exact QK LP optimum & dual weight | $2/3$, $w^* = (0, \frac{1}{3}, \frac{1}{3}, \frac{1}{3}, 0, 0, 0, 0)$ |
| Exact $\mathcal{K}(D)$ LP optimum | $2/3$ |
| Unique IS-maximizer under $w^*$ | $S = \{4\}$ with coverage $1$, uncovered set $U = \{0\}$ |
| 1-step King-Repair pairs | $\{0, 1\}$ (misses $\{5\}$), $\{0, 2\}$ (misses $\{6\}$), $\{0, 3\}$ (misses $\{7\}$): all 3 fail to be QKs |
| Singleton-king rescues | $\{5\}, \{6\}, \{7\} \in \mathcal{K}(D)$, each a QK achieving coverage $2/3$ under $w^*$ |

**Verdict:** Every claim of Theorem 2.9 is independently confirmed in exact rational arithmetic (Gate 1).

---

### 2. Audit of Theorem 2.10 (Universal Chvátal–Lovász Weight-Peeling & $|\mathrm{supp}(w)| \le 3$ Closure): PASS (with Scope Precision Note)

**Statement.** Let $D = (V, A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons, arbitrary sources/sinks) and $w : V \to \mathbb{R}_{\ge 0}$. If there exists $x \in V$ such that $w(N^+_D(x)) \le w(x)$, then the existence of an independent QK $Q_H$ of $H = D - N^+_D[x]$ with $w(N^+_H[Q_H]) \ge \frac{1}{2} w(V(H))$ implies the existence of an independent QK $Q$ of $D$ with $w(N^+_D[Q]) \ge \frac{1}{2} w(V)$.

**Re-derived Proof & Edge-Case Audit.**
1. **Empty $H$ ($V = N^+_D[x]$):** Then $Q = \{x\}$ is an independent QK of $D$ with $w(N^+_D[Q]) = w(V) \ge \frac{1}{2} w(V)$.
2. **Nonempty $H$:** Let $Q_H$ be an independent QK of $H$ with $w(N^+_H[Q_H]) \ge \frac{1}{2} w(V(H))$ (if $w(V(H)) = 0$, any QK of $H$—guaranteed by Chvátal–Lovász 1974—suffices). Since $D$ is loopless, $x \notin N^+_D(x)$, so $w(V(H)) = w(V) - w(x) - w(N^+_D(x))$ holds even in the presence of digons $x \leftrightarrow y$ (every digon neighbor $y$ lies in $N^+_D(x)$ and is deleted from $H$).
   - **Case A ($Q_H \cap N^-_D(x) \neq \emptyset$):** Pick $q \in Q_H$ with $q \to x$. Then $Q = Q_H$ is independent in $D$, 2-covers $V(H)$ inside $H$, 1-covers $x$ via $q \to x$, and 2-covers every $y \in N^+_D(x)$ via $q \to x \to y$ (including digon neighbors). Since $x \notin V(H)$ and $N^+_H[Q_H] \subseteq V(H)$,
     $$w(N^+_D[Q]) \ge w(x) + w(N^+_H[Q_H]) \ge w(x) + \frac{1}{2}\big(w(V) - w(x) - w(N^+_D(x))\big) = \frac{1}{2} w(V) + \frac{w(x) - w(N^+_D(x))}{2} \ge \frac{1}{2} w(V).$$
   - **Case B ($Q_H \cap N^-_D(x) = \emptyset$):** Set $Q = Q_H \cup \{x\}$. There are no arcs from $x$ to $Q_H$ (since $Q_H \subseteq V \setminus N^+_D[x]$) and no arcs from $Q_H$ to $x$ (by case hypothesis), so $Q$ is independent in $D$. Every $v \in V(H)$ is 2-covered by $Q_H$ and every $v \in N^+_D[x]$ is 1-covered by $x$. Since $N^+_D[x]$ and $V(H)$ are disjoint,
     $$w(N^+_D[Q]) \ge w(N^+_D[x]) + w(N^+_H[Q_H]) \ge w(N^+_D[x]) + \frac{1}{2}\big(w(V) - w(N^+_D[x])\big) = \frac{1}{2} w(V) + \frac{1}{2} w(N^+_D[x]) \ge \frac{1}{2} w(V).$$
3. **Sources in $H$:** Handled automatically because the statement holds for all finite loopless digraphs (with or without sources) and induced subdigraphs preserve hereditary classes (such as oriented digraphs or $\alpha(D) \le 2$).
4. **Precision Note on $|\mathrm{supp}(w)| \le 3$:** In a minimal **oriented** counterexample $(D, w)$ with $\sum w = 1$, every $x \in V$ satisfies $w(N^+_D(x)) > w(x)$. Multiplying by $w(x)$ and summing yields $\sum_x w(x)^2 < \sum_{(u,v) \in A} w(u)w(v) \le \frac{1 - \sum_x w(x)^2}{2}$, where the second inequality uses the **oriented** (no-digon) hypothesis. Hence $\sum_x w(x)^2 < 1/3$, and Cauchy–Schwarz gives $|\mathrm{supp}(w)| > 3$, i.e. $|\mathrm{supp}(w)| \ge 4$.
5. **Generalization to Independent Sets $S$:** Confirmed! The exact same proof lifts cleanly to any nonempty independent set $S$ with $w(N^+_D(S)) \le w(S)$ (proved in full as **Theorem 2.12** below).

**Verdict:** Airtight (Gate 2: 100/100 digon/source lifts + 120/120 $|\mathrm{supp}(w)| \le 3$ lifts).

---

### 3. Audit of Theorem 2.11 (King-Pair $\Psi$-Identity & $\Delta(\overline{D}) \le 3$ $|M^-_{0,0}| \le 2$ Bound) & Thm 2.8 Precision Note: PASS

1. **Weighted King-Pair $\Psi$-Identity:** Let $D$ be an oriented digraph with $\alpha(D) \le 2$ and $w : V \to \mathbb{R}_{\ge 0}$, $\sum_{x \in V} w(x) = 1$. For each $x \in V$, $T_x = D[N_{\overline{D}}(x)]$ is a tournament. If $T_x = \emptyset$, set $Q_w(x) = \{x\}$. Otherwise, choose $k_w(x) \in V(T_x)$ maximizing $(w(N^+_{T_x}[k]), d^+_{T_x}(k))$ lexicographically, and set $Q_w(x) = \{x, k_w(x)\}$.
   - *$k_w(x)$ is a king of $T_x$:* If some $v \in V(T_x)$ were not 2-covered by $k_w(x)$ in $T_x$, then $v$ would beat $k_w(x)$ and all of $N^+_{T_x}(k_w(x))$, so $N^+_{T_x}[v] \supsetneq N^+_{T_x}[k_w(x)]$, giving $w(N^+_{T_x}[v]) \ge w(N^+_{T_x}[k_w(x)])$ and $d^+_{T_x}(v) > d^+_{T_x}(k_w(x))$, contradiction.
   - *Weight bound on $T_x$:* In any weighted tournament $T$, $\sum_{u \in T} w(u) w(N^+_T[u]) = \frac{w(T)^2 + \sum_{u \in T} w(u)^2}{2} \ge \frac{1}{2} w(T)^2$, so $w(N^+_{T_x}[k_w(x)]) \ge \frac{1}{2} w(N_{\overline{D}}(x))$.
   - *Global average:* Since $N^+_D[x]$ and $N_{\overline{D}}(x)$ are disjoint,
     $$\sum_{x \in V} w(x) w(N^+_D[Q_w(x)]) \ge \sum_{x \in V} w(x) w(N^+_D[x]) + \frac{1}{2} \sum_{x \in V} w(x) w(N_{\overline{D}}(x)) = \sum_{x \in V} w(x)^2 + \sum_{\{u, v\} \subseteq V} w(u) w(v) = \frac{1 + \sum_{x \in V} w(x)^2}{2} \ge \frac{n + 1}{2n}.$$
2. **$|M^-_{0,0}| \le 2$ at $\Delta(\overline{D}) \le 3$:** When $B = N_{\overline{D}}(u^*) = \{b_1, b_2, b_3\} \cong C_3$ and $M^-_{0,0} = \{m \in M^- : \deg^-_B(m) = \deg^+_B(m) = 0\}$ (vertices completely non-adjacent to $B$), every $m \in M^-_{0,0}$ is non-adjacent to $b_1$, as is $u^* \notin M^-_{0,0}$. Hence $|M^-_{0,0}| \le |N_{\overline{D}}(b_1) \setminus \{u^*\}| \le \Delta(\overline{D}) - 1 \le 2$.
3. **Theorem 2.8 Precision Note:** Confirmed. In the 3-pair $C_3$-averaging sum $\sum_{i=1}^3 w(N^+_D[\{u^*, b_i\}])$, a vertex $m \in M^- \setminus N^+_D(u^*)$ is 1-covered by $\{u^*, b_i\}$ iff $b_i \to m$, so its multiplicity in the sum is $\deg^-_B(m)$. Thus the zero-contribution set is $M^-_0 = \{m \in M^- \setminus N^+_D(u^*) : \deg^-_B(m) = 0\}$ (zero *in-arcs from* $B$).

**Verdict:** Airtight (Gate 3: 100/100 $\Psi$-identity + 100/100 $|M^-_{0,0}| \le 2$ + `G_9^KR` / `G_8^{noKR}` degree checks).

---

## Part II — New Unconditional Theorems & Breakthrough Advances

### Theorem 2.12 (Universal Independent-Set Weight-Peeling)
Let $D = (V, A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons) and $w : V \to \mathbb{R}_{\ge 0}$. If $S \subseteq V$ is any nonempty independent set with
$$w(N^+_D(S)) \le w(S),$$
and $H = D - N^+_D[S]$ admits an independent QK $Q_H$ with $w(N^+_H[Q_H]) \ge \frac{1}{2} w(V(H))$ (vacuously true if $H$ is empty), then $D$ admits an independent QK $Q$ with $w(N^+_D[Q]) \ge \frac{1}{2} w(V)$.

**Proof.** If $H$ is empty, $Q = S$ is an independent QK of $D$ with $w(N^+_D[S]) = w(V) \ge \frac{1}{2} w(V)$. Otherwise, partition $S = S_{\mathrm{hit}} \sqcup S_{\mathrm{free}}$, where $S_{\mathrm{hit}} = \{s \in S : N^-_D(s) \cap Q_H \neq \emptyset\}$ and $S_{\mathrm{free}} = S \setminus S_{\mathrm{hit}}$. Set $Q = Q_H \cup S_{\mathrm{free}}$.
- **Independence:** $Q_H$ is independent in $H \subseteq D$ and $S_{\mathrm{free}} \subseteq S$ is independent in $D$. There are no arcs from $S_{\mathrm{free}}$ to $Q_H$ (since $Q_H \subseteq V \setminus N^+_D[S]$) and no arcs from $Q_H$ to $S_{\mathrm{free}}$ (by definition of $S_{\mathrm{free}}$).
- **Quasi-kernel:** Every $v \in V(H)$ has $\mathrm{dist}_H(Q_H, v) \le 2$. Every $s \in S_{\mathrm{free}}$ is in $Q$, so $s$ and $N^+_D(s)$ are 1-covered. Every $s \in S_{\mathrm{hit}}$ has an in-neighbor $q \in Q_H$, so $s$ is 1-covered and every $y \in N^+_D(s)$ is 2-covered via $q \to s \to y$.
- **Coverage weight:** $Q$ 1-covers both $N^+_H[Q_H] \subseteq V(H)$ and all of $S = S_{\mathrm{free}} \cup S_{\mathrm{hit}}$, which are disjoint. Since $S$ is independent, $S \cap N^+_D(S) = \emptyset$, so $w(V(H)) = w(V) - w(S) - w(N^+_D(S))$. Hence
$$w(N^+_D[Q]) \ge w(S) + w(N^+_H[Q_H]) \ge w(S) + \frac{1}{2}\big(w(V) - w(S) - w(N^+_D(S))\big) = \frac{1}{2} w(V) + \frac{w(S) - w(N^+_D(S))}{2} \ge \frac{1}{2} w(V). \quad \square$$

**Corollary 2.12.1.** In any minimal counterexample $(D, w)$ to $\max_{Q \in \mathrm{QK}(D)} w(N^+_D[Q]) \ge \frac{1}{2} w(V)$ (arbitrary $\alpha(D)$, arbitrary digons), every nonempty independent set $S \subseteq V$ satisfies $w(N^+_D(S)) > w(S)$ and hence $w(S) < \frac{1}{2} w(V)$.

---

### Theorem 2.13 (Acyclic-Remainder 100%-Coverage & Peeling Lemma)
Let $D = (V, A)$ be any finite loopless digraph and $w : V \to \mathbb{R}_{\ge 0}$ with support $T = \mathrm{supp}(w)$.
1. **(100%-Coverage of Acyclic Supports):** If $D[T]$ is acyclic, then $D$ admits an independent QK $Q$ with $T \subseteq N^+_D[Q]$ (i.e., $w(N^+_D[Q]) = w(V)$).
2. **(Acyclic-Remainder Peeling):** For any nonempty independent set $S \subseteq V$, if the remainder $R_S = T \setminus N^+_D[S]$ induces an acyclic subdigraph $D[R_S]$, then $D$ admits an independent QK $Q$ with
   $$w(N^+_D[Q]) \ge w(V) - w(N^+_D(S)).$$

**Proof.**
1. Induct on $|T|$. If $T = \emptyset$, any QK of $D$ (Chvátal–Lovász 1974) suffices. If $|T| \ge 1$, since $D[T]$ is a finite DAG, $D[T]$ has a sink $z \in T$ ($N^+_D(z) \cap T = \emptyset$). In $H = D - N^+_D[z]$, the support is $T \setminus \{z\}$, which still induces a DAG of size $|T| - 1$. By induction, $H$ has an independent QK $Q_H$ with $T \setminus \{z\} \subseteq N^+_H[Q_H]$. Lifting $Q_H$ to $D$ via $Q = Q_H$ (if $Q_H \cap N^-_D(z) \neq \emptyset$) or $Q = Q_H \cup \{z\}$ (otherwise) produces an independent QK of $D$ that 1-covers both $T \setminus \{z\}$ and $z$, hence all of $T$.
2. Apply Part (1) to $H = D - N^+_D[S]$ (whose support is $R_S$) to obtain an independent QK $Q_H$ of $H$ with $R_S \subseteq N^+_H[Q_H]$. Lift via $Q = Q_H \cup (S \setminus N^+_D(Q_H))$ as in Theorem 2.12. Then $Q$ is an independent QK of $D$ that 1-covers both $R_S$ and $S$, which are disjoint, so $w(N^+_D[Q]) \ge w(R_S) + w(S) = w(V) - w(N^+_D(S))$. $\square$

---

### Theorem 2.14 (Universal $|\mathrm{supp}(w)| \le 5$ Closure for ALL Oriented Digraphs)
For **every** finite oriented digraph $D = (V, A)$ (arbitrary $\alpha(D)$, arbitrary $|V|$, no strong-connectivity or source-free hypothesis) and **every** probability distribution $w : V \to \mathbb{R}_{\ge 0}$ ($\sum_{v \in V} w(v) = 1$) with $|T| = |\mathrm{supp}(w)| \le 5$, there exists an independent QK $Q$ of $D$ with $w(N^+_D[Q]) \ge \frac{1}{2}$.

**Proof.** Suppose $(D, w)$ is a minimal counterexample (minimizing $|V|$).
- By Theorem 2.10, every $v \in T$ satisfies $w(N^+_T(v)) = w(N^+_D(v)) > w(v) > 0$, so $d^+_T(v) \ge 1$ and $w(v) < \frac{1}{2}$ (since $w(v) + w(N^+_T(v)) \le 1$).
- By Theorem 2.13(2) applied to $S = \{v\}$, every $v \in T$ whose remainder $R_v = T \setminus N^+_T[v]$ induces an acyclic subdigraph $D[R_v]$ satisfies $1 - w(N^+_T(v)) < \frac{1}{2}$, i.e., $w(N^+_T(v)) > \frac{1}{2}$.
- **Orientation Obstruction (immediately sealing $|T| \le 4$):** We cannot have $w(N^+_T(v)) > \frac{1}{2}$ for all $v \in T$, because summing $w(v) w(N^+_T(v))$ over $v \in T$ in an oriented digraph yields
  $$\frac{1}{2} = \sum_{v \in T} \frac{1}{2} w(v) < \sum_{v \in T} w(v) w(N^+_T(v)) = \sum_{(u, v) \in A(T)} w(u) w(v) \le \frac{1 - \sum_{v \in T} w(v)^2}{2} < \frac{1}{2},$$
  a contradiction. Therefore, there exists $x \in T$ with $w(N^+_T(x)) \le \frac{1}{2}$, so $D[R_x]$ must contain a directed cycle. Since $D$ is oriented, every directed cycle has length $\ge 3$, so $|R_x| \ge 3$ and
  $$|T| = |N^+_T[x]| + |R_x| = (1 + d^+_T(x)) + |R_x| \ge 2 + 3 = 5.$$
  This immediately closes all $|T| \le 4$.
- **Case $|T| = 5$:** The equality $|T| = 5$ forces $d^+_T(x) = 1$, say $N^+_T(x) = \{y\}$, and $D[R_x] \cong C_3$ on $R_x = \{a, b, c\}$ with $a \to b \to c \to a$. Since $N^+_T(x) = \{y\}$, we have $w(y) > w(x)$, $y \not\to x$, and $x$ has no out-arcs to $\{a, b, c\}$. Moreover, every $v \in T$ with $d^+_T(v) = 1$ has $w(N^+_T(v)) < \frac{1}{2}$, so $D[R_v]$ must be a $C_3$, whereas every $v \in T$ with $d^+_T(v) \ge 2$ has $|R_v| \le 2$ (acyclic), so $w(N^+_T(v)) > \frac{1}{2}$.
  - Could $d^+_T(y) = 1$? Say $y \to a$; then $R_y = \{x, b, c\}$ cannot be a $C_3$ because $x$ has no out-arcs to $\{b, c\}$. Contradiction. Hence $d^+_T(y) \ge 2$.
  - Since $y \not\to x$, $y$ beats at least two vertices of $C_3 = \{a, b, c\}$; by rotational symmetry of $C_3$, assume WLOG $y \to a$ and $y \to b$. Then $a \not\to y$ and $b \not\to y$, so $N^+_T(a) \subseteq \{b, x\}$ and $N^+_T(b) \subseteq \{c, x\}$.
  - Could both $d^+_T(a) \ge 2$ and $d^+_T(b) \ge 2$? Then $N^+_T(a) = \{b, x\}$ and $N^+_T(b) = \{c, x\}$, giving $w(b) + w(x) > \frac{1}{2}$ and $w(c) + w(x) > \frac{1}{2}$. Adding gives $1 < w(b) + w(c) + 2 w(x) = 1 - w(a) - w(y) + w(x) < 1$ (since $w(x) < w(y)$ and $w(a) > 0$), contradiction.
  - Hence at least one of $a, b$ has $d^+_T = 1$:
    - *Subcase 1 ($d^+_T(b) = 1$):* Then $N^+_T(b) = \{c\}$, so $w(c) > w(b)$, and $R_b = \{x, y, a\}$ must be a $C_3$. Since $x \to y \to a$, this forces $a \to x$, so $d^+_T(a) = 2$ and $N^+_T(a) = \{b, x\}$, giving $w(b) + w(x) > \frac{1}{2}$. Since $w(c) > w(b)$ and $w(y) > w(x)$, we also have $w(c) + w(y) > w(b) + w(x) > \frac{1}{2}$, contradicting $w(a) + (w(b) + w(x)) + (w(c) + w(y)) = 1$.
    - *Subcase 2 ($d^+_T(a) = 1$):* Then $N^+_T(a) = \{b\}$, so $w(b) > w(a)$, and $R_a = \{x, y, c\}$ must be a $C_3$. Since $x \to y$ and $x$ has no out-arcs to $c$, this forces $y \to c \to x$. Now $y$ beats all three of $a, b, c$, so $N^+_T(v) \subseteq \{v^+, x\}$ for all $v \in \{a, b, c\}$; by the same addition argument, at most one of $\{a, b, c\}$ has $d^+_T \ge 2$. Since $c$ already has $c \to a, x$ ($d^+_T(c) = 2$), both $a$ and $b$ have $d^+_T = 1$, giving $w(a) < w(b) < w(c)$. Then $N^+_T(c) = \{a, x\}$ gives $w(a) + w(x) > \frac{1}{2}$, and $w(b) + w(y) > w(a) + w(x) > \frac{1}{2}$, contradicting $w(c) + (w(a) + w(x)) + (w(b) + w(y)) = 1$. $\square$

**Sharpness at $|\mathrm{supp}(w)| = 6$:** The 6-vertex SC tournament $T_6^*$ (`adj = [10, 20, 33, 38, 13, 19]`, formed from $A = \{0,1,2\}$ with $0 \to 1 \to 2 \to 0$, $B = \{3,4,5\}$ with $3 \to 5 \to 4 \to 3$, $0 \to 3, 1 \to 4, 2 \to 5$, and $3 \to 1,2$, $4 \to 2,0$, $5 \to 0,1$) under $w = (\frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{2}{15}, \frac{2}{15}, \frac{2}{15})$ satisfies $w(N^+(u)) = \frac{1}{3} > \frac{1}{5}$ with $D[R_u] \cong C_3$ for $u \in A$, and $w(N^+(v)) = \frac{8}{15} > \frac{1}{2} > \frac{2}{15}$ for $v \in B$. Since $\alpha(T_6^*) = 1$, $T_6^*$ survives all of Theorems 2.10, 2.12, and 2.13, proving $|\mathrm{supp}(w)| \le 5$ is the exact sharp threshold of weight-peeling + acyclic-remainder peeling (Gate 5).

---

### Theorem 2.15 (Disjoint-$Z_i$ Structure & Deg-0-$Z_i$ Singleton-King Rescue at $\Delta(\overline{D}) \le 3$)
Let $D$ be an oriented $\alpha(D) \le 2$ digraph with probability distribution $w \ge 0$. Let $S$ maximize $(w(N^+_D[S]), |N^+_D[S]|)$ over all independent sets, suppose $U = V \setminus N^{++}_D[S] \neq \emptyset$ (so $D[U]$ is a tournament with king $u^*$), and suppose $B = N_{\overline{D}}(u^*) \cap N^+_D[S] = \{b_1, b_2, b_3\} \cong C_3$ ($b_1 \to b_2 \to b_3 \to b_1$). For each $i \in \{1, 2, 3\}$, let $P_i = \{u^*, b_i\}$ and $Z_i = V \setminus N^{++}_D[P_i]$. Then:
1. Every $z \in Z_i$ lies in $(N^{++}_D[S] \setminus N^+_D[S]) \setminus N^+_D(u^*)$ and has **unique in-neighbor $b_{i-1}$ in $B$** ($b_{i-1} \to z$, $b_i \not\to z$, $b_{i+1} \not\to z$). Hence **$Z_1, Z_2, Z_3$ are pairwise disjoint** and disjoint from $M^-_0 = \{m \in M^- \setminus N^+_D(u^*) : \deg^-_B(m) = 0\}$.
2. If $N_{\overline{D}}(u^*) = B$ (automatic whenever $\Delta(\overline{D}) \le 3$), every $z \in Z_i$ satisfies $z \to u^*$ and
   $$\{u^*\} \cup N^+_D(u^*) \cup \{b_i, b_{i+1}\} \subseteq N^+_D(z) \cup N_{\overline{D}}(z).$$
3. If $N_{\overline{D}}(u^*) = B$ and $N_{\overline{D}}(z) = \emptyset$ for all $z \in Z_i$ (e.g., $\overline{D} = K_{1,3}$, explaining `G_8^{noKR}`), then $D[Z_i]$ is a tournament and **any king $z_i^*$ of $D[Z_i]$ is a singleton king (QK) of $D$** satisfying
   $$N^+_D[z_i^*] \supseteq \{z_i^*, u^*\} \cup N^+_D(u^*) \cup \{b_i, b_{i+1}\},$$
   weakly dominating $P_i = \{u^*, b_i\}$ on $\{u^*\} \cup N^+_D(u^*) \cup B$.

**Proof.**
1. Fix $z \in Z_i$. Since $u^*$ is a king of $D[U]$, $U \subseteq N^{++}_D[u^*] \subseteq N^{++}_D[P_i]$, so $z \notin U$, i.e. $z \in N^{++}_D[S]$. Also $z \notin N^+_D[S]$ (since $B \subseteq N^{++}_D[b_i]$ and $N^+_D[S] \setminus B \subseteq N^+_D(u^*)$). Hence $z \in N^{++}_D[S] \setminus N^+_D[S]$, so some $y \in N^+_D(S)$ satisfies $y \to z$. We cannot have $y \in N^+_D(S) \setminus B \subseteq N^+_D(u^*)$ (else $u^* \to y \to z$ 2-covers $z$), so $y \in B$. Since $b_i \not\to z$ (1-cover) and $b_{i+1} \not\to z$ (2-cover via $b_i \to b_{i+1} \to z$), we must have $y = b_{i-1}$. Disjointness of $Z_1, Z_2, Z_3, M^-_0$ follows immediately.
2. Since $z \notin N_{\overline{D}}(u^*) = B$ and $u^* \not\to z$, we have $z \to u^*$. No vertex of $N^+_D(u^*) \cup \{b_i, b_{i+1}\}$ can beat $z$ (else $P_i$ would 2-cover $z$), so every such vertex lies in $N^+_D(z) \cup N_{\overline{D}}(z)$.
3. If $N_{\overline{D}}(z) = \emptyset$ for all $z \in Z_i$, then $D[Z_i]$ is a tournament and any king $z_i^*$ of $D[Z_i]$ beats all of $\{u^*\} \cup N^+_D(u^*) \cup \{b_i, b_{i+1}\}$. Consequently, $z_i^*$ 2-covers: (i) $b_{i-1}$ via $z_i^* \to b_{i+1} \to b_{i-1}$; (ii) all of $N^{++}_D[u^*]$ via $N^+_D(u^*)$; (iii) all of $Z_{i+1}$ via $z_i^* \to b_i \to Z_{i+1}$ and all of $Z_{i-1}$ via $z_i^* \to b_{i+1} \to Z_{i-1}$; and (iv) all of $Z_i$ because $z_i^*$ is a king of $D[Z_i]$. Since $V = N^{++}_D[u^*] \cup B \cup Z_1 \cup Z_2 \cup Z_3$, $\{z_i^*\}$ is a singleton QK of $D$. $\square$

---

## Part III — Weighted King-Pair Repair (`repair_qw`) Findings & Exact Remaining Open Step

When $Q_w(x) = \{x, k_w(x)\}$ in Theorem 2.11 is not a QK of $D$, let $Z_x = V \setminus N^{++}_D[Q_w(x)] \subseteq N^-_D(x)$.
1. **Structural Correction:** $D[Z_x]$ is **not** always a tournament (Gate 7 observed 58 non-tournament $Z_x$ pairs among 591 non-QK $Q_w(x)$ calls), because two vertices $z_1, z_2 \in Z_x$ can both beat $x$ while being non-adjacent to each other without violating $\alpha(D) \le 2$.
2. **Exact Monotonicity Inclusion:** For every $z \in Z_x$, since no vertex of $N^+_D[Q_w(x)]$ beats $z$,
   $$\{z\} \cup N^+_D[Q_w(x)] \subseteq N^+_D[z] \cup N_{\overline{D}}(z).$$
3. **Adversarial Verification (`repair_qw`):** Iteratively replacing non-QK $Q_w(x)$ by $\{z^*\}$ (if QK) or $Q_w(z^*)$ where $z^* \in Z_x$ maximizes $(w(N^+_D[z]), d^+_{Z_x}(z))$ achieved **0 cycles** and **0 drops below $1/2$** across all 218 benchmark graphs (`C_6(1,2)`, `G_8^{noKR}`, `G_9^KR`, 5 Petersen, 5 Grötzsch, 5 Clebsch, and 200 random oriented SC $\alpha(D) \le 2$ digraphs; minimum repaired average $21/32 = 0.65625 \ge 1/2$, Gate 7).
4. **Exact Remaining Open Gap:** Closing universal $\Delta(\overline{D}) \le 3$ (and general $\alpha(D) \le 2$) QK half-coverage unconditionally reduces to controlling the weight absorbed into $N_{\overline{D}}(z)$ when $z \in Z_i$ has $\deg_{\overline{D}}(z) \in \{1, 2, 3\}$ (or proving termination and $\ge 1/2$ preservation for `repair_qw`), and—on the support-size front—extending Theorem 2.14 from $|\mathrm{supp}(w)| \le 5$ to $|\mathrm{supp}(w)| \ge 6$ beyond the $T_6^*$ peeling barrier.

---

## Verification Receipt (`verify_all.py`)

Run command: `python3 scratch/sqk-lane-audit-l262-and-weightpeel-alpha2/verify_all.py` (exit code 0):
- `[PASS] Gate 1`: Lane 262 Theorem 2.9 (`G_8^{noKR}`) audited in exact `Fraction` (LP $= 2/3$).
- `[PASS] Gate 2`: Lane 262 Theorem 2.10 audited (100 digon/source lifts + 120/120 $|\mathrm{supp}| \le 3$ lifts).
- `[PASS] Gate 3`: Lane 262 Theorem 2.11 (100/100 $\Psi$ + 100/100 $|M^-_{0,0}| \le 2$) & Thm 2.8 note audited.
- `[PASS] Gate 4`: NEW Theorems 2.12 (93 IS-peels) & 2.13 (120/120 100%-DAG-coverage) verified.
- `[PASS] Gate 5`: NEW Theorem 2.14 ($|\mathrm{supp}(w)| \le 5$ universal closure: 729 + 59,049 exhaustive, 200/200 lifts, $T_6^*$ sharp at 6).
- `[PASS] Gate 6`: NEW Theorem 2.15 (Disjoint-$Z_i$ & Deg-0-$Z_i$ Rescue: 69/69 disjoint, 11/11 singleton-king rescues).
- `[PASS] Gate 7`: `repair_qw` verified on 218 graphs (`non_qk=591`, `non_tourn_Z_x=58`, 0 cycles, `min_avg=21/32 >= 1/2`).
