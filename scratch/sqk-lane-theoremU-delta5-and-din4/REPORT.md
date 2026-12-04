# Lane 120: Theorem U+ (Arbitrary $T(v)$) & Complete Unconditional Full Integral SQK for ALL $\Delta^+(D) \le 5$ Digraphs (Arbitrary Digons & Arbitrary Sinks)

## Executive Summary

1. **Audit & Generalization of Lane 118 Theorem U $\to$ Theorem U+ (Target 1 — PROVED UNCONDITIONALLY):**
   - Audited Lane 118's Theorem U line by line: confirmed that $T(v) = \emptyset$ guarantees $N^+(S(v)) \subseteq U(v)$ (so no arcs exist between $S(v)$ and $Q_{\mathrm{rest}}$ in either direction) and makes $H_0 = D - U(v)$ already source-free; moreover, taking $Q_0 = \{v\}$ in Case 1 ($v \notin N^+(Q_{\mathrm{rest}})$) and $Q_0 = S(v)$ in Case 2 ($v \in N^+(Q_{\mathrm{rest}})$) does not even require $a_1(v) = 1$.
   - **Generalized to Arbitrary $T(v)$ via Airtight CSC (Theorem U+):** For **any** finite loopless source-free digraph $D$ (arbitrary digons and arbitrary sinks) and **any** non-sink $v \in W$, if
     $$\Delta(v) - |T(v)| \le +1 \qquad \text{(equivalently, } |S(v)| \le d^+(v) + |T(v)| + 1 \text{)},$$
     then deleting $U(v) = N^+[v] \cup S(v) \cup T(v)$, applying Airtight CSC to $H_0 = D - U(v)$ to obtain $Q_{\mathrm{cur}}$ and source-free $H^*$, recursing on $H^*$, and lifting $Q' = Q_{\mathrm{cur}} \cup Q^*$ via $Q_0 = S(v)$ (when $a_1(v) = 0$ or $v \in N^+(Q')$) or $Q_0 = \{v\} \cup S_{\mathrm{dom}}$ (when $a_1(v) = 1$ and $v \notin N^+(Q')$, where $S_{\mathrm{dom}} \subseteq S(v)$ minimally 1-dominates $T(v)$) **unconditionally yields a valid small quasi-kernel $Q$ of size $|Q| \le \lfloor n/2 \rfloor$**. Theorem U+ strictly dominates Clow R1 by $+2$ whenever $a_1(v) = 1$, for arbitrary $T(v)$.

2. **LANDMARK: Complete Unconditional Full Integral SQK for ALL $\Delta^+(D) \le 5$ Digraphs (Target 2 — PROVED UNCONDITIONALLY):**
   - **Main Structural Theorem (Theorem 2):** Every finite loopless source-free digraph $D$ with $\Delta^+(D) \le 5$ (**arbitrary digons and arbitrary sinks**) has a non-sink $v \in W$ satisfying $\Delta(v) - |T(v)| \le +1$.
   - **Corollary (Theorem 2B):** Because $\Delta^+(H^*) \le \Delta^+(D) \le 5$ is hereditary under induced subdigraphs (zero sink-creation gap!), Theorem U+ yields a **complete, unconditional, polynomial-time constructive proof of the Small Quasi-Kernel Conjecture ($|Q| \le \lfloor n/2 \rfloor$)** for **all finite loopless source-free $\Delta^+(D) \le 5$ digraphs (arbitrary digons, arbitrary sinks, even and odd order)** — advancing the Lane 115/118 $\Delta^+(D) \le 4$ landmark by a full degree.
   - **Sharp Threshold at $\Delta^+(D) = 6$ (Theorem 3A):** `SL-C_3[I_2]+4p` ($n = 30$, oriented SC sink-free, $\Delta^+ = 6$) has $\min_{v \in W}(\Delta(v) - |T(v)|) = +2$, and `SL-C_3[I_3]+3p` ($n = 36$, oriented SC sink-free, $\Delta^+ = 6$) has $\min_{v \in W}(\Delta(v) - |T(v)|) = +3$. Thus $\Delta^+(D) \le 5$ is the exact sharp threshold of Theorem U+.

3. **Oriented $\Delta^-(D) \le 4$ Boundary (Target 3):**
   - **Sink-bearing oriented $\Delta^-(D) \le 4$ (even restricted to $d^-(z) = 1$ sinks) is sharply refuted for Theorem U+ and peeling:** `C_3[I_2]+2p+2sinks` ($n = 30$, oriented, $\Delta^- = 4$, all 12 sinks have $d^-(z) = 1$) has $\min_{v \in W}(\Delta(v) - |T(v)|) = \Delta^*_W = +2$; `P_7 + 6sinks` ($n = 49$, oriented, $\Delta^- = 3 \le 4$, all 42 sinks have $d^-(z) = 1$) has $\min_{v \in W}(\Delta(v) - |T(v)|) = +9$ (and refutes all IS + arc peeling). Thus Theorem U+ (which can create sinks in $H^*$) cannot alone close oriented $\Delta^-(D) \le 4$ without a separate sink-elimination mechanism.
   - **Oriented sink-free $\Delta^-(D) \le 4$:** Across 750,000+ aggressive seeded SA steps (450k seeded from `C_3[I_2]+2p` / `C_4[I_2]+2p` + 300k weighted), **0 violations** of $\Delta^*_W \le 0$ and **0 violations** of $\min_{v \in V}(\Delta(v) - |T(v)|) \le 0$ were found. We also establish global necessary conditions under Theorem U+ failure ($n_1 \ge n_3 + 2n_4$, $\sum_{v \in V} |T(v)| \le n_1 - n_3 - 2n_4$, and $|T(s)| \ge 1$ for every $s \in V_1$ with $d^+(s) = 1$, forcing $|V_1^{(\ge 2)}| \ge n_3 + 2n_4$).

---

## Notation and Conventions

Let $D = (V, A)$ be a finite loopless source-free digraph ($d^-(v) \ge 1$ for all $v \in V$) of order $n = |V|$. Digons ($u \leftrightarrow v$) and sinks ($d^+(z) = 0$) are both allowed unless explicitly restricted. Let $W := \{v \in V : d^+(v) \ge 1\}$ and $Z := \{v \in V : d^+(v) = 0\}$. Note that $W \neq \emptyset$ whenever $n \ge 1$ (since $D$ is source-free).

For any $v \in W$:
- $N^+[v] := \{v\} \cup N^+(v)$ (size $1 + d^+(v)$).
- $S(v) := \{w \in V \setminus N^+[v] : N^-(w) \subseteq N^+[v]\}$ (the sources of $D - N^+[v]$). Since $D$ is source-free and $S(v) \cap N^+[v] = \emptyset$, every $s \in S(v)$ satisfies $\emptyset \neq N^-(s) \subseteq N^+(v)$, so $s \in N^{++}(v)$ and $S(v)$ is an independent set.
- $T(v) := N^+(S(v)) \setminus (N^+[v] \cup S(v))$.
- $U(v) := N^+[v] \cup S(v) \cup T(v)$ (pairwise disjoint union of sizes $1 + d^+(v)$, $|S(v)|$, $|T(v)|$).
- $a_1(v) := \mathbf{1}[v \notin N^+(S(v))] \in \{0, 1\}$.
- $\Delta(v) := |S(v)| - d^+(v)$.

A **quasi-kernel** (out-quasi-kernel) $Q \subseteq V$ is an independent set such that every $w \in V$ is reachable from $Q$ by a directed path of length $\le 2$ ($V = Q \cup N^+(Q) \cup N^{++}(Q)$). A **small quasi-kernel** satisfies $|Q| \le \lfloor n/2 \rfloor$.

---

## Section 1: Audit of Lane 118 Theorem U & Proof of Theorem U+ (Arbitrary $T(v)$)

### Audit of Lane 118 Theorem U ($T(v) = \emptyset$)
When $T(v) = \emptyset$, $U(v) = N^+[v] \cup S(v)$ and $N^+(S(v)) \subseteq U(v)$. Therefore:
1. **No arcs between $S(v)$ and $H_0 = D - U(v)$ in either direction:** $H_0 \not\to S(v)$ because $N^-(S(v)) \subseteq N^+[v] \subseteq U(v)$, and $S(v) \not\to H_0$ because $N^+(S(v)) \subseteq U(v)$ (since $T(v) = \emptyset$).
2. **$H_0 = D - U(v)$ is source-free:** If $w \in H_0$ had $N^-(w) \subseteq U(v) = N^+[v] \cup S(v)$, then $N^-(w) \cap S(v) = \emptyset$ (else $w \in T(v) = \emptyset$), so $N^-(w) \subseteq N^+[v]$, contradicting $w \notin S(v)$.
3. **Both lift branches are airtight (without even needing $a_1(v) = 1$):** For any small QK $Q_{\mathrm{rest}}$ of $H_0$:
   - If $v \notin N^+(Q_{\mathrm{rest}})$, $Q = \{v\} \cup Q_{\mathrm{rest}}$ is independent (no $v \to Q_{\mathrm{rest}}$ since $N^+(v) \subseteq U(v)$; no $Q_{\mathrm{rest}} \to v$ by case), 2-dominates $U(v)$ ($v$ 0-dominates $v$, 1-dominates $N^+(v)$, and 2-dominates every $s \in S(v)$), and has $|Q| \le 1 + \lfloor (n - |U(v)|)/2 \rfloor \le \lfloor n/2 \rfloor$ since $|U(v)| \ge 2$.
   - If $v \in N^+(Q_{\mathrm{rest}})$, $Q = S(v) \cup Q_{\mathrm{rest}}$ is independent (by (1)), 2-dominates $U(v)$ ($Q_{\mathrm{rest}}$ 1-dominates $v$ and 2-dominates $N^+(v)$; $S(v)$ 0-dominates $S(v)$), and has $|U(v)| - 2|S(v)| = 1 - \Delta(v) \ge 0$ whenever $\Delta(v) \le +1$.

### Theorem 1 (Theorem U+ — Universal Source-Omitting Reduction for Arbitrary $T(v)$)

> **Theorem 1 (Theorem U+):** Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$ (arbitrary digons and arbitrary sinks). Suppose there exists $v \in W$ such that
> $$\Delta(v) - |T(v)| \le +1 \qquad \text{(equivalently, } |S(v)| \le d^+(v) + |T(v)| + 1 \text{)}.$$
> Let $H_0 := D - U(v)$, and run **Airtight Covered-Source Completion (CSC)** on $H_0$: initialize $H := H_0$, $Q_{\mathrm{cur}} := \emptyset$, $Z_{\mathrm{iso}} := \emptyset$, and while $H$ contains a source $w$ ($N^-_H(w) = \emptyset$), if $d^+_H(w) = 0$ move $w$ to $Z_{\mathrm{iso}}$ and delete $w$ from $H$, else add $w$ to $Q_{\mathrm{cur}}$ and delete $N^+_H[w]$ from $H$. Let $H^*$ be the resulting source-free induced subdigraph of $D$.
> Then from **any** small quasi-kernel $Q^*$ of $H^*$ ($|Q^*| \le \lfloor |H^*|/2 \rfloor$, with $Q^* = \emptyset$ if $H^* = \emptyset$), setting $Q' := Q_{\mathrm{cur}} \cup Q^*$ and
> $$Q_0 := \begin{cases} S(v) & \text{if } a_1(v) = 0 \text{ or } v \in N^+(Q'), \\ \{v\} \cup S_{\mathrm{dom}} & \text{if } a_1(v) = 1 \text{ and } v \notin N^+(Q'), \end{cases}$$
> where $S_{\mathrm{dom}} \subseteq S(v)$ is any subset of size $|S_{\mathrm{dom}}| \le \min(|T(v)|, |S(v)|)$ satisfying $T(v) \subseteq N^+(S_{\mathrm{dom}})$, produces a valid quasi-kernel $Q := Q_0 \cup Q'$ of $D$ with $|Q| \le \lfloor n/2 \rfloor$.

**Proof:**
1. **Existence of $S_{\mathrm{dom}}$:** By definition $T(v) \subseteq N^+(S(v))$. Picking one in-neighbor $s_t \in S(v) \cap N^-(t)$ for each $t \in T(v)$ yields $S_{\mathrm{dom}} \subseteq S(v)$ with $T(v) \subseteq N^+(S_{\mathrm{dom}})$ and $|S_{\mathrm{dom}}| \le \min(|T(v)|, |S(v)|)$.
2. **Properties of $Q' = Q_{\mathrm{cur}} \cup Q^*$:**
   - *Independence:* $Q^*$ is independent in $H^*$. Each $w \in Q_{\mathrm{cur}}$ was a source of the current $H$ when chosen (so no vertex remaining in $H$ has an arc into $w$), and $N^+_H[w]$ was deleted immediately (so $w$ has no arc into any remaining vertex). Hence $Q'$ is independent in $D$.
   - *Size:* Each $w \in Q_{\mathrm{cur}}$ deletes $1 + d^+_H(w) \ge 2$ vertices from $H$, and each $z \in Z_{\mathrm{iso}}$ deletes $1$ vertex. Thus $|H_0| \ge |H^*| + |Z_{\mathrm{iso}}| + 2|Q_{\mathrm{cur}}| \ge |H^*| + 2|Q_{\mathrm{cur}}|$, giving
     $$|Q'| = |Q_{\mathrm{cur}}| + |Q^*| \le |Q_{\mathrm{cur}}| + \lfloor |H^*|/2 \rfloor \le \lfloor |H_0|/2 \rfloor.$$
   - *2-Domination of $H_0$:* Every vertex of $H^*$ is 2-dominated by $Q^*$, and every vertex deleted in $N^+_H[w]$ ($w \in Q_{\mathrm{cur}}$) is 0- or 1-dominated by $w$. For any $z \in Z_{\mathrm{iso}}$, at the step $z$ was deleted it had no in-neighbors in the current $H$; moreover, no earlier $z' \in Z_{\mathrm{iso}}$ had an arc to $z$ (since $d^+_H(z') = 0$ at deletion), no $w \in Q_{\mathrm{cur}}$ had an arc to $z$ (else $z$ would have been deleted in $N^+_H[w]$), and no $s \in S(v)$ had an arc to $z$ (since $N^+(S(v)) \subseteq U(v)$). Thus
     $$N^-_D(z) \subseteq N^+[v] \cup T(v) \cup \bigcup_{w \in Q_{\mathrm{cur}}} N^+_{H_0}(w).$$
     Since $z \notin N^+[v] \cup S(v)$, $N^-_D(z) \not\subseteq N^+[v]$, so $z$ has an in-neighbor in $T(v) \cup \bigcup_{w \in Q_{\mathrm{cur}}} N^+_{H_0}(w)$. Hence $z$ is 2-dominated by $Q_{\mathrm{cur}} \cup S_{\mathrm{dom}}$ (and hence by $Q_{\mathrm{cur}} \cup S(v)$ as well).
3. **No arcs between $S(v)$ and $Q'$:** $Q' \subseteq H_0 = V \setminus U(v)$, while $N^-(S(v)) \subseteq N^+[v] \subseteq U(v)$ and $N^+(S(v)) \subseteq U(v)$.
4. **Branch A ($a_1(v) = 0$ or $v \in N^+(Q')$, $Q_0 = S(v)$):**
   - *Independence:* $S(v)$ and $Q'$ are independent with no arcs between them.
   - *2-Domination:* $v$ is 1-dominated by $S(v)$ (if $a_1(v) = 0$) or by $Q'$ (if $v \in N^+(Q')$), so $N^+(v)$ is 2-dominated by $Q$. $S(v)$ 0-dominates $S(v)$ and 1-dominates $T(v)$, and by (2) all of $H_0$ is 2-dominated by $Q$.
   - *Size:*
     $$|U(v)| - 2|Q_0| = (1 + d^+(v) + |S(v)| + |T(v)|) - 2|S(v)| = 1 + |T(v)| - \Delta(v) \ge 0,$$
     so $|Q| = |Q_0| + |Q'| \le |Q_0| + \lfloor (n - |U(v)|)/2 \rfloor = \lfloor (n - (|U(v)| - 2|Q_0|))/2 \rfloor \le \lfloor n/2 \rfloor$.
5. **Branch B ($a_1(v) = 1$ and $v \notin N^+(Q')$, $Q_0 = \{v\} \cup S_{\mathrm{dom}}$):**
   - *Independence:* $S_{\mathrm{dom}} \subseteq S(v)$ is independent; $v \not\to S_{\mathrm{dom}}$ ($S(v) \cap N^+[v] = \emptyset$); $S_{\mathrm{dom}} \not\to v$ ($a_1(v) = 1$); $v \not\to Q'$ ($N^+(v) \subseteq U(v)$); $Q' \not\to v$ (case); and $S_{\mathrm{dom}} \leftrightarrow Q'$ has no arcs.
   - *2-Domination:* $v$ 0-dominates $v$, 1-dominates $N^+(v)$, and 2-dominates all of $S(v)$; $S_{\mathrm{dom}}$ 1-dominates $T(v)$; and by (2) all of $H_0$ is 2-dominated by $Q$.
   - *Size:* Since $|S_{\mathrm{dom}}| \le \min(|T(v)|, |S(v)|)$ and $d^+(v) \ge 1$,
     $$|U(v)| - 2|Q_0| = (d^+(v) - 1) + \big(|S(v)| + |T(v)| - 2|S_{\mathrm{dom}}|\big) \ge (d^+(v) - 1) + \big||S(v)| - |T(v)|\big| \ge 0,$$
     so $|Q| = |Q_0| + |Q'| \le \lfloor n/2 \rfloor$. $\blacksquare$

---

## Section 2: Complete Unconditional Full Integral SQK for ALL $\Delta^+(D) \le 5$ Digraphs (Arbitrary Digons & Arbitrary Sinks)

### Theorem 2 (Main Structural Theorem for $\Delta^+(D) \le 5$)

> **Theorem 2:** Every finite loopless source-free digraph $D = (V, A)$ with $\Delta^+(D) \le 5$ (arbitrary digons and arbitrary sinks) contains a non-sink $v \in W$ satisfying
> $$\Delta(v) - |T(v)| \le +1.$$

### Corollary 2B (Complete Unconditional Full Integral SQK for $\Delta^+(D) \le 5$)

> **Theorem 2B:** Every finite loopless source-free digraph $D = (V, A)$ with $\Delta^+(D) \le 5$ (arbitrary digons, arbitrary sinks, even or odd order) admits a quasi-kernel $Q$ of size $|Q| \le \lfloor |V|/2 \rfloor$, computable in polynomial time.

**Proof of Theorem 2B from Theorems 1 and 2:** By strong induction on $n = |V|$. For $n = 0$, $Q = \emptyset$ works. For $n \ge 1$, $W \neq \emptyset$, so Theorem 2 yields $v \in W$ with $\Delta(v) - |T(v)| \le +1$. Since the residual source-free induced subdigraph $H^*$ from Airtight CSC satisfies $|H^*| < n$ and $\Delta^+(H^*) \le \Delta^+(D) \le 5$, the induction hypothesis gives a small QK $Q^*$ of $H^*$, and Theorem 1 (Theorem U+) lifts $Q^*$ to a valid QK $Q$ of $D$ with $|Q| \le \lfloor n/2 \rfloor$. Finding $v$ and running CSC take $O(n^2)$ time per step over at most $n$ steps, giving $O(n^3)$ total time. $\blacksquare$

---

### Complete Self-Contained Proof of Theorem 2

Suppose for contradiction that $D = (V, A)$ is a finite loopless source-free digraph with $\Delta^+(D) \le 5$ such that for **every** $v \in W$,
$$|S(v)| \ge d^+(v) + |T(v)| + 2. \tag{$\star$}$$
Define
$$\Delta^* := \min_{v \in W} \Delta(v) \ge 2, \qquad \epsilon(v) := \Delta(v) - \Delta^* \ge 0 \quad (v \in W), \qquad M := \{v \in W : \epsilon(v) = 0\}.$$
Then for every $v \in W$:
$$|S(v)| = d^+(v) + \Delta^* + \epsilon(v), \qquad |T(v)| \le \Delta(v) - 2 = \Delta^* + \epsilon(v) - 2.$$

For any $u \in W$ and $x \in N^+(u)$, define:
- $A_x(u) := N^+(x) \cap S(u)$, and $c_x(u) := |A_x(u)| \in \{0, 1, 2, 3, 4, 5\}$,
- $B_x(u) := N^+(x) \setminus S(u)$, of size $b_x(u) := d^+(x) - c_x(u) \le 5 - c_x(u)$,
- $S_B(x; u) := \{w \in S(x) : N^-(w) \cap B_x(u) \neq \emptyset\} = \bigcup_{y \in B_x(u)} A_y(x)$,
- $S_A(x; u) := S(x) \setminus S_B(x; u) = \{w \in S(x) : \emptyset \neq N^-(w) \subseteq A_x(u)\}$.

#### Key Unified Inequality ($\dagger$, Arbitrary Digons & Arbitrary Sinks)
For every $u \in W$ and every $x \in N^+(u) \cap W$:
1. $S_A(x; u) \subseteq \{u\} \cup T(u)$, and if $u \in B_x(u)$ (a digon $x \to u$) then $u \notin S_A(x; u)$.
   *Proof:* Take $w \in S_A(x; u)$. Since $\emptyset \neq N^-(w) \subseteq A_x(u) \subseteq S(u)$ and $S(u)$ is independent, $w \in N^+(S(u)) \subseteq N^+[u] \cup T(u)$. If $w \in N^+(u)$, then $u \in N^-(w)$, contradicting $N^-(w) \subseteq A_x(u) \subseteq S(u)$ (as $u \notin S(u)$). Thus $w \in \{u\} \cup T(u)$. If $u \in B_x(u) \subseteq N^+(x)$, then $u \notin S(x) \supseteq S_A(x; u)$. $\square$
2. Consequently,
   $$d^+(x) + \Delta^* + \epsilon(x) = |S(x)| = |S_A(x; u)| + |S_B(x; u)| \le \mathbf{1}[u \in S_A(x; u)] + |S_A(x; u) \setminus \{u\}| + \sum_{y \in B_x(u)} c_y(x). \tag{$\dagger$}$$
   Since $|S_A(x; u) \setminus \{u\}| \le |T(u)| \le \Delta^* + \epsilon(u) - 2$, this immediately implies:
   $$\sum_{y \in B_x(u)} c_y(x) \ge d^+(x) + 2 - \mathbf{1}[u \in S_A(x; u)] + \epsilon(x) - \epsilon(u) \ge d^+(x) + 1 + \epsilon(x) - \epsilon(u). \tag{$\dagger'$}$$

For each integer $e \ge 0$, let $C(e) := \max \{ c_x(u) : u \in W,\; \epsilon(u) = e,\; x \in N^+(u) \}$ (with $\max \emptyset = 0$).

#### Lemma 2.1 (Bootstrap Bounds on $C(e)$)
For every $u \in W$ and $x \in N^+(u)$:
1. $c_x(u) = 5 \implies \epsilon(u) \ge 6$.
2. $c_x(u) = 4 \implies \epsilon(u) \ge 3$.
Hence $C(e) \le 3$ for $e \in \{0, 1, 2\}$, $C(e) \le 4$ for $e \in \{3, 4, 5\}$, and $C(e) \le 5$ for $e \ge 6$.

**Proof:**
1. If $c_x(u) = 5$, then $d^+(x) = 5$ and $B_x(u) = \emptyset$. By ($\dagger'$), $0 \ge 6 + \epsilon(x) - \epsilon(u) \implies \epsilon(u) \ge \epsilon(x) + 6 \ge 6$.
2. Suppose for contradiction that some pair $(u, x)$ has $c_x(u) = 4$ and $\epsilon(u) \le 2$; choose one minimizing $\epsilon(u)$. If $d^+(x) = 4$, then $B_x(u) = \emptyset$ and ($\dagger'$) gives $0 \ge 5 + \epsilon(x) - \epsilon(u) \implies \epsilon(u) \ge 5$, contradiction. Thus $d^+(x) = 5$ and $B_x(u) = \{y\}$. By ($\dagger'$),
   $$c_y(x) \ge 6 + \epsilon(x) - \epsilon(u).$$
   - Since $c_y(x) \le 5$ and $\epsilon(u) \le 2$, we have $\epsilon(x) \le \epsilon(u) - 1 \le 1$.
   - If $\epsilon(u) = 0$: impossible since $\epsilon(x) \ge 0$.
   - If $\epsilon(u) = 1$: forces $\epsilon(x) = 0$ and $c_y(x) = 5$, contradicting (1).
   - If $\epsilon(u) = 2$: forces $\epsilon(x) \in \{0, 1\}$ and $c_y(x) \ge 4 + \epsilon(x) \ge 4$, contradicting the minimality of $\epsilon(u) = 2$. $\blacksquare$

#### Lemma 2.2 (The 4-Line Kill & $C(0) \le 2$)
For every minimizer $v \in M$ ($\epsilon(v) = 0$) and every $x \in N^+(v)$, $c_x(v) \le 2$. That is, $C(0) \le 2$.

**Proof:** By Lemma 2.1, $c_x(v) \le 3$. Suppose some $v \in M$ and $x \in N^+(v)$ have $c_x(v) = 3$. Set $d := d^+(x) \in \{3, 4, 5\}$ and $b := |B_x(v)| = d - 3 \in \{0, 1, 2\}$.
- $b = 0$ ($d = 3$): ($\dagger'$) gives $0 \ge 4 + \epsilon(x)$, impossible.
- $b = 1$ ($d = 4$, $B_x(v) = \{y\}$): ($\dagger'$) gives $c_y(x) \ge 5 + \epsilon(x)$, forcing $\epsilon(x) = 0$ and $c_y(x) = 5$, contradicting Lemma 2.1.
- $b = 2$ ($d = 5$, $B_x(v) = \{y_1, y_2\}$): ($\dagger'$) gives
  $$c_{y_1}(x) + c_{y_2}(x) \ge 7 - \mathbf{1}[v \in S_A(x; v)] + \epsilon(x) \ge 6 + \epsilon(x).$$
  By Lemma 2.1, $c_{y_1}(x) + c_{y_2}(x) \le 2 C(\epsilon(x))$, which is $\le 6$ for $\epsilon(x) \in \{0, 1, 2\}$, $\le 8$ for $\epsilon(x) \in \{3, 4, 5\}$, and $\le 10$ for $\epsilon(x) \ge 6$. Every $\epsilon(x) \ge 1$ gives $2 C(\epsilon(x)) < 6 + \epsilon(x)$, contradiction!
  Therefore **$\epsilon(x) = 0$** ($x \in M$), **$c_{y_1}(x) = c_{y_2}(x) = 3$**, and **$\mathbf{1}[v \in S_A(x; v)] = 1$**. In particular, $v \in S_A(x; v)$ means $N^-(v) \subseteq A_x(v)$, so **$y_1 \not\to v$** (as $y_1 \in B_x(v)$ is disjoint from $A_x(v)$).

Now apply the exact same deduction to the pair $(x, y_1)$ (since $x \in M$ and $c_{y_1}(x) = 3$): this forces $x \in S_A(y_1; x) \subseteq S(y_1)$, so $N^-(x) \subseteq N^+(y_1)$. Since $v \to x$, we have $v \in N^-(x) \subseteq N^+(y_1)$, i.e., $y_1 \to v$ — contradicting $y_1 \not\to v$! $\blacksquare$

#### Lemma 2.3 (Domino Cascade: $C(e) \le \min(5, 2 + \lfloor e/2 \rfloor)$)
We have $C(3) \le 3$ and $C(1) \le 2$. Consequently, for **every** $e \ge 0$,
$$C(e) \le \min\!\big(5,\; 2 + \lfloor e/2 \rfloor\big) \qquad \text{and equivalently} \qquad e \ge 2\big(C(e) - 2\big).$$

**Proof:**
1. *$C(3) \le 3$:* Suppose $\epsilon(u) = 3$ and $c_x(u) = 4$. If $d^+(x) = 4$, ($\dagger'$) gives $0 \ge 5 + \epsilon(x) - 3 = 2 + \epsilon(x)$, impossible. Thus $d^+(x) = 5$, $B_x(u) = \{y\}$, and ($\dagger'$) gives $c_y(x) \ge 6 + \epsilon(x) - 3 = 3 + \epsilon(x)$. Comparing with $C(\epsilon(x))$:
   - $\epsilon(x) = 0$: $C(0) \le 2 < 3$ (Lemma 2.2), contradiction;
   - $\epsilon(x) \in \{1, 2\}$: $C(\epsilon(x)) \le 3 < 3 + \epsilon(x)$, contradiction;
   - $\epsilon(x) \in \{3, 4, 5\}$: $C(\epsilon(x)) \le 4 < 6$, contradiction;
   - $\epsilon(x) \ge 6$: $C(\epsilon(x)) \le 5 < 9$, contradiction.
2. *$C(1) \le 2$:* Suppose $\epsilon(u) = 1$ and $c_x(u) = 3$. Set $d := d^+(x) \in \{3, 4, 5\}$, $b := d - 3$.
   - $b = 0$: $0 \ge 3 + \epsilon(x)$, impossible.
   - $b = 1$ ($B_x(u) = \{y\}$): $c_y(x) \ge 4 + \epsilon(x)$, impossible for every $\epsilon(x) \ge 0$ (since $C(0) \le 2$, $C(1), C(2), C(3) \le 3$, $C(4), C(5) \le 4$, $C(\ge 6) \le 5$).
   - $b = 2$ ($B_x(u) = \{y_1, y_2\}$): ($\dagger'$) gives
     $$c_{y_1}(x) + c_{y_2}(x) \ge 6 - \mathbf{1}[u \in S_A(x; u)] + \epsilon(x) \ge 5 + \epsilon(x).$$
     Comparing $2 C(\epsilon(x))$ with $5 + \epsilon(x)$:
     - $\epsilon(x) = 0$: $4 < 5$; $\epsilon(x) = 2$: $6 < 7$; $\epsilon(x) = 3$: $6 < 8$ (by (1)); $\epsilon(x) = 4$: $8 < 9$; $\epsilon(x) = 5$: $8 < 10$; $\epsilon(x) \ge 6$: $10 < 11$.
     Hence **$\epsilon(x) = 1$**, **$c_{y_1}(x) = c_{y_2}(x) = 3$**, and **$u \in S_A(x; u)$** (so $y_1 \not\to u$). Repeating on $(x, y_1)$ gives $x \in S(y_1) \implies u \in N^-(x) \subseteq N^+(y_1) \implies y_1 \to u$, contradiction!

Combining Lemmas 2.1–2.3 gives $C(0), C(1) \le 2$; $C(2), C(3) \le 3$; $C(4), C(5) \le 4$; $C(\ge 6) \le 5$, i.e., $C(e) \le \min(5, 2 + \lfloor e/2 \rfloor)$ and $e \ge 2(C(e) - 2)$ for all $e \ge 0$. $\blacksquare$

#### Lemma 2.4 (Universal $S_A$-Lower Bound & Overlap Disjointness)
Let $x \in W$ and $y_1, \dots, y_m \in N^+(x)$. Write $c_i := c_{y_i}(x)$, $C_i := \max(2, C(\epsilon(y_i))) \in \{2, 3, 4, 5\}$ (so $C(\epsilon(y_i)) \le C_i$ and $\epsilon(y_i) \ge 2(C_i - 2)$), and $L_i := |S_A(y_i; x) \setminus \{x\}|$.
1. **Universal Lower Bound:** Whenever $c_i \in \{3, 4, 5\}$,
   $$L_i \ge \Delta^* + (c_i - 3) C_i. \tag{$\ddagger\ddagger$}$$
   *Proof:* By ($\dagger$) applied to $(x, y_i)$, setting $d_i := d^+(y_i) \in \{c_i, \dots, 5\}$,
   $$L_i \ge d_i + \Delta^* + \epsilon(y_i) - 1 - (d_i - c_i) C_i.$$
   Since $C_i \ge 2$, the RHS is minimized over $d_i \in \{c_i, \dots, 5\}$ at $d_i = 5$, giving
   $$L_i \ge \Delta^* + 4 + \epsilon(y_i) - (5 - c_i) C_i \ge \Delta^* + 4 + 2(C_i - 2) - (5 - c_i) C_i = \Delta^* + (c_i - 3) C_i. \qquad \square$$
2. **Pairwise Overlap Bound:** For any $i \neq j$, let $q_{ij} := |A_{y_i}(x) \cap A_{y_j}(x)|$. Then
   $$\big|(S_A(y_i; x) \setminus \{x\}) \cap (S_A(y_j; x) \setminus \{x\})\big| \le q_{ij} \cdot \min(C_i, C_j).$$
   *Proof:* Every $w$ in the intersection has $\emptyset \neq N^-(w) \subseteq A_{y_i}(x) \cap A_{y_j}(x)$, so $w \in N^+(s) \cap S(y_i)$ for some $s \in A_{y_i}(x) \cap A_{y_j}(x) \subseteq N^+(y_i)$. Each such $s$ has $|N^+(s) \cap S(y_i)| = c_s(y_i) \le C_i$, and symmetrically $\le C_j$. $\square$

#### Lemma 2.5 (Eliminating $d^+(x) \le 4$ and $\epsilon(x) \ge 1$ when $v \in M, c_x(v) = 2$)
Let $v \in M$ ($\epsilon(v) = 0$) and $x \in N^+(v)$ with $c_x(v) = 2$. Then $d^+(x) = 5$, $\epsilon(x) = 0$ ($x \in M$), $c_y(x) = 2$ for all three $y \in B_x(v)$, and $v \in S_A(x; v)$.

**Proof:** Let $d := d^+(x) \in \{2, 3, 4, 5\}$ and $b := |B_x(v)| = d - 2 \in \{0, 1, 2, 3\}$. Set $e := \epsilon(x) \ge 0$. By ($\dagger'$):
$$|S_B(x; v)| \ge d + 2 - \mathbf{1}[v \in S_A(x; v)] + e \ge d + 1 + e.$$
- **$d = 2$ ($b = 0$):** $0 \ge 3 + e$, impossible.
- **$d = 3$ ($b = 1$):** $C(e) \ge 4 + e$, contradicting Lemma 2.3 ($C(e) \le 2 + \lfloor e/2 \rfloor < 4 + e$ for all $e \ge 0$).
- **$d = 4$ ($b = 2$):** $2 C(e) \ge 5 + e$, contradicting Lemma 2.3 ($2 C(e) \le 4 + e < 5 + e$ for all $e \ge 0$).
- **$d = 5$ ($b = 3$, $B_x(v) = \{y_1, y_2, y_3\}$ with $c_1 \ge c_2 \ge c_3$):**
  Suppose for contradiction that **$e \ge 1$**. Define the overlap $\Omega_B := (c_1 + c_2 + c_3) - |S_B(x; v)| = n_{12} + n_{13} + n_{23} + 2 n_{123} \ge 0$ (where $n_{ij}$ counts vertices in exactly $A_{y_i}(x), A_{y_j}(x)$ and $n_{123} = |A_{y_1}(x) \cap A_{y_2}(x) \cap A_{y_3}(x)|$). Then
  $$6 + e + \Omega_B \le c_1 + c_2 + c_3 \le 3 C(e),$$
  and $q_{12} + q_{13} + q_{23} = n_{12} + n_{13} + n_{23} + 3 n_{123} \le \lfloor \frac{3}{2}\Omega_B \rfloor$. Also $L_i \le |T(x)| \le \Delta^* + e - 2$ for each $i$, and by inclusion-exclusion on the subsets $S_A(y_i; x) \setminus \{x\} \subseteq T(x)$:
  $$L_i + L_j - q_{ij}\min(C_i, C_j) \le \Delta^* + e - 2 \quad (i < j), \qquad \sum_{i=1}^3 L_i - \sum_{i < j} q_{ij}\min(C_i, C_j) \le \Delta^* + e - 2.$$
  Since $3 C(e) \le 15$, $e \le 9$. For $e = 1$, $3 C(1) = 6 < 7$, impossible. Thus $e \in \{2, \dots, 9\}$.
  Moreover, if $c_2 \le 2$, then $c_3 \le 2$ and $c_1 \ge 2 + e > 2 + \lfloor e/2 \rfloor \ge C(e)$, impossible; hence **$c_1 \ge c_2 \ge 3$**.

  - **Case A ($c_3 \le 2$):** Then $4 + e + \Omega_B \le c_1 + c_2 \le 2 C(e) \le 4 + e$, forcing $\Omega_B = 0$ (so $q_{12} = 0$) and $c_1 + c_2 = 4 + e$. By ($\ddagger\ddagger$) with $C_1, C_2 \ge 2$,
    $$L_1 + L_2 \ge 2\Delta^* + 2(c_1 + c_2 - 6) = 2\Delta^* + 2e - 4 > \Delta^* + e - 2 \quad (\text{since } \Delta^* \ge 2, e \ge 2),$$
    contradiction!

  - **Case B ($c_1 \ge c_2 \ge c_3 \ge 3$):** Using $L_i \ge \Delta^* + (c_i - 3)C_i$ ($\ddagger\ddagger$) and $C_i \ge 2$:
    - *$e = 2$:* $c_i \le 3 \implies (3,3,3)$, $\Omega_B \le 1$, so some pair $(i, j)$ has $q_{ij} = 0$, giving $L_i + L_j \ge 2\Delta^* > \Delta^*$.
    - *$e = 3$:* $c_i \le 3 \implies (3,3,3)$, $\Omega_B = 0$, giving $L_1 + L_2 + L_3 \ge 3\Delta^* > \Delta^* + 1$.
    - *$e = 4$:* $c_i \le 4$, $\Omega_B \le 2$. If $(4,3,3)$ ($\Omega_B = 0$) or $(4,4,3)$ ($\Omega_B \le 1$), some disjoint pair $(i, j)$ has $c_i + c_j \ge 7$, giving $L_i + L_j \ge 2\Delta^* + 2 > \Delta^* + 2$. If $(4,4,4)$ ($\Omega_B \le 2$), $L_i \ge \Delta^* + C_i \le \Delta^* + 2$ forces $C_1 = C_2 = C_3 = 2$, and $q_{12} + q_{13} + q_{23} \le 3$, so triple IE gives $3(\Delta^* + 2) - 3 \cdot 2 = 3\Delta^* > \Delta^* + 2$.
    - *$e = 5$:* $c_i \le 4$, $\Omega_B \le 1$, and $(c_1, c_2, c_3) \in \{(4,4,3), (4,4,4)\}$. Either way some disjoint pair $(i, j)$ has $c_i = c_j = 4$, giving $L_i + L_j \ge 2\Delta^* + 4 > \Delta^* + 3$.
    - *$e = 9$:* $(5,5,5)$, $\Omega_B = 0$: $L_1 + L_2 + L_3 \ge 3\Delta^* + 12 > \Delta^* + 7$.
    - *$e = 8$:* $\Omega_B \le 1$, $(5,5,4)$ ($\Omega_B = 0$) or $(5,5,5)$ ($\Omega_B \le 1$); some disjoint pair has $c_i = c_j = 5$, giving $L_i + L_j \ge 2\Delta^* + 8 > \Delta^* + 6$.
    - *$e = 7$:* $\Omega_B \le 2$. For $(5,4,4)$ or $(5,5,3)$ ($\Omega_B = 0$) or $(5,5,4)$ ($\Omega_B \le 1$), some disjoint pair has $c_i + c_j \ge 9$, giving $L_i + L_j \ge 2\Delta^* + 6 > \Delta^* + 5$. For $(5,5,5)$ ($\Omega_B \le 2$), $2C_i \le 5 \implies C_1 = C_2 = C_3 = 2$ and $\sum q_{ij} \le 3$, so triple IE gives $3(\Delta^* + 4) - 6 = 3\Delta^* + 6 > \Delta^* + 5$.
    - *$e = 6$:* $\Omega_B \le 3$, $|T(x)| \le \Delta^* + 4$, and every $c_i = 5$ forces $2C_i \le 4 \implies C_i = 2$.
      - $(5,5,5)$ ($\Omega_B \le 3$): $C_1 = C_2 = C_3 = 2$, $\sum q_{ij} \le 4$, triple IE gives $3(\Delta^* + 4) - 8 = 3\Delta^* + 4 > \Delta^* + 4$.
      - $(5,5,4)$ ($\Omega_B \le 2$): $C_1 = C_2 = 2$ (so all $\min(C_i, C_j) = 2$), $\sum q_{ij} \le 3$, triple IE gives $(2\Delta^* + 8 + \Delta^* + 2) - 6 = 3\Delta^* + 4 > \Delta^* + 4$.
      - $(5,5,3)$ ($\Omega_B \le 1$): $C_1 = C_2 = 2$, $q_{12} \le 1$, so $L_1 + L_2 - 2q_{12} \ge 2\Delta^* + 6 > \Delta^* + 4$.
      - $(5,4,4)$ ($\Omega_B \le 1$): either $q_{12} = 0$ or $q_{13} = 0$, giving $L_1 + L_j \ge 2\Delta^* + 6 > \Delta^* + 4$.
      - $(5,4,3)$ or $(4,4,4)$ ($\Omega_B = 0$): $L_1 + L_2 + L_3 \ge 3\Delta^* + 6 > \Delta^* + 4$.

  Every $e \ge 1$ yields a contradiction! Therefore **$e = \epsilon(x) = 0$** ($x \in M$). By Lemma 2.2, $c_{y_i}(x) \le 2$ for $i = 1, 2, 3$. By ($\dagger'$),
  $$6 \ge c_{y_1}(x) + c_{y_2}(x) + c_{y_3}(x) \ge 7 - \mathbf{1}[v \in S_A(x; v)],$$
  which forces $\mathbf{1}[v \in S_A(x; v)] = 1$ (so $v \in S_A(x; v)$) and $c_{y_1}(x) = c_{y_2}(x) = c_{y_3}(x) = 2$. $\blacksquare$

#### Final 4-Line Contradiction (Completing Theorem 2)
Pick any $v \in M$. By Lemma 2.2, $c_x(v) \le 2$ for every $x \in N^+(v)$. Since $\sum_{x \in N^+(v)} c_x(v) \ge |S(v)| = d^+(v) + \Delta^* \ge d^+(v) + 2$, there exists $x \in N^+(v)$ with $c_x(v) = 2$. By Lemma 2.5 applied to $(v, x)$, we have $x \in M$, $B_x(v) = \{y_1, y_2, y_3\}$ with $c_{y_1}(x) = 2$, and $v \in S_A(x; v)$ (so $N^-(v) \subseteq A_x(v)$, hence **$y_1 \not\to v$**). Applying Lemma 2.5 to $(x, y_1)$ gives $x \in S_A(y_1; x) \subseteq S(y_1)$, so $v \in N^-(x) \subseteq N^+(y_1)$, i.e., **$y_1 \to v$** — contradiction! $\blacksquare$

---

## Section 3: Exact Boundaries — $\Delta^+(D) = 6$ and Oriented $\Delta^-(D) \le 4$

### Theorem 3A (Sharpness of Theorem U+ at $\Delta^+(D) = 6$)
In the same-layer partner blowup `SL-C_k[I_r] + qp` ($k \ge 3$, $n = kr(1 + q)$, oriented, strongly connected, sink-free, $\Delta^+(D) = r + q$), every hub $u$ has $d^+(u) = r + q$, $|S(u)| = rq$, $T(u) = \emptyset$, and $\Delta(u) - |T(u)| = rq - r - q = (r - 1)(q - 1) - 1$; every partner $p \in L_x$ has $d^+(p) = r - 1$, $|S(p)| = (r - 1)q$, $|T(p)| = 1$, and $\Delta(p) - |T(p)| = (r - 1)(q - 1) - 1$.
- At $\Delta^+ = 5$: $(r, q) \in \{(3, 2), (2, 3)\}$ gives $\Delta(v) - |T(v)| = +1$ (closed by Theorem U+!).
- At $\Delta^+ = 6$:
  - `SL-C_3[I_2]+4p` ($n = 30$, oriented SC sink-free, $\Delta^+ = 6$): $\min_{v \in W}(\Delta(v) - |T(v)|) = \Delta^*_W = +2$.
  - `SL-C_3[I_3]+3p` ($n = 36$, oriented SC sink-free, $\Delta^+ = 6$): $\min_{v \in W}(\Delta(v) - |T(v)|) = \Delta^*_W = +3$.
Thus $\Delta^+(D) \le 5$ is the **exact sharp threshold** for Theorem U+.

### Theorem 3B (Oriented $\Delta^-(D) \le 4$ — Sink-Bearing Refutation & Sink-Free Frontier)
1. **Sink-bearing oriented $\Delta^-(D) \le 4$ (even with all sinks $d^-(z) = 1$) sharply refutes Theorem U+:**
   - `C_3[I_2]+2p+2sinks` ($n = 30$, oriented, $\Delta^- = 4$, 12 sinks all with $d^-(z) = 1$): every hub $u$ has $d^+(u) = 6$, $|S(u)| = 8$, $T(u) = \emptyset$; every partner $p$ has $d^+(p) = 1$, $|S(p)| = 4$, $|T(p)| = 1$; thus $\min_{v \in W}(\Delta(v) - |T(v)|) = \Delta^*_W = +2$.
   - `P_7 + 6sinks` ($n = 49$, oriented, $\Delta^- = 3 \le 4$, 42 sinks all with $d^-(z) = 1$): every $u \in V(P_7)$ has $d^+(u) = 9$, $|S(u)| = 18$, $T(u) = \emptyset$, so $\min_{v \in W}(\Delta(v) - |T(v)|) = +9$ (and Lane 116 showed it simultaneously refutes all IS peeling and all arc peeling).
   - Because applying Theorem U+ to a sink-free $\Delta^-(D) \le 4$ digraph can create sinks in $H^*$, Theorem U+ alone cannot close oriented $\Delta^-(D) \le 4$ inductively without a separate sink-elimination mechanism.
2. **Oriented sink-free $\Delta^-(D) \le 4$:**
   - *Finite SA evidence:* Across 750,000+ aggressive seeded SA steps (`probe_d5_invariants.cpp`, `probe_din4_invariants.cpp`, `probe_din4_weighted.cpp`), **0 violations** of $\Delta^*_W \le 0$ and **0 violations** of $\min_{v \in V}(\Delta(v) - |T(v)|) \le 0$ (`SL-C_3[I_2]+2p`, $n = 18$, is tight at $0$).
   - *Global necessary conditions under Theorem U+ failure ($\Delta(v) - |T(v)| \ge 2$ everywhere):* Letting $n_k := |\{v : d^-(v) = k\}|$ ($k = 1,2,3,4$), double counting $\sum_{v \in V}(|S(v)| - d^+(v)) = \sum_{s \in V}(|\{v : s \in S(v)\}| - d^-(s)) \le 3n_1 + 2n_2 + n_3$ yields $\sum_{v \in V} |T(v)| \le n_1 - n_3 - 2n_4$. Moreover, for every $s \in V_1$ with $d^+(s) = 1$ ($N^+(s) = \{y\}$), if $T(s) = \emptyset$ then orientation forbids $S(s) \to y$ and sink-freeness forces $S(s) \to s$, contradicting $d^-(s) = 1 < 3 \le |S(s)|$; hence $|T(s)| \ge 1$ for all $s \in V_1^{(1)}$, forcing $|V_1^{(\ge 2)}| \ge n_3 + 2n_4$.

---

## Section 4: Computational Verification Receipts

- `verify_all.py`: Passes all 3 exact integer verification suites with exit code `0` (all tight $\Delta^+(D) \le 5$ blowups, 500 random $\Delta^+(D) \le 5$ digraphs with digons & sinks, exhaustive verification of Lemmas 2.1–2.4 with 0 survivors, and all $\Delta^+ = 6$ / $\Delta^- \le 4$ boundary witnesses).
- `stress_delta5_solver.cpp`: Constructive Theorem U+ solver passed **20,010 / 20,010** $\Delta^+(D) \le 5$ digraphs (arbitrary digons & sinks, even & odd order, 34,994 recursive calls, 30,252 $T(v) \neq \emptyset$ steps, 29,130 isolated-source prunings, 0 failures).
- `probe_theoremU_sa.cpp`, `probe_seeded_delta5_din4.cpp`, `probe_d5_invariants.cpp`: **1,530,000+ SA steps** on $\Delta^+(D) \le 5$ (0 violations of $\min_{v \in W}(\Delta(v) - |T(v)|) \le +1$) and **750,000+ SA steps** on oriented sink-free $\Delta^-(D) \le 4$ (0 violations of $\Delta^*_W \le 0$).
