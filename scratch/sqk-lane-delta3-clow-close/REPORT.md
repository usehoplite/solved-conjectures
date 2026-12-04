# Lane 100 Report — Complete Sink-Free $\Delta^+(D) \le 3$ Clow Conjecture 5.1 Closure, Unconditional `Sim(D')` for Semicomplete / Quasi-Transitive / $\Delta^- \le 1$, and $\Delta^-(D) \le 3$ Global Sink-Count Threshold

All artifacts live under `scratch/sqk-lane-delta3-clow-close/` (zero tracked repository files modified). Every theorem, identity, and witness is verified with exact integer and `Fraction` arithmetic in `verify_all.py` (6 suites, exit code 0).

---

## Executive Summary

### Proved Theorems (Unconditional, Digons Allowed Unless Stated)

1. **Theorem 1 (Complete Closure of Clow's Conjecture 5.1 for ALL Sink-Free $\Delta^+(D) \le 3$ Digraphs, Digons Allowed):**
   Every finite loopless source-free and sink-free digraph $D$ with $\Delta^+(D) \le 3$ (digons allowed) contains a vertex $v \in V(D)$ satisfying Clow's $t = 1$ criterion ($|E(v)| \ge |S(v)| + 1$ if $v \notin N^+(S(v))$, and $|E(v)| \ge |S(v)| - 1$ if $v \in N^+(S(v))$).
   - **Key breakthrough:** A **10-line unified $\Delta^* \ge 1$ proof** (zero case splits on $\Delta^* = 1, 2, 3$, digons allowed!) via a second application of the Full-Fan-In Drop Lemma at $(x_1, y_1)$, combined with a complete **$\Delta^* = 0$ closure (digons allowed)** via Claim A ($k_x = 1$ for all $x \in N^+(v^*)$).
   - **Scope note on $b_{\max} = 1$:** The exact same 10-line proof also closes **$\Delta^* \ge 1$** for $b_{\max} = 1, a(v) \ge 2$ with arbitrary sinks and digons. At $\Delta^* = 0$ with $b_{\max} = 1$, we exhibit an explicit 12-vertex witness showing that `argmin_{v \in W} (|S(v)| - d^+(v))` can contain a failing vertex $v^*$ when $S(v^*) \subseteq Z$ (while other vertices in $W$ still pass $t = 1$).

2. **Theorem 2 (Unconditional `Sim(D')` for All Semicomplete Digraphs, Digons Allowed):**
   Every finite loopless source-free semicomplete digraph $D'$ ($n \ge 2$, digons allowed) satisfies `Sim(D')` via any optimal strategy $p \in \Delta(V(D'))$ of the skew-symmetric game $M$ ($M_{u,v} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$): every $u \in \mathrm{supp}(p)$ is a king ($\{u\} \in \mathcal{Q}(D')$), $\mathbb{E}_p[|Q|] = 1 \le n/2$, and $p(N^-[v]) \ge 1/2$ for all $v \in V(D')$. By Lane 95 Theorem 1.3, this yields **Arbitrary-Sink Integral SQK** for every digraph whose sink-free core $D - Z$ is semicomplete.

3. **Theorem 3 (Unconditional `Sim(D')` for All Quasi-Transitive Digraphs, Digons Allowed):**
   Every finite loopless source-free quasi-transitive digraph $D'$ (digons allowed) satisfies `Sim(D')` via recursive Bang–Jensen–Huang substitution decomposition (handling universal digon vertices separately via $\frac{1}{2}\lambda_{W_j} + \frac{1}{2}\lambda_{W_{i_0}}$, and all other strong semicomplete quotients via $p_i \le 1/2$ and $p(N^-_S(j)) + \frac{1}{2} p_j \ge 1/2$). Consequently, **Arbitrary-Sink Integral SQK** holds whenever $D - Z$ is quasi-transitive.

4. **Theorem 4 (Unconditional 2-Disjoint-QK $N^+$-Cover & `Sim(D')` for $\Delta^-(D') \le 1$, Digons Allowed):**
   Every finite loopless source-free digraph $D'$ with $\Delta^-(D') \le 1$ admits two disjoint quasi-kernels $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V(D')$ (and hence `Sim(D')` with $\lambda = \frac{1}{2}\mathbf{1}_{Q_1} + \frac{1}{2}\mathbf{1}_{Q_2}$ and Arbitrary-Sink Integral SQK).

5. **Theorem 5 (Global Sink-Count Threshold & $b_{\max} \le 1, Z_1(V_3) = \emptyset$ Closure for $\Delta^-(D) \le 3$, Digons Allowed):**
   For every source-free $\Delta^-(D) \le 3$ digraph with sink set $Z = Z_1 \sqcup Z_2 \sqcup Z_3$ and sink-free core $D' = D - Z$:
   $$\sum_{r \in W} (|S_D(r)| - d^+_D(r) - 1) \le 2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| - |W|.$$
   Consequently, no minimum-order source-free Integral SQK counterexample in $\Delta^-(D) \le 3$ can have:
   - $2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| < |W|$ (in particular, **$|Z| = 1$ is completely impossible** for all $|W|$), OR
   - $b_{\max}(D) \le 1$ with $Z_1(V_3) = \emptyset$ (strictly generalizing Lane 97 Theorem 2.1 in 5 lines to include all $d^-(z) = 1$ sinks with parent in $V_1(D') \cup V_2(D')$).
   We also construct an explicit **18-vertex sharp $b_{\max} = 2$ obstruction** ($C_3[\overline{K_3}]$ + 1 sink per pair in each layer: $\Delta^-(D) = 3$, $d^-(z) = 2$, $b_{\max} = 2$) where $|S_D(r)| = 6 > 5 = d^+_D(r)$ for **every** $r \in W$ (refuting any positive-weight $|S_D(r)| \le d^+_D(r)$ sum at $b_{\max} = 2$), while Theorem 3 closes $C_3[\overline{K_3}]$ with arbitrary sinks immediately.

### Finite Search Evidence (Distinguished from Proved Theorems)

- **2-OKP 2-Disjoint-QK $N^+$-Cover:** Across **16,691** random source-free 2-OKP digraphs ($n = 5 \dots 10$, 2-acyclic & 2-bipartite, oriented & digons) and **516,000** targeted SA evaluations ($n = 6 \dots 11$, 2-acyclic & 2-bipartite, oriented & digons), we observed **0 failures** of 2-disjoint-QK $N^+$-cover (minimum number of covering disjoint pairs $\ge 1$). We also verified that a fixed non-minimal 2-OKP construction $Q_1 = (K_1 \setminus N^+(K_2)) \cup K_2$ can fail to have a disjoint covering partner ($n = 6$ witness where $Q_1 = \{0, 1, 4\}$ is a non-minimal out-kernel, while its minimal subset $\{0, 1\}$ pairs with $\{3, 4\}$). Proving `Sim(D')` for all 2-OKP digraphs would imply Integral SQK for all 4-colorable digraphs and remains open.
- **$b_{\max} = 1, \Delta^+(D) \le 3, a(v) \ge 2$:** 720,000 SA evaluations ($n_w = 6, 8, 10$, oriented & digons) found **0 failures** of Clow's $t = 1$ criterion.

---

## Part 1 — Target 1: Complete Proof of Clow's Conjecture 5.1 for All Sink-Free $\Delta^+(D) \le 3$ Digraphs (Digons Allowed)

### Notation
For a finite loopless source-free digraph $D = (V, A)$ and $v \in V$:
- $S(v) := \{s \in V \setminus N^+[v] : N^-(s) \subseteq N^+(v)\}$ (independent, since $s_1 \to s_2$ in $S(v)$ would give $s_1 \in N^-(s_2) \subseteq N^+(v)$, contradiction).
- $T(v) := N^+(S(v)) \setminus (N^+[v] \cup S(v))$, and $E(v) := N^+(v) \cup (N^+(S(v)) \setminus \{v\}) = N^+(v) \sqcup T(v)$, so $|E(v)| = d^+(v) + |T(v)|$.
- $\Delta(v) := |S(v)| - d^+(v)$, and $\Delta^* := \min_{v \in V} \Delta(v)$.
- Clow's $t = 1$ criterion holds at $v$ iff $|U(v)| \ge 2|K_0(v)|$, where $U(v) = N^+[v] \cup N^+[S(v)]$ has size $1 + |S(v)| + d^+(v) + |T(v)|$ and $K_0(v) = S(v)$ (if $v \in N^+(S(v))$) or $K_0(v) = \{v\} \cup S(v)$ (if $v \notin N^+(S(v))$). Equivalently, $v$ **fails** $t = 1$ iff:
  - $|T(v)| \le \Delta(v)$ when $v \notin N^+(S(v))$,
  - $|T(v)| \le \Delta(v) - 2$ when $v \in N^+(S(v))$.
  In particular, whenever $v$ fails $t = 1$:
  $$|T(v)| + \mathbf{1}_{v \in N^+(S(v))} \le \Delta(v). \tag{$\star$}$$
  (Note: $(\star)$ also holds under the stricter threshold $|E(v)| \ge |S(v)|$ when $v \in N^+(S(v))$.)

### Lemma 1.1 (Full-Fan-In Drop Lemma, Digons Allowed — Lane 97 / Self-Contained Proof)
*Let $D$ be a finite loopless source-free and sink-free digraph with $2 \le d^+(v) \le 3$ for all $v \in V$. If $v \in V$ fails $t = 1$ and $x \in N^+(v)$ satisfies $N^+(x) \subseteq S(v)$, then $\Delta(x) \le \Delta(v) - 2$.*

**Proof.** Every $w \in S(x)$ satisfies $\emptyset \neq N^-(w) \subseteq N^+(x) \subseteq S(v)$, so $w \in N^+(S(v)) \subseteq \{v\} \cup N^+(v) \cup T(v)$. No $w \in N^+(v)$ can belong to $S(x)$, because $v \in N^-(w) \subseteq S(v)$ is impossible ($v \notin S(v)$). Also $v \in S(x)$ requires $v \in N^+(S(v))$. Hence $S(x) \subseteq T(v) \cup (\{v\} \text{ if } v \in N^+(S(v)))$, so $|S(x)| \le |T(v)| + \mathbf{1}_{v \in N^+(S(v))} \le \Delta(v)$ by $(\star)$. Since $d^+(x) \ge 2$, $\Delta(x) = |S(x)| - d^+(x) \le \Delta(v) - 2$. $\blacksquare$

### Theorem 1 (Clow's Conjecture 5.1 for All Sink-Free $\Delta^+(D) \le 3$ Digraphs, Digons Allowed)
*Every finite loopless source-free and sink-free digraph $D$ with $\Delta^+(D) \le 3$ (digons allowed) contains a vertex $v \in V(D)$ satisfying Clow's $t = 1$ criterion.*

**Proof.** If $\delta^+(D) = 1$, Lane 95 Theorem 2.1 yields a vertex satisfying strict Conjecture 5.1 (digons allowed). Assume henceforth that $2 \le d^+(v) \le 3$ for all $v \in V$, and suppose for contradiction that **no** vertex of $D$ satisfies Clow's $t = 1$ criterion. Let $\Delta^* := \min_{v \in V} \Delta(v)$ and pick $v^* \in \arg\min_{v \in V} \Delta(v)$.

**Case 1: $\Delta^* \le -1$.**
Then $|T(v^*)| \ge 0 \ge \Delta^* + 1$, so $|E(v^*)| = d^+(v^*) + |T(v^*)| \ge |S(v^*)| + 1$, contradicting that $v^*$ fails $t = 1$.

**Case 2: $\Delta^* \ge 1$ (Unified Proof, Digons Allowed).**
By Lemma 1.1, no $x \in N^+(v^*)$ satisfies $N^+(x) \subseteq S(v^*)$, so $k_x := |N^+(x) \cap S(v^*)| \le d^+(x) - 1 \le 2$ for every $x \in N^+(v^*)$. Since every $s \in S(v^*)$ has $\emptyset \neq N^-(s) \subseteq N^+(v^*)$,
$$\sum_{x \in N^+(v^*)} k_x \ge |S(v^*)| = d^+(v^*) + \Delta^* \ge d^+(v^*) + 1.$$
By pigeonhole, some $x_1 \in N^+(v^*)$ has $k_{x_1} \ge 2$. Since $k_{x_1} \le d^+(x_1) - 1 \le 2$, we must have $k_{x_1} = 2$ and $d^+(x_1) = 3$. Write $N^+(x_1) = \{s_1, s_2, y_1\}$ with $s_1, s_2 \in S(v^*)$ and $y_1 \notin S(v^*)$.

Partition $S(x_1) = S_0(x_1) \sqcup S_1(x_1)$, where
$$S_0(x_1) := \{w \in S(x_1) : N^-(w) \subseteq \{s_1, s_2\}\}, \qquad S_1(x_1) := \{w \in S(x_1) : y_1 \in N^-(w)\}.$$
For any $w \in S_0(x_1)$, we have $\emptyset \neq N^-(w) \subseteq S(v^*)$, so just as in Lemma 1.1, $w \notin N^+(v^*)$ and $w \in T(v^*) \cup (\{v^*\} \text{ if } v^* \in N^+(S(v^*)))$. By $(\star)$, $|S_0(x_1)| \le \Delta^*$. Meanwhile $S_1(x_1) \subseteq N^+(y_1)$, so $|S_1(x_1)| \le d^+(y_1) \le 3$.

By minimality of $\Delta^*$,
$$3 + \Delta^* \le d^+(x_1) + \Delta(x_1) = |S(x_1)| = |S_0(x_1)| + |S_1(x_1)| \le \Delta^* + d^+(y_1) \le \Delta^* + 3.$$
Equality holds throughout: $|S_1(x_1)| = d^+(y_1) = 3$ (hence $N^+(y_1) = S_1(x_1) \subseteq S(x_1)$) and $\Delta(x_1) = \Delta^*$. Applying Lemma 1.1 to the minimizer $x_1$ and its out-neighbor $y_1 \in N^+(x_1)$ gives $\Delta(y_1) \le \Delta(x_1) - 2 = \Delta^* - 2 < \Delta^*$, contradiction!

**Case 3: $\Delta^* = 0$ (Digons Allowed).**
Since $v^*$ fails $t = 1$ and $\Delta(v^*) = 0$, we must have $v^* \notin N^+(S(v^*))$ (otherwise $|T(v^*)| \le 0 - 2 = -2$, impossible) and $T(v^*) = \emptyset$. Thus every $s \in S(v^*)$ satisfies $N^+(s) \subseteq N^+(v^*)$.

*Claim A:* At any minimizer $v$ with $\Delta(v) = 0$, every $x \in N^+(v)$ satisfies $k_x(v) := |N^+(x) \cap S(v)| = 1$, and the sets $N^+(x) \cap S(v)$ are pairwise disjoint (so every $s \in S(v)$ has $d^-(s) = 1$).

*Proof of Claim A.* By Lemma 1.1, $k_x(v) \le d^+(x) - 1 \le 2$. If some $x \in N^+(v)$ has $k_x(v) = 2$, then $d^+(x) = 3$ and $N^+(x) = \{s_1, s_2, y\}$ with $s_1, s_2 \in S(v), y \notin S(v)$. Since $v \notin N^+(S(v))$ and $T(v) = \emptyset$, we have $S_0(x) = \emptyset$, so $|S(x)| = |S_1(x)| \le d^+(y) \le 3$. Minimality of $\Delta^* = 0$ forces $|S(x)| = d^+(y) = 3$, hence $N^+(y) = S(x)$ and $\Delta(x) = 0$. Lemma 1.1 at $(x, y)$ then gives $\Delta(y) \le -2 < 0$, contradiction. Thus $k_x(v) \le 1$ for all $x \in N^+(v)$. Since $\sum_{x \in N^+(v)} k_x(v) \ge |S(v)| = d^+(v)$, equality $k_x(v) = 1$ holds for all $x \in N^+(v)$ with pairwise disjoint singletons. $\triangle$

For every $s \in S(v^*)$, since $N^+(s) \subseteq N^+(v^*)$, any $w \in S(s)$ has $\emptyset \neq N^-(w) \subseteq N^+(s) \subseteq N^+(v^*)$. No $x \in N^+(v^*)$ can belong to $S(s)$ (as $v^* \in N^-(x)$ and $v^* \notin N^+(s)$). Hence $S(s) \subseteq \{v^*\} \cup (S(v^*) \setminus \{s\})$.

- **Subcase 3a: $d^+(v^*) = 2$.** Write $N^+(v^*) = \{x_1, x_2\}$ and $S(v^*) = \{s_1, s_2\}$ with $N^-(s_1) = \{x_1\}, N^-(s_2) = \{x_2\}$ (Claim A). Since $d^+(s_i) \ge 2$ and $N^+(s_i) \subseteq \{x_1, x_2\}$, we have $N^+(s_1) = N^+(s_2) = \{x_1, x_2\}$. Minimality of $\Delta^* = 0$ gives $|S(s_1)| \ge 2$, forcing $S(s_1) = \{v^*, s_2\}$ and hence $N^-(v^*) \subseteq \{x_1, x_2\}$. Since $D$ is source-free, pick $x_j \in N^-(v^*)$ (say $x_1 \to v^*$). Then $S(s_2) = \{v^*, s_1\}$ ($\Delta(s_2) = 0$), and $x_1 \in N^+(s_2)$ sends arcs to both $v^*$ and $s_1$ in $S(s_2)$, so $k_{x_1}(s_2) \ge 2$, contradicting Claim A at the minimizer $s_2$.

- **Subcase 3b: $d^+(v^*) = 3$ and $v^* \notin S(s)$ for all $s \in S(v^*)$.** Write $N^+(v^*) = \{x_1, x_2, x_3\}$ and $S(v^*) = \{s_1, s_2, s_3\}$ with $N^-(s_i) = \{x_i\}$ (Claim A). Then for each $i$, $S(s_i) \subseteq S(v^*) \setminus \{s_i\}$ has size $\le 2$, while $|S(s_i)| \ge d^+(s_i) \ge 2$. Hence $d^+(s_i) = 2$, $\Delta(s_i) = 0$, and $S(s_i) = S(v^*) \setminus \{s_i\}$ for all $i \in \{1, 2, 3\}$. Since $N^-(s_j) = \{x_j\}$, this forces $N^+(s_i) = \{x_j : j \neq i\}$ for all $i$. Then $s_2 \in S(s_1)$ has $x_1 \in N^+(s_2) \setminus (N^+[s_1] \cup S(s_1)) = T(s_1)$, so $|T(s_1)| \ge 1 = \Delta(s_1) + 1$ and $s_1$ passes strict Conjecture 5.1, contradiction.

- **Subcase 3c: $d^+(v^*) = 3$ and $v^* \in S(s)$ for some $s \in S(v^*)$.** Then $\emptyset \neq N^-(v^*) \subseteq N^+(s) \subseteq \{x_1, x_2, x_3\}$. Pick $x_1 \in N^-(v^*)$; by Claim A, $N^+(x_1) \cap \{v^*, s_1, s_2, s_3\} = \{v^*, s_1\}$. Let $S_0(x_1) := \{w \in S(x_1) : N^-(w) \subseteq \{v^*, s_1\}\} \subseteq \{x_2, x_3\}$. Since $s_2$ has $d^+(s_2) \ge 2$ and $N^+(s_2) \subseteq \{x_1, x_2, x_3\}$, $s_2$ sends an arc to at least one of $x_2, x_3$, so $|S_0(x_1)| \le 1$.
  - If $d^+(x_1) = 2$: $S(x_1) = S_0(x_1)$ has size $\le 1$, so $\Delta(x_1) \le -1 < 0$, contradiction.
  - If $d^+(x_1) = 3$: write $N^+(x_1) = \{v^*, s_1, y\}$ ($y \notin \{v^*, s_1, s_2, s_3\}$) and $S_1(x_1) = S(x_1) \setminus S_0(x_1) \subseteq N^+(y)$ (size $\le 3$).
    - If $|S(x_1)| \le 2$: $\Delta(x_1) \le -1 < 0$, contradiction.
    - If $|S_0(x_1)| = 0, |S_1(x_1)| = 3$: then $\Delta(x_1) = 0$ and $N^+(y) = S(x_1)$, contradicting Lemma 1.1 at $(x_1, y)$.
    - If $|S_0(x_1)| = 1$ (say $S_0(x_1) = \{x_2\}$) and $|S_1(x_1)| = 2$: then $\Delta(x_1) = 0$, so $x_1$ failing $t = 1$ forces $T(x_1) = \emptyset$ and $x_1 \notin N^+(S(x_1))$, hence $N^+(w) \subseteq \{v^*, s_1, y\}$ for all $w \in S_1(x_1)$. Since $x_1 \notin S_1(x_1)$ and $x_2 \in S_0(x_1)$ is disjoint from $S_1(x_1)$, at least one $w \in S_1(x_1)$ satisfies $w \notin \{x_1, x_2, x_3\}$. Because $N^-(v^*) \subseteq \{x_1, x_2, x_3\}$ and $N^-(s_1) = \{x_1\}$, such $w$ cannot point to $v^*$ or $s_1$, forcing $N^+(w) \subseteq \{y\}$ and $d^+(w) \le 1 < 2$, contradiction.
    - If $|S_0(x_1)| = 1$ (say $S_0(x_1) = \{x_2\}$) and $|S_1(x_1)| = 3$: then $\Delta(x_1) = 1$. Since $x_2 \in S(x_1)$ and $x_2 \to s_2$ (Claim A), and $s_2 \notin N^+[x_1] \cup S(x_1)$ (if $s_2 \in S(x_1)$ then $x_2 \in N^-(s_2) \subseteq N^+(x_1)$, impossible since $x_2 \in S(x_1)$), we have $s_2 \in T(x_1)$. Pick $w \in S_1(x_1) \setminus \{x_1, x_2, x_3\}$ (exists since $|S_1(x_1)| = 3$ and $x_1, x_2 \notin S_1(x_1)$). If $w \to x_1$, then $x_1 \in N^+(S(x_1))$ and $|U(x_1)| - 2|K_0(x_1)| = 1 - \Delta(x_1) + |T(x_1)| = |T(x_1)| \ge 1 > 0$, so $x_1$ passes $t = 1$. Otherwise $w \not\to x_1$; since $N^-(v^*) \subseteq \{x_1, x_2, x_3\}$, $N^-(s_1) = \{x_1\}$, $N^-(s_2) = \{x_2\}$, and $S(x_1)$ is independent, $w$ cannot point to $v^*, s_1, s_2$, or $S(x_1)$. Since $d^+(w) \ge 2$, $w$ has an out-neighbor $t' \neq y$ in $T(x_1) \setminus \{s_2\}$. Thus $\{s_2, t'\} \subseteq T(x_1)$, so $|T(x_1)| \ge 2 = \Delta(x_1) + 1$ and $x_1$ passes strict Conjecture 5.1, contradiction! $\blacksquare$

### Remark on $b_{\max} = 1, \Delta^+(D) \le 3$
When $D$ has sinks ($b_{\max} = 1$) and $a(v) \ge 2$ for all $v \in W$, sinks have out-degree $0$ and send no arcs into $S(v)$, so **Lemma 1.1 and Case 2 ($\Delta^* \ge 1$) hold verbatim** for $\Delta^* = \min_{v \in W}(|S(v)| - d^+(v))$. At $\Delta^* = 0$, however, `argmin_{v \in W} \Delta(v)` can contain a failing vertex $v^*$ when $S(v^*) \subseteq Z$ (verified on an explicit 12-vertex witness in `verify_all.py` Suite 1 where $v^* = 11$ has $N^+(11) = \{0, 2\}$, $S(11) = \{6, 8\} \subseteq Z$, $T(11) = \emptyset$, $\mathrm{margin}_{t=1}(11) = -1$, while other vertices in $W$ pass $t = 1$).

---

## Part 2 — Target 2: Unconditional `Sim(D')` Theorems & $\Delta^-(D) \le 3$ Global Sink-Count Threshold

Recall **Lane 95 Theorem 1.3:** If a sink-free source-free digraph $D'$ satisfies **`Sim(D')`** — i.e., admits a probability distribution $\lambda \in \Delta(\mathcal{Q}(D'))$ on quasi-kernels of $D'$ such that
$$\mathbb{E}_\lambda[|Q|] \le \frac{|V(D')|}{2} \qquad \text{and} \qquad \Pr_\lambda[v \in N^+_{D'}[Q]] \ge \frac{1}{2} \quad \forall v \in V(D'),$$
then **every** digraph $D$ obtained from $D'$ by attaching an arbitrary sink set $Z$ (with each $z \in Z$ having $N^-_D(z) \subseteq V(D')$ nonempty) admits a quasi-kernel of size $\le \lfloor |V(D)|/2 \rfloor$.

### Theorem 2 (Unconditional `Sim(D')` for All Semicomplete Digraphs, Digons Allowed)
*Every finite loopless source-free semicomplete digraph $D$ ($n \ge 2$, digons allowed) satisfies `Sim(D)`.*

**Proof.** Define the $n \times n$ skew-symmetric matrix $M$ by $M_{u,v} := \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u} \in \{-1, 0, +1\}$ (so $M_{u,v} = 0$ on digons and the diagonal). By von Neumann's Minimax Theorem, the zero-sum game $M$ has value $0$, so there exists $p \in \Delta(V)$ with $(M^T p)_v \ge 0$ for every $v \in V$.

1. **Plain WLQK ($\ge 1/2$):** Since $D$ is semicomplete, $V = N^-[v] \sqcup (N^+(v) \setminus N^-(v))$. Expanding $(M^T p)_v$:
   $$0 \le (M^T p)_v = p(N^-(v) \setminus N^+(v)) - p(N^+(v) \setminus N^-(v)) = p(N^-[v]) - p_v - p(N^-(v) \cap N^+(v)) - (1 - p(N^-[v])).$$
   Hence $2 p(N^-[v]) \ge 1 + p_v + p(N^-(v) \cap N^+(v)) \ge 1$, i.e., $p(N^-[v]) \ge \frac{1}{2}$ for all $v \in V$.
2. **Every $u \in \mathrm{supp}(p)$ is a king ($\{u\} \in \mathcal{Q}(D)$):** Since $p^T M p = 0$ and $M^T p \ge 0$, complementary slackness gives $(M^T p)_u = 0$ for every $u \in \mathrm{supp}(p)$, so $p(N^-(u) \setminus N^+(u)) = p(N^+(u) \setminus N^-(u))$. Suppose for contradiction that $u \in \mathrm{supp}(p)$ is not a king: there exists $v \in V \setminus N^+[u]$ with $N^+(u) \cap N^-(v) = \emptyset$. Since $D$ is semicomplete, $v \in N^-(u) \setminus N^+(u)$, and every $w \in N^-(v)$ satisfies $w \notin N^+[u]$, so $N^-[v] \subseteq N^-(u) \setminus N^+(u)$. Thus $p(N^-(u) \setminus N^+(u)) \ge p(N^-[v]) \ge \frac{1}{2}$. Because $\{u\}$, $N^-(u) \setminus N^+(u)$, and $N^+(u) \setminus N^-(u)$ are pairwise disjoint,
   $$1 = \sum_{w \in V} p_w \ge p_u + p(N^-(u) \setminus N^+(u)) + p(N^+(u) \setminus N^-(u)) \ge p_u + \frac{1}{2} + \frac{1}{2} = 1 + p_u > 1,$$
   contradiction!
3. **Simultaneous FSQK ($\le 1/2$):** Setting $\lambda(\{u\}) := p_u$ gives a distribution on 1-vertex quasi-kernels with $\mathbb{E}_\lambda[|Q|] = 1 \le \frac{n}{2}$ (as $n \ge 2$) and $\Pr_\lambda[v \in N^+[Q]] = p(N^-[v]) \ge \frac{1}{2}$ for all $v \in V$. $\blacksquare$

### Theorem 3 (Unconditional `Sim(D')` for All Quasi-Transitive Digraphs, Digons Allowed)
*Every finite loopless quasi-transitive digraph $D$ admits a QK distribution $\lambda \in \Delta(\mathcal{Q}(D))$ with $\Pr_\lambda[v \in N^+[Q]] \ge 1/2$ for all $v \in V(D)$; moreover, if $D$ is source-free, $\lambda$ simultaneously satisfies $\mathbb{E}_\lambda[|Q|] \le |V(D)|/2$ (i.e., `Sim(D)` holds).*

**Proof.** By induction on $|V(D)|$, using the Bang–Jensen–Huang (1995) canonical decomposition of quasi-transitive digraphs:
- **Base case $|V(D)| = 1$:** $Q = V(D)$ gives $\Pr[v \in N^+[Q]] = 1 \ge 1/2$ (not source-free).
- **Disconnected:** $D = D_1 \sqcup \dots \sqcup D_r$ ($r \ge 2$). Take the product distribution of $\lambda_{D_i}$ across components; both inequalities add/preserve directly.
- **Connected, non-strong:** $D = T[W_1, \dots, W_k]$ where $T$ is a transitive oriented graph ($k \ge 2$) and each $W_i$ is quasi-transitive. Let $W_1, \dots, W_r$ be the source components of $T$ ($N^-_T(i) = \emptyset$). Take the product distribution $\lambda$ of $\lambda_{W_1}, \dots, \lambda_{W_r}$ ($Q = \bigcup_{i=1}^r Q_i$). Since $T$ is transitive, every $W_j$ ($j > r$) has a direct arc from some $W_i$ ($i \le r$), so $W_j \subseteq N^+(Q)$ with probability $1 \ge 1/2$, while each $v \in W_i$ ($i \le r$) is covered with probability $\ge 1/2$ by induction. If $D$ is source-free, every source component $W_i$ ($i \le r$) is source-free, so $\mathbb{E}_\lambda[|Q|] = \sum_{i=1}^r \mathbb{E}[|Q_i|] \le \sum_{i=1}^r |W_i|/2 \le |V(D)|/2$.
- **Strong ($|V(D)| \ge 2$):** $D = S[W_1, \dots, W_k]$ where $S$ is a strong semicomplete digraph ($k \ge 2$) and each $W_i$ is quasi-transitive. By induction, each $W_i$ admits $\lambda_{W_i} \in \Delta(\mathcal{Q}(W_i))$ with $\Pr_{\lambda_{W_i}}[v \in N^+_{W_i}[Q_i]] \ge 1/2$. Note that for any king $i$ of $S$ and any $Q_i \in \mathcal{Q}(W_i)$, $Q_i$ is a quasi-kernel of $D$ (independent, 2-dominates $W_i$ internally, and 2-dominates all $W_j$ ($j \neq i$) via $i$'s king paths in $S$).
  - *Subcase A:* Some $j \in V(S)$ has $j \to i$ for all $i \neq j$. Since $S$ is strong, pick $i_0 \in N^-_S(j)$ (so $j \leftrightarrow i_0$). Both $j$ and $i_0$ are kings of $S$ ($i_0 \to j \to$ all). Set $\lambda := \frac{1}{2}\lambda_{W_j} + \frac{1}{2}\lambda_{W_{i_0}}$. Then $\mathbb{E}_\lambda[|Q|] \le \frac{1}{2}(|W_j| + |W_{i_0}|) \le |V(D)|/2$; every $v \in W_j$ is in $N^+(Q_{i_0})$ w.p. $1$ (so $\Pr \ge 1/2$), and every $v \in W_i$ ($i \neq j$) is in $N^+(Q_j)$ w.p. $1$ (so $\Pr \ge 1/2$).
  - *Subcase B:* No $j \in V(S)$ beats all other vertices of $S$. Let $p \in \Delta(V(S))$ be a bipartisan optimal strategy of $S$ (Theorem 2). For every $j \in V(S)$, there exists $i \neq j$ with $j \not\to i$ (hence $M_{j,i} = -1$), so $0 \le (M^T p)_i \le -p_j + (1 - p_j) = 1 - 2p_j$, forcing **$p_j \le \frac{1}{2}$ for ALL $j \in V(S)$**! Moreover, for every $j \in \mathrm{supp}(p)$, complementary slackness $(M^T p)_j = 0$ gives $p(N^-_S(j)) + \frac{1}{2} p_j = \frac{1}{2} + \frac{1}{2} p(N^-_S(j) \cap N^+_S(j)) \ge \frac{1}{2}$; and for $j \notin \mathrm{supp}(p)$, $p_j = 0$ so $p(N^-_S(j)) = p(N^-_S[j]) \ge \frac{1}{2}$. Setting $\lambda := \sum_{i \in \mathrm{supp}(p)} p_i \lambda_{W_i}$ yields:
    $$\mathbb{E}_\lambda[|Q|] \le \sum_{i} p_i |W_i| \le \frac{1}{2} \sum_{i} |W_i| = \frac{|V(D)|}{2},$$
    $$\Pr_\lambda[v \in N^+_D[Q]] = p(N^-_S(j)) + p_j \Pr_{\lambda_{W_j}}[v \in N^+_{W_j}[Q_j]] \ge p(N^-_S(j)) + \frac{1}{2} p_j \ge \frac{1}{2} \quad \forall v \in W_j.$$
  This completes the induction. $\blacksquare$

### Theorem 4 (Unconditional 2-Disjoint-QK $N^+$-Cover & `Sim(D')` for $\Delta^-(D') \le 1$)
*Every finite loopless source-free digraph $D'$ with $\Delta^-(D') \le 1$ (digons allowed) admits two disjoint quasi-kernels $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V(D')$, and hence satisfies `Sim(D')`.*

**Proof.** Every vertex has $d^-(v) = 1$, so each connected component is a directed cycle $C_L = (c_0 \to c_1 \to \dots \to c_{L-1} \to c_0)$ ($L \ge 2$) with directed out-trees hanging off cycle vertices. On each cycle, set $Q_1 \cap C_L = \{c_0, c_2, \dots, c_{2\lfloor L/2 \rfloor - 2}\}$ and $Q_2 \cap C_L = \{c_1, c_3, \dots, c_{2\lfloor L/2 \rfloor - 1}\}$. Both are independent, disjoint, 2-dominate $C_L$, and satisfy $N^+[Q_1] \cup N^+[Q_2] \supseteq C_L$; if $L = 2k+1$ is odd, the unique uncovered-by-$Q_1 \cup Q_2$ vertex $c_{2k}$ lies in $N^+(Q_2)$. Extend down each hanging out-tree by BFS from the cycle: for each tree vertex $v$ with unique parent $u$, put $v \in Q_2$ if $u \in Q_1$, put $v \in Q_1$ if $u \in Q_2$, and put $v \in Q_1$ if $u \notin Q_1 \cup Q_2$ (which occurs only at $u = c_{2k} \in N^+(Q_2)$, so $v$ is 2-dominated by $Q_2$ and 1-dominated by $Q_1$). Then $Q_1 \cap Q_2 = \emptyset$, both are quasi-kernels of $D'$, and $N^+[Q_1] \cup N^+[Q_2] = V(D')$. $\blacksquare$

### Theorem 5 ($\Delta^-(D) \le 3$ Global Sink-Count Threshold & $b_{\max} \le 1, Z_1(V_3) = \emptyset$ Closure)
*Let $D$ be a finite loopless source-free digraph with $\Delta^-(D) \le 3$, sink set $Z = Z_1 \sqcup Z_2 \sqcup Z_3$ (partitioned by $d^-_D(z) \in \{1, 2, 3\}$), non-sink set $W = V \setminus Z$, and sink-free core $D' = D - Z$. Partition $Z_1 = Z_1(V_1) \sqcup Z_1(V_2) \sqcup Z_1(V_3)$ by the in-degree of $z$'s unique parent in $D'$. Then:*
$$\sum_{r \in W} (|S_D(r)| - d^+_D(r) - 1) \le 2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| - |W|.$$
*Consequently, no minimum-order source-free Integral SQK counterexample $D$ in $\Delta^-(D) \le 3$ can satisfy:*
1. *$2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| < |W|$ (in particular, $|Z| = 1$ is impossible for all $|W|$); or*
2. *$b_{\max}(D) \le 1$ and $Z_1(V_3) = \emptyset$ (closing all $b_{\max} \le 1$ digraphs where no $d^-(z) = 1$ sink has parent in $V_3(D')$, strictly generalizing Lane 97 Theorem 2.1).*

**Proof.** By Lane 95 Theorem 1.2 and Lane 92 Theorem 1.1 ($\sum_{r \in W}(|S_{D'}(r)| - d^+_{D'}(r)) \le 0$),
$$\sum_{r \in W} (|S_D(r)| - d^+_D(r) - 1) = \sum_{z \in Z} (|R_D(z)| - d^-_D(z)) + \sum_{r \in W} (|S_{D'}(r)| - d^+_{D'}(r)) - |W| \le \sum_{z \in Z} (|R_D(z)| - d^-_D(z)) - |W|.$$
Since $\Delta^-(D) \le 3$:
- $z \in Z_1(V_k)$ has $|R_D(z)| \le k$, so $|R_D(z)| - 1 \le k - 1$ ($\le 0, 1, 2$ for $k = 1, 2, 3$);
- $z \in Z_2$ has $|R_D(z)| \le 3$, so $|R_D(z)| - 2 \le 1$;
- $z \in Z_3$ has $|R_D(z)| \le 3$, so $|R_D(z)| - 3 \le 0$.
Summing gives the claimed upper bound.

For (1): if $2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| < |W|$, then $\sum_{r \in W}(|S_D(r)| - d^+_D(r) - 1) < 0$, so some $r \in W$ has $|S_D(r)| \le d^+_D(r)$, contradicting Lane 95 Theorem 1.1. If $|Z| = 1$: either $z \in Z_1(V_3)$ (forcing $|W| \ge 4 > 2$), or $2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| \le 1 < 2 \le |W|$ (since $D'$ is sink-free and source-free).

For (2): when $b_{\max}(D) \le 1$, we have $|Z_1| + 2|Z_2| + 3|Z_3| = \sum_{u \in W} b(u) \le |W|$. With $Z_1(V_3) = \emptyset$,
$$2|Z_1(V_3)| + |Z_1(V_2)| + |Z_2| - |W| \le |Z_1| + |Z_2| - (|Z_1| + 2|Z_2| + 3|Z_3|) = -|Z_2| - 3|Z_3| \le 0.$$
Equality ($= 0$) forces $|Z_2| = |Z_3| = 0$ and $|Z_1| = |W|$, whence $|V(D)| = |W| + |Z| = 2|W|$ is **even**, contradicting Lane 92 Theorem 1.2 (every minimum-order counterexample in $\Delta^-(D) \le 3$ has odd order). $\blacksquare$

### Sharp $b_{\max} = 2$ Obstruction
On $D' = C_3[\overline{K_3}]$ (9 vertices, 3-regular) with 1 sink attached to each of the $\binom{3}{2} = 3$ pairs in each layer (9 sinks total, $n = 18$, $\Delta^-(D) = 3$, $d^-(z) = 2$, $b_{\max} = 2$), every $r \in W$ has $|S_D(r)| = 6 > 5 = d^+_D(r)$. Thus no positive-weight sum $\sum_{r \in W} w(r)(|S_D(r)| - d^+_D(r)) \le 0$ can hold at $b_{\max} = 2$; nevertheless, $C_3[\overline{K_3}]$ is quasi-transitive, so Theorem 3 closes it with arbitrary sinks immediately (verified in `verify_all.py` Suite 5).

---

## Verification & Artifacts

- `scratch/sqk-lane-delta3-clow-close/verify_all.py`: 6 exact integer / `Fraction` suites, all passing (exit code 0).
- `scratch/sqk-lane-delta3-clow-close/probe_delta01_and_2okp.cpp`, `probe_2okp_and_cores.cpp`, `probe_2okp_q1q2.cpp`, `probe_2okp_and_slack.cpp`, `probe_hard_2okp_and_bmax1.cpp`: C++17 search and diagnostic sources.
- Zero tracked repository files modified.
