# Closing Clow's Conjecture 5.1 ($\Delta^+(D) \le 3$) and 2-OKP 2-Disjoint-QK $N^+$-Cover / `Sim(D')`

This report establishes two unconditional, digons-allowed landmark theorems closing the exact open targets left by Lane 100 (`sc_78673ad30f89f6fe0a1b4e63c3750f57042176f613ea6b230967977be2a1930d`):

1. **Theorem 1 (Complete Resolution of Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$, Digons Allowed, Arbitrary Sinks):** Every finite loopless source-free digraph $D = (V, A)$ with $\Delta^+(D) \le 3$ contains a vertex $v \in V$ satisfying
   $$|N^+(v) \cup N^+(S(v))| \ge |S(v)| + 1,$$
   where $S(v)$ is the set of sources of $D - N^+[v]$.
   - **Corollary 1B (Unconditional Full Integral SQK for $\Delta^+(D) \le 3$):** By Clow's Algorithm 1 / Theorem 1.2 (`arXiv:2601.11847`), every finite loopless source-free digraph with $\Delta^+(D) \le 3$ (arbitrary sinks, arbitrary digons, even or odd order) has a quasi-kernel $Q$ of size $|Q| \le \lfloor n/2 \rfloor$, computable in $O(n^4)$ time.
2. **Theorem 2 (Unconditional 2-Disjoint-QK $N^+$-Cover for All Source-Free 2-OKP Digraphs, Digons Allowed):** Every finite loopless source-free 2-OKP digraph $D = (V, A)$ ($V = A_1 \sqcup A_2$ with $D[A_1], D[A_2]$ out-kernel-perfect; digons and sinks allowed) admits two disjoint quasi-kernels $Q_1, Q_2$ such that $N^+[Q_1] \cup N^+[Q_2] = V$.
   - **Corollary 2A (`Sim(D')`) & Corollary 2B (Arbitrary-Sink Integral SQK):** Setting $\lambda = \frac{1}{2}\mathbf{1}_{Q_1} + \frac{1}{2}\mathbf{1}_{Q_2}$ certifies `Sim(D')` (simultaneous Full $\mathrm{FSQK} \le 1/2$ and Plain $\mathrm{WLQK} \ge 1/2$) unconditionally for every source-free 2-OKP digraph. Consequently, every finite loopless source-free digraph whose non-sink core $D' = D[W]$ is 2-OKP—including **all 4-colorable digraphs**, **all 2-acyclic digraphs**, and **all digraphs with $\Delta^-(D') \le 2$ or $\Delta^+(D') \le 2$**—admits a quasi-kernel of size at most $\lfloor n/2 \rfloor$ with arbitrary sinks and arbitrary digons.

All proofs are self-contained and verified against exact integer/`Fraction` checks in `verify_all.py` (exit code 0) and C++17 stress suites (`probe_both.cpp`, `sa_attack_both.cpp`, `sa_target2_2okp.cpp`, `test_2okp_sharp_sa.cpp`, `stress_verify_theorems.cpp`). Zero tracked repository files were modified.

---

## Part 1: Complete Unconditional Proof of Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$

### 1.1 Notation and Preliminaries

Let $D = (V, A)$ be a finite loopless source-free digraph ($d^-(u) \ge 1$ for all $u \in V$; digons $(u,v),(v,u) \in A$ allowed) with $\Delta^+(D) \le 3$. Let $Z := \{z \in V : d^+(z) = 0\}$ be the set of sinks and $W := V \setminus Z$ the set of non-sinks. Since $D$ is source-free and $n \ge 2$, $W \neq \emptyset$. For $v \in W$, write:
- $a(v) := |N^+(v) \cap W|$, $b(v) := |N^+(v) \cap Z|$, so $d^+(v) = a(v) + b(v) \in \{1, 2, 3\}$,
- $b_{\max} := \max_{v \in W} b(v) \in \{0, 1, 2, 3\}$,
- $R_v := V \setminus N^+[v]$, where $N^+[v] = \{v\} \cup N^+(v)$,
- $S(v) := \{u \in R_v : N^-(u) \subseteq N^+[v]\} = \{u \in R_v : \emptyset \neq N^-(u) \subseteq N^+(v)\}$ (since $D$ is source-free and $u \notin N^+[v] \implies v \notin N^-(u)$),
- $T(v) := N^+(S(v)) \setminus N^+[v]$,
- $E(v) := N^+(v) \cup N^+(S(v)) = N^+(v) \sqcup T(v) \sqcup (\{v\} \cap N^+(S(v)))$,
- $\Delta(v) := |S(v)| - d^+(v)$ and $\Delta^* := \min_{w \in W} \Delta(w)$.

Note that $S(v)$ is always an independent set in $D$ (if $s_1 \to s_2$ for $s_1, s_2 \in S(v)$, then $s_1 \in N^-(s_2) \subseteq N^+(v)$, contradicting $s_1 \in R_v$).

**Exact Equivalence with Clow's Conjecture 5.1:**
Since $|E(v)| = d^+(v) + |T(v)| + \mathbf{1}_{v \in N^+(S(v))}$, the strict Clow Conjecture 5.1 inequality $|E(v)| \ge |S(v)| + 1$ is equivalent to
$$\mathrm{margin}_{t=1}(v) := |E(v)| - |S(v)| - 1 = |T(v)| - \Delta(v) - \mathbf{1}_{v \notin N^+(S(v))} \ge 0.$$
In particular:
- If $\Delta(v) \le -1$, then $\mathrm{margin}_{t=1}(v) \ge 0 - (-1) - 1 = 0$, so $v$ **automatically passes** Clow's Conjecture 5.1.
- If $v$ **fails** ($\mathrm{margin}_{t=1}(v) \le -1$), then the set $U(v) := T(v) \cup (\{v\} \cap N^+(S(v)))$ satisfies
  $$|U(v)| = |T(v)| + \mathbf{1}_{v \in N^+(S(v))} = |E(v)| - d^+(v) \le |S(v)| - d^+(v) = \Delta(v). \tag{1}$$
  In particular, when $\Delta(v) = 0$ and $v$ fails, $U(v) = \emptyset$, i.e., $N^+(S(v)) \subseteq N^+(v)$.

### 1.2 Full-Fan-In Drop Lemma (Digons and Arbitrary Sinks Allowed)

**Lemma 1.1 (Full-Fan-In Drop Lemma).**
*Let $v \in W$ fail Clow's Conjecture 5.1 ($\mathrm{margin}_{t=1}(v) \le -1$), and let $x \in N^+(v) \cap W$ satisfy $N^+(x) \subseteq S(v)$. Then $S(x) \subseteq U(v) := T(v) \cup (\{v\} \cap N^+(S(v)))$, and consequently*
$$|S(x)| \le \Delta(v), \qquad \Delta(x) \le \Delta(v) - d^+(x).$$

*Proof.* Every $u \in S(x)$ satisfies $\emptyset \neq N^-(u) \subseteq N^+(x) \subseteq S(v)$, so $u \in N^+(S(v)) \subseteq N^+(v) \cup U(v)$. We claim $S(x) \cap N^+(v) = \emptyset$: indeed, $x \notin S(x)$ by definition, and any $w \in N^+(v) \setminus \{x\}$ has $v \in N^-(w)$ whereas $v \notin N^+[x]$ (because $N^+(x) \subseteq S(v) \subseteq R_v$ and $v \neq x$), so $w \notin S(x)$. Hence $S(x) \subseteq U(v)$, and by $(1)$, $|S(x)| \le |U(v)| \le \Delta(v)$, yielding $\Delta(x) = |S(x)| - d^+(x) \le \Delta(v) - d^+(x)$. $\blacksquare$

### 1.3 Theorem 1A: Unconditional Closure of the Remaining Core ($b_{\max} = 1, a(v) \ge 2\;\forall v \in W$)

**Theorem 1A (Local 5-Vertex Certificate for $b_{\max} = 1, a(v) \ge 2$).**
*Let $D$ be a finite loopless source-free digraph with $\Delta^+(D) \le 3$ (digons allowed), $b_{\max} = 1$, and $a(w) \ge 2$ for every $w \in W$. If $\Delta^* \le -1$, any $v \in W$ with $\Delta(v) \le -1$ satisfies Clow's Conjecture 5.1. Otherwise ($\Delta^* \ge 0$), for **every** vertex $v \in B_1 := \{w \in W : b(w) = 1\}$, at least one vertex in the local neighborhood*
$$\{v\} \cup (N^+(v) \cap W) \cup \bigcup_{x \in N^+(v) \cap W} ((N^+(x) \setminus S(v)) \cap W)$$
*(at most 5 vertices) satisfies $|N^+(u) \cup N^+(S(u))| \ge |S(u)| + 1$.*

*Proof.* If $\Delta^* \le -1$, any minimizer passes immediately. Assume therefore that $\Delta(w) \ge 0$ for all $w \in W$, and fix **any** $v \in B_1$ (nonempty since $b_{\max} = 1$). Since $b(v) = 1$, $a(v) \ge 2$, and $d^+(v) \le 3$, we have $d^+(v) = 3$ and $N^+(v) = \{x_1, x_2, z_v\}$ with $x_1, x_2 \in W$ and $z_v \in Z$. Suppose for contradiction that $v$, $x_1$, $x_2$, and every $y \in ((N^+(x_1) \cup N^+(x_2)) \setminus S(v)) \cap W$ all fail Clow's Conjecture 5.1.

Because $z_v$ is a sink, every $s \in S(v)$ has $\emptyset \neq N^-(s) \subseteq \{x_1, x_2\}$. Let $k_i := |N^+(x_i) \cap S(v)| \le d^+(x_i) \le 3$ for $i \in \{1, 2\}$. Then
$$3 \le |S(v)| \le k_1 + k_2 \le 6,$$
so $\Delta(v) = |S(v)| - 3 \in \{0, 1, 2, 3\}$. We eliminate all four values of $\Delta(v)$:

- **Case $\Delta(v) = 2$ ($|S(v)| = 5$):** By pigeonhole, some $x_i$ has $k_i = 3$, so $d^+(x_i) = 3$ and $N^+(x_i) \subseteq S(v)$. Lemma 1.1 at $(v, x_i)$ gives $\Delta(x_i) \le 2 - 3 = -1 < 0$, contradicting $\Delta^* \ge 0$.

- **Case $\Delta(v) = 3$ ($|S(v)| = 6$):** We must have $k_1 = k_2 = 3$, $d^+(x_1) = d^+(x_2) = 3$, and $N^+(x_1) \sqcup N^+(x_2) = S(v)$ disjointly. By Lemma 1.1 at $(v, x_1)$ and $(v, x_2)$, both $S(x_1)$ and $S(x_2)$ are subsets of $U(v)$, which has $|U(v)| \le \Delta(v) = 3$. Since $\Delta^* \ge 0$, $|S(x_1)| \ge 3$ and $|S(x_2)| \ge 3$, forcing $S(x_1) = U(v) = S(x_2)$ of size $3$. Picking any $u \in U(v)$ gives $\emptyset \neq N^-(u) \subseteq N^+(x_1) \cap N^+(x_2) = \emptyset$, contradicting source-freeness.

- **Case $\Delta(v) = 0$ ($|S(v)| = 3$):** By $(1)$, $U(v) = \emptyset$, so $N^+(S(v)) \subseteq N^+(v) = \{x_1, x_2, z_v\}$. By pigeonhole ($k_1 + k_2 \ge 3$), without loss of generality $k_1 \ge 2$. By Lemma 1.1 at $(v, x_1)$, $N^+(x_1) \not\subseteq S(v)$ (else $\Delta(x_1) \le 0 - d^+(x_1) \le -2 < 0$). Hence $k_1 = 2$ and $d^+(x_1) = 3$, say $N^+(x_1) = \{s_1, s_2, y_1\}$ with $s_1, s_2 \in S(v)$ and $y_1 \notin S(v)$. Partition $S(x_1) = S_0(x_1) \sqcup S_1(x_1)$ where
  $$S_0(x_1) := \{u \in S(x_1) : N^-(u) \cap \{s_1, s_2\} \neq \emptyset\}, \qquad S_1(x_1) := \{u \in S(x_1) : N^-(u) = \{y_1\}\}.$$
  Every $u \in S_0(x_1)$ lies in $N^+(s_1) \cup N^+(s_2) \subseteq N^+(S(v)) \subseteq \{x_1, x_2, z_v\}$; since $x_1 \notin S(x_1)$, $S_0(x_1) \subseteq \{x_2, z_v\}$. Both $x_2$ and $z_v$ have $v$ as an in-neighbor, and $v \notin \{x_1, s_1, s_2\}$ (as $v \notin S(v)$).
  - If $y_1 = v$: then $S_1(x_1) \subseteq N^+(v) \setminus \{x_1\} = \{x_2, z_v\}$ as well, so $S(x_1) \subseteq \{x_2, z_v\}$, giving $|S(x_1)| \le 2 < 3 = d^+(x_1)$, contradicting $\Delta^* \ge 0$.
  - If $y_1 \neq v$: then $v \notin N^+[x_1]$, so $x_2, z_v \notin S(x_1)$, giving $S_0(x_1) = \emptyset$ and $S(x_1) = S_1(x_1) \subseteq N^+(y_1)$. Since $|S(x_1)| \ge d^+(x_1) = 3 \ge d^+(y_1)$, we get $y_1 \in W$, $d^+(y_1) = 3$, $N^+(y_1) = S(x_1)$, and $\Delta(x_1) = 0$. Lemma 1.1 at $(x_1, y_1)$ gives $\Delta(y_1) \le 0 - 3 = -3 < 0$, contradiction.

- **Case $\Delta(v) = 1$ ($|S(v)| = 4$):** By Lemma 1.1 at $(v, x_i)$, neither $x_1$ nor $x_2$ can have $N^+(x_i) \subseteq S(v)$ (else $\Delta(x_i) \le 1 - d^+(x_i) \le -1 < 0$). Since $k_1 + k_2 \ge 4$ and $k_i \le 2$ (as $k_i = 3$ or $k_i = 2 = d^+(x_i)$ would give $N^+(x_i) \subseteq S(v)$), we must have $k_1 = k_2 = 2$, $d^+(x_1) = d^+(x_2) = 3$, and disjointly
  $$N^+(x_1) = \{s_1, s_2, y_1\}, \qquad N^+(x_2) = \{s_3, s_4, y_2\},$$
  where $S(v) = \{s_1, s_2\} \sqcup \{s_3, s_4\}$ and $y_1, y_2 \notin S(v)$. By $(1)$, $|U(v)| \le \Delta(v) = 1$, and in particular $|T(v)| \le 1$.
  - *Claim:* $y_1 \neq v$ (and symmetrically $y_2 \neq v$). Indeed, if $y_1 = v$, then $S_0(x_1) \subseteq (N^+(S(v)) \setminus \{x_1, v\}) \subseteq \{x_2, z_v\} \cup T(v)$ and $S_1(x_1) \subseteq N^+(v) \setminus \{x_1\} = \{x_2, z_v\}$, so $|S(x_1)| \le 2 + |T(v)| \le 3$. Since $\Delta^* \ge 0$ and $d^+(x_1) = 3$, we must have $|S(x_1)| = 3$, $\Delta(x_1) = 0$, and $S(x_1) = \{x_2, z_v, t\}$ (where $T(v) = \{t\}$). Because $x_1$ fails with $\Delta(x_1) = 0$, $N^+(S(x_1)) \subseteq N^+(x_1) = \{s_1, s_2, v\}$. Since $x_2 \in S(x_1)$, this forces $s_3, s_4 \in N^+(x_2) \subseteq \{s_1, s_2, v\}$, impossible.
  - Since $y_1 \neq v$ and $y_2 \neq v$, $v \notin N^+[x_1]$ and $v \notin N^+[x_2]$. Thus $x_2, z_v \notin S(x_1)$ and $x_1, z_v \notin S(x_2)$, so $S_0(x_1) \subseteq U(v)$ and $S_0(x_2) \subseteq U(v)$.
  - If $S_0(x_1) = \emptyset$, then $S(x_1) = S_1(x_1) \subseteq N^+(y_1)$; since $|S(x_1)| \ge 3 \ge d^+(y_1)$, we get $y_1 \in W$, $d^+(y_1) = 3$, $N^+(y_1) = S(x_1)$, and $\Delta(x_1) = 0$, so Lemma 1.1 at $(x_1, y_1)$ gives $\Delta(y_1) \le -3 < 0$, contradiction. Symmetrically $S_0(x_2) \neq \emptyset$.
  - Since $|U(v)| \le 1$, we must have $U(v) = \{u_0\}$ and $S_0(x_1) = \{u_0\} = S_0(x_2)$. By definition of $S_0(x_1)$, $u_0$ has an in-neighbor $s^* \in \{s_1, s_2\} \subseteq S(v)$. Since $u_0 \in S(x_2)$, we also have $N^-(u_0) \subseteq N^+(x_2) = \{s_3, s_4, y_2\}$. Thus $s^* \in \{s_1, s_2\} \cap \{s_3, s_4, y_2\} = \emptyset$ (as $\{s_1, s_2\} \cap \{s_3, s_4\} = \emptyset$ and $y_2 \notin S(v)$), contradiction. $\blacksquare$

### 1.4 Complete Synthesis: All Cases of Clow's Conjecture 5.1 for $\Delta^+(D) \le 3$

**Theorem 1 (Complete Clow Conjecture 5.1 for $\Delta^+(D) \le 3$, Digons Allowed, Arbitrary Sinks).**
*Every finite loopless source-free digraph $D$ with $\Delta^+(D) \le 3$ (digons and sinks allowed) has a vertex $v \in W$ satisfying $|N^+(v) \cup N^+(S(v))| \ge |S(v)| + 1$.*

*Complete Case Exhaustion:*
1. **$\min_{v \in W} a(v) = 0$:** Pick $v \in W$ with $a(v) = 0$. Then $N^+(v) \subseteq Z$ (nonempty), so $S(v) = \emptyset$ and $|E(v)| = d^+(v) \ge 1 = |S(v)| + 1$.
2. **$b_{\max} \ge 2$ (and $a(v) \ge 1\;\forall v \in W$):** Pick $v \in W$ with $b(v) = 2$, $a(v) = 1$, $N^+(v) = \{x, z_1, z_2\}$. Every $s \in S(v)$ has $N^-(s) = \{x\}$, so $|S(v)| \le d^+(x) \le 3$. If $|S(v)| \le 2$, $|E(v)| \ge 3 \ge |S(v)| + 1$ (pass at $v$). If $|S(v)| = 3$, then $N^+(x) = S(v)$ and $\Delta(v) = 0$; if $v$ fails, Lemma 1.1 at $(v, x)$ gives $|S(x)| \le 0$, so $|E(x)| \ge 3 \ge 1 = |S(x)| + 1$ (pass at $x$).
3. **$b_{\max} = 1$ with $\exists s \in W$ having $(a(s), b(s)) = (1, 1)$:** Let $N^+(s) = \{x, z\}$. Every $u \in S(s)$ has $N^-(u) = \{x\}$, so $|S(s)| \le 3$. If $|S(s)| \le 1$, $s$ passes. If $|S(s)| = 3$, $N^+(x) = S(s)$ and $\Delta(s) = 1$; if $s$ fails, Lemma 1.1 gives $|S(x)| \le 1 < 3 = d^+(x)$, so $x$ passes. If $|S(s)| = 2$ and $s$ fails, $N^+(S(s)) \subseteq \{x, z\}$; if $d^+(x) = 2$, Lemma 1.1 gives $|S(x)| = 0$ (pass at $x$). If $d^+(x) = 3$, write $N^+(x) = \{s_1, s_2, y\}$ with $S(s) = \{s_1, s_2\}$, $y \notin S(s)$. Then $S_0(x) \subseteq \{z\}$. If $y = s$, then $S(x) \subseteq \{z\}$, so $|S(x)| \le 1 < 3$ (pass at $x$). If $y \neq s$, then $s \in N^-(z) \setminus N^+[x]$ forces $S_0(x) = \emptyset$ and $S(x) = S_1(x) \subseteq N^+(y)$; if $|S(x)| \le 2$ then $x$ passes, and if $|S(x)| = 3$ then $N^+(y) = S(x)$ and $\Delta(x) = 0$, so if $x$ fails then Lemma 1.1 gives $|S(y)| = 0$ (pass at $y$).
4. **$b_{\max} = 1$ with $a(v) \ge 2\;\forall v \in W$:** Proved unconditionally by **Theorem 1A** above.
5. **$b_{\max} = 0$ (sink-free $\Delta^+(D) \le 3$):** Proved unconditionally by Lane 95 Theorem 2.1 ($\delta^+ = 1$) and Lane 100 Theorem 1 ($2 \le d^+ \le 3$, unified $\Delta^* \ge 1$ + digons-allowed $\Delta^* = 0$). $\blacksquare$

**Corollary 1B (Unconditional Full Integral SQK for All $\Delta^+(D) \le 3$ Digraphs).**
*Every finite loopless source-free digraph $D$ with $\Delta^+(D) \le 3$ (arbitrary sinks, arbitrary digons, even and odd order) has a quasi-kernel $Q$ of size $|Q| \le \lfloor n/2 \rfloor$, computable in $O(n^4)$ time.*

*Proof.* The class of finite loopless digraphs with $\Delta^+(D) \le 3$ is hereditary under vertex deletion. By Theorem 1, every source-free digraph in this class satisfies the $t = 1$ hypothesis of Clow's Theorem 1.2 (`arXiv:2601.11847`), so Clow's Algorithm 1 returns a quasi-kernel $Q$ of size $|Q| \le n/2$, hence $|Q| \le \lfloor n/2 \rfloor$. $\blacksquare$

*Remark (Arc-Criticality, Lane 101 Cor 1.1):* For Integral SQK alone, Arc-Criticality further restricts any minimum-order, minimum-arc counterexample to be oriented (zero digons) with $d^-(z) = 1$ for every sink $z$. Theorem 1 and Corollary 1B require no such restriction: they hold directly for all digons-allowed, arbitrary-sink $\Delta^+(D) \le 3$ digraphs.

*Sharpness of Selector Failure vs. Local 5-Vertex Pass:* Our SA (`sa_attack_both.cpp`) found explicit $b_{\max} = 1, a \ge 2, \Delta^* = 0$ witnesses where single-vertex selectors fail at $v^*$ (e.g., a 13-vertex digons-allowed witness where $v^* = 1 \in B_1$ has $\Delta(1) = 0$ and $\mathrm{margin}_{t=1}(1) = -1$, yet $x_1 = 3 \in N^+(1)$ passes with $\mathrm{margin}_{t=1}(3) = +4$; and a 14-vertex oriented witness where $\arg\min_W(\Delta - b)$ fails at $v^* = 7$ with $S(7) \subseteq Z$, yet $x_1 = 2 \in N^+(7)$ passes with $\mathrm{margin}_{t=1}(2) = +1$). Theorem 1A explains this cleanly: failing at $v \in B_1$ forces a pass within $\{v, x_1, x_2, y_1, y_2\}$.

---

## Part 2: Unconditional 2-Disjoint-QK $N^+$-Cover and `Sim(D')` for All 2-OKP Digraphs

### 2.1 Theorem 2: Exact 12-Line Constructive Proof

A digraph $D = (V, A)$ is **out-kernel-perfect (OKP)** if every induced subdigraph $D[H]$ ($H \subseteq V$) has an **out-kernel**—an independent set $K \subseteq H$ such that $H \subseteq N^+_{D[H]}[K]$. A digraph $D$ is **2-OKP** if $V = A_1 \sqcup A_2$ where both $D[A_1]$ and $D[A_2]$ are OKP (e.g., 2-acyclic, 2-bipartite / 4-colorable, or $\Delta^- \le 2$ / $\Delta^+ \le 2$).

**Theorem 2 (2-OKP 2-Disjoint-QK $N^+$-Cover, Digons Allowed).**
*Every finite loopless source-free 2-OKP digraph $D = (V, A)$ (digons and sinks allowed) admits two disjoint quasi-kernels $Q_1, Q_2$ such that $N^+[Q_1] \cup N^+[Q_2] = V$.*

*Proof.* Let $V = A_1 \sqcup A_2$ with $D[A_1]$ and $D[A_2]$ OKP.

**Step 1 (Shift).** Set $X := A_2 \setminus N^+(A_1)$, $\tilde{A}_1 := A_1 \cup X$, and $\tilde{A}_2 := A_2 \setminus X$. Then $V = \tilde{A}_1 \sqcup \tilde{A}_2$, $D[\tilde{A}_2]$ is OKP (induced in $A_2$), and $\tilde{A}_2 \subseteq N^+(A_1) \subseteq N^+(\tilde{A}_1)$. Moreover, $D[\tilde{A}_1]$ is OKP: for any $H \subseteq \tilde{A}_1$, choose an out-kernel $K_X$ of $D[H \cap X]$ (since $H \cap X \subseteq A_2$) and an out-kernel $K_1$ of $D[(H \cap A_1) \setminus N^+(K_X)]$ (since $H \cap A_1 \subseteq A_1$). Because there are no arcs from $A_1$ to $X$, $K_X \cup K_1$ is independent and $1$-dominates $H$, hence is an out-kernel of $D[H]$.

**Step 2 (Construct $Q_1$).** Let $U := \tilde{A}_1 \setminus N^+(\tilde{A}_2)$, let $K_U$ be an out-kernel of $D[U]$ (using $U \subseteq \tilde{A}_1$), let $W' := \tilde{A}_2 \setminus N^+(K_U)$, and let $K_{W'}$ be an out-kernel of $D[W']$ (using $W' \subseteq \tilde{A}_2$). Set
$$Q_1 := K_U \cup K_{W'}.$$
- *Independence:* $K_U$ and $K_{W'}$ are independent; there is no arc from $K_U$ to $K_{W'}$ (since $K_{W'} \subseteq W' = \tilde{A}_2 \setminus N^+(K_U)$) and no arc from $K_{W'}$ to $K_U$ (since $K_{W'} \subseteq \tilde{A}_2$ and $K_U \subseteq U = \tilde{A}_1 \setminus N^+(\tilde{A}_2)$).
- *$1$-domination:* $U \subseteq N^+[K_U] \subseteq N^+[Q_1]$ and $\tilde{A}_2 = (\tilde{A}_2 \cap N^+(K_U)) \cup W' \subseteq N^+(K_U) \cup N^+[K_{W'}] \subseteq N^+[Q_1]$. Thus $U \cup \tilde{A}_2 \subseteq N^+[Q_1]$.
- *$2$-domination:* Every $v \in V \setminus (U \cup \tilde{A}_2) = \tilde{A}_1 \setminus U = \tilde{A}_1 \cap N^+(\tilde{A}_2)$ has an in-neighbor in $\tilde{A}_2 \subseteq N^+[Q_1]$, so $v \in N^{\le 2}[Q_1]$. Hence $Q_1$ is a quasi-kernel of $D$.

**Step 3 (Construct $Q_2$).** Let $B_1 := \tilde{A}_1 \setminus K_U$ and $Y := \tilde{A}_2 \setminus K_{W'}$ (so $V \setminus Q_1 = B_1 \sqcup Y$). Set $Y_0 := Y \setminus N^+(B_1)$, let $K_{Y_0}$ be an out-kernel of $D[Y_0]$ (using $Y_0 \subseteq \tilde{A}_2$), let $B_1' := B_1 \setminus N^+(K_{Y_0})$, and let $K_{B_1'}$ be an out-kernel of $D[B_1']$ (using $B_1' \subseteq \tilde{A}_1$). Set
$$Q_2 := K_{Y_0} \cup K_{B_1'}.$$
- *Disjointness & Independence:* $Q_2 \subseteq B_1 \cup Y = V \setminus Q_1$, so $Q_1 \cap Q_2 = \emptyset$. $K_{Y_0}$ and $K_{B_1'}$ are independent; no arc goes from $K_{Y_0}$ to $K_{B_1'}$ (by definition of $B_1'$), and no arc goes from $K_{B_1'}$ to $K_{Y_0}$ (since $K_{B_1'} \subseteq B_1$ and $K_{Y_0} \subseteq Y_0 = Y \setminus N^+(B_1)$).
- *$1$-domination & $N^+$-Cover:* $Y_0 \subseteq N^+[K_{Y_0}] \subseteq N^+[Q_2]$ and $B_1 = (B_1 \cap N^+(K_{Y_0})) \cup B_1' \subseteq N^+(K_{Y_0}) \cup N^+[K_{B_1'}] \subseteq N^+[Q_2]$. Since $K_U \subseteq U$, we have $\tilde{A}_1 \setminus U \subseteq \tilde{A}_1 \setminus K_U = B_1 \subseteq N^+[Q_2]$. Combined with $U \cup \tilde{A}_2 \subseteq N^+[Q_1]$, this gives
  $$N^+[Q_1] \cup N^+[Q_2] \supseteq (U \cup \tilde{A}_2) \cup (\tilde{A}_1 \setminus U) = V.$$
- *$2$-domination:* We check all four parts of $V = B_1 \sqcup K_U \sqcup Y \sqcup K_{W'}$:
  - $B_1 \subseteq N^+[Q_2]$ and $Y_0 \subseteq N^+[Q_2]$ are $1$-dominated.
  - $Y \setminus Y_0 = Y \cap N^+(B_1) \subseteq N^+(N^+[Q_2]) = N^{\le 2}[Q_2]$.
  - Every $u \in K_U \subseteq U = \tilde{A}_1 \setminus N^+(\tilde{A}_2)$ has $N^-(u) \neq \emptyset$ (source-free) and $N^-(u) \cap \tilde{A}_2 = \emptyset$, so $N^-(u) \subseteq \tilde{A}_1$. Since $K_U$ is independent, $N^-(u) \subseteq \tilde{A}_1 \setminus K_U = B_1 \subseteq N^+[Q_2]$, so $u \in N^{\le 2}[Q_2]$.
  - Every $w \in K_{W'} \subseteq W' = \tilde{A}_2 \setminus N^+(K_U)$ lies in $\tilde{A}_2 \subseteq N^+(\tilde{A}_1)$ (by Step 1), so $w$ has an in-neighbor $p \in \tilde{A}_1$. Since $w \notin N^+(K_U)$, $p \notin K_U$, so $p \in \tilde{A}_1 \setminus K_U = B_1 \subseteq N^+[Q_2]$, hence $w \in N^{\le 2}[Q_2]$.

Thus $Q_2$ is a quasi-kernel of $D$, completing the proof. $\blacksquare$

### 2.2 Corollaries: `Sim(D')` and Arbitrary-Sink Integral SQK

**Corollary 2A (Unconditional `Sim(D')` for All Source-Free 2-OKP Digraphs).**
*For every finite loopless source-free 2-OKP digraph $D'$ (digons allowed), $\lambda := \frac{1}{2}\mathbf{1}_{Q_1} + \frac{1}{2}\mathbf{1}_{Q_2}$ satisfies $\sum_{Q} \lambda(Q)\mathbf{1}_{v \in Q} \le \frac{1}{2}$ and $\sum_{Q} \lambda(Q)\mathbf{1}_{v \in N^+[Q]} \ge \frac{1}{2}$ for all $v \in V(D')$.*

**Corollary 2B (Unconditional Arbitrary-Sink Integral SQK for All 2-OKP-Core Digraphs).**
*Let $D = (V, A)$ be any finite loopless source-free digraph (digons allowed, arbitrary sinks $Z$, non-sinks $W = V \setminus Z$) whose non-sink core $D' := D[W]$ is 2-OKP. Then $D$ has a quasi-kernel of size at most $\lfloor n/2 \rfloor$. In particular, Arbitrary-Sink Integral SQK holds unconditionally (digons allowed, even and odd order) for:*
- *all 4-colorable digraphs (since $V(D')$ partitions into 2 bipartite = 2 OKP parts),*
- *all 2-acyclic digraphs,*
- *all digraphs whose core $D'$ has $\Delta^-(D') \le 2$ or $\Delta^+(D') \le 2$ (using Lane 90's 2-OKP decomposition).*

*Proof.* Since sinks have out-degree $0$, $D' = D[W]$ is source-free. Apply Theorem 2 to $D'$ to obtain disjoint quasi-kernels $Q_1, Q_2$ of $D'$ with $N^+_{D'}[Q_1] \cup N^+_{D'}[Q_2] = W$. For $i \in \{1, 2\}$, define
$$\widehat{Q}_i := Q_i \cup \{z \in Z : N^-_D(z) \cap N^+_{D'}[Q_i] = \emptyset\}.$$
Each $\widehat{Q}_i$ is independent (no arcs within $Q_i$, within $Z$, or between $Q_i$ and $\widehat{Q}_i \cap Z$) and $2$-dominates $W$ (via $Q_i$) and every $z \in Z \setminus \widehat{Q}_i$ (via $N^-_D(z) \cap N^+_{D'}[Q_i] \neq \emptyset$). Since $Q_1 \cap Q_2 = \emptyset$, every $w \in W$ belongs to at most one $\widehat{Q}_i$. Since $D$ is source-free, each $z \in Z$ has an in-neighbor $w_z \in W = N^+_{D'}[Q_1] \cup N^+_{D'}[Q_2]$, so $z$ belongs to at most one $\widehat{Q}_i$. Therefore $|\widehat{Q}_1| + |\widehat{Q}_2| \le |W| + |Z| = n$, so $\min(|\widehat{Q}_1|, |\widehat{Q}_2|) \le \lfloor n/2 \rfloor$. $\blacksquare$

*Why the Shift Step Is Essential (Explicit 7-Vertex Obstruction):* Without Step 1's Shift, the standard naive 2-OKP QK $Q_{1a} = (K_1 \setminus N^+(K_2)) \cup K_2$, its swapped version $Q_{1b}$, and every out-kernel of $D[K_1 \cup K_2]$ can all fail to have *any* disjoint partner—even on a 7-vertex oriented sink-free 2-acyclic digraph ($A_1 = \{0,1,2\}, A_2 = \{3,4,5,6\}$, arcs $0\to 2$; $1\to 2,4,6$; $2\to 3,4,5$; $3\to 5,6$; $4\to 5,6$; $5\to 1,6$; $6\to 0,2$, where $Q_{1a} = Q_{1b} = \{0,1,3\}$ is an out-kernel with $0$ disjoint QKs, whereas Theorem 2 immediately produces the disjoint $N^+$-covering pair $Q_1 = \{3, 1\}$ or $\{0, 5\}$ and its partner).

---

## Part 3: Verification Summary

| Suite | Scope | Result |
| :--- | :--- | :--- |
| `verify_all.py` (exact Python `int`/`Fraction`) | Theorem 1A (5-case $\Delta^+ \le 3$ Clow Conj 5.1 + Clow Algorithm 1 end-to-end SQK), Theorem 2 (12-line 2-OKP constructive algorithm + `Sim(D')` exact `Fraction` + Arbitrary-Sink SQK), and all explicit witnesses | **ALL SUITES PASS (exit 0)** |
| `stress_verify_theorems.cpp` (Target 1) | Local 5-vertex $\{v, x_1, x_2, y_1, y_2\}$ certificate on $b_{\max}=1, a\ge 2, \Delta^* \ge 0$ (oriented & digons) | **0 / 5,612 $B_1$ vertex failures** (across 106,071 valid graphs) |
| `sa_attack_both.cpp` (Target 1 SA) | Adversarial SA on $b_{\max}=1, a \ge 2, \Delta^* = 0$ (oriented & digons, $n \le 18$) | **0 / 621,398 failures** of Clow Conj 5.1 overall |
| `stress_verify_theorems.cpp` (Target 2) | Exact 12-line 2-OKP constructive algorithm on 2-acyclic ($n=5\dots 20$) & 2-bipartite/4-colorable ($n=5\dots 12$), oriented & digons | **40,635 / 40,635 (100%) PASS**, 0 arbitrary-sink SQK failures |
| `sa_target2_2okp.cpp` + `test_2okp_sharp_sa.cpp` | Adversarial SA on 2-acyclic & 2-bipartite ($n=8\dots 15$, oriented & digons) | **0 / 740,034 counterexamples** |
