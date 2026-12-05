# SQK Lane 222 — Audit of Lane 220, $\Delta^- \le 2$ Strong-$P$ Structural Theorems, and $|B|=4$ $C_4$-Proxy-Cycle Closure ($\alpha(D) \le 2$)

**Scope & Workspace Isolation:** All artifacts live strictly under `scratch/sqk-lane-audit-l220-and-universal-dminus2-strongp/`. No tracked repository or Lean files were modified. All computational verifications use exact integer and `fractions.Fraction` arithmetic in `verify_all.py`.

---

## Executive Summary

| Target | Result | Status / Scope | Exact Verification (`verify_all.py`) |
| :--- | :--- | :--- | :--- |
| **1.1** | Lane 220 Residual In-Degree Drop Lemma | **Airtight** (all $\Delta^- \le 2$ SF digraphs, incl. digons, sinks, non-SC) | 120 digraphs, 1,414 QKs — PASS |
| **1.2** | Lane 220 Unconditional $\Delta^- \le 1$ 2-QK Cover (Strong-$P$) | **Airtight** (all $\Delta^- \le 1$ SF digraphs, incl. odd cycles, digons, sinks, non-SC) | 80/80 constructive — PASS |
| **1.3** | Lane 220 $K_1 \cup W_0$ Zero-Drop Criterion | **Partial $\to$ Repaired** (Sharp Catch `W6_NK1_Only`: $Q_0$ 2-reached is insufficient; $B_0$ must also be 2-reached; 1-covering $Q_0$ is sufficient) | 80/80 exact equivalence + `W6_NK1_Only` — PASS |
| **1.4** | Lane 220 Proxy Cycle Spectrum (Thm 2.1) | **Airtight** ($L$-cycle in $G_{\mathrm{proxy}}[B]$ for $\alpha \le 2$ iff $L \ge 4$, realized by oriented SC $D_L = K_2 \sqcup K_{L-2}$) | $D_L$ for $L = 4 \dots 10$ — PASS |
| **1.5** | Lane 220 Multi-Proxy 50/50 Cover (Thm 2.2) | **Airtight as stated** (requires $z_b \notin M$; boundary witness confirmed for $z_b \in M$) | 80/80 exact `Fraction` lifts + `z_in_M` witness — PASS |
| **2.1** | **Theorem 2.1:** Residual-Complement Kernel Strong-$P$ Criterion | **Proved** (for any SF digraph $D$, if $D - Q_0$ has a kernel $Q_1$, then $(Q_0, Q_1)$ is Strong-$P$) | 150/150 $\Delta^- \le 2$ graphs closed constructively — PASS |
| **2.2** | **Theorem 2.2:** Exact Two-Set Obstruction ($Q_0 \cup B_0$) & 1-Cover Corollary | **Proved** (exact iff condition for $Q_1 = K_1 \cup W_0$ on $\Delta^- \le 2$ with odd-cycle-free $D[R_0]$) | 150/150 graphs closed (150/150 via 1-cover cor.) — PASS |
| **2.3** | **Theorem 2.3:** Odd-Cycle-in-$R_0$ Structural Rigidity | **Proved** (every vertex of an odd cycle $C \subseteq R_0$ for inclusion-maximal $Q_0$ has $d^-=2$ and an arc to $Q_0$; $|N^+(C) \cap Q_0| \ge \lceil |C|/2 \rceil \ge 2$) | 5/5 inclusion-maximal odd-$R_0$ QKs verified — PASS |
| **2.D** | Universal $\Delta^- \le 2$ Strong-$P$ Diagnostic | **Open universally** (0 counterexamples in 555,750 $n=6$ 2-in-reg SC + 3,000 random $n=7\dots 14$; universal repair remains open) | C++17 `diag_dminus2_strongp.cpp` + `probe_obstructions.cpp` |
| **3.1** | **Lemma 3.1:** 14-Orbit King-to-$C_4$ Classification & Upgrade | **Proved** (exact 50 patterns in 14 rotation orbits; $K^{(0)}$ and $K^{(1)}$ deterministic QK upgrades) | 50/50 patterns, 14/14 orbits — PASS |
| **3.2** | **Lemma 3.2:** Universal $\alpha(D) \le 2$ Weighted 1-Cover Lemma | **Proved** (exact bound $\mathbb{E}[w(N^+[I] \cap X)] \ge \frac{1}{2}w(X) + \frac{\sum w(x)^2}{2w(X)} > \frac{1}{2}w(X)$) | 100/100 exact `Fraction` — PASS |
| **3.3** | **Theorem 3.1:** Unconditional $|B|=4$ $C_4$-Proxy-Cycle Closure (Semicomplete $K$) | **Proved** (all $|K| \ge 0$, all disjoint $P, M$, incl. $K^{(0)} \cap M$, $B \cap M$, zero-$m$-surplus, via 5 explicit distributions) | 240/240 exact `Fraction` (120 zero-$m$ + 120 heavy-$M$) — PASS |

---

## Preliminaries & Conventions

Let $D = (V, A)$ be a finite loopless source-free (SF) digraph ($d^-_D(v) \ge 1$ for all $v \in V$; digons $u \leftrightarrow v$, sinks $d^+_D(v) = 0$, and non-strongly-connected digraphs are all allowed unless stated otherwise).
- $N^+_D(S) = \{v \in V \setminus S : \exists u \in S,\ u \to v\}$, $N^+_D[S] = S \cup N^+_D(S)$, and $N^2_D[S] = N^+_D[N^+_D[S]]$.
- A **quasi-kernel (QK)** is an independent set $Q \subseteq V$ with $N^2_D[Q] = V$. A **kernel** is an independent set $K \subseteq V$ with $N^+_D[K] = V$.
- A **Strong-$P$ pair (2-QK Cover)** is a pair $(Q_0, Q_1)$ of disjoint QKs ($Q_0 \cap Q_1 = \emptyset$) such that $N^+_D[Q_0] \cup N^+_D[Q_1] = V$. Such a pair immediately gives a 50/50 JSS distribution $\nu = \frac{1}{2} Q_0 + \frac{1}{2} Q_1$ with $\Pr[v \in N^+[Q]] \ge \frac{1}{2}$ and $\Pr[v \in Q] \le \frac{1}{2}$ for every $v \in V$, hence $\min(|Q_0|, |Q_1|) \le |V|/2$.
- For JSS duality: given disjoint sets $P, M \subseteq V$ with weights $p : P \to \mathbb{Q}_{\ge 0}$, $m : M \to \mathbb{Q}_{\ge 0}$, $(p, m) \ne (0, 0)$, define for any QK $Q$:
  $$\Phi_{p, m}(Q) = p(N^+_D[Q]) - \frac{1}{2} p(V) + \frac{1}{2} m(V) - m(Q),$$
  and $\Phi_{p, m}(\nu) = \mathbb{E}_{Q \sim \nu}[\Phi_{p, m}(Q)]$. By Farkas' Lemma, JSS holds on $D$ iff for every such $(p, m)$ there exists a probability distribution $\nu$ on $\mathcal{QK}(D)$ with $\Phi_{p, m}(\nu) \ge 0$.
- For $\alpha(D) \le 2$: let $K(D) = \{v \in V : N^2_D[\{v\}] = V\}$ be the set of kings, and $B = V \setminus K(D)$ the non-kings. For $b \in B$ and $z \in V \setminus \{b\}$, write $b \Rightarrow z$ ($z$ is a **proxy** of $b$, i.e. $z \in U(b)$) if $z \to b$, $b \not\to z$, and $N^+_D(b) \cap N^-_D(z) = \emptyset$ (equivalently, $z \notin N^2_D[\{b\}]$ and $z \to b$; when $\alpha(D) \le 2$, every vertex $z \notin N^2_D[\{b\}]$ that is adjacent to $b$ satisfies $b \Rightarrow z$).

---

## Target 1: Independent Audit of Lane 220 (`thr_bd8efbdb29124414a6d99969e6912e1f`)

### 1.1 Residual In-Degree Drop Lemma — **VERDICT: AIRTIGHT**

**Lemma 1.1.** Let $D = (V, A)$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$, let $Q_0 \in \mathcal{QK}(D)$, and let $R_0 = V \setminus N^+_D[Q_0]$. Then:
1. For every $v \in N^+_D(Q_0)$, $d^-_{D - Q_0}(v) \le 1$.
2. For every $u \in R_0$, $d^-_{D[R_0]}(u) \le 1$, i.e., $\Delta^-(D[R_0]) \le 1$.

**Proof.**
1. Every $v \in N^+_D(Q_0)$ has at least one in-neighbor $q \in Q_0$. Removing $Q_0$ deletes at least one incoming arc of $v$, so $d^-_{D - Q_0}(v) \le d^-_D(v) - 1 \le 2 - 1 = 1$.
2. Every $u \in R_0 = V \setminus N^+_D[Q_0]$ is 2-reached by $Q_0$ (since $Q_0$ is a QK), so $u$ has at least one in-neighbor $w \in N^+_D(Q_0)$. Because $N^+_D(Q_0) \cap R_0 = \emptyset$, $w \notin R_0$, so at most $d^-_D(u) - 1 \le 1$ in-neighbors of $u$ lie in $R_0$. $\square$

*Edge cases:* Holds verbatim with digons (only incoming arcs are counted), sinks (in-degree condition unaffected), and disconnected/non-SC digraphs. Verified on 120 diverse digraphs / 1,414 QKs in `verify_all.py`.

---

### 1.2 Unconditional $\Delta^- \le 1$ 2-QK Cover (Strong-$P$) Theorem — **VERDICT: AIRTIGHT**

**Theorem 1.2.** Every finite loopless source-free digraph $D$ with $\Delta^-(D) \le 1$ admits a Strong-$P$ pair $(Q_0, Q_1)$, constructible in $O(|V|)$ time.

**Proof.** Since $D$ is source-free and $\Delta^-(D) \le 1$, every vertex $v$ has a unique in-neighbor $\pi(v)$ (1-in-regular). Thus $D$ decomposes into vertex-disjoint weakly connected components, each of which is a unicyclic out-pseudotree: a unique directed cycle $C = (c_0 \to c_1 \to \dots \to c_{k-1} \to c_0)$ ($k \ge 2$, since $D$ is loopless; $k = 2$ is a digon) with directed out-trees attached to vertices of $C$.

Construct $(Q_0, Q_1)$ independently on each component via a 3-state coloring $\chi : V \to \{0, 1, 2\}$ (putting color $0$ into $Q_0$, color $1$ into $Q_1$, and leaving color $2$ uncolored):
- If $k$ is even: set $\chi(c_i) = i \bmod 2$ for $0 \le i \le k-1$.
- If $k = 2m + 1$ is odd ($m \ge 1$): set $\chi(c_i) = i \bmod 2$ for $0 \le i \le 2m - 1$ and $\chi(c_{2m}) = 2$.
- For every tree vertex $v \notin C$ in topological order down from $C$: set $\chi(v) = 0$ if $\chi(\pi(v)) \in \{1, 2\}$, and $\chi(v) = 1$ if $\chi(\pi(v)) = 0$.

Verify all four Strong-$P$ properties component-wise:
1. **Disjointness:** $Q_0 \cap Q_1 = \emptyset$ by construction.
2. **Independence:** For every arc $u \to v$:
   - On $C$: if $k$ is even, colors alternate $0, 1, \dots, 0, 1$. If $k = 2m+1$ is odd, $\chi(c_0) = 0, \dots, \chi(c_{2m-1}) = 1, \chi(c_{2m}) = 2$, so no two adjacent vertices on $C$ share color $0$ or color $1$.
   - For tree arcs $\pi(v) \to v$: if $\chi(\pi(v)) = 0$ then $\chi(v) = 1$; if $\chi(\pi(v)) = 1$ then $\chi(v) = 0$; if $\chi(\pi(v)) = 2$ then $\chi(v) = 0$. No monochromatic $0$-arc or $1$-arc exists.
3. **1-Coverage ($N^+_D[Q_0] \cup N^+_D[Q_1] = V$):** Every vertex with $\chi(v) \in \{0, 1\}$ is in $Q_0 \cup Q_1$. The only vertices with $\chi(v) = 2$ are $c_{2m}$ on odd cycles, which have $\chi(\pi(c_{2m})) = \chi(c_{2m-1}) = 1$, so $c_{2m} \in N^+_D(Q_1)$.
4. **2-Reachability of $Q_0$ and $Q_1$:**
   - Every vertex $v$ with $\chi(v) = 0$ is in $Q_0$, and its parent $\pi(v)$ has $\chi(\pi(v)) \in \{1, 2\}$: if $\chi(\pi(v)) = 1$, then $v \in N^+_D(Q_1)$; if $\chi(\pi(v)) = 2$, then $\pi(v) = c_{2m}$ whose parent is $c_{2m-1} \in Q_1$, so $v \in N^2_D[Q_1]$.
   - Every vertex $v$ with $\chi(v) = 1$ is in $Q_1$, and its parent $\pi(v)$ has $\chi(\pi(v)) = 0 \in Q_0$, so $v \in N^+_D(Q_0)$.
   - Every vertex $c_{2m}$ ($\chi = 2$) has $\pi(c_{2m}) = c_{2m-1} \in Q_1$ and $\pi(c_{2m-1}) = c_{2m-2} \in Q_0$, so $c_{2m} \in N^+_D(Q_1) \cap N^2_D[Q_0]$.

Thus both $Q_0$ and $Q_1$ are QKs of $D$ and $(Q_0, Q_1)$ is a Strong-$P$ pair. $\square$

*Edge cases:* Digons ($k = 2$), odd cycles ($k = 3, 5, \dots$), sinks (leaves of attached out-trees, including trees hanging off $c_{2m}$), and disconnected non-SC digraphs all work verbatim. Verified constructively on 80/80 instances in `verify_all.py`.

---

### 1.3 Constructive $K_1 \cup W_0$ Zero-Drop Criterion — **VERDICT: PARTIAL $\to$ REPAIRED (Sharp Catch `W6_NK1_Only`)**

In Lane 220, given $Q_0 \in \mathcal{QK}(D)$ with $D[R_0]$ odd-cycle-free, one takes a kernel $K_1$ of $D[R_0]$ (which exists in linear time since $\Delta^-(D[R_0]) \le 1$), sets $U_0 = N^+_D(Q_0) \setminus N[K_1]$ (where $N[K_1] = K_1 \cup N^+_D(K_1) \cup N^-_D(K_1)$), takes a QK $W_0$ of $D[U_0]$ (exists in linear time since $\Delta^-(D[U_0]) \le 1$), and sets $Q_1 = K_1 \cup W_0$.

**Sharp Audit Catch (`W6_NK1_Only`):** Checking only that $Q_0 \subseteq N^2_D[Q_1]$ is **NOT** sufficient for $Q_1$ to be a QK. Vertices in the boundary set
$$B_0 := \bigl(N^+_D(Q_0) \cap N^-_D(K_1)\bigr) \setminus N^+_D(K_1)$$
are excluded from $U_0$ (to keep $W_0$ independent from $K_1$), are not 1-covered by $K_1$, and can fail to be 2-reached by $Q_1$ **even when every $q \in Q_0$ is 2-reached by $Q_1$**.

**Explicit Witness `W6_NK1_Only` ($n = 6$, $\Delta^- \le 2$ SF):**
- Vertices $\{0, 1, 2, 3, 4, 5\}$, arcs: $0 \to 1, 0 \to 2, 1 \to 3, 2 \to 4, 2 \to 5, 3 \to 4, 4 \to 5, 4 \to 0, 5 \to 2$.
- $Q_0 = \{0\}$ is a QK: $N^+(Q_0) = \{1, 2\}$, $R_0 = \{3, 4, 5\}$ (directed path $3 \to 4 \to 5$, unique kernel $K_1 = \{3, 5\}$).
- $2 \in N^+(K_1)$ (via $5 \to 2$) and $1 \in N^-(K_1) \setminus N^+(K_1)$ (via $1 \to 3$), so $U_0 = \emptyset$, $W_0 = \emptyset$, $Q_1 = \{3, 5\}$, and $B_0 = \{1\}$.
- $Q_0 = \{0\}$ **IS** 2-reached by $Q_1$ ($3 \to 4 \to 0$), so $Q_0 \subseteq N^2_D[Q_1]$.
- Yet $1 \in B_0$ has unique in-neighbor $0 \notin N^+_D[Q_1]$, so $1 \notin N^2_D[Q_1]$ and $Q_1 = \{3, 5\}$ is **NOT** a QK.

**Exact Repair (proved as Theorem 2.2 below):** $(Q_0, K_1 \cup W_0)$ is a Strong-$P$ pair **if and only if** $Q_0 \cup B_0 \subseteq N^2_D[Q_1]$. In particular, the stronger condition $Q_0 \subseteq N^+_D(Q_1)$ (1-covering $Q_0$) is **unconditionally sufficient**, because $B_0 \subseteq N^+_D(Q_0) \subseteq N^+_D(N^+_D(Q_1)) \subseteq N^2_D[Q_1]$. Verified on 80/80 instances + `W6_NK1_Only` in `verify_all.py`.

---

### 1.4 Exact Cycle Spectrum of $G_{\mathrm{proxy}}[B]$ ($\alpha(D) \le 2$, Lane 220 Thm 2.1) — **VERDICT: AIRTIGHT**

**Theorem 1.4.** A directed $L$-cycle occurs in $G_{\mathrm{proxy}}[B]$ for a finite loopless source-free (even oriented SC) digraph $D$ with $\alpha(D) \le 2$ **if and only if $L \ge 4$**.

**Proof.**
- *No 2-cycles:* $b_0 \Rightarrow b_1$ requires $b_1 \to b_0$ and $b_0 \not\to b_1$, which is asymmetric.
- *No 3-cycles:* If $b_0 \Rightarrow b_1 \Rightarrow b_2 \Rightarrow b_0$, then $b_1 \to b_0$, $b_2 \to b_1$, and $b_0 \to b_2$. Then $b_0 \to b_2 \to b_1$ gives $b_2 \in N^+(b_0) \cap N^-(b_1)$, contradicting $b_0 \Rightarrow b_1$.
- *Existence for every $L \ge 4$:* Define the oriented digraph $D_L = (V, A)$ on $V = \{0, 1, \dots, L-1\}$ by:
  $$A = \{(1, 0), (2, 1), (0, L-1)\} \cup \{(i, j) : 2 \le j < i \le L-1\}.$$
  1. *Oriented & SC:* No pair has both arcs (strictly decreasing on $\{2, \dots, L-1\}$, plus $(1,0), (2,1), (0, L-1)$). The spanning cycle $L-1 \to L-2 \to \dots \to 2 \to 1 \to 0 \to L-1$ makes $D_L$ strongly connected (hence source-free).
  2. *$\alpha(D_L) \le 2$:* $V = \{0, 1\} \sqcup \{2, \dots, L-1\}$ partitions $V$ into two cliques ($K_2$ and $K_{L-2}$), so every set of 3 vertices has at least 2 in the same clique.
  3. *Exact proxy $L$-cycle $0 \Rightarrow 1 \Rightarrow \dots \Rightarrow L-1 \Rightarrow 0$ (and $K(D_L) = \emptyset$):*
     - $0 \Rightarrow 1$: $1 \to 0$, $0 \not\to 1$. $N^+(0) = \{L-1\}$, $N^-(1) = \{2\}$; since $L \ge 4$, $L-1 \ne 2$, so $N^+(0) \cap N^-(1) = \emptyset$.
     - $1 \Rightarrow 2$: $2 \to 1$, $1 \not\to 2$. $N^+(1) = \{0\}$, $N^-(2) = \{3, \dots, L-1\}$; disjoint.
     - $i \Rightarrow i+1$ ($2 \le i \le L-2$): $i+1 \to i$, $i \not\to i+1$. $N^+(i) \subseteq \{1, 2, \dots, i-1\}$, $N^-(i+1) \subseteq \{i+2, \dots, L-1\} \cup (\{0\} \text{ if } i = L-2)$; disjoint.
     - $L-1 \Rightarrow 0$: $0 \to L-1$, $L-1 \not\to 0$. $N^+(L-1) = \{2, \dots, L-2\}$, $N^-(0) = \{1\}$; disjoint.
     Because every vertex $i$ fails to 2-reach $(i+1) \bmod L$, $K(D_L) = \emptyset$ and $B = V(D_L)$. $\square$

Verified explicitly for $L = 4 \dots 10$ in `verify_all.py`.

---

### 1.5 Multi-Proxy Simultaneous King-Set 50/50 Cover (Lane 220 Thm 2.2) — **VERDICT: AIRTIGHT AS STATED**

**Theorem 1.5.** Let $D$ have $\alpha(D) \le 2$, disjoint $P, M \subseteq V$, $p(P) > 0$, $B_P = B \cap P = B_1 \sqcup B_2$, and $K_P = K \cap P$. Suppose:
1. Each $b \in B_1$ admits a QK $Q_b = \{b, y_b\}$ with $y_b \notin M$ (so $m(Q_b) = 0$).
2. Each $b \in B_2$ has a 1-step king proxy $z_b \in K \setminus M$ ($b \Rightarrow z_b$, so $z_b \to b$, $b \not\to z_b$, $N^+(b) \cap N^-(z_b) = \emptyset$).
3. Letting $Z = \{z_b : b \in B_2\}$, the set $X' = K_P \cup B_1 \cup Z$ is semicomplete (a clique in the underlying graph of $D$, possibly with digons), and every $b \in B_2$ is adjacent to every $u \in X' \setminus \{b\}$.

Define the aggregated weight on QKs $\mathcal{F} = \{\{x\} : x \in K_P \cup Z\} \cup \{Q_b : b \in B_1\}$:
- For $x \in K_P \cup Z$: $w(\{x\}) = p(x) + \sum_{b \in B_2 : z_b = x} p(b)$ (with $p(x) = 0$ if $x \notin K_P$).
- For $b \in B_1$: $w(Q_b) = p(b)$.
Let $W = \sum_{Q \in \mathcal{F}} w(Q) = p(V)$ and define $\nu(Q) = w(Q) / W$. Then:
$$\Phi_{p, m}(\nu) \ge \frac{\sum_{Q \in \mathcal{F}} w(Q)^2}{2 W} + \frac{1}{2} m(V) > 0.$$

**Proof.**
1. *Zero $M$-penalty:* Every $Q \in \mathcal{F}$ is disjoint from $M$ (since $K_P \cup B_1 \subseteq P$, $Z \subseteq K \setminus M$, and $y_b \notin M$), so $m(Q) = 0$ for all $Q \in \mathcal{F}$, contributing $+\frac{1}{2} m(V)$ to $\Phi_{p, m}(\nu)$.
2. *Proxy coverage transfer:* For any $b \in B_2$ with proxy $z_b \in Z$ and any $u \in X' \setminus \{z_b\}$:
   - If $u \to z_b$: since $b$ is adjacent to $u$ and $N^+(b) \cap N^-(z_b) = \emptyset$, we cannot have $b \to u$, so we **must** have $u \to b$.
   - If $u = z_b$: $z_b \to b$, so $\{z_b\}$ covers $b$.
   Thus, for every $u \in X'$, $u \in N^-[z_b] \implies u \to b$ (so $b \in N^+[Q_u]$ whenever $z_b \in N^+[Q_u]$).
3. *Semicomplete 50/50 sum:* Map each $Q \in \mathcal{F}$ to its anchor $a(Q) \in X'$ ($a(\{x\}) = x$, $a(Q_b) = b$). By (2), whenever $a(Q') \in N^+[a(Q)]$, every vertex of $P$ assigned to $Q'$ is in $N^+[Q]$. Since $X'$ is semicomplete, for every unordered pair of distinct $Q, Q' \in \mathcal{F}$ at least one of $a(Q) \to a(Q')$ or $a(Q') \to a(Q)$ holds (digons only help), contributing at least $w(Q) w(Q') / W$; and diagonal terms $Q = Q'$ contribute $w(Q)^2 / W$. Hence:
   $$\mathbb{E}_{Q \sim \nu}[p(N^+[Q])] \ge \frac{1}{W} \left(\sum_{Q \in \mathcal{F}} w(Q)^2 + \sum_{\{Q, Q'\}} w(Q) w(Q')\right) = \frac{W}{2} + \frac{\sum_{Q \in \mathcal{F}} w(Q)^2}{2 W},$$
   giving $\Phi_{p, m}(\nu) \ge \frac{\sum w(Q)^2}{2W} + \frac{1}{2} m(V) > 0$. $\square$

*Sharp boundary check ($z_b \in M$):* The hypothesis $z_b \notin M$ is sharp. On the 4-vertex digraph $1 \to 0, 1 \to 2, 2 \to 3, 3 \to 1, 2 \to 0, 3 \to 0, 0 \to 2$ with $0 \Rightarrow 1$, $p = (1, 0, 0, 0)$, $m = (0, 10, 0, 0)$, placing mass 1 on $\{1\}$ yields $\Phi = -9/2 < 0$. Verified on 80/80 exact `Fraction` lifts (including digons, zero weights, shared proxies, $|B_P| \in \{2, 3\}$, $|B| \in \{4, 5, 6\}$) + `z_in_M` witness in `verify_all.py`.

---

## Target 2: Toward a Universal Zero-Induction Proof of Strong-$P$ on $\Delta^- \le 2$

### 2.1 Large-Scale C++17 Diagnostic Evidence

Before proving structural theorems, we ran two fast C++17 diagnostics (`diag_dminus2_strongp.cpp`, `probe_obstructions.cpp`) across:
- **All 555,750** 2-in-regular strongly connected digraphs on $n = 6$ vertices: **555,750 / 555,750 (100%)** admit a Strong-$P$ pair.
- **3,000** random source-free $\Delta^- \le 2$ digraphs ($n = 7 \dots 14$): **3,000 / 3,000 (100%)** admit a Strong-$P$ pair.
- **Adversarial SA obstruction search:** 0 Strong-$P$ counterexamples found.

Crucially, the diagnostics also revealed **two non-trivial obstructions** that any universal proof must handle:
1. Some QKs $Q_0$ have **odd cycles inside $D[R_0]$** (so $D[R_0]$ is not always kernel-perfect for an arbitrary $Q_0$), although every tested graph also possessed at least one QK $Q_0$ whose residual $D[R_0]$ was odd-cycle-free.
2. Even when $D[R_0]$ is odd-cycle-free, the greedy extension $Q_1 = K_1 \cup W_0$ can fail on a given $Q_0$ by leaving a vertex in $Q_0$ or $B_0$ un-2-reached (as in `W6_NK1_Only`).

### 2.2 Proved Structural Theorems for $\Delta^- \le 2$ Strong-$P$

#### Theorem 2.1 (Residual-Complement Kernel Sufficient Condition)
Let $D = (V, A)$ be **any** finite loopless source-free digraph and let $Q_0 \in \mathcal{QK}(D)$. If the induced subdigraph $H = D - Q_0$ admits a kernel $Q_1$, then $(Q_0, Q_1)$ is a Strong-$P$ pair of $D$.

**Proof.**
1. $Q_1 \subseteq V(H) = V \setminus Q_0$, so $Q_0 \cap Q_1 = \emptyset$, and $Q_1$ is independent in $D$.
2. Since $Q_1$ is a kernel of $H$, $N^+_D[Q_1] \supseteq N^+_H[Q_1] = V \setminus Q_0$, so $N^+_D[Q_0] \cup N^+_D[Q_1] \supseteq Q_0 \cup (V \setminus Q_0) = V$.
3. Every $q \in Q_0$ has an in-neighbor $u \in V \setminus Q_0$ (as $D$ is source-free and $Q_0$ is independent). Since $u \in V \setminus Q_0 = N^+_H[Q_1] \subseteq N^+_D[Q_1]$, we have $q \in N^+_D(u) \subseteq N^2_D[Q_1]$. Thus $Q_1 \in \mathcal{QK}(D)$. $\square$

*Significance for $\Delta^- \le 2$:* By Lemma 1.1, in $H = D - Q_0$, every $v \in N^+_D(Q_0)$ has $d^-_H(v) \le 1$, and every $u \in R_0$ has $d^-_{R_0}(u) \le 1$. Empirically, **150/150** diverse $\Delta^- \le 2$ SF digraphs in `verify_all.py` possess a QK $Q_0$ for which $D - Q_0$ has a kernel. Proving unconditionally that every $\Delta^- \le 2$ SF digraph has a QK $Q_0$ with a kernel in $D - Q_0$ would immediately prove Strong-$P$ (and SQK) for all $\Delta^- \le 2$ SF digraphs.

#### Theorem 2.2 (Exact Two-Set Obstruction Characterization & 1-Cover Corollary)
Let $D$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$, let $Q_0 \in \mathcal{QK}(D)$, and suppose $D[R_0]$ is odd-cycle-free so it admits a kernel $K_1 \subseteq R_0$ (constructible in $O(|V|)$ time since $\Delta^-(D[R_0]) \le 1$). Let
$$U_0 = N^+_D(Q_0) \setminus N[K_1], \qquad B_0 = \bigl(N^+_D(Q_0) \cap N^-_D(K_1)\bigr) \setminus N^+_D(K_1),$$
let $W_0$ be any QK of $D[U_0]$ (constructible in $O(|V|)$ time since $\Delta^-(D[U_0]) \le 1$), and set $Q_1 = K_1 \cup W_0$. Then:
1. $Q_1$ is independent in $D$, $Q_0 \cap Q_1 = \emptyset$, and $N^+_D[Q_0] \cup N^+_D[Q_1] = V(D)$.
2. $V(D) \setminus (Q_0 \cup B_0) \subseteq N^2_D[Q_1]$.
3. **Exact Iff:** $(Q_0, Q_1)$ is a Strong-$P$ pair **if and only if** $Q_0 \cup B_0 \subseteq N^2_D[Q_1]$.
4. **1-Cover Sufficient Corollary:** If $Q_0 \subseteq N^+_D(Q_1)$, then $(Q_0, Q_1)$ is unconditionally a Strong-$P$ pair.

**Proof.**
1. $K_1 \subseteq R_0$ and $W_0 \subseteq U_0 \subseteq N^+_D(Q_0)$ are disjoint from $Q_0$ and from each other; since $U_0 \cap N[K_1] = \emptyset$, there are no arcs in either direction between $K_1$ and $W_0$, so $Q_1$ is independent. Because $K_1$ is a kernel of $D[R_0]$, $R_0 \subseteq N^+_D[K_1] \subseteq N^+_D[Q_1]$, hence $N^+_D[Q_0] \cup N^+_D[Q_1] \supseteq N^+_D[Q_0] \cup R_0 = V(D)$.
2. Partition $V(D) = Q_0 \sqcup R_0 \sqcup \bigl(N^+_D(Q_0) \cap N^+_D(K_1)\bigr) \sqcup U_0 \sqcup B_0$. Every vertex in $R_0 \cup (N^+_D(Q_0) \cap N^+_D(K_1))$ lies in $N^+_D[K_1] \subseteq N^+_D[Q_1]$. Every vertex in $U_0$ lies in $N^2_{D[U_0]}[W_0] \subseteq N^2_D[Q_1]$. Thus only $Q_0 \cup B_0$ can fail to be 2-reached by $Q_1$.
3. Immediate from (1) and (2).
4. If $Q_0 \subseteq N^+_D(Q_1)$, then $Q_0 \subseteq N^+_D[Q_1] \subseteq N^2_D[Q_1]$, and every $v \in B_0 \subseteq N^+_D(Q_0)$ has an in-neighbor $q \in Q_0 \subseteq N^+_D(Q_1)$, so $v \in N^2_D[Q_1]$. Apply (3). $\square$

In `verify_all.py`, **150/150** diverse $\Delta^- \le 2$ SF digraphs admit a QK $Q_0$ closing via the 1-cover corollary (and exact iff holds with 0 exceptions across every QK).

#### Theorem 2.3 (Odd-Cycle-in-$R_0$ Structural Rigidity)
Let $D$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$, and let $Q_0 \in \mathcal{QK}(D)$ be an **inclusion-maximal** QK (no $u \in V \setminus Q_0$ satisfies $Q_0 \cup \{u\} \in \mathcal{QK}(D)$). If $D[R_0]$ contains an odd directed cycle $C = (u_0 \to u_1 \to \dots \to u_{2m} \to u_0)$ ($m \ge 1$), then:
1. For every $u_i \in C$, $d^-_D(u_i) = 2$ and $N^-_D(u_i) = \{u_{i-1}, v_i\}$ with $v_i \in N^+_D(Q_0)$.
2. Every $u_i \in C$ has an outgoing arc into $Q_0$: $N^+_D(u_i) \cap Q_0 \ne \emptyset$.
3. $|N^+_D(C) \cap Q_0| \ge \lceil |C| / 2 \rceil \ge 2$. In particular, if $Q_0 = \{q\}$ is a singleton inclusion-maximal QK (a king), then $D[R_0]$ is **automatically odd-cycle-free** (hence admits a kernel $K_1$).

**Proof.**
1. Each $u_i \in R_0$ has in-neighbor $u_{i-1} \in R_0$ and (since $Q_0$ is a QK) at least one in-neighbor $v_i \in N^+_D(Q_0)$. Since $R_0 \cap N^+_D(Q_0) = \emptyset$ and $d^-_D(u_i) \le 2$, $N^-_D(u_i) = \{u_{i-1}, v_i\}$.
2. Since $u_i \in R_0 = V \setminus N^+_D[Q_0]$, no arc goes from $Q_0$ to $u_i$. If also $N^+_D(u_i) \cap Q_0 = \emptyset$, then $Q_0 \cup \{u_i\}$ is independent and still 2-reaches $V(D)$, contradicting inclusion-maximality of $Q_0$.
3. By (2), at least $|C|$ arcs leave $C$ and enter $Q_0$. Each $q \in Q_0$ has $d^-_D(q) \le 2$, so by pigeonhole $|N^+_D(C) \cap Q_0| \ge \lceil |C| / 2 \rceil \ge \lceil 3/2 \rceil = 2$. $\square$

**Honest Status of Target 2:** Universal Strong-$P$ for all $\Delta^- \le 2$ SF digraphs remains **open**; Theorems 2.1–2.3 isolate the exact remaining hurdle: proving unconditionally that every $\Delta^- \le 2$ SF digraph admits a QK $Q_0$ for which $D - Q_0$ has a kernel (or for which $Q_1 = K_1 \cup W_0$ satisfies $Q_0 \cup B_0 \subseteq N^2_D[Q_1]$).

---

## Target 3: Unconditional $|B| = 4$ $C_4$-Proxy-Cycle Closure ($\alpha(D) \le 2$)

Let $D = (V, A)$ be a finite loopless source-free digraph with $\alpha(D) \le 2$, $|B| = 4$ ($B = V \setminus K(D) = \{b_0, b_1, b_2, b_3\}$), such that $G_{\mathrm{proxy}}[B]$ contains the directed 4-cycle $b_0 \Rightarrow b_1 \Rightarrow b_2 \Rightarrow b_3 \Rightarrow b_0$.
By the Induced-$C_4$ Proxy-Cycle Lemma (Lane 216 / Lane 220), $D[B]$ is the chordless, digon-free directed 4-cycle
$$b_1 \to b_0 \to b_3 \to b_2 \to b_1,$$
with maximal independent sets $I_0 = \{b_0, b_2\}$ and $I_1 = \{b_1, b_3\}$.
Partition $K = K(D)$ into three disjoint classes:
- $K^{(0)} = \{k \in K : N^-_D(k) \cap B = \emptyset\}$,
- $K^{(2)} = \{k \in K : N^-_D(k) \cap I_0 \ne \emptyset \text{ and } N^-_D(k) \cap I_1 \ne \emptyset\}$,
- $K^{(1)} = K \setminus (K^{(0)} \cup K^{(2)})$.

### Lemma 3.1 (14-Orbit King-to-$C_4$ Classification & Deterministic QK Upgrades)
Every king $k \in K$ realizes one of **50** valid $(N^-(k) \cap B,\ N^+(k) \cap B)$ patterns (forming **14** rotation orbits under $\mathbb{Z}_4$). Moreover:
1. **($K^{(0)}$ Full-$B_P$ Upgrade):** Every $x \in K^{(0)}$ has $N^+(x) \cap I_0 \ne \emptyset$ and $N^+(x) \cap I_1 \ne \emptyset$. Hence $B_P \setminus N^+(x)$ is either $\emptyset$, a singleton $\{b\}$, or an adjacent pair $\{b_{i+1}, b_i\}$ with $b_{i+1} \to b_i$. Defining the single QK
   $$\mu_x := \begin{cases} \{x\} & \text{if } B_P \subseteq N^+(x), \\ \{x, b\} & \text{if } B_P \setminus N^+(x) = \{b\}, \\ \{x, b_{i+1}\} & \text{if } B_P \setminus N^+(x) = \{b_{i+1}, b_i\} \text{ with } b_{i+1} \to b_i, \end{cases}$$
   we have: $\mu_x$ is a valid QK of $D$, $B_P \subseteq N^+_D[\mu_x]$ (100% 1-coverage of $B_P$), and $m(\mu_x) = m(x)$ (zero penalty on $B \cap M$, since any added vertex lies in $B_P$ which is disjoint from $M$).
2. **($K^{(1)}$ 50/50-$B$ Upgrade):** Every $y \in K^{(1)}$ has a **unique** in-neighbor $b_i \in B$ ($N^-(y) \cap B = \{b_i\}$), satisfies $y \to b_{i-1}$, and is **non-adjacent** to $b_{i+1}$ (indices mod 4). Defining the 50/50 QK distribution
   $$\mu_y := \begin{cases} \frac{1}{2}\{y, b_{i+1}\} + \frac{1}{2}\{y\} & \text{if } y \to b_{i+2}, \\ \frac{1}{2}\{y, b_{i+1}\} + \frac{1}{2}\{y, b_{i+2}\} & \text{if } y \not\to b_{i+2}, \end{cases}$$
   every QK in $\mathrm{supp}(\mu_y)$ is valid, every $b \in B$ has $\Pr_{\mu_y}[b \in N^+_D[Q]] \ge \frac{1}{2}$, and every $b \in B$ has $\Pr_{\mu_y}[b \in Q] \le \frac{1}{2}$.

**Proof.**
- For $x \in K^{(0)}$: since $\alpha(D) \le 2$ and $I_0 = \{b_0, b_2\}$ is independent, $x$ is adjacent to at least one vertex of $I_0$; since $N^-(x) \cap B = \emptyset$, $x$ must have an out-neighbor in $I_0$, and similarly in $I_1$. Thus $B \setminus N^+(x)$ contains at most one vertex of $I_0$ and at most one of $I_1$; if it has size 2, those two vertices are adjacent on $C_4$, so the tail $b_{i+1}$ beats the head $b_i$. Because $x \in K^{(0)}$ has no arcs from $B$, $x$ is non-adjacent to every $b \in B \setminus N^+(x)$; and because $x$ is a king, $\{x, b\}$ is automatically a QK.
- For $y \in K^{(1)}$: WLOG $N^-(y) \cap B \subseteq \{b_0, b_2\}$ and is non-empty. If both $b_0 \to y$ and $b_2 \to y$, then $b_0 \Rightarrow b_1$ forbids $y \to b_1$, and $b_2 \Rightarrow b_3$ forbids $y \to b_3$; since $N^-(y) \cap \{b_1, b_3\} = \emptyset$, $\{y, b_1, b_3\}$ would be an independent set of size 3, contradicting $\alpha(D) \le 2$. Hence $N^-(y) \cap B = \{b_i\}$ is a singleton. Then $b_i \Rightarrow b_{i+1}$ gives $y \not\to b_{i+1}$, so $y$ is non-adjacent to $b_{i+1}$. By $\alpha(D) \le 2$ on $\{y, b_{i+1}, b_{i-1}\}$, $y$ must be adjacent to $b_{i-1}$, so $y \to b_{i-1}$.
  - In $\{y, b_{i+1}\}$: $y$ covers $b_{i-1}$ and $b_{i+1}$ covers $\{b_{i+1}, b_i\}$ (since $b_{i+1} \to b_i$).
  - If $y \to b_{i+2}$, then $\{y, b_{i+1}\}$ covers all of $B$ and $\{y\}$ covers $\{b_{i-1}, b_{i+2}\}$, so $\frac{1}{2}\{y, b_{i+1}\} + \frac{1}{2}\{y\}$ covers every $b \in B$ with prob $\ge \frac{1}{2}$ and puts $b_{i+1}$ in $Q$ with prob $\frac{1}{2}$.
  - If $y \not\to b_{i+2}$, then $y$ is non-adjacent to $b_{i+2}$ (so $\{y, b_{i+2}\}$ is a QK covering $\{b_{i-1}, b_{i+2}, b_{i+1}\}$ since $b_{i+2} \to b_{i+1}$), and $\frac{1}{2}\{y, b_{i+1}\} + \frac{1}{2}\{y, b_{i+2}\}$ covers $b_{i-1}, b_{i+1}$ with prob 1 and $b_i, b_{i+2}$ with prob $\frac{1}{2}$, while each $b \in B$ enters $Q$ with prob $\le \frac{1}{2}$. $\square$

### Lemma 3.2 (Universal $\alpha(D) \le 2$ Weighted 1-Cover Lemma)
Let $D$ be any digraph with $\alpha(D) \le 2$, $X \subseteq V(D)$ non-empty, and $w : X \to \mathbb{Q}_{>0}$. For each $x \in X$, let $I_x = \{y \in X \setminus \{x\} : x, y \text{ non-adjacent}\}$. Set $S_x = \{x\}$ if $I_x = \emptyset$, and otherwise pick $y_x \in I_x$ maximizing $w(N^+[y_x] \cap I_x)$ and set $S_x = \{x, y_x\}$. Defining $\sigma_X$ by sampling $x \in X$ with probability $w(x)/w(X)$ and outputting $S_x$, every $S_x$ is an independent set of size $\le 2$ in $X$ and:
$$\mathbb{E}_{S \sim \sigma_X}[w(N^+_D[S] \cap X)] \ge \frac{1}{2} w(X) + \frac{\sum_{x \in X} w(x)^2}{2 w(X)} > \frac{1}{2} w(X).$$

**Proof.** Since $\alpha(D) \le 2$, $D[I_x]$ is semicomplete, so weighted tournament 1-cover gives $w(N^+[y_x] \cap I_x) \ge \frac{1}{2} w(I_x)$. Summing over all $x \in X$:
- Diagonal pairs $(x, x)$ contribute $\sum_x w(x)^2 / w(X)$.
- Unordered adjacent pairs $\{x, z\}$ have $x \to z$ or $z \to x$, contributing at least $w(x) w(z) / w(X)$.
- Non-adjacent pairs: $\sum_{x \in X} \frac{w(x)}{w(X)} w(N^+[y_x] \cap I_x) \ge \frac{1}{2 w(X)} \sum_{x \in X} \sum_{z \in I_x} w(x) w(z) = \sum_{\{x, z\} \text{ non-adj}} \frac{w(x) w(z)}{w(X)}$.
Summing all three gives $\frac{1}{w(X)} \bigl(\sum_x w(x)^2 + \sum_{\{x,z\}} w(x) w(z)\bigr) = \frac{1}{2} w(X) + \frac{\sum w(x)^2}{2 w(X)} > \frac{1}{2} w(X)$. $\square$

### Theorem 3.1 (Unconditional $|B| = 4$ $C_4$-Proxy-Cycle Closure for Semicomplete $K$)
Let $D = (V, A)$ be a finite loopless source-free digraph with $\alpha(D) \le 2$, $|B| = 4$, $G_{\mathrm{proxy}}[B]$ containing a directed $C_4$, and $D[K]$ semicomplete (arbitrary $|K| \ge 0$, arbitrary digons and sinks). Then $D$ satisfies **JSS** (for all disjoint $P, M \subseteq V$ and all weights $p, m \ge 0$, including $K^{(0)} \cap M \ne \emptyset$, $B \cap M \ne \emptyset$, and zero $m$-surplus).

**Proof.** Let $B_P = B \cap P$, $K_P = K \cap P$.

- **Case 0 ($P = \emptyset$, $m(V) > 0$):**
  - If $|K| \ge 2$: pick distinct $k_1, k_2 \in K$; $\nu = \frac{1}{2}\{k_1\} + \frac{1}{2}\{k_2\}$ has $\Pr[v \in Q] \le \frac{1}{2}$ for all $v$, so $\Phi(\nu) \ge 0$.
  - If $|K| = 0$: $\nu = \frac{1}{2} I_0 + \frac{1}{2} I_1$ has $\Pr[v \in Q] = \frac{1}{2}$, so $\Phi(\nu) = 0$.
  - If $|K| = 1$, say $K = \{k\}$: since $D$ is source-free, $k \notin K^{(0)}$. If $k \in K^{(2)}$, both $I_0, I_1$ are QKs and $\frac{1}{2} I_0 + \frac{1}{2} I_1$ gives $\Phi \ge 0$. If $k \in K^{(1)}$ with unique in-neighbor $b_i \in B$, then $\{k, b_{i+1}\}$ and $\{b_i, b_{i+2}\}$ are disjoint QKs, giving $\Phi \ge 0$.

- **Case 1 ($B_P = \emptyset$, $K_P \ne \emptyset$):** Lemma 3.2 on $X = K_P$ yields $\sigma_{K_P}$ supported on QKs disjoint from $M$ with $\Phi(\sigma_{K_P}) > 0$.

- **Case 2 ($B_P \ne \emptyset$, $K_P = \emptyset$):**
  - If both $I_0, I_1$ are QKs: $\nu_B = \frac{1}{2} I_0 + \frac{1}{2} I_1$ gives $\Pr[b \in N^+[Q]] = 1$ for all $b \in B_P$ and $\Pr[v \in Q] \le \frac{1}{2}$ for all $v \in V$, so $\Phi(\nu_B) \ge \frac{1}{2} p(B_P) > 0$.
  - Otherwise, some $k_0 \in K^{(0)}$ is not 2-reached by $I_0$ or $I_1$ (hence $K^{(0)} \ne \emptyset$). Because $N^-(k_0) \cap B = \emptyset$ and $D$ is source-free, $k_0$ has an in-neighbor in $K$, so $|K| \ge 2$. Pick any $x \in K \setminus \{k_0\}$ and set $\nu = \frac{1}{2} \mu_{k_0} + \frac{1}{2} \{x\}$. Every $b \in B_P$ has $\Pr[b \in N^+[Q]] \ge \frac{1}{2}$ (from $\mu_{k_0}$), and every $v \in M$ has $\Pr[v \in Q] \le \frac{1}{2}$ (since $x \ne k_0$ and $\mu_{k_0}$ only adds vertices in $B_P$, disjoint from $M$). Thus $\Phi(\nu) \ge 0$.

- **Case 3 ($B_P \ne \emptyset$, $K_P \ne \emptyset$):** Define the upgraded king distribution $\mu^{\mathrm{up}}_{K_P}$ by sampling $x \in K_P$ with probability $p(x)/p(K_P)$ and outputting $\mu_x$ if $x \in K^{(0)}_P \cup K^{(1)}_P$, or $\{x\}$ if $x \in K^{(2)}_P$.
  - Since $D[K_P]$ is semicomplete, $\mathbb{E}[p(N^+[Q] \cap K_P)] \ge \frac{1}{2} p(K_P) + \frac{\sum_{x \in K_P} p(x)^2}{2 p(K_P)}$.
  - On $M$: every $v \in M \cap K$ has $\Pr[v \in Q] = 0$, and every $v \in M \cap B$ has $\Pr[v \in Q] \le \frac{p(K^{(1)}_P)}{p(K_P)} \cdot \frac{1}{2} \le \frac{1}{2}$ (by Lemma 3.1), so $M$ contributes $\ge \frac{1}{2} m(K) \ge 0$.
  - On $B_P$: $x \in K^{(0)}_P$ gives 100% coverage ($+\frac{1}{2} p(B_P)$), $x \in K^{(1)}_P$ gives $\ge 50\%$ coverage ($\ge 0$), and $x \in K^{(2)}_P$ gives $\ge 0\%$ ($-\frac{1}{2} p(B_P)$).
  Hence:
  $$\Phi_{p, m}(\mu^{\mathrm{up}}_{K_P}) \ge \frac{p(K^{(0)}_P) - p(K^{(2)}_P)}{2 p(K_P)} \cdot p(B_P) + \frac{\sum_{x \in K_P} p(x)^2}{2 p(K_P)} + \frac{1}{2} m(K).$$

  - **Subcase 3.1 ($p(K^{(0)}_P) \ge p(K^{(2)}_P)$):** $\Phi_{p, m}(\mu^{\mathrm{up}}_{K_P}) > 0$ immediately.
  - **Subcase 3.2 ($p(K^{(2)}_P) > p(K^{(0)}_P)$):** Note that any $k_0 \in K^{(0)}$ missed by $I_0 = \{b_0, b_2\}$ cannot receive an arc from any $z \in K^{(2)} \cup K^{(1, \mathrm{even})}$ (where $K^{(1, \mathrm{even})} = \{y \in K^{(1)} : N^-(y) \cap I_0 \ne \emptyset\}$), because every such $z$ lies in $N^+(I_0)$ and $z \to k_0$ would put $k_0 \in N^2[I_0]$. Since $D[K]$ is semicomplete, **$k_0 \to K^{(2)} \cup K^{(1, \mathrm{even})}$**. Symmetrically, any $k_0' \in K^{(0)}$ missed by $I_1$ satisfies **$k_0' \to K^{(2)} \cup K^{(1, \mathrm{odd})}$**.
    - **Subcase 3.2A (Both $I_0, I_1$ are QKs):** $\nu_B = \frac{1}{2} I_0 + \frac{1}{2} I_1$ gives:
      $$\Phi_{p, m}(\nu_B) = \frac{1}{2} p(B_P) + \frac{1}{2}\bigl(p(K^{(2)}_P) - p(K^{(0)}_P)\bigr) + \frac{1}{2} m(K) > \frac{1}{2} p(B_P) > 0.$$
    - **Subcase 3.2B ($I_1$ is a QK, $I_0$ misses $k_0 \in K^{(0)}$; symmetric if $I_0$ is a QK):** Set $\nu = \frac{1}{2} I_1 + \frac{1}{2} \mu_{k_0}$. Every $v \in M$ has $\Pr[v \in Q] \le \frac{1}{2}$. Both $I_1$ and $\mu_{k_0}$ cover 100% of $B_P$ and 100% of $K^{(2)}_P$; $I_1$ covers $K^{(1, \mathrm{odd})}_P$ and $\mu_{k_0}$ covers $K^{(1, \mathrm{even})}_P$ (so every $y \in K^{(1)}_P$ has prob $\ge \frac{1}{2}$). Hence:
      $$\Phi_{p, m}(\nu) \ge \frac{1}{2} p(B_P) + \frac{1}{2}\bigl(p(K^{(2)}_P) - p(K^{(0)}_P)\bigr) > \frac{1}{2} p(B_P) > 0.$$
    - **Subcase 3.2C1 ($I_0$ misses $k_0$, $I_1$ misses $k_0'$ with $k_0 \ne k_0'$):** Set $\nu = \frac{1}{2} \mu_{k_0} + \frac{1}{2} \mu_{k_0'}$. Since $k_0 \ne k_0'$, every $v \in M$ has $\Pr[v \in Q] \le \frac{1}{2}$; both cover 100% of $B_P$ and $K^{(2)}_P$; together they cover $K^{(1)}_P$ with prob $\ge \frac{1}{2}$. Hence:
      $$\Phi_{p, m}(\nu) \ge \frac{1}{2} p(B_P) + \frac{1}{2}\bigl(p(K^{(2)}_P) - p(K^{(0)}_P)\bigr) > \frac{1}{2} p(B_P) > 0.$$
    - **Subcase 3.2C2 ($I_0$ and $I_1$ miss the same $k_0 \in K^{(0)}$):** Then $k_0 \to K^{(1)} \cup K^{(2)}$, so $\mu_{k_0}$ covers 100% of $B_P \cup K^{(1)}_P \cup K^{(2)}_P$.
      - If $k_0 \notin M$: $\Phi_{p, m}(\mu_{k_0}) \ge \frac{1}{2} p(B_P) + \frac{1}{2} p(K^{(1)}_P) + \frac{1}{2}(p(K^{(2)}_P) - p(K^{(0)}_P)) > 0$.
      - If $k_0 \in M$ (so $k_0 \notin K_P$): set $\nu = \frac{1}{2} \mu_{k_0} + \frac{1}{2} \mu^{\mathrm{up}}_{K_P}$. Every $v \in M$ has $\Pr[v \in Q] \le \frac{1}{2}$ (specifically $\frac{1}{2}$ for $k_0$, $0$ for $M \cap K \setminus \{k_0\}$, $\le \frac{1}{4}$ for $M \cap B$). On $P$:
        $$\mathbb{E}_\nu[p(N^+[Q])] > \frac{1}{2}\bigl(p(B_P) + p(K^{(1)}_P) + p(K^{(2)}_P)\bigr) + \frac{1}{2}\left(\frac{1}{2} p(K_P)\right) = \frac{1}{2} p(V) + \frac{1}{4}\bigl(p(K^{(1)}_P) + p(K^{(2)}_P) - p(K^{(0)}_P)\bigr) > \frac{1}{2} p(V),$$
        giving $\Phi_{p, m}(\nu) > 0$. $\square$

Verified constructively (zero search, exact deterministic formula) on **240/240** exact `Fraction` instances (120 zero-$m$-surplus + 120 heavy-$M$ including $K^{(0)} \cap M$ and $B \cap M$, $|K| \in \{1 \dots 7\}$) in `verify_all.py`.

### Remaining Open Subcases for 100% Unconditional $|B| = 4$ Closure ($\alpha(D) \le 2$)
1. **$C_4$-proxy-cycle with non-semicomplete $K$:** Specifically, handling non-adjacent pairs $(x, y)$ between $K^{(0)}_P$ and $K^{(1)}_P \cup K^{(2)}_P$ when $K^{(0)}$ has a vertex $k_0 \in M$ non-adjacent to $K^{(2)}_P$.
2. **Acyclic $G_{\mathrm{proxy}}[B]$ with $M$-king-only proxies:** When some $b \in B_P$ has all 1-step king proxies in $K \cap M$ (violating Theorem 1.5's $z_b \notin M$ hypothesis).
3. **Length-$\ge 2$ proxy chains with non-adjacency:** $b_0 \Rightarrow b_1 \Rightarrow z$ where $K_P \not\subseteq N[b_1]$ (identified in Lane 220 Sharp Catch #1 `W4_ChainNonAdj`).

---

## Reproducibility

```bash
python3 scratch/sqk-lane-audit-l220-and-universal-dminus2-strongp/verify_all.py
```

Observed output (exit code 0):
- Target 1: `[1.1]` 120 digraphs / 1,414 QKs PASS; `[1.2]` 80/80 PASS; `[1.3]` 80/80 + `W6_NK1_Only` PASS; `[1.4]` $D_4 \dots D_{10}$ PASS; `[1.5]` 80/80 + `z_in_M` PASS.
- Target 2: `[2.1]` 150/150 PASS; `[2.2]` 150/150 (150/150 1-cover) PASS; `[2.3]` 5/5 inclusion-maximal odd-$R_0$ QKs PASS.
- Target 3: `[3.1]` 50 patterns / 14 orbits PASS; `[3.2]` 100/100 PASS; `[3.3]` 120/120 zero-$m$ + 120/120 heavy-$M$ (240/240) PASS.
