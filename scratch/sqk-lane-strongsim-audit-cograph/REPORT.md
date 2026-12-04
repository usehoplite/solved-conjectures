# Lane Report: Independent Audit of Lane 131 Theorems 1.1 & 1.2, New 3-Cycle Fan `StrongSim(D)` Reduction, and Depth $\ge 3$ Cograph Lifting

## Executive Summary

1. **Target 1A — Independent Line-by-Line Audit of Lane 131 (`sc_85070a6075e4a1682a02bc92ed2a385a9dcdb2d954520abcb801dba1b03463bf`) Theorems 1.1 & 1.2: 100% AIRTIGHT.**
   - Verified every step, edge case ($S_2 = \emptyset$, $S_2 = V_2$, $|S_2| \ge 2$, $p_2 = 0$, both branches of $B_{\mathrm{self}}^{(2)}$), and exact class scope of Theorem 1.1 (Transitive-Out Arc Deletion) and Theorem 1.2 (2-Vertex-Connectedness via Lemma 1.2A Source-Contraction `zero_c_split` + 3-Bucket Coupling).
   - Exact class scope of Theorem 1.2: holds in **every hereditary class closed under contracting an independent source set to a single source**, which includes Universal (all finite loopless digraphs), oriented digraphs, bounded in-degree $\Delta^- \le k$, and $k$-acyclic ($\vec{\chi} \le k$) digraphs, while not preserving $\Delta^+ \le k$ or undirected $\chi \le k$ in general.
2. **Target 1B — NEW Unconditional Minimum-Counterexample Reduction for Universal `StrongSim(D)` (and Every Hereditary Class):**
   - **Theorem 1.3 (3-Cycle Fan / Out-Degree-1 $w$-Dominating Reduction):** Let $\mathcal{F}$ be any hereditary class of finite loopless digraphs (arbitrary digons and sinks allowed), and let $D \in \mathcal{F}$ be source-free. If $v \in V(D)$ has $N^+_D(v) = \{w\}$ and $N^-_D(v) \subseteq N^+_D(w)$ (arbitrary $d^-_D(v) \ge 1$ and arbitrary $d^-_D(w) \ge 1$), then Forced-Seed `StrongSim(D - \{v\}, Src(D - \{v\}))` $\implies$ `StrongSim(D)`.
   - Combined with Lane 131 Theorem 1.1, in any minimum-$(|V|, |A|)$ counterexample to Universal `StrongSim(D)`, no vertex $v$ with $d^+(v) = 1$ ($v \to w$) and $d^-(v) \ge 2$ can have $w$ adjacent to all of $N^-(v)$, and no degree-$(1,1)$ vertex can lie on a directed 3-cycle $u \to v \to w \to u$.
3. **Target 2 — Depth $\ge 3$ Cographs & Arbitrary-Depth Complete Joins:**
   - **Theorem 2.1 (Dominating-Side Complete-Join Lifting, arbitrary depth, digons & sinks):** If $C = H_1 \bowtie H_2$ is a source-free complete join with $H_1$ non-independent, $V(H_2) \subseteq N^+_C(u)$ for all $u \in V(H_1)$, and $H_1$ satisfying Forced-Seed `StrongSim(H_1, Src(H_1))`, then `StrongSim(C)` holds directly via $\mu_1$ itself.
   - **Theorem 2.2 (QK-Quotient Semicomplete Lifting, arbitrary depth, digons & sinks):** For any source-free complete join $C = H_1 \bowtie \dots \bowtie H_k$ ($k \ge 2$) of source-free `StrongSim` digraphs $H_i$ with distributions $\lambda_i$, if the QK-quotient $S_{\mathrm{QK}}$ ($i \to j \iff \forall Q \in \mathrm{supp}(\lambda_i),\ H_j \subseteq N^+_C(Q)$) is source-free semicomplete (allowing arbitrary non-uniform mixed cross-arcs), then `StrongSim(C)` holds via Lane 122 Lemma B1's Half-Self distribution $\nu$ on $S_{\mathrm{QK}}$.
   - **Explicit Depth-3 Cograph Witness & Sharpness:** $C_{10}^{P_7} = (P_7 \sqcup \{a\}) \bowtie \{b, c\}$ ($n = 10$, oriented SC depth-3 cograph with $k = 2$ co-components) has 0 QKs inside $H_2$ and 0 2-Disjoint-QK $N^+$-Covers, yet satisfies `StrongSim` with exact $\beta_{\mathrm{strong}} = 1/2$.
   - **Finite Search Evidence (not proof):** 0 / 13,368 SA failures of Disjoint-Pair `StrongSim` on depth $\ge 3$ SC cographs ($n = 6 \dots 11$, oriented & digons, $\min = 1/2$); 3,937 / 5,000 (78.7%) of depth $\ge 3$ SC cographs have an out-kernel with a disjoint QK (closed in 2 lines by Lane 129 Theorem 4); 2,236 / 2,236 tested out-kernel-free depth-3 SC cographs had $\beta_{\mathrm{strong}} \ge 2/3$. Full unconditional `StrongSim(D)` for arbitrary-depth cographs without an out-kernel and with non-semicomplete $S_{\mathrm{QK}}$ remains open.

---

## Part 1 — Independent Line-by-Line Audit of Lane 131 Theorems 1.1 & 1.2

### 1.1 Audit of Theorem 1.1 (Transitive-Out Arc Deletion) — **100% AIRTIGHT**

**Statement (Lane 131):** Let $D$ be a finite loopless source-free digraph (digons and sinks allowed), and let $u \to v \in A(D)$ satisfy $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$. Let $D' := D - (u \to v)$. Then $D'$ is source-free and `StrongSim(D')` $\implies$ `StrongSim(D)`.

**Audit Check:**
1. *Source-freeness of $D'$:* Only $d^-(v)$ decreases (by $1$), so $d^-_{D'}(v) = d^-_D(v) - 1 \ge 1$.
2. *Pushforward map:* Given $\lambda' \in \Delta(\mathcal{Q}(D'))$, map $Q \mapsto \tilde{Q} := Q \setminus \{v\}$ if $\{u, v\} \subseteq Q$ and $\tilde{Q} := Q$ otherwise.
3. *Independence in $D$:* $A(D) = A(D') \cup \{u \to v\}$. If $v \to u \in A(D)$ (digon), then $v \to u \in A(D')$ already prevents $\{u, v\} \subseteq Q$. Otherwise, removing $v$ whenever $\{u, v\} \subseteq Q$ destroys the sole possible new arc $u \to v$.
4. *Closed out-neighborhood monotonicity ($N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}]$):* Trivial if $\tilde{Q} = Q$. If $\{u, v\} \subseteq Q$, then $u \in \tilde{Q}$, $v \in N^+_D(u) \subseteq N^+_D[u]$, and $N^+_{D'}(v) = N^+_D(v) \subseteq N^+_D[u]$, so $N^+_{D'}[v] \subseteq N^+_D[u] \subseteq N^+_D[\tilde{Q}]$.
5. *2-domination and marginals:* From $N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}]$ and $A(D') \subseteq A(D)$, one more out-step gives $V(D) = N^{++}_{D'}[Q] \subseteq N^{++}_D[\tilde{Q}]$, so $\tilde{Q} \in \mathcal{Q}(D)$. Also $\tilde{Q} \subseteq Q \implies \Pr[x \in \tilde{Q}] \le \Pr[x \in Q] \le 1/2$, and $N^+_{D'}[Q] \subseteq N^+_D[\tilde{Q}] \implies \Pr[x \in N^+_D[\tilde{Q}]] \ge \Pr[x \in N^+_{D'}[Q]] \ge 1/2$.

Verified in `verify_all.py` Suite 1 on 40 exact `Fraction` instances (with digons and sinks).

### 1.2 Audit of Theorem 1.2 (2-Vertex-Connectedness) — **100% AIRTIGHT**

**Statement (Lane 131):** Let $\mathcal{F}$ be a hereditary class of finite loopless digraphs closed under contracting an independent set of sources to a single source. Every minimum-$|V(D)|$ (or minimum-$(|V|, |A|)$) counterexample $D \in \mathcal{F}$ to `StrongSim(D)` is **2-vertex-connected**.

**Line-by-Line Audit of Subtleties (a)–(e):**
Suppose $D$ is strongly connected with a cut-vertex $c$, so $V(D) = \{c\} \sqcup V_1 \sqcup V_2$ ($V_1, V_2 \neq \emptyset$, no arcs between $V_1$ and $V_2$). Both $D_1 = D[V_1 \cup \{c\}]$ and $D_2 = D[V_2 \cup \{c\}]$ are strongly connected of order $< |V(D)|$, so by minimality they admit `StrongSim` distributions $\lambda_1, \lambda_2$ with $p_i = \Pr_{\lambda_i}[c \in Q_i] \le 1/2$. WLOG $p_1 \le p_2$. Let $H_2 := D_2 - \{c\}$ and $S_2 := \mathrm{Src}(H_2) \subseteq N^+_{D_2}(c)$.

- **(a) Source status of $s^*$ in $H_2^* = H_2 / S_2$:** Because $S_2 = \mathrm{Src}(H_2)$ has no in-neighbors in $H_2$, contracting $S_2 \to s^*$ produces **no** in-arcs into $s^*$, so $s^* \in \mathrm{Src}(H_2^*)$. Conversely, every $x \in V_2 \setminus S_2$ had an in-neighbor $y \in V_2$ in $H_2$ (which stays $y \to x$ if $y \notin S_2$, or becomes $s^* \to x$ if $y \in S_2$), so $\mathrm{Src}(H_2^*) = \{s^*\}$ **exactly**.
- **(b) Un-contraction independence & 1-domination equivalence:** For $Q^* \subseteq V(H_2^*)$ from Forced-Seed `StrongSim(H_2^*, \{s^*\})` (which forces $\Pr[s^* \in Q^*] = 1/2$ because $s^* \in N^+_{H_2^*}[Q^*] \iff s^* \in Q^*$), set $\Phi(Q^*) := (Q^* \setminus \{s^*\}) \cup S_2$ if $s^* \in Q^*$ and $Q^*$ otherwise. Since $N^+_{H_2^*}(s^*) = \bigcup_{u \in S_2} N^+_{H_2}(u)$ and $N^-_{H_2}(S_2) = \emptyset$, $\Phi(Q^*)$ is always independent in $H_2$, $u \in N^+_{H_2}[\Phi(Q^*)] \iff s^* \in Q^*$ for $u \in S_2$, and $x \in N^+_{H_2}[\Phi(Q^*)] \iff x \in N^+_{H_2^*}[Q^*]$ for $x \in V_2 \setminus S_2$. Thus $(\alpha_2, \beta_2)$ (pushforwards of $s^* \in Q^*$ and $s^* \notin Q^*$, each of mass $1/2$) satisfy all `zero_c_split` marginals.
- **(c) Both branches of $B_{\mathrm{self}}^{(2)}$ when paired with $E_2^{(1)}$ ($c \notin N^+_{D_1}[Q_1]$):**
  - Branch 1 ($\gamma \lambda_2|_{c \notin Q_2}$, mass $\gamma(1-p_2)$): Here $Q_2 \subseteq V_2$ and $Q_2 \in \mathcal{Q}(D_2)$, so $N^{++}_D[Q_2] \supseteq N^{++}_{D_2}[Q_2] = V_2 \cup \{c\}$ unconditionally inside $D$ (even if $Q_2$ 2-dominates $S_2$ via $Q_2 \to c \to S_2$, that 2-path lies in $D_2 \subseteq D$!).
  - Branch 2 ($(1-\gamma)\alpha_2$, mass $(1-\gamma)/2$): Here $S_2 \subseteq Q_2 \subseteq V_2$ and $Q_2$ 2-dominates $V_2 \setminus S_2$ inside $H_2$, so $N^{++}_D[Q_2] \supseteq V_2$ unconditionally.
  - Meanwhile, $B_\beta^{(2)} = (1-\gamma)\beta_2$ is paired **exclusively** with $E_1^{(1)}$ (where $c \in N^+_{D_1}(Q_1)$, so $Q_1 \to c \to S_2$ 2-dominates $S_2$, while $Q_2$ 2-dominates $V_2 \setminus S_2$).
  - Mass check: $M_{\mathrm{self}} = \gamma(1-p_2) + \frac{1-\gamma}{2} = \frac{1}{2} + \gamma(\frac{1}{2} - p_2) \ge \frac{1}{2} \ge r_1 = 1 - p_1 - q_1$, where $\gamma = p_1 / p_2 \in [0, 1]$ for $p_2 > 0$ (and $\gamma = 1$ for $p_2 = p_1 = 0$, giving $B_0^{(2)} = 0$ and $M_{\mathrm{self}} = 1 \ge r_1$).
- **(d) Degenerate cases $S_2 = \emptyset$ and $S_2 = V_2$:**
  - If $S_2 = \emptyset$: $H_2$ is already source-free of order $< |V(D)|$, so `StrongSim(H_2)` gives $\nu_2 \in \Delta(\mathcal{Q}(H_2))$; setting $\alpha_2 = \beta_2 = \frac{1}{2}\nu_2$ satisfies all `zero_c_split` axioms.
  - If $S_2 = V_2$: $H_2^* = \{s^*\}$ (order $1 < |V(D)|$), $\mu^* = \frac{1}{2}\delta_{\{s^*\}} + \frac{1}{2}\delta_\emptyset$, un-contracting to $\alpha_2 = \frac{1}{2}\delta_{V_2}$, $\beta_2 = \frac{1}{2}\delta_\emptyset$, which satisfies all `zero_c_split` axioms.
- **(e) Exact class scope:** Source-contraction $H_2 \mapsto H_2 / S_2$ preserves orientedness (since $d^-(s^*) = 0$ creates no digons), $\Delta^- \le k$ (in-degrees in $V_2 \setminus S_2$ can only stay equal or decrease), and $k$-acyclicity $\vec{\chi} \le k$ ($s^*$ lies in no directed cycle). It does **not** in general preserve $\Delta^+ \le k$ or undirected $\chi \le k$.

All 4 edge cases ($S_2 = \emptyset$, $S_2 = V_2$, $|S_2| = 2$, $p_2 = 0$) plus 25 random SC pairs verified in exact `Fraction` arithmetic in `verify_all.py` Suite 1.

---

## Part 2 — NEW Theorem 1.3: 3-Cycle Fan / Out-Degree-1 $w$-Dominating Reduction

**Theorem 1.3 (Unconditional, Any Hereditary Class, Arbitrary Digons & Sinks):**
Let $\mathcal{F}$ be any hereditary class of finite loopless digraphs, and let $D \in \mathcal{F}$ be source-free. Suppose $v \in V(D)$ satisfies:
1. $d^+_D(v) = 1$, say $N^+_D(v) = \{w\}$, and
2. $N^-_D(v) \subseteq N^+_D(w)$ (so $w \to u$ for every $u \in N^-_D(v)$; note $d^-_D(v) \ge 1$ and $d^-_D(w) \ge 1$ are arbitrary, and looplessness forces $w \notin N^-_D(v)$).

Let $H := D - \{v\} \in \mathcal{F}$. If $(H, \mathrm{Src}(H))$ satisfies Forced-Seed `StrongSim(H, Src(H))` (in particular, if every strongly connected proper induced subdigraph of $D$ satisfies `StrongSim`), then `StrongSim(D)` holds.

**Proof:**
Since $D$ is source-free and $N^+_D(v) = \{w\}$, we have $\mathrm{Src}(H) \subseteq \{w\}$ (with $\mathrm{Src}(H) = \{w\}$ iff $d^-_D(w) = 1$, and $\mathrm{Src}(H) = \emptyset$ iff $d^-_D(w) \ge 2$). Let $\mu$ be a Forced-Seed `StrongSim(H, Src(H))` distribution over independent sets $Q' \subseteq V(H)$ that 2-dominate $V(H) \setminus \mathrm{Src}(H)$, with $\Pr_\mu[x \in Q'] \le 1/2$ and $\Pr_\mu[x \in N^+_H[Q']] \ge 1/2$ for all $x \in V(H)$.

Because $w \to u$ for every $u \in N^-_D(v)$, no independent set $Q'$ of $H$ can contain both $w$ and a vertex of $N^-_D(v)$. Thus $\mu$ partitions into four pairwise disjoint events:
- $E_w := \{w \in Q'\}$ (probability $p_w \le 1/2$, with $p_w = 1/2$ if $w \in \mathrm{Src}(H)$),
- $E_{\mathrm{in}} := \{Q' \cap N^-_D(v) \neq \emptyset\}$ (probability $p_{\mathrm{in}}$),
- $E_{\mathrm{uncov}} := \{w \notin Q',\ N^-_D(v) \cap N^+_H[Q'] = \emptyset\}$ (probability $p_{\mathrm{uncov}}$),
- $E_{\mathrm{free}} := \{w \notin Q',\ Q' \cap N^-_D(v) = \emptyset,\ N^-_D(v) \cap N^+_H(Q') \neq \emptyset\}$ (probability $p_{\mathrm{free}}$).

Pick any $u_0 \in N^-_D(v)$ (nonempty since $D$ is source-free). Then $E_{\mathrm{uncov}} \subseteq \{u_0 \notin N^+_H[Q']\}$, so
$$p_{\mathrm{uncov}} \le 1 - \Pr_\mu[u_0 \in N^+_H[Q']] \le \frac{1}{2}.$$
On $E_{\mathrm{uncov}} \cup E_{\mathrm{free}}$, neither $w$ nor any vertex of $N^-_D(v)$ lies in $Q'$, so $Q' \cup \{v\}$ is **independent in $D$**. Define $\lambda$ from $\mu$ as follows:
- On $E_w$: keep $Q := Q'$. Since $w \in Q'$ and $w \to u_0 \to v$, $Q$ 2-dominates $v$ and contains $w$, so $Q \in \mathcal{Q}(D)$.
- On $E_{\mathrm{in}}$: keep $Q := Q'$. Some $u \in N^-_D(v) \cap Q'$ gives $u \to v \to w$, so $Q$ 1-dominates $v$ and 2-dominates $w$; hence $Q \in \mathcal{Q}(D)$.
- On $E_{\mathrm{uncov}} \cup E_{\mathrm{free}}$:
  - **Case 1 ($w \in \mathrm{Src}(H)$, i.e. $d^-_D(w) = 1$):** Here $p_w = 1/2$, so $p_{\mathrm{uncov}} + p_{\mathrm{free}} = 1/2 - p_{\mathrm{in}} \le 1/2$. Set $Q := Q' \cup \{v\}$ on **all** of $E_{\mathrm{uncov}} \cup E_{\mathrm{free}}$. Then $v \in Q$ and $v \to w$ 1-dominates $w$, so $Q \in \mathcal{Q}(D)$. For $v$: $\Pr_\lambda[v \in Q] = 1/2 - p_{\mathrm{in}} \le 1/2$ and $\Pr_\lambda[v \in N^+_D[Q]] = p_{\mathrm{in}} + (1/2 - p_{\mathrm{in}}) = 1/2$.
  - **Case 2 ($w \notin \mathrm{Src}(H)$, i.e. $d^-_D(w) \ge 2$):** Every $Q' \in \mathrm{supp}(\mu)$ already 2-dominates $w$ in $H$, and on $E_{\mathrm{free}}$ it already 2-dominates $v$ via $N^-_D(v) \cap N^+_H(Q')$. Set $Q := Q' \cup \{v\}$ on all of $E_{\mathrm{uncov}}$, and independently with probability $\alpha := \min\bigl(1, \frac{1/2 - p_{\mathrm{uncov}}}{p_{\mathrm{free}}}\bigr)$ (or $0$ if $p_{\mathrm{free}} = 0$) on $E_{\mathrm{free}}$ (keeping $Q := Q'$ with probability $1 - \alpha$). Then every realized $Q$ lies in $\mathcal{Q}(D)$, and:
    - $\Pr_\lambda[v \in Q] = \min(1/2, p_{\mathrm{uncov}} + p_{\mathrm{free}}) \le 1/2$.
    - If $p_{\mathrm{uncov}} + p_{\mathrm{free}} \ge 1/2$: $\Pr_\lambda[v \in N^+_D[Q]] = p_{\mathrm{in}} + 1/2 \ge 1/2$.
    - If $p_{\mathrm{uncov}} + p_{\mathrm{free}} < 1/2$: $\Pr_\lambda[v \in N^+_D[Q]] = p_{\mathrm{in}} + (p_{\mathrm{uncov}} + p_{\mathrm{free}}) = 1 - p_w \ge 1/2$.
- For every $x \in V(H)$: $x \in Q \iff x \in Q'$ and $N^+_H[Q'] \subseteq N^+_D[Q]$, so both `StrongSim` marginals are preserved. $\blacksquare$

Verified in `verify_all.py` Suite 2 across 60 exact `Fraction` instances covering all 4 regimes ($d^-(v) \in \{1, \ge 2\} \times d^-(w) \in \{1, \ge 2\}$), plus sharpness witness in Suite 4 (hanging transitive triangle $u \to v \to w, u \to w$ on $C_5$, $n = 6$, where $Q' = \{1, 3\}$ neither 2-dominates $v$ nor extends to $Q' \cup \{v\}$).

---

## Part 3 — Depth $\ge 3$ Cographs & Arbitrary-Depth Complete Joins

### 3.1 New Proved Unconditional Theorems (Arbitrary Depth, Arbitrary Digons & Sinks)

**Theorem 2.1 (Dominating-Side Complete-Join Lifting):**
Let $C = H_1 \bowtie H_2$ be a source-free complete join of two nonempty digraphs $H_1, H_2$ such that $H_1$ is non-independent, $V(H_2) \subseteq N^+_C(u)$ for every $u \in V(H_1)$ (digon back-arcs $H_2 \to H_1$ allowed), and $(H_1, \mathrm{Src}(H_1))$ satisfies Forced-Seed `StrongSim(H_1, Src(H_1))` with distribution $\mu_1$. Then $\mu_1$ itself is a `StrongSim(C)` distribution.

**Proof:** Since $H_1$ is non-independent, $V(H_1) \setminus \mathrm{Src}(H_1) \neq \emptyset$, so every $Q_1 \in \mathrm{supp}(\mu_1)$ is nonempty. Hence $V(H_2) \subseteq N^+_C(Q_1)$. Because $C$ is source-free, every $s \in \mathrm{Src}(H_1)$ has an in-neighbor in $H_2$, so $Q_1 \to H_2 \to s$ 2-dominates $\mathrm{Src}(H_1)$; together with 2-domination of $V(H_1) \setminus \mathrm{Src}(H_1)$ inside $H_1$, every $Q_1 \in \mathrm{supp}(\mu_1)$ is in $\mathcal{Q}(C)$. For $u \in V(H_1)$, both marginals are inherited from $\mu_1$; for $v \in V(H_2)$, $\Pr[v \in Q_1] = 0 \le 1/2$ and $\Pr[v \in N^+_C[Q_1]] = 1 \ge 1/2$. $\blacksquare$

**Theorem 2.2 (QK-Quotient Semicomplete Lifting):**
Let $C = H_1 \bowtie \dots \bowtie H_k$ ($k \ge 2$) be a source-free complete join of source-free digraphs $H_1, \dots, H_k$ admitting `StrongSim(H_i)` distributions $\lambda_i \in \Delta(\mathcal{Q}(H_i))$. Define the QK-quotient $S_{\mathrm{QK}}$ on $\{1, \dots, k\}$ by $i \to j \iff \forall Q \in \mathrm{supp}(\lambda_i),\ V(H_j) \subseteq N^+_C(Q)$. If $S_{\mathrm{QK}}$ is source-free and semicomplete (arbitrary non-uniform mixed cross-arcs and digons allowed), then `StrongSim(C)` holds.

**Proof:** By Lane 122 Lemma B1 (Half-Self Semicomplete Theorem), $S_{\mathrm{QK}}$ admits $\nu \in \Delta(\mathcal{Q}(S_{\mathrm{QK}}))$ such that $\frac{1}{2}\nu(\{i\}) + \sum_{j \to i} \nu(\{j\}) \ge \frac{1}{2}$ for all $i$. For any $\{i\} \in \mathcal{Q}(S_{\mathrm{QK}})$ and $Q_i \in \mathrm{supp}(\lambda_i)$: $Q_i$ 2-dominates $H_i$ internally, 1-dominates every $H_j$ with $i \to j$, and 2-dominates every $H_\ell$ with $i \to j \to \ell$ (since $H_j \subseteq N^+_C(Q_i)$ and $H_\ell \subseteq N^+_C(Q_j) \subseteq N^+_C(H_j)$); hence $Q_i \in \mathcal{Q}(C)$. Setting $\lambda := \sum_i \nu(\{i\}) \lambda_i$, for any $v \in H_i$: $\Pr_\lambda[v \in Q] = \nu(\{i\})\Pr_{\lambda_i}[v \in Q_i] \le 1 \cdot \frac{1}{2} = \frac{1}{2}$, and $\Pr_\lambda[v \in N^+_C[Q]] \ge \frac{1}{2}\nu(\{i\}) + \sum_{j \to i} \nu(\{j\}) \ge \frac{1}{2}$. $\blacksquare$

Both Theorems 2.1 and 2.2 verified on 30 + 30 exact `Fraction` depth $\ge 3$ instances in `verify_all.py` Suite 3.

### 3.2 Explicit Depth-3 Witness & Finite Search Evidence (Open Frontier)

- **Explicit Depth-3 Witness $C_{10}^{P_7} = (P_7 \sqcup \{a\}) \bowtie \{b, c\}$ ($n = 10$, oriented SC, $k = 2$ co-components):** $P_7$ on $\{0..6\}$, $a = 7$, $H_2 = \{8, 9\}$ with $i \to \{8, 9\}$ for $i \in \{1..6\}$, $\{8, 9\} \to 0$, $8 \to 7$, $7 \to 9$. Verified in `verify_all.py` Suite 4: strongly connected, 0 QKs inside $H_2$, 0 2-Disjoint-QK $N^+$-Covers, yet exact $\beta_{\mathrm{strong}} = 1/2$ (via 2-path QKs $\{i\}$ for $i \in \{1..6\}$ using $i \to 8 \to 7$).
- **Finite Search Evidence (not proof):**
  - `probe_cograph_and_mince.cpp`: **0 / 13,368** SA failures of Disjoint-Pair `StrongSim(C)` on depth $\ge 3$ SC cographs ($n = 6 \dots 11$, oriented & digons, $\min = 0.5$, 1,949 hits at $0.5$).
  - `probe_cograph_structure.cpp`: Across 5,000 depth $\ge 3$ SC cographs ($n = 5 \dots 10$), **3,937 (78.7%)** have an out-kernel $K$, and **3,937 / 3,937** had a disjoint QK (closed immediately by Lane 129 Theorem 4).
  - `probe_tight_duals.cpp`: Across **2,236** out-kernel-free depth-3 SC cographs ($n = 6, 7, 8$), $\min \beta_{\mathrm{strong}} = 2/3$.
- **Remaining Open Frontier:** Proving `StrongSim(C)` unconditionally for strongly connected depth $\ge 3$ cographs $C = H_1 \bowtie \dots \bowtie H_k$ with **no out-kernel** and **non-semicomplete QK-quotient $S_{\mathrm{QK}}$** (where 2-path QKs crossing between co-components are essential).

---

## Artifacts & Verification Receipts

- `scratch/sqk-lane-strongsim-audit-cograph/verify_all.py` — 100% pure-`Fraction` exact rational simplex & verification across Suites 1–4 (exit code 0).
- `scratch/sqk-lane-strongsim-audit-cograph/probe_all.cpp`, `probe_cograph_and_mince.cpp`, `probe_cograph_dual.cpp`, `probe_lcanon_and_cuts.cpp`, `probe_cograph_structure.cpp`, `probe_tight_duals.cpp` — C++17 search and diagnostic probes.
- Zero tracked repository files modified.
