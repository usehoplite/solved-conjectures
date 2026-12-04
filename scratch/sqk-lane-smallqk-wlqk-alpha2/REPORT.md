# Lane 111 Report: Sharp Refutations of $B$-Covered-Irreducible $\alpha \le 2$ $V \times S_{\mathrm{ok}}$ LP & Universal Small-QK WLQK, and Universal Downstream-DAG `Sim(D)` Lifting

**Scope & Repository Discipline:** All artifacts live under `scratch/sqk-lane-smallqk-wlqk-alpha2/` with zero tracked repository file modifications. All theorems and explicit counterexamples are verified with exact integer/`Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## Executive Summary

1. **Theorem 1.1 (Sharp Refutation of the $B$-Covered-Irreducible $\alpha(D) \le 2$ $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$):**
   Even after exhaustive $B$-covered reduction (Lane 107 Theorem 1.2), the rectangular $V \times S_{\mathrm{ok}}(D)$ LP on $\alpha(D) \le 2$ digraphs **fails to be $\ge 1/2$**. We exhibit an explicit **13-vertex oriented, strongly connected, source-free, sink-free, co-bipartite** ($\alpha = 2$), **$B$-covered-irreducible** digraph $G_{13}^{\mathrm{irred}}$ with $|V \setminus S_{\mathrm{ok}}| = 1$ ($S_{\mathrm{ok}} = \{1, \dots, 12\}$, $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(0) \to M(0)) = 2/5$) whose exact rectangular $V \times S_{\mathrm{ok}}$ LP value is **$84/169 < 1/2$**, certified by exact primal and dual solutions. Full `Plain WLQK` on $G_{13}^{\mathrm{irred}}$ is **$15/19 \ge 1/2$** (which also certifies `Sim` and `Small-QK WLQK` since every QK has size $\le 2$).
2. **Proposition 1.2 ($B(u) \subseteq M(u) \implies u \in S_{\mathrm{ok}}(D)$ for $\alpha(D) \le 2$, Digons Allowed):**
   In any $\alpha(D) \le 2$ digraph (digons and sources allowed), if every blocker of $u$ is non-adjacent to $u$ (in particular, if $u$ is a source), then $K(D[M(u)]) \subseteq M_{\mathrm{QK}}(u)$, so $u \in S_{\mathrm{ok}}(D)$. Consequently, every $u \notin S_{\mathrm{ok}}(D)$ has a blocker $b \in B(u)$ with $b \to u$ and $u \not\to b$.
3. **Theorem 2.1 (Sharp Refutation of Universal Small-QK WLQK — Sink-Bearing $\Delta^- = 3$, Oriented SC Sink-Free, and Asymptotic $1/3$ Family):**
   Universal **Small-QK WLQK** ($\exists \lambda \in \Delta(\mathcal{Q}_{\le \lfloor n/2 \rfloor}(D))$ with $\Pr_\lambda[v \in N^+[Q]] \ge 1/2\;\forall v$) is **FALSE** on general source-free digraphs, even on:
   - $D_9^{\mathrm{sink}}$ ($n = 9$, oriented, source-free, $\Delta^- = 3$, 5-colorable, sink-bearing): exact value **$2/5 < 1/2$**, while `Sim` holds ($\mathbb{E}[|Q|] = 3 \le 9/2$, min coverage $1/2$).
   - $D_{11}^{\mathrm{ori,sc}} = F_1$ ($n = 11$, oriented, strongly connected, source-free, sink-free, 5-colorable): exact value **$2/5 < 1/2$**, while `Sim` holds ($\mathbb{E}[|Q|] = 7/2 \le 11/2$, min coverage $1/2$).
   - Infinite family $F_m$ ($m \ge 1$, $n = 4m + 7$, oriented, strongly connected, source-free, sink-free): exact dual upper bound **$(m+1)/(3m+2) \to 1/3$**, while `Sim(F_m)` holds unconditionally with $\mathbb{E}[|Q|] = m + 5/2 \le (4m+7)/2$ and min coverage $1/2$.
4. **Theorem 2.2 (Universal Arbitrary-Sink / Downstream-DAG `Sim(D)` Lifting — Arbitrary $\alpha$, Digons Allowed):**
   If $z$ is any sink of a source-free digraph $D$ (so $N^+_D(z) = \emptyset$, $N^-_D(z) \neq \emptyset$) and $D - z$ satisfies `Sim(D - z)`, then $D$ unconditionally satisfies **`Sim(D)`**. By iterating single-sink deletion, **Universal `Sim(D)` for all source-free digraphs reduces completely to sink-free source-free cores** (and lifts `Sim` across arbitrary multi-layer downstream acyclic attachments, strictly strengthening the independent-sink SQK bridge of Lanes 97/100).
5. **Finite Search Evidence for Universal `Sim(D)`:**
   Across **594,324** exact-Simplex SA evaluations (512,833 general source-free $n = 6 \dots 11$, oriented & digons, sink-free & sink-bearing + 81,491 $\Delta^- \le 3$ and 5-colorable $n = 7 \dots 12$) plus structured $P_7 + k$ sinks and $P_7 + 1\text{v}$ tests: **0 counterexamples to `Sim(D)`** (`min = 4/7`).

---

## Part 1: Target 1 — $B$-Covered-Irreducible $\alpha(D) \le 2$ Digraphs

### Definitions
For a finite loopless digraph $D = (V, A)$ with $\alpha(D) \le 2$:
- $M(u) := \{v \in V \setminus \{u\} : u \not\to v \text{ and } v \not\to u\}$ is a semicomplete subdigraph (clique).
- $B(u) := V \setminus N^{++}_D(u)$ is the set of blockers of $u$.
- $D$ is **$B$-covered-irreducible** if for every $u \in V$ and every $b \in B(u)$, $N^-_D[b] \cap M(u) \neq \emptyset$ (no vertex can be deleted by Lane 107 Theorem 1.2).
- $M_{\mathrm{QK}}(u) := \{x \in M(u) : B(u) \subseteq N^{++}_D(x)\}$. Vertex $u \in S_{\mathrm{ok}}(D)$ iff $B(u) = \emptyset$, or $M(u) \neq \emptyset$ and $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge 1/2$.
- The rectangular $V \times S_{\mathrm{ok}}(D)$ LP maximizes $t$ over $p \in \Delta(S_{\mathrm{ok}}(D))$ subject to $p(N^-[v]) + \frac{1}{2} p(M(v)) \ge t$ for all $v \in V$; by LP duality, its value is $\min_{w \in \Delta(V)} \max_{u \in S_{\mathrm{ok}}(D)} \Phi_w(u)$, where $\Phi_w(u) := w(N^+[u]) + \frac{1}{2} w(M(u))$.

### Theorem 1.1 (Sharp Refutation of $B$-Covered-Irreducible $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$)
**Statement.** There exists a 13-vertex oriented, strongly connected, source-free, sink-free, co-bipartite ($\alpha = 2$), $B$-covered-irreducible digraph $G_{13}^{\mathrm{irred}}$ whose exact rectangular $V \times S_{\mathrm{ok}}(G_{13}^{\mathrm{irred}})$ LP value is $84/169 < 1/2$.

**Explicit Witness $G_{13}^{\mathrm{irred}}$ ($V = \{0, \dots, 12\}$, co-bipartite sides $S_1 = \{0, \dots, 6\}$ and $S_2 = \{7, \dots, 12\}$):**
Its 54 directed arcs (obtained by deleting the two zero-weight vertices $\{2, 3\}$ from the 15-vertex SA witness `G15_irred` and relabeling) are:
- $0 \to \{2, 3, 4, 5, 6\}$
- $1 \to \{0, 3, 7, 12\}$
- $2 \to \{1, 3, 4, 6, 10, 11\}$
- $3 \to \{5, 6, 8, 9, 10, 11, 12\}$
- $4 \to \{1, 3, 5, 9, 10, 11, 12\}$
- $5 \to \{1, 2, 8\}$
- $6 \to \{1, 4, 5, 8, 11\}$
- $7 \to \{0, 9, 10, 11, 12\}$
- $8 \to \{1, 2, 7, 9\}$
- $9 \to \{2, 10, 11, 12\}$
- $10 \to \{1, 8, 11\}$
- $11 \to \{8, 12\}$
- $12 \to \{8, 10\}$.

**Exact Verification (Suite 1 of `verify_all.py`):**
1. **Properties:** Oriented, source-free, sink-free, strongly connected; both $S_1 = \{0..6\}$ and $S_2 = \{7..12\}$ are tournaments, so $\alpha(G_{13}^{\mathrm{irred}}) = 2$; for every $u \in V$ and $b \in B(u)$, $N^-[b] \cap M(u) \neq \emptyset$ ($B$-covered-irreducible).
2. **Exact $S_{\mathrm{ok}}(G_{13}^{\mathrm{irred}}) = \{1, \dots, 12\}$:**
   - For $u = 0$: $B(0) = \{7\}$, $M(0) = \{8, 9, 10, 11, 12\}$, and $M_{\mathrm{QK}}(0) = \{8, 10, 11, 12\}$ (since $8 \to 7$ and $\{10, 11, 12\} \to 8 \to 7$, whereas $9 \to \{10, 11, 12\}$ has no 2-path to $7$). Inside $M(0)$, $8 \to 9$, $9 \to \{10, 11, 12\}$, $\{10, 11, 12\} \to 8$, and $10 \to 11 \to 12 \to 10$ is a 3-cycle. Putting dual weights $\mu(9) = 2/5, \mu(10)=\mu(11)=\mu(12)=1/5, \mu(8)=0$ yields $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(0) \to M(0)) = 2/5 < 1/2$, so $0 \notin S_{\mathrm{ok}}$.
   - Every $u \in \{1, \dots, 12\}$ has $\mathrm{val}_{\mathrm{cov}} \ge 1/2$ (verified by exact `Fraction` Simplex).
3. **Exact Dual Certificate:** With
```math
w^* = \frac{1}{169}(40, 19, 20, 25, 6, 23, 14, 0, 22, 0, 0, 0, 0),
```
every $u \in \{1, \dots, 12\}$ satisfies $\Phi_{w^*}(u) \le 84/169 < 1/2$ (while $\Phi_{w^*}(0) = 139/169$). Exact primal-dual Simplex confirms the exact $V \times S_{\mathrm{ok}}$ LP value is **$84/169$**.
4. **Full `Plain WLQK` Still Holds:** Against $w^*$, the 2-element QK $\{0, 8\}$ covers **100%** of $w^*$ ($w^*(N^+[\{0, 8\}]) = 1$); the exact full `Plain WLQK` LP value of $G_{13}^{\mathrm{irred}}$ is **$15/19 \ge 1/2$**. Thus the failure is strictly an artifact of replacing weight-dependent $M_{\mathrm{QK}}(u)$ selection with weight-independent $S_{\mathrm{ok}}(D)$.

### Proposition 1.2 ($B(u) \subseteq M(u) \implies u \in S_{\mathrm{ok}}(D)$ for $\alpha(D) \le 2$, Digons Allowed)
**Proof.** Suppose $\alpha(D) \le 2$ and $B(u) \subseteq M(u)$ (which holds in particular whenever $u$ is a source, since $B(u) \cap N^+[u] = \emptyset$). If $B(u) = \emptyset$, then $u \in S_{\mathrm{ok}}(D)$ by definition. Otherwise $M(u) \neq \emptyset$, and because $\alpha(D) \le 2$, the induced subdigraph $D[M(u)]$ is semicomplete. Let $p \in \Delta(M(u))$ be an optimal bipartisan distribution of $D[M(u)]$ (maximizing $\min_{v \in M(u)} p(N^-[v] \cap M(u)) \ge 1/2$). Every vertex $x \in \operatorname{supp}(p)$ is a king of $D[M(u)]$: if $y \in M(u) \setminus N^{++}_{D[M(u)]}(x)$, then $N^+_{D[M(u)]}[x] \subseteq N^+_{D[M(u)]}(y)$, contradicting optimality of $p$ (or, equivalently, the standard theorem that every vertex in the bipartisan support of a semicomplete digraph is a king). Since $B(u) \subseteq M(u)$, every king $x$ of $D[M(u)]$ satisfies $B(u) \subseteq M(u) \subseteq N^{++}_{D[M(u)]}(x) \subseteq N^{++}_D(x)$, so $\operatorname{supp}(p) \subseteq M_{\mathrm{QK}}(u)$. Hence $\mathrm{val}_{\mathrm{cov}}(M_{\mathrm{QK}}(u) \to M(u)) \ge 1/2$ and $u \in S_{\mathrm{ok}}(D)$. $\square$

---

## Part 2: Target 2 — Universal Small-QK WLQK & Universal `Sim(D)`

### Theorem 2.1 (Sharp Refutation of Universal Small-QK WLQK)
**Statement.**
1. *(Minimal sink-bearing, $\Delta^- = 3$, 5-colorable):* On $n = 9$ vertices, let $D_9^{\mathrm{sink}}$ consist of hub $0$, 3-cycle $1 \to 2 \to 3 \to 1$ with $\{1, 2, 3\} \to 0$, vertex $4$ with $0 \to 4$ and $4 \to \{1, 2, 3\}$, and 4 sinks $Z = \{5, 6, 7, 8\}$ with $0 \to Z$. Then $D_9^{\mathrm{sink}}$ is oriented, source-free, 5-colorable, has $\Delta^-(D_9^{\mathrm{sink}}) = 3$, satisfies `Sim(D_9^{\mathrm{sink}})` via $\frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{4\} \cup Z}$ ($\mathbb{E}[|Q|] = 3 \le 9/2$, min coverage $1/2$), and has **exact Small-QK WLQK value $2/5 < 1/2$**.
2. *(Oriented, strongly connected, sink-free infinite family $F_m$, $m \ge 1$):* On $n = 4m + 7$ vertices, let $F_m$ consist of:
   - hub $0$;
   - regular tournament $T_{2m+1}$ on $\{1, \dots, 2m+1\}$ ($i \to i + d \pmod{2m+1}$ for $d = 1, \dots, m$) with $T_{2m+1} \to 0$;
   - vertex $c$ with $0 \to c$ and $c \to T_{2m+1}$;
   - collector $u_0$ with $u_0 \to 0$ and $c \to u_0$;
   - independent set $Z$ of size $2m + 3$ with $0 \to Z$ and $Z \to u_0$.
   Then $F_m$ is oriented, strongly connected, source-free, and sink-free, satisfies `Sim(F_m)` via $\frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{c\} \cup Z}$ ($\mathbb{E}[|Q|] = m + 5/2 < (4m+7)/2$, min coverage $1/2$), and satisfies
```math
\mathrm{Small\text{-}QK\text{-}WLQK}(F_m) \le \frac{m + 1}{3m + 2} \longrightarrow \frac{1}{3} \quad (m \to \infty).
```
   For $m = 1$ ($D_{11}^{\mathrm{ori,sc}} = F_1$, $n = 11$, 5-colorable), the exact Small-QK WLQK value is **$2/5 < 1/2$**; for $m = 2$ ($n = 15$), exact enumeration of all 1,285 small QKs confirms the dual bound **$3/8 < 1/2$**.

**Proof (applies identically to $D_9^{\mathrm{sink}}$ with $m=1, |Z|=4$, no $u_0$, and to all $F_m$):**
Consider the probability weight $w \in \Delta(V(F_m))$ defined by
```math
w(c) = \frac{m + 1}{3m + 2}, \qquad w(v) = \frac{1}{3m + 2} \;\;\forall v \in T_{2m+1}, \qquad w(0) = w(u_0) = w(Z) = 0.
```
We claim $w(N^+[Q]) \le \frac{m+1}{3m+2}$ for every QK $Q \in \mathcal{Q}(F_m)$ with $|Q| \le \lfloor n/2 \rfloor = 2m + 3$:
1. **No small QK contains $c$:** Since $N^+(c) = T_{2m+1} \cup \{u_0\}$ and no vertex in $T_{2m+1} \cup \{u_0\}$ has an arc to $Z$, we have $N^{++}(c) \cap Z = \emptyset$. Moreover, $c$ is adjacent to every vertex of $V(F_m) \setminus Z$ ($0 \to c$, $c \to T_{2m+1} \cup \{u_0\}$). Therefore, any independent set containing $c$ is a subset of $\{c\} \cup Z$; to 2-dominate $Z$, it must be the full set $\{c\} \cup Z$, which has size $1 + (2m + 3) = 2m + 4 > 2m + 3 = \lfloor n/2 \rfloor$.
2. **Upper bound for QKs not containing $c$:** Let $Q \in \mathcal{Q}_{\le 2m+3}(F_m)$, so $c \notin Q$.
   - If $0 \in Q$: since $0$ is adjacent to every vertex of $V(F_m) \setminus \{0\}$, we must have $Q = \{0\}$, and $N^+[0] \cap (\{c\} \cup T_{2m+1}) = \{c\}$, so $w(N^+[Q]) = w(c) = \frac{m+1}{3m+2}$.
   - If $0 \notin Q$: then $c \notin N^+[Q]$ (since $N^-(c) = \{0\}$). Since $T_{2m+1}$ is a tournament, $|Q \cap T_{2m+1}| \le 1$, and vertices in $\{u_0\} \cup Z$ have no arcs into $T_{2m+1}$. Thus $|N^+[Q] \cap T_{2m+1}| \le m + 1$, giving $w(N^+[Q]) \le \frac{m+1}{3m+2}$.

By LP duality, $\mathrm{Small\text{-}QK\text{-}WLQK}(F_m) \le \frac{m+1}{3m+2} < \frac{1}{2}$ for every $m \ge 1$. On the other hand, $\{0\}$ and $\{c\} \cup Z$ are both QKs of $F_m$ (as $0 \to c \to T_{2m+1}$, $0 \to Z \to u_0$, and $c \to T_{2m+1} \to 0$, $c \to u_0$) with $N^+[0] \cup N^+[\{c\} \cup Z] = V(F_m)$ and average size $\frac{1 + (2m+4)}{2} = m + \frac{5}{2} \le \frac{4m+7}{2} = \frac{n}{2}$, certifying `Sim(F_m)`. $\square$

---

### Theorem 2.2 (Universal Arbitrary-Sink / Downstream-DAG `Sim(D)` Lifting — Arbitrary $\alpha$, Digons Allowed)
**Statement.** Let $D$ be any finite loopless source-free digraph, and let $z \in V(D)$ be a sink ($N^+_D(z) = \emptyset$, $N^-_D(z) \neq \emptyset$). Set $D' := D - z$ (which is automatically source-free since $z$ has no outgoing arcs). If $D'$ satisfies `Sim(D')`, then $D$ satisfies `Sim(D)`.

**Corollary 2.3.** Iteratively deleting sinks from any finite source-free digraph $D$ yields a unique sink-free, source-free core $D_{\mathrm{core}}$. If $D_{\mathrm{core}}$ satisfies `Sim(D_core)`, then $D$ satisfies `Sim(D)`. In particular, Universal `Sim(D)` for all source-free digraphs reduces completely to sink-free source-free digraphs, and `Sim(D)` holds unconditionally whenever $D_{\mathrm{core}}$ is 2-OKP (all 4-colorable, 2-acyclic, $\Delta^- \le 2$, $\Delta^+ \le 2$ cores), semicomplete, quasi-transitive, complete multipartite (depth-2 cograph), or regular tournament — even with arbitrary multi-layer downstream acyclic attachments.

**Proof of Theorem 2.2.** Let $\lambda \in \Delta(\mathcal{Q}(D'))$ certify `Sim(D')`, so $\mathbb{E}_{Q \sim \lambda}[|Q|] \le |V(D')|/2$ and $\Pr_{Q \sim \lambda}[v \in N^+_{D'}[Q]] \ge 1/2$ for all $v \in V(D')$. Partition $\mathcal{Q}(D')$ into three disjoint events for $z$:
```math
E_1 := \{Q : z \in N^+_D(Q)\}, \qquad E_2 := \{Q : z \in N^{++}_D(Q) \setminus N^+_D(Q)\}, \qquad E_3 := \{Q : z \notin N^{++}_D(Q)\},
```
with probabilities $p_1, p_2, p_3$ ($p_1 + p_2 + p_3 = 1$). Since $D$ is source-free, pick any in-neighbor $u_z \in N^-_D(z) \subseteq V(D')$. Whenever $u_z \in N^+_{D'}[Q]$, we have $z \in N^{++}_D(Q)$, so $\{u_z \in N^+_{D'}[Q]\} \subseteq E_1 \cup E_2$. Hence
```math
p_1 + p_2 \ge \Pr_{Q \sim \lambda}[u_z \in N^+_{D'}[Q]] \ge \frac{1}{2} \implies p_3 = 1 - p_1 - p_2 \le \frac{1}{2}.
```
Define $\alpha \in [0, 1]$ by:
- if $p_1 \ge 1/2$, set $\alpha := 0$;
- if $p_1 < 1/2$, then $p_2 = 1 - p_1 - p_3 > \frac{1}{2} - p_3 \ge 0$, so set $\alpha := \frac{1/2 - p_3}{p_2} \in [0, 1]$ (since $\frac{1}{2} - p_3 \le p_2 \iff p_2 + p_3 \ge \frac{1}{2} \iff p_1 \le \frac{1}{2}$).

Construct a random set $Q^* \subseteq V(D)$ by sampling $Q \sim \lambda$ and setting:
- $Q^* := Q$ if $Q \in E_1$;
- $Q^* := Q \cup \{z\}$ with probability $\alpha$ and $Q^* := Q$ with probability $1 - \alpha$ if $Q \in E_2$;
- $Q^* := Q \cup \{z\}$ if $Q \in E_3$.

We verify all three `Sim(D)` conditions:
1. **$Q^* \in \mathcal{Q}(D)$ almost surely:** $z$ has no outgoing arcs, and $z$ is added to $Q$ only when $Q \notin E_1$ (no arc from $Q$ to $z$), so $Q^*$ is independent in $D$. Every $v \in V(D')$ is 2-dominated by $Q \subseteq Q^*$, and $z$ is 2-dominated by $Q$ on $E_1 \cup E_2$ and belongs to $Q^*$ on $E_3$.
2. **Expected size:**
```math
\mathbb{E}[|Q^*|] = \mathbb{E}[|Q|] + p_3 + \alpha p_2 \le \frac{|V(D')|}{2} + \frac{1}{2} = \frac{|V(D)|}{2},
```
   since $p_3 + \alpha p_2 = p_3 \le 1/2$ when $p_1 \ge 1/2$ and $p_3 + \alpha p_2 = 1/2$ when $p_1 < 1/2$.
3. **Coverage probability:** For every $v \in V(D')$, $N^+_D[Q^*] \cap V(D') = N^+_{D'}[Q]$, so $\Pr[v \in N^+_D[Q^*]] \ge 1/2$. For $z$, $z \in N^+_D[Q^*]$ iff $Q \in E_1$ or $z \in Q^*$, which are disjoint events, so
```math
\Pr[z \in N^+_D[Q^*]] = p_1 + p_3 + \alpha p_2 \ge \frac{1}{2},
```
   being $p_1 + p_3 \ge p_1 \ge 1/2$ when $p_1 \ge 1/2$ and $p_1 + 1/2 \ge 1/2$ when $p_1 < 1/2$. $\square$

---

## Part 3: Summary of C++17 Search Campaigns & Artifacts

- `attack_target1_irred_alpha2.cpp`: 630,675 $B$-covered-irreducible $\alpha \le 2$ SA evaluations ($n = 8 \dots 14$, oriented & digons, co-bipartite & general), min $0.537083$.
- `probe_target1_gadgets.cpp`: 356,745 gadget-seeded $B$-covered-irreducible evaluations ($n = 9 \dots 15$), min $0.523169$.
- `probe_target1_dual_struct.cpp` & `probe_t1_2gadget_fast.cpp`: 692,904 targeted dual/2-gadget evaluations ($n = 10 \dots 16$), reaching $0.500000$ at $n = 13$ with `not_sok = 1`.
- `push_below_half.cpp`: Found `G15_irred` ($n = 15$, exact value $84/169 < 1/2$, `not_sok = 1`), which minimizes to $G_{13}^{\mathrm{irred}}$ ($n = 13$, exact value $84/169 < 1/2$).
- `attack_target2_smallqk_sim.cpp`: 512,833 general source-free SA evaluations ($n = 6 \dots 11$, oriented & digons, sink-free & sink-bearing); 0 `Sim(D)` failures (`min = 4/7`).
- `attack_target2_sim_deep.cpp`: 81,491 $\Delta^- \le 3$ and 5-colorable SA evaluations ($n = 7 \dots 12$) plus $P_7 + k$ sinks ($k \le 5$) and $P_7 + 1\text{v}$; 0 `Sim(D)` failures (`min = 4/7`).
- `verify_all.py`: Self-contained exact integer/`Fraction` verification of Suites 1–3 (exit code 0).
