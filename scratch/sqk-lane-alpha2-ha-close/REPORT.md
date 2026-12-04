# Lane 121: Sharp Refutation of Heavy-Vertex Invariant `HA` (Unreduced & $B$-Covered-Irreducible) and Unconditional Closure of One-Sided Dominating-$M$ Co-Bipartite Digraphs

All artifacts live under `scratch/sqk-lane-alpha2-ha-close/` with zero tracked repository modifications. Every theorem, witness, and exact primal-dual LP value below is independently verified in exact integer/`Fraction` arithmetic by `verify_all.py` (exit code 0).

## Executive Summary

1. **Theorem 1 (Sharp Refutation of Heavy-Vertex Invariant `HA` — Both Unreduced and $B$-Covered-Irreducible):**
   - **Unreduced `HA` fails at $n = 9$:** The oriented, strongly connected, source-free, sink-free, co-bipartite digraph $H_9^{\mathrm{HA}}$ with exact rational weight $w^* = (18, 0, 8, 0, 16, 25, 22, 20, 16)/125$ satisfies $f_{w^*}(u) = 62/125 < 1/2$ for every $u \notin \{0, 5\}$, while $0, 5 \in S_0(H_9^{\mathrm{HA}})$ lie in **no** quasi-kernel ($\Phi_{w^*}(0) = \Phi_{w^*}(5) = 0$). Hence $\max_{u : f_{w^*}(u) \ge 1/2} \Phi_{w^*}(u) = 0$ (and $\lambda(H_9^{\mathrm{HA}}, \{0, 5\}) = 62/125 < 1/2$), while full `Plain WLQK` $= 2/3 \ge 1/2$.
   - **$B$-covered-irreducible `HA` ALSO fails at $n = 19$:** Replacing the two $B$-covered blockers of $H_9^{\mathrm{HA}}$ by $W_7^{\mathrm{sharp}}$-style $\vec{C}_3$ gadgets yields the 19-vertex oriented, strongly connected, source-free, sink-free, co-bipartite, **$B$-covered-irreducible** digraph $H_{19}^{\mathrm{HA,irred}}$ (0 $B$-covered vertices) where every vertex outside $\{0, 5\}$ has $f_{w^*}(u) \le 62/125 < 1/2$ while $\Phi_{w^*}(0) = \Phi_{w^*}(5) = 0$, giving $\max_{u : f_{w^*}(u) \ge 1/2} \Phi_{w^*}(u) = 0$ (meanwhile the QK $\{2, 6\}$ covers $109/125 \ge 1/2$).
   - **Auxiliary Refutations:** Single-step $B(I^*)$-king completion ($\exists k \in B(I^*)$ with $\Phi_w(k) \ge 1/2$) is sharply refuted at $n = 9$ by the oriented SC $\alpha(D) \le 2$ digraph $H_9^{B(I^*)}$ where $I^* = \{1, 5\}$ maximizes $(w(N^+[I]), |N^+[I]|) = (1, 5)$ and $B(I^*) = \{4\} \subseteq S_0(D)$ ($\max_{k \in B(I^*)} \Phi_w(k) = 0$). Restricting co-bipartite `Plain WLQK` to QKs intersecting $\mathrm{Kings}(K_1) \cup \mathrm{Kings}(K_2)$ is also refuted (13/6,000 failures, min $0$).

2. **Theorem 2 (Unconditional Closure of One-Sided Hereditary Dominating-$M$ Co-Bipartite Digraphs — Arbitrary Digons & Arbitrary Sinks):**
   Let $D = (V, A)$ be a finite loopless co-bipartite digraph with clique partition $V = K_1 \sqcup K_2$ (arbitrary digons inside $K_1$, inside $K_2$, and between $K_1, K_2$; arbitrary sinks and sources allowed). If for every $u \in K_1$, the semicomplete induced subdigraph $D[M(u)]$ is **hereditarily dominated** (equivalently, admits a dominating ordering $x_1, \dots, x_r$ with $x_i \to x_j$ for all $1 \le i < j \le r$; when $D[K_2]$ is oriented, equivalently $D[M(u)]$ is $\vec{C}_3$-free), then:
   - $D$ satisfies **`Plain WLQK >= 1/2`** unconditionally (constructively certified in polynomial time via a single $|U| \times |U|$ minimax solve on $U = K_1 \cup K_{\mathrm{glob}}$ after exhaustive $B$-covered deletion);
   - If $D$ is source-free, $D$ satisfies **`Sim(D)`** and **Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)** unconditionally.
   - **Immediate Unconditional Corollaries** (all with arbitrary digons & sinks):
     - **Corollary 2.1 (Almost-Semicomplete Digraphs / $|K_2| \le 1$):** Every digraph $D$ with a vertex $z$ such that $D - z$ is semicomplete (includes $W_7^{\mathrm{sharp}}$ and arbitrary $K_1 \cup \vec{C}_3$'s).
     - **Corollary 2.2 ($\min(|K_1|, |K_2|) \le 2$ Co-Bipartite):** Every co-bipartite digraph with one clique of size $\le 2$ (arbitrary digons everywhere).
     - **Corollary 2.3 (Acyclic / Hereditarily-Dominated Side):** Every co-bipartite digraph where $D[K_2]$ is hereditarily dominated (in particular, $D[K_2]$ acyclic / transitive tournament of arbitrary size).
     - **Corollary 2.4 (One-Sided $\deg_{\overline{D}}(u) \le 2$):** Every co-bipartite digraph where $|M(u)| \le 2$ for every $u \in K_1$ — even when **both** $D[K_1]$ and $D[K_2]$ contain arbitrary $\vec{C}_3$'s and vertices of $K_2$ have unbounded non-degree $|M(z)|$.
   - Verified constructively with **0 failures** across **50,640** irreducible C++17 instances (18,380 dominating-ordered + 32,260 general one-sided including 8,010 with both $K_1, K_2$ non-hereditarily-dominated) and **122** exact-`Fraction` Python instances (including $W_7^{\mathrm{sharp}}$ and $H_9^{\mathrm{HA}}$).

3. **Theorem 3 (Universal Weighted Chvátal–Lovász Heavy-Self-Weight Deletion — Arbitrary $\alpha(D)$, Arbitrary Digons & Sinks):**
   For any finite loopless digraph $D$ and weight $w \in \Delta(V)$, if any vertex $v \in V$ satisfies $w(v) \ge w(N^+(v))$ (in particular, any sink of $\operatorname{supp}(w)$), then every QK $Q'$ of $D - N^+[v]$ with $w(N^+_{D - N^+[v]}[Q']) \ge \frac{1}{2} w(V \setminus N^+[v])$ lifts via Chvátal–Lovász to a QK $Q \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge 1/2$.

---

## 1. Exact Refutation of Heavy-Vertex Invariant `HA` (Theorem 1)

Recall the Heavy-Vertex Invariant `HA` for an $\alpha(D) \le 2$ digraph $D = (V, A)$ and weight $w \in \Delta(V)$:

```math
\exists u \in V(D) \quad\text{s.t.}\quad f_w(u) := w(N^+[u]) + \frac{1}{2} w(M(u)) \ge \frac{1}{2} \quad\text{and}\quad \Phi_w(u) := \max_{Q \in \mathcal{Q}(D),\, u \in Q} w(N^+[Q]) \ge \frac{1}{2},
```

with $\Phi_w(u) := 0$ when $u \in S_0(D) := \{v \in V : \text{no } Q \in \mathcal{Q}(D) \text{ contains } v\}$. For any subset $T \subseteq V$, `HA` fails with $\{u : f_w(u) \ge 1/2\} \subseteq T$ if and only if the linear program

```math
\lambda(D, T) := \min_{w \in \Delta(V)} \max\Big( \max_{u \notin T} f_w(u),\; \max_{Q \in \mathcal{Q}(D),\, Q \cap T \neq \emptyset} w(N^+[Q]) \Big)
```

satisfies $\lambda(D, T) < 1/2$.

### 1.1 Unreduced Witness $H_9^{\mathrm{HA}}$ ($n = 9$)

Define $H_9^{\mathrm{HA}}$ on $V = \{0, 1, \dots, 8\}$ with out-neighborhoods:
- $N^+(0) = \{1, 4, 5, 6\}$, $N^+(1) = \{5\}$, $N^+(2) = \{0, 1, 3, 5\}$, $N^+(3) = \{0, 1, 5\}$,
- $N^+(4) = \{2, 6, 8\}$, $N^+(5) = \{4, 6, 7, 8\}$, $N^+(6) = \{7, 8\}$, $N^+(7) = \{0, 2, 3, 4\}$, $N^+(8) = \{0, 2, 3, 7\}$.

Properties (verified in exact `Fraction` arithmetic by `verify_all.py`):
- Oriented (0 digons), strongly connected, source-free, sink-free, co-bipartite with cliques $K_0 = \{0, 1, 2, 3, 5\}$ and $K_1 = \{4, 6, 7, 8\}$.
- $B(0) = \{3\}$ and $M(0) = \emptyset$; $B(5) = \{1\}$ and $M(5) = \emptyset$. Thus $S_0(H_9^{\mathrm{HA}}) = \{0, 5\}$ (both are $B$-covered).
- With exact rational weight $w^* = (18, 0, 8, 0, 16, 25, 22, 20, 16)/125$:
  - $f_{w^*}(0) = 81/125$, $\Phi_{w^*}(0) = 0$;
  - $f_{w^*}(5) = 99/125$, $\Phi_{w^*}(5) = 0$;
  - $f_{w^*}(u) = 62/125 < 1/2$ for **every** $u \in \{1, 2, 3, 4, 6, 7, 8\}$.
- Exact LP values: $\lambda(H_9^{\mathrm{HA}}, \{0, 5\}) = 62/125 < 1/2$, while full `Plain WLQK`$(H_9^{\mathrm{HA}}) = 2/3 \ge 1/2$ (and $\{2, 6\} \in \mathcal{Q}(H_9^{\mathrm{HA}})$ covers $109/125$ of $w^*$).

### 1.2 $B$-Covered-Irreducible Witness $H_{19}^{\mathrm{HA,irred}}$ ($n = 19$)

Starting from $H_9^{\mathrm{HA}}$, blow up vertex $3 \in K_0$ into a $\vec{C}_3$ $T_3 = \{3_a, 3_b, 3_c\} \subset K_0$ and vertex $1 \in K_0$ into a $\vec{C}_3$ $T_1 = \{1_a, 1_b, 1_c\} \subset K_0$ (inheriting all arcs to/from the remaining vertices of $H_9^{\mathrm{HA}}$). Add two $\vec{C}_3$'s $A = \{a_0, a_1, a_2\} \subset K_1$ and $B_{\mathrm{v}} = \{b_0, b_1, b_2\} \subset K_1$ with:
- $W_7^{\mathrm{sharp}}$ couplings between $(A, T_3)$ and $(B_{\mathrm{v}}, T_1)$: $a_i \to 3_{i+1}$, $3_i \to \{a_i, a_{i+1}\}$; $b_i \to 1_{i+1}$, $1_i \to \{b_i, b_{i+1}\}$ (indices mod $3$);
- Non-adjacencies: $M(a_i) = \{0, 2\}$ and $M(b_i) = \{2, 5\}$ (so $M(0) = A$ and $M(5) = B_{\mathrm{v}}$);
- Remaining arcs: $A \to \{4, 6\} \cup B_{\mathrm{v}}$, $\{5, 7, 8\} \cup T_1 \to A$; $B_{\mathrm{v}} \to \{4, 6\}$, $\{0, 7, 8\} \cup T_3 \to B_{\mathrm{v}}$.

Exact `Fraction` verification (`verify_all.py` Suite 1):
- Oriented (0 digons), strongly connected, source-free, sink-free, co-bipartite ($|K_0| = 9$, $|K_1| = 10$), and **0 $B$-covered vertices** ($B$-covered-irreducible).
- Keeping the same weight $w^*$ supported on $\{0, 2, 4, 5, 6, 7, 8\}$ (weight $0$ on $T_3, T_1, A, B_{\mathrm{v}}$):
  - $B(0) = T_3$, $M(0) = A$, $M_{\mathrm{QK}}(0) = \emptyset \implies \Phi_{w^*}(0) = 0$ with $f_{w^*}(0) = 81/125$;
  - $B(5) = T_1$, $M(5) = B_{\mathrm{v}}$, $M_{\mathrm{QK}}(5) = \emptyset \implies \Phi_{w^*}(5) = 0$ with $f_{w^*}(5) = 99/125$;
  - Every other vertex $u \notin \{0, 5\}$ satisfies $f_{w^*}(u) \le 62/125 < 1/2$ ($f(a_i) = 51/125$, $f(b_i) = 109/250$, $f(3_i) = f(1_i) = 62/125$).
- Thus $\max_{u : f_{w^*}(u) \ge 1/2} \Phi_{w^*}(u) = 0$, sharply refuting `HA` even on $B$-covered-irreducible strongly connected oriented co-bipartite digraphs. (Meanwhile $\{2, 6\} \in \mathcal{Q}(H_{19}^{\mathrm{HA,irred}})$ covers $109/125 \ge 1/2$.)

### 1.3 Refutation of Single-Step $B(I^*)$-King Completion ($H_9^{B(I^*)}$)

On $V = \{0, \dots, 8\}$ with $N^+(0) = \{1, 2, 4, 7, 8\}$, $N^+(1) = \{2, 3\}$, $N^+(2) = \{5, 7, 8\}$, $N^+(3) = \{0, 2, 5\}$, $N^+(4) = \{1\}$, $N^+(5) = \{8\}$, $N^+(6) = \{4, 5\}$, $N^+(7) = \{1, 3, 4, 6, 8\}$, $N^+(8) = \{1, 3, 6\}$ (oriented, SC, $\alpha(D) \le 2$): for $w$ uniform on $\{1, 2, 3, 5, 8\}$, the independent set $I^* = \{1, 5\}$ maximizes $(w(N^+[I]), |N^+[I]|) = (1, 5)$ with $B(I^*) = \{4\}$, yet $4 \in S_0(D)$ ($\max_{k \in B(I^*)} \Phi_w(k) = 0$), while global king $\{0\}$ covers $3/5 \ge 1/2$.

---

## 2. Theorem 2: Unconditional Closure of One-Sided Hereditary Dominating-$M$ Co-Bipartite Digraphs

**Definition.** A semicomplete digraph $H$ is *hereditarily dominated* if every non-empty induced subdigraph $H[S]$ has a dominating vertex (a vertex $x \in S$ with $S \subseteq N^+_H[x]$). Equivalently, $H$ admits an ordering $x_1, \dots, x_r$ such that $x_i \to x_j$ for all $1 \le i < j \le r$ (allowing arbitrary reverse digon arcs $x_j \to x_i$); when $H$ is oriented (a tournament), this is equivalent to $H$ being acyclic ($\vec{C}_3$-free).

**Theorem 2.** *Let $D = (V, A)$ be a finite loopless co-bipartite digraph with clique partition $V = K_1 \sqcup K_2$ (arbitrary digons and arbitrary sinks allowed) such that for every $u \in K_1$, the semicomplete induced subdigraph $D[M(u)]$ is hereditarily dominated. Then:*
1. *$D$ satisfies `Plain WLQK >= 1/2` unconditionally.*
2. *If $D$ is source-free, then $D$ satisfies `Sim(D)` and Arbitrary-Sink Integral SQK ($|Q| \le \lfloor n/2 \rfloor$) unconditionally.*

### Complete Proof

**Step 1 ($B$-Covered Deletion Reduction).**
By Lane 107's Universal $B$-Covered Deletion Theorem, deleting any $B$-covered vertex $u$ (a vertex with some $b \in B(u)$ satisfying $N^-(b) \cap M(u) = \emptyset$) preserves $\mathcal{Q}(D - u) \subseteq \mathcal{Q}(D)$ and lifts `Plain WLQK >= 1/2` from $D - u$ to $D$ (arbitrary digons and sinks allowed). Exhaustively delete $B$-covered vertices until obtaining a $B$-covered-irreducible induced subdigraph $D' = (K_1' \sqcup K_2', A')$. Because being co-bipartite and having hereditarily dominated $D[M(u)]$ for every $u \in K_1$ are both hereditary under vertex deletion, $D'$ retains the exact hypothesis of Theorem 2. Relabel $D'$ as $D = (K_1 \sqcup K_2, A)$. If $|V| \le 1$, $\{v\} \in \mathcal{Q}(D)$ covers $1 \ge 1/2$.

**Step 2 (Canonical Quasi-Kernel Family on $U = K_1 \cup K_{\mathrm{glob}}$).**
Let $K_{\mathrm{glob}} := \{z \in K_2 : B_D(z) = \emptyset\}$ be the set of global kings of $D$ inside $K_2$, and set $U := K_1 \cup K_{\mathrm{glob}}$. For each $u \in U$, define a canonical quasi-kernel $Q_u \in \mathcal{Q}(D)$ as follows:
- If $u \in K_{\mathrm{glob}}$: set $Q_u := \{u\} \in \mathcal{Q}(D)$.
- If $u \in K_1$ and $M(u) = \emptyset$: since $D$ is $B$-covered-irreducible, $B_D(u) = \emptyset$ (otherwise any $b \in B_D(u)$ satisfies $N^-(b) \cap M(u) = \emptyset$). Set $Q_u := \{u\} \in \mathcal{Q}(D)$.
- If $u \in K_1$ and $M(u) \neq \emptyset$: since $D[M(u)]$ is hereditarily dominated, pick a dominating vertex $z(u) \in M(u) \subseteq K_2$ (so $M(u) \subseteq N^+[z(u)]$). For every $b \in B_D(u)$, since $u$ is not $B$-covered, there exists $x \in M(u)$ with $x \to b$. Because $x \in N^+[z(u)]$, we have $b \in N^{++}_D[z(u)]$, so $b \notin B_D(z(u))$. Hence $B_D(u) \cap B_D(z(u)) = \emptyset$, and $Q_u := \{u, z(u)\} \in \mathcal{Q}(D)$.

**Step 3 (Symmetric Coverage on $U \times U$).**
Define the $|U| \times |V|$ coverage matrix $C[u, v] := \mathbf{1}_{v \in N^+[Q_u]}$. We claim that for every $u, v \in U$:

```math
C[u, v] + C[v, u] \ge 1.
```

*Proof:* If $u = v$, $C[u, u] = 1$. If $u$ and $v$ are adjacent in $D$, then either $u \to v$ (so $C[u, v] = 1$) or $v \to u$ (so $C[v, u] = 1$). If $u$ and $v$ are non-adjacent, then since $K_1$ and $K_2$ are cliques, without loss of generality $u \in K_1$ and $v \in K_{\mathrm{glob}} \subseteq K_2$. Then $v \in M(u) \subseteq N^+[z(u)] \subseteq N^+[Q_u]$, so $C[u, v] = 1$.

Consequently, the $|U| \times |U|$ matrix $M_U := 2 C|_{U \times U} - J$ satisfies $M_U + M_U^T \ge 0$, so its zero-sum game value is at least $0$. By von Neumann's minimax theorem, there exists a probability distribution $p^* \in \Delta(U)$ such that

```math
\forall v \in U, \qquad \sum_{u \in U} p^*(u) C[u, v] \ge \frac{1}{2}.
```

**Step 4 (Blocker Domination for $K_2 \setminus K_{\mathrm{glob}}$).**
We first establish a key implication: for every $z \in K_2 \setminus K_{\mathrm{glob}}$, every $b \in B_D(z)$, and every $u \in U$:

```math
C[u, z] = 0 \implies C[u, b] = 0.
```

*Proof:* Suppose $C[u, z] = 0$, i.e., $z \notin N^+[Q_u]$.
- If $u \in K_{\mathrm{glob}} \subseteq K_2$: then $Q_u = \{u\}$, and $z \notin N^+[u]$ implies $u \neq z$ and $u \not\to z$. Since $D[K_2]$ is semicomplete, $z \to u$, so $u \in N^+(z)$. Because $b \in B_D(z)$, we have $b \notin N^{++}_D[z]$, hence $b \neq u$ and $u \not\to b$, i.e., $b \notin N^+[Q_u]$ and $C[u, b] = 0$.
- If $u \in K_1$: since $z \notin N^+[Q_u]$, we have $z \notin N^+[u]$ and $z \notin M(u)$ (for if $z \in M(u)$, then $z \in N^+[z(u)] \subseteq N^+[Q_u]$). Thus $u$ and $z$ are adjacent and $u \not\to z$, so $z \to u$, i.e., $u \in N^+(z)$. Moreover, if $M(u) \neq \emptyset$, then $z(u) \in K_2$ satisfies $z \notin N^+[z(u)]$; since $D[K_2]$ is semicomplete, $z \to z(u)$, i.e., $z(u) \in N^+(z)$. Therefore $Q_u \subseteq N^+(z)$. Since $b \in B_D(z)$, no vertex in $N^+(z)$ equals $b$ or has an arc to $b$, so $b \notin N^+[Q_u]$ and $C[u, b] = 0$.

Now let $z \in K_2 \setminus K_{\mathrm{glob}}$ (so $B_D(z) \neq \emptyset$). We prove $\sum_{u \in U} p^*(u) C[u, z] \ge 1/2$ by induction on decreasing $d^+_{K_2}(z) := |N^+(z) \cap K_2|$:
- If $B_D(z) \cap K_1 \neq \emptyset$: pick $b \in B_D(z) \cap K_1 \subseteq U$. By the implication above, $C[u, b] \le C[u, z]$ for all $u \in U$, so $\sum_{u \in U} p^*(u) C[u, z] \ge \sum_{u \in U} p^*(u) C[u, b] \ge 1/2$.
- If $B_D(z) \cap K_1 = \emptyset$: then $B_D(z) \subseteq K_2$ is non-empty. Pick any $z' \in B_D(z) \subseteq K_2$. For every $x \in N^+_{K_2}[z]$, since $z' \in B_D(z)$, we have $x \neq z'$ and $x \not\to z'$; because $D[K_2]$ is semicomplete, $z' \to x$. Hence $N^+_{K_2}[z] \subseteq N^+_{K_2}(z')$, so

```math
d^+_{K_2}(z') \ge |N^+_{K_2}[z]| = d^+_{K_2}(z) + 1 > d^+_{K_2}(z).
```

Thus $z'$ either lies in $K_{\mathrm{glob}} \subseteq U$ or has strictly larger out-degree in $K_2$ than $z$. By the implication above and the induction hypothesis, $\sum_{u \in U} p^*(u) C[u, z] \ge \sum_{u \in U} p^*(u) C[u, z'] \ge 1/2$.

Therefore $\mu := \sum_{u \in U} p^*(u) \delta_{Q_u}$ certifies `Plain WLQK >= 1/2` on $D$. Part 2 follows immediately from Lane 117 Theorem 4 (`Plain WLQK >= 1/2` $\iff$ `Sim(D)` for all source-free $\alpha(D) \le 2$) and Lane 111 Theorem 2.2 (Arbitrary-Sink Integral SQK from `Sim(D)`). $\blacksquare$

---

## 3. Theorem 3: Universal Weighted Chvátal–Lovász Heavy-Self-Weight Deletion

**Theorem 3.** *Let $D = (V, A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons) and let $w \in \Delta(V)$. Suppose there exists a vertex $v \in V$ such that $w(v) \ge w(N^+(v))$. Let $H := D - N^+[v]$. Then every quasi-kernel $Q' \in \mathcal{Q}(H)$ satisfying $w(N^+_H[Q']) \ge \frac{1}{2} w(V(H))$ lifts via Chvátal–Lovász to a quasi-kernel $Q \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge \frac{1}{2}$.*

*Proof.* If $V(H) = \emptyset$, then $Q = \{v\} \in \mathcal{Q}(D)$ covers $w(N^+[v]) = 1 \ge 1/2$. Otherwise:
- **Case 1 ($Q' \cap N^-(v) = \emptyset$):** Then $Q := Q' \cup \{v\}$ is an independent set with $N^{++}_D[Q] \supseteq N^+[v] \cup V(H) = V$, so $Q \in \mathcal{Q}(D)$, and
  $$w(N^+_D[Q]) \ge w(N^+[v]) + w(N^+_H[Q']) \ge w(N^+[v]) + \frac{1}{2}(1 - w(N^+[v])) = \frac{1}{2} + \frac{1}{2} w(N^+[v]) \ge \frac{1}{2}.$$
- **Case 2 ($Q' \cap N^-(v) \neq \emptyset$):** Then $v \in N^+_D(Q')$, so $N^+[v] \subseteq N^{++}_D[Q']$ and hence $Q := Q' \in \mathcal{Q}(D)$. Since $v \in N^+_D[Q'] \setminus V(H)$,
  $$w(N^+_D[Q']) \ge w(N^+_H[Q']) + w(v) \ge \frac{1}{2}\big(1 - w(v) - w(N^+(v))\big) + w(v) = \frac{1}{2} + \frac{w(v) - w(N^+(v))}{2} \ge \frac{1}{2}. \quad \blacksquare$$

---

## 4. Remaining Frontier & Finite Search Summary (Not Proof)

- **Open Core for $\alpha(D) \le 2$:** Co-bipartite digraphs where **both** $K_1$ and $K_2$ contain vertices $u$ whose non-neighborhood $D[M(u)]$ is not hereditarily dominated (e.g., both sides contain induced $K_1 \cup \vec{C}_3$ structures, as in `G13_irred` and $H_{19}^{\mathrm{HA,irred}}$), and non-co-bipartite $\alpha(D) \le 2$ digraphs with $\Delta(\overline{D}) \ge 3$ and induced $K_1 \cup \vec{C}_3$.
- **Finite Search Evidence (not proof):**
  - `probe_subclasses.cpp`: 0/86,515 SA failures for reduced $V \times S_{\mathrm{ok}}$ on $\Delta(\overline{D}) \le 3$ (min `0.538971`), 0/78,288 on acyclic-$K_2$ co-bipartite, 0/100,125 on $|K_2| \le 2$ co-bipartite.
  - `probe_engines_alpha2.cpp`: 0/16,000 failures for best-pivot Chvátal–Lovász safe lift on random & adversarial $\alpha(D) \le 2$ digraphs (min `0.500000`).
  - `test_thm_cobip_domorder.cpp` & `test_thm2_onesided_cobip.cpp`: 0/50,640 constructive failures for Theorem 2 across arbitrary digons & sinks (including 8,010 instances where both $K_1$ and $K_2$ contain cycles).

## 5. File Inventory (`scratch/sqk-lane-alpha2-ha-close/`)

- `REPORT.md` — this report.
- `verify_all.py` — exact integer/`Fraction` verification of all 4 suites (exit code 0).
- `attack_ha.cpp`, `sa_break_ha.cpp`, `sa_break_ha_irred.cpp`, `sa_ha_irred_multiT.cpp` — C++17 LP/SA attacks on `HA`.
- `inspect_ha_ce.py`, `test_blowup_ha_irred.py` — exact `Fraction` analysis of $H_9^{\mathrm{HA}}$ and construction of $H_{19}^{\mathrm{HA,irred}}$.
- `probe_bistar_and_cobip.cpp`, `sa_attack_m1.cpp`, `probe_engines_alpha2.cpp`, `probe_subclasses.cpp`, `probe_cobip_acyclic.cpp` — structural probes.
- `test_thm_cobip_domorder.cpp`, `test_thm2_onesided_cobip.cpp` — 50,640-instance constructive verification of Theorem 2.
