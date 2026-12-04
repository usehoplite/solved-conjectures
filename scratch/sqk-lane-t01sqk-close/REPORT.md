# Lane 98 Report: Pushing Both `T01-SQK` Frontiers (Heavy Complete Joins / Cographs & 2-KP)

All artifacts reside under `scratch/sqk-lane-t01sqk-close/` (zero tracked repository file modifications). All five exact integer verification suites pass in `verify_all.py` (exit code 0).

---

## Executive Summary

We establish **four unconditional theorems** (all allowing digons and arbitrary sources where stated) and **two sharp finite refutations** that isolate the exact remaining obstructions on both the Cograph `T01-SQK` and 2-KP `T01-SQK` frontiers:

1. **Theorem 1 (Universal Two-Target `T01-QK` Lemma):** *Every* finite loopless digraph $G$ (digons and sources allowed) and *every* pair $u, v \in V(G)$ admits a quasi-kernel $Q$ of $G$ with $\{u, v\} \subseteq N^+_G[Q]$ (10-line constructive proof).
2. **Theorem 2 (Hereditary Covered-Source SQK & `T01-SQK` Bridge):** For *any* hereditary class $\mathcal{C}$ satisfying `T01-SQK` on source-free digraphs of order $\le r$, *every* $G \in \mathcal{C}$ of order $\le r$ (with arbitrary source set $Z = \mathrm{Src}(G)$) admits:
   - an independent set $Q \subseteq V(G)$ of size $|Q| \le \lfloor |V(G)|/2 \rfloor$ 2-dominating $V(G) \setminus Z$, and
   - for every non-source $x \in V(G) \setminus Z$, an independent set $Q_x \subseteq V(G)$ of size $|Q_x| \le \lfloor |V(G)|/2 \rfloor$ 2-dominating $V(G) \setminus Z$ with $x \in N^+_G[Q_x]$ (15-line constructive proof).
3. **Theorem 3 (Universal Heavy-Join $L_0 = \emptyset$ Closure for $v \in S$):** For *every* source-free complete join $H = L \bowtie S$ of order $m$ (no cograph assumption on $L$ or $S$) with $|S| \le \lfloor (m-1)/2 \rfloor$, $v \in S$, and $L_0 := \{u \in L : N^-_H(u) \cap S = \emptyset\} = \emptyset$, `T01-SQK(H, v)` holds unconditionally. (Strictly generalizes Lane 93 Thm 1.3 $\overline{K_r} \bowtie S$ to arbitrary $L$ when $v \in S$ and every vertex of $L$ has an in-neighbor in $S$.)
4. **Theorem 4 (Universal Complete-Join Contraction Lemma):** For *every* complete join $H = L \bowtie S$, $v \in S$, and non-empty independent set $Q_L \subseteq L$, either $Q_L$ 1-dominates $v$ and 2-dominates $S$, or there exists an independent set $Q_0 \subseteq S$ ($|Q_0| \le |S|$) that 1-dominates $v$, 2-dominates $S$, and 1-dominates *every* vertex of $Q_L$ (hence 2-dominates $N^+_{H[L]}[Q_L]$). Immediate Corollary: whenever $H[L]$ admits an out-kernel of size $\le \lfloor m/2 \rfloor$ (e.g., stars, transitive cographs, or 1-KP with a small out-kernel), `T01-SQK(H, v)` holds unconditionally for all $v \in S$.
5. **Theorem 5 (Sharp Refutation of the Minimal-`T01-QK` Complement Hypothesis on 2-KP):** Explicit 7-vertex oriented (digon-free) 2-acyclic digraphs — including the 9-arc **1-KP + 1v** witness $G_7^{K_1 K_2}$ — where the shrunk $(K_1, K_2)$ `T01-QK` $Q_1$ has $|Q_1| = 4 > 3 = \lfloor 7/2 \rfloor$ yet $(V \setminus Q_1) \cup \{v\}$ contains **zero** `T01-SQK`s of $H$ for $v$ (refuting the naive Lane 93 82/82 complement conjecture; $H$ still has a size-2 `T01-SQK`).
6. **Proposition 6 (Sharp Refutation of Naive All-$Q_S$ $W^*$-Size Bound on Depth-3 Heavy Cograph Joins):** Explicit 9-vertex oriented depth-3 cograph $H_9^{\mathrm{star}} = K_{1,5} \bowtie K_{1,2}$ ($v \in S$) where $S$ contains no `T01-QK` of $H$ for $v$ and the unique `T01-QK` $Q_S = \{6\}$ of $H[S]$ has $W^*(Q_S) = \overline{K_5}$ (minimum QK size $5 > 4 = \lfloor 9/2 \rfloor$), while Theorem 4 immediately yields the size-1 `T01-SQK` $\{0\}$.

**Finite Search Status (Zero `T01-SQK` Counterexamples Found):**
- **Cograph heavy joins:** 0 `T01-SQK` failures across 17,767 heavy cograph joins (159,370 $(H, v)$ pairs, $m = 5 \dots 12$) and 73,254 general heavy joins.
- **2-KP `T01-SQK`:** 0 `T01-SQK` failures across 28,373 random/sparse 2-KP digraphs and 420,487 adversarial SA steps ($m = 5 \dots 11$).

---

## Definitions & Conventions (Outward QK Convention)

Let $H = (V, A)$ be a finite loopless digraph of order $m = |V|$ (digons $u \leftrightarrow v$ allowed).
- $N^+_H(u) = \{w \in V : u \to w\}$, $N^+_H[u] = \{u\} \cup N^+_H(u)$; for $X \subseteq V$, $N^+_H[X] = X \cup \bigcup_{x \in X} N^+_H(x)$. Similarly $N^-_H(u), N^-_H[u]$.
- $\mathrm{Src}(H) = \{u \in V : N^-_H(u) = \emptyset\}$; $H$ is **source-free** iff $\mathrm{Src}(H) = \emptyset$.
- An **independent set (IS)** $Q \subseteq V$ has no arcs between its vertices.
- A **quasi-kernel (QK)** of $H$ is an IS $Q \subseteq V$ with $N^+_H[N^+_H[Q]] = V$ (every vertex is at distance $\le 2$ from $Q$).
- **`T01-QK(H, v)`**: a QK $Q$ of $H$ with $v \in N^+_H[Q]$. **`T01-SQK(H, v)`**: a `T01-QK(H, v)` with $|Q| \le \lfloor m/2 \rfloor$.

---

## Section 1: Universal Two-Target `T01-QK` & Hereditary Covered-Source Bridge

### Theorem 1 (Universal Two-Target `T01-QK` Lemma)
*For every finite loopless digraph $G = (V, A)$ (digons and sources allowed) and every pair $u, v \in V$, there exists a quasi-kernel $Q$ of $G$ such that $\{u, v\} \subseteq N^+_G[Q]$.*

**Proof.**
1. **Case $u = v$:** Let $Q_0$ be any QK of $G - N^+_G[v]$ (exists by Chvátal–Lovász). If $Q_0 \cap N^-_G(v) \neq \emptyset$, set $Q := Q_0$; otherwise set $Q := Q_0 \cup \{v\}$. Then $Q$ is a QK of $G$ with $v \in N^+_G[Q]$.
2. **Case $u, v$ non-adjacent:** Let $Q_0$ be any QK of $G - N^+_G[\{u, v\}]$, and set $S_0 := \{w \in \{u, v\} : Q_0 \cap N^-_G(w) = \emptyset\}$. Since $u, v$ are non-adjacent, $Q_0$ has no arcs from $\{u, v\}$, and no arcs to $S_0$, the set $Q := Q_0 \cup S_0$ is independent. Each $w \in \{u, v\}$ lies in $S_0 \subseteq Q$ or in $N^+_G(Q_0) \subseteq N^+_G(Q)$, so $\{u, v\} \subseteq N^+_G[Q]$. Consequently $N^+_G(\{u, v\})$ is at distance $\le 2$ from $Q$, and $G - N^+_G[\{u, v\}]$ is 2-dominated by $Q_0 \subseteq Q$.
3. **Case $u, v$ adjacent:** Without loss of generality $v \to u$. Let $Q_0$ be any QK of $G - N^+_G[\{u, v\}]$. Note that there are no arcs from $\{u, v\}$ to $Q_0$.
   - *Subcase 3a ($Q_0 \cap N^-_G(v) = \emptyset$):* Set $Q := Q_0 \cup \{v\}$. Then $Q$ is independent, $v \in Q$, and $v \to u \implies u \in N^+_G(Q)$. Moreover $N^+_G[v]$ is 1-dominated by $v$, $N^+_G(u)$ is 2-dominated by $v$ (via $v \to u \to N^+_G(u)$), and $G - N^+_G[\{u, v\}]$ is 2-dominated by $Q_0$.
   - *Subcase 3b ($Q_0 \cap N^-_G(v) \neq \emptyset$ and $Q_0 \cap N^-_G(u) \neq \emptyset$):* Set $Q := Q_0$. Then $\{u, v\} \subseteq N^+_G(Q_0)$, so $N^+_G[\{u, v\}]$ is 2-dominated by $Q_0$, and $G - N^+_G[\{u, v\}]$ is 2-dominated by $Q_0$.
   - *Subcase 3c ($Q_0 \cap N^-_G(v) \neq \emptyset$ and $Q_0 \cap N^-_G(u) = \emptyset$):* Set $Q := Q_0 \cup \{u\}$. Since $Q_0$ has no arcs from $u$ and no arcs to $u$, $Q$ is independent; $u \in Q$ and $v \in N^+_G(Q_0) \subseteq N^+_G(Q)$. Moreover $N^+_G[u]$ is 1-dominated by $u$, $N^+_G[v]$ is 2-dominated by $Q_0$ (since $v \in N^+_G(Q_0)$), and $G - N^+_G[\{u, v\}]$ is 2-dominated by $Q_0$. $\square$

---

### Theorem 2 (Hereditary Covered-Source SQK & `T01-SQK` Bridge)
*Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs (digons allowed) and $r \ge 1$.*
- **(A) Covered-Source SQK:** *If every source-free $G \in \mathcal{C}$ of order $\le r$ has an SQK ($|Q| \le \lfloor |V(G)|/2 \rfloor$), then every $G \in \mathcal{C}$ of order $\le r$ (with arbitrary source set $Z := \mathrm{Src}(G)$) has an independent set $Q \subseteq V(G)$ of size $|Q| \le \lfloor |V(G)|/2 \rfloor$ that 2-dominates $V(G) \setminus Z$.*
- **(B) Covered-Source `T01-SQK`:** *If every source-free $G \in \mathcal{C}$ of order $\le r$ satisfies `T01-SQK`, then every $G \in \mathcal{C}$ of order $\le r$ and every non-source $x \in V(G) \setminus Z$ admits an independent set $Q \subseteq V(G)$ of size $|Q| \le \lfloor |V(G)|/2 \rfloor$ that 2-dominates $V(G) \setminus Z$ and satisfies $x \in N^+_G[Q]$.*

**Proof.** We prove (A) and (B) by strong induction on $n := |V(G)| \le r$. If $Z = \emptyset$, then $G$ is source-free and the hypothesis on $\mathcal{C}$ applies directly. Assume $Z \neq \emptyset$, and set $R := G - Z$ and $Z_1 := \mathrm{Src}(R)$. If $V(R) = \emptyset$, take $Q = \emptyset$ for (A) (and (B) is vacuous). Every $u \in Z_1$ has $N^-_R(u) = \emptyset$ and $u \notin Z = \mathrm{Src}(G)$, hence has an in-neighbor in $Z$. Choose an inclusion-minimal subset $S_0 \subseteq Z$ such that $Z_1 \subseteq N^+_G(S_0)$. By minimality, each $z \in S_0$ has a private out-neighbor $u_z \in Z_1$ with $N^-_G(u_z) \cap S_0 = \{z\}$, so $|S_0| \le |Z_1|$ and $|S_0| \le |Z|$. Define $R' := R - N^+_G(S_0) = G - (Z \cup N^+_G(S_0))$. Since $Z \cap N^+_G(S_0) = \emptyset$ and $Z_1 \subseteq N^+_G(S_0)$, we have
```math
|V(R')| = n - |Z| - |N^+_G(S_0)| \le n - 2|S_0| < n.
```

**Proof of (A):** By induction on $R' \in \mathcal{C}$, let $Q' \subseteq V(R')$ be an IS of size $|Q'| \le \lfloor |V(R')|/2 \rfloor \le \lfloor n/2 \rfloor - |S_0|$ 2-dominating $V(R') \setminus \mathrm{Src}(R')$. Set $Q := S_0 \cup Q'$. Then $|Q| \le \lfloor n/2 \rfloor$, and $Q$ is independent ($S_0 \subseteq Z$ has no internal or incoming arcs; $Q' \subseteq R'$ has no incoming arcs from $S_0$). Every $u \in V(R) \cap N^+_G(S_0)$ is 1-dominated by $S_0$; every $u \in V(R') \setminus \mathrm{Src}(R')$ is 2-dominated by $Q'$; and every $u \in \mathrm{Src}(R')$ lies outside $Z_1 = \mathrm{Src}(R)$, so $u$ has an in-neighbor in $V(R) \setminus V(R') = V(R) \cap N^+_G(S_0)$ and is 2-dominated by $S_0$.

**Proof of (B):** Let $x \in V(G) \setminus Z = V(R)$.
- *Case 1 ($x \in N^+_G(S_0)$):* The set $Q = S_0 \cup Q'$ from (A) already satisfies $x \in N^+_G(S_0) \subseteq N^+_G[Q]$.
- *Case 2 ($x \in V(R') \setminus \mathrm{Src}(R')$):* Apply induction (B) to $(R', x)$ to obtain $Q' \subseteq V(R')$ of size $\le \lfloor n/2 \rfloor - |S_0|$ with $x \in N^+_{R'}[Q']$ 2-dominating $V(R') \setminus \mathrm{Src}(R')$; then $Q := S_0 \cup Q'$ satisfies all requirements.
- *Case 3 ($x \in \mathrm{Src}(R')$):*
  - *Subcase 3a ($|Z| + |N^+_G(S_0)| \ge 2|S_0| + 1$):* Set $R'' := R' - N^+_{R'}[x]$. Then $|V(R'')| \le |V(R')| - 1 \le n - 2(|S_0| + 1)$. By (A) on $R'' \in \mathcal{C}$, pick an IS $Q'' \subseteq V(R'')$ of size $\le \lfloor n/2 \rfloor - |S_0| - 1$ 2-dominating $V(R'') \setminus \mathrm{Src}(R'')$, and set $Q := S_0 \cup \{x\} \cup Q''$. Since $x \in \mathrm{Src}(R')$ has no in-neighbors in $R' \supseteq Q''$ and no out-neighbors in $R''$, $Q$ is independent, $|Q| \le \lfloor n/2 \rfloor$, and $x \in Q$. Every $u \in \mathrm{Src}(R'')$ either has an in-neighbor in $N^+_{R'}[x]$ (2-dominated by $x$) or belongs to $\mathrm{Src}(R') \setminus \{x\}$ (has an in-neighbor in $V(R) \cap N^+_G(S_0)$, 2-dominated by $S_0$).
  - *Subcase 3b ($|Z| + |N^+_G(S_0)| = 2|S_0|$):* Since $|S_0| \le |Z|$ and $|S_0| \le |Z_1| \le |N^+_G(S_0)|$, we have $S_0 = Z$ and $N^+_G(Z) = Z_1$ with $|Z| = |Z_1|$. The private out-neighbor map $z \mapsto u_z$ is therefore a bijection $Z \to Z_1$, so every $w \in Z_1$ has a *unique* in-neighbor $z_w \in Z$. Since $x \in \mathrm{Src}(R')$ lies outside $Z_1 = \mathrm{Src}(R)$, $x$ has an in-neighbor $w \in V(R) \cap N^+_G(Z) = Z_1$. Set $S_0' := (Z \setminus \{z_w\}) \cup \{w\}$. Then $S_0'$ is independent (no $z \in Z \setminus \{z_w\}$ has an arc to $w$), $|S_0'| = |Z| = |S_0|$, $x \in N^+_G(w) \subseteq N^+_G[S_0']$, and $Z_1 \subseteq N^+_G[S_0']$. Setting $R^* := R - N^+_G[S_0']$, we have $Z_1 \cup \{x\} \subseteq V(R) \cap N^+_G[S_0']$ with $x \notin Z_1$, so $|V(R^*)| \le n - |Z| - |Z_1| - 1 = n - 2|S_0'| - 1$. By (A) on $R^* \in \mathcal{C}$, pick an IS $Q^* \subseteq V(R^*)$ of size $\le \lfloor n/2 \rfloor - |S_0'|$ 2-dominating $V(R^*) \setminus \mathrm{Src}(R^*)$, and set $Q := S_0' \cup Q^*$. Since $w \in Z_1 = \mathrm{Src}(R)$ has no in-neighbors in $R \supseteq Q^*$ and $Q^*$ is disjoint from $N^+_G[S_0']$, $Q$ is independent, $|Q| \le \lfloor n/2 \rfloor$, $x \in N^+_G[Q]$, and every $u \in \mathrm{Src}(R^*)$ lies outside $Z_1 = \mathrm{Src}(R)$ and hence has an in-neighbor in $V(R) \cap N^+_G[S_0']$, so $Q$ 2-dominates $V(G) \setminus Z$. $\square$

---

## Section 2: Heavy Complete Joins & Cograph `T01-SQK`

### Theorem 3 (Universal Heavy-Join $L_0 = \emptyset$ Closure for $v \in S$)
*Let $H = L \bowtie S$ be any source-free complete join of order $m \ge 2$ (digons allowed; no cograph assumption on $L$ or $S$) with $|S| \le \lfloor (m-1)/2 \rfloor$ and $v \in S$. Define $L_0 := \{u \in L : N^-_H(u) \cap S = \emptyset\}$. If $L_0 = \emptyset$, then `T01-SQK(H, v)` holds unconditionally.*

**Proof.** Note $|S| \le \lfloor m/2 \rfloor$. If $S$ contains a `T01-QK` of $H$ for $v$, its size is $\le |S| \le \lfloor m/2 \rfloor$ and we are done. Suppose $S$ contains no `T01-QK` of $H$ for $v$.

Take any `T01-QK` $Q_S$ of $H[S]$ for $v$ (Theorem 1 with $u = v$). Since $Q_S$ is not a QK of $H$, by Lane 93 Thm 1.1 (Universal Join Complement `T01-QK` Lemma), $W^* := L \setminus N^+_H(N^+_{H[S]}[Q_S]) \neq \emptyset$ and every QK of $H[W^*]$ is a `T01-QK` of $H$ for $v$ inside $L$. Hence $L$ contains at least one `T01-QK` of $H$ for $v$. Let $Q \subseteq L$ be a **minimum-size** `T01-QK` of $H$ for $v$ inside $L$, and suppose for contradiction that $|Q| > \lfloor m/2 \rfloor$.

1. **At least two vertices of $Q$ send an arc to $v$:** Suppose only one vertex $x_v \in Q$ satisfies $x_v \to v$. By the complete-join property, every $y \in Q \setminus \{x_v\}$ satisfies $v \to y$. Then $Q \setminus \{x_v\} \subseteq N^+_H(v) \subseteq N^+_H(N^+_{H[S]}[Q_S])$, so $W^*(Q_S) \subseteq L \setminus (Q \setminus \{x_v\})$. Hence
   ```math
   |W^*(Q_S)| \le |L| - (|Q| - 1) \le (m - 1) - \lfloor m/2 \rfloor = \lceil m/2 \rceil - 1 \le \lfloor m/2 \rfloor.
   ```
   Any QK of $H[W^*(Q_S)]$ is then a `T01-QK` of $H$ for $v$ inside $L$ of size $\le \lfloor m/2 \rfloor < |Q|$, contradicting minimality of $Q$.
2. **Pigeonhole self-private vertex:** Since at least two vertices of $Q$ 1-dominate $v$, for every $x \in Q$ the set $Q \setminus \{x\}$ still 1-dominates $v$, so by minimality of $Q$ there exists a private vertex $p(x) \in V(H)$ 2-dominated by $x$ and not by $Q \setminus \{x\}$. The vertices $\{p(x) : x \in Q\}$ are pairwise distinct. Because $|V(H) \setminus Q| = m - |Q| < |Q|$, by the Pigeonhole Principle some $x \in Q$ satisfies $p(x) \in Q$, which forces $p(x) = x$ (since every $y \in Q \setminus \{x\}$ is at distance 0 from $Q \setminus \{x\}$).
3. **Complete-join forcing + Two-Target `T01-QK`:** Because $L_0 = \emptyset$, $x$ has an in-neighbor $s_x \in S$ ($s_x \to x$). For every $y \in Q \setminus \{x\}$, we cannot have $y \to s_x$ (otherwise $y \to s_x \to x$ would 2-dominate $x$ from $Q \setminus \{x\}$); by the complete-join property, $s_x \to y$. Hence $s_x \to q$ for **every** $q \in Q$. Apply Theorem 1 to $H[S]$ for $(v, s_x)$ to obtain a QK $Q'_S$ of $H[S]$ with $\{v, s_x\} \subseteq N^+_{H[S]}[Q'_S]$. Since $S$ contains no `T01-QK` of $H$ for $v$, Lane 93 Thm 1.1 yields $W^{**} := L \setminus N^+_H(N^+_{H[S]}[Q'_S]) \neq \emptyset$ such that every QK of $H[W^{**}]$ is a `T01-QK` of $H$ for $v$ inside $L$. Because $s_x \in N^+_{H[S]}[Q'_S]$ and $s_x \to Q$, we have $Q \subseteq N^+_H(N^+_{H[S]}[Q'_S])$, whence $W^{**} \subseteq L \setminus Q$ and
   ```math
   |W^{**}| \le |L| - |Q| \le (m - 1) - (\lfloor m/2 \rfloor + 1) < \lfloor m/2 \rfloor.
   ```
   Any QK of $H[W^{**}]$ has size $< \lfloor m/2 \rfloor < |Q|$, contradiction. $\square$

---

### Theorem 4 (Universal Complete-Join Contraction Lemma)
*Let $H = L \bowtie S$ be any finite loopless complete join, let $v \in S$, and let $Q_L \subseteq L$ be any non-empty independent set of $H[L]$. Then at least one of the following holds:*
1. *$Q_L$ 1-dominates $v$ and 2-dominates all of $S$;*
2. *there exists an independent set $Q_0 \subseteq S$ (hence $|Q_0| \le |S|$) that 1-dominates $v$, 2-dominates all of $S$, and 1-dominates every vertex of $Q_L$ (hence 2-dominates all of $N^+_{H[L]}[Q_L]$).*

**Proof.** Construct the auxiliary digraph $G_{S, Q_L}$ on $S \cup \{q^*\}$ by keeping $H[S]$ and adding:
- $q^* \to s$ whenever $\exists q \in Q_L$ with $q \to s$, and
- $s \to q^*$ whenever $\forall q \in Q_L$, $s \to q$.

For every $s \in S$, if $q^* \not\to s$, then no $q \in Q_L$ sends an arc to $s$, so by the complete-join property every $q \in Q_L$ satisfies $s \to q$, giving $s \to q^*$. Thus $q^*$ is adjacent to every vertex of $S$ in $G_{S, Q_L}$.

Apply Theorem 1 to $G_{S, Q_L}$ for the pair $(v, q^*)$ to obtain a QK $Q_0$ of $G_{S, Q_L}$ with $\{v, q^*\} \subseteq N^+_{G_{S, Q_L}}[Q_0]$. Since $q^*$ is adjacent to all of $S$, either $Q_0 = \{q^*\}$ or $Q_0 \subseteq S$:
- If $Q_0 = \{q^*\}$, then $q^* \to v$ (so $Q_L$ 1-dominates $v$) and every $s \in S$ is at distance $\le 2$ from $q^*$ in $G_{S, Q_L}$ (either $q^* \to s$ or $q^* \to s' \to s$, so $Q_L$ 2-dominates $S$), giving Outcome 1.
- If $Q_0 \subseteq S$, then $Q_0$ is an IS in $S$ with $v \in N^+_{H[S]}[Q_0]$. Because $q^* \in N^+_{G_{S, Q_L}}(Q_0)$, some $s_0 \in Q_0$ satisfies $s_0 \to q^*$, i.e., $s_0 \to q$ for every $q \in Q_L$; thus $Q_0$ 1-dominates all of $Q_L$ and 2-dominates $N^+_{H[L]}[Q_L]$. Finally, every $s \in S$ is at distance $\le 2$ from $Q_0$ in $G_{S, Q_L}$: any 2-path inside $S$ lifts directly, and any 2-path $s_0 \to q^* \to s$ lifts to a genuine 2-path $s_0 \to q \to s$ in $H$ (since $s_0 \to q$ for all $q \in Q_L$ and some $q \in Q_L$ has $q \to s$). This gives Outcome 2. $\square$

**Corollary 4.1:** *If $H = L \bowtie S$ ($|S| \le \lfloor m/2 \rfloor$, $v \in S$) is any complete join such that $H[L]$ admits an out-kernel $Q_L$ of size $|Q_L| \le \lfloor m/2 \rfloor$ (e.g., $H[L]$ is a disjoint union of stars or transitive cographs), then `T01-SQK(H, v)` holds unconditionally.*

---

### Proposition 6 (Sharp Obstruction to Naive All-$Q_S$ $W^*$-Size Bound on Heavy Cograph Joins)
The depth-3 oriented source-free cograph $H_9^{\mathrm{star}} = L \bowtie S$ of order $m = 9$ ($\lfloor m/2 \rfloor = 4$) with $L = \{0 \to 1, 2, 3, 4, 5\}$ ($K_{1,5}$), $S = \{6 \to 7, 6 \to 8\}$ ($K_{1,2}$), $v = 6$, and cross-arcs $\{1,2,3,4,5\} \to \{6,7,8\}$, $0 \to \{6,8\}$, $7 \to 0$ satisfies:
- $S$ contains **no** `T01-QK` of $H_9^{\mathrm{star}}$ for $v = 6$;
- the unique `T01-QK` $Q_S = \{6\}$ of $H[S]$ for $v = 6$ has $W^*(Q_S) = \{1, 2, 3, 4, 5\} = \overline{K_5}$ (minimum QK size $5 > 4$);
- yet Corollary 4.1 (with $Q_L = \{0\}$) immediately returns the size-1 `T01-SQK` $\{0\}$.

---

## Section 3: Sharp Refutation of the Minimal-`T01-QK` Complement Hypothesis on 2-KP

### Theorem 5 (7-Vertex Oriented 2-Acyclic / 1-KP + 1v Refutations)
Both the arbitrary minimal-`T01-QK` complement hypothesis and the $(K_1, K_2)$ shrunk minimal-`T01-QK` complement hypothesis are **false** at $m = 7$ ($\lfloor m/2 \rfloor = 3$) even for oriented (digon-free) 2-acyclic digraphs:

1. **$G_7^{\mathrm{arb}}$ (2-acyclic: $A_1 = \{0,1,2,3\}$, $A_2 = \{4,5,6\}$, $v = 0$, 9 arcs):**
   ```
   Arcs: (1,2), (2,3), (2,5), (3,4), (3,6), (5,6), (6,0), (6,1), (6,2)
   ```
   - $I = \{0, 1, 4, 5\}$ is an inclusion-minimal `T01-QK` of size $4 > 3$.
   - $(V \setminus I) \cup \{0\} = \{0, 2, 3, 6\}$ contains **0** `T01-SQK`s of $G_7^{\mathrm{arb}}$ for $v = 0$.
   - $G_7^{\mathrm{arb}}$ still admits the size-2 `T01-SQK` $\{4, 6\}$.

2. **$G_7^{K_1 K_2}$ (1-KP + 1v: $A_1 = \{0\}$, $A_2 = \{1,2,3,4,5,6\}$ acyclic, $v = 0$, 9 arcs):**
   ```
   Arcs: (0,1), (1,2), (1,3), (1,4), (1,6), (3,4), (4,0), (4,5), (5,0)
   ```
   - $U = V \setminus N^+_H[0] = \{2, 3, 4, 5, 6\} \subseteq A_2$ has unique out-kernel $Q_0 = \{2, 3, 5, 6\}$. Since $5 \to 0$, $Q_1 = Q_0 = \{2, 3, 5, 6\}$ is already a `T01-QK` of size $4 > 3$, and is **inclusion-minimal** (dropping $2, 3, 6$ leaves that vertex at distance 3; dropping $5$ leaves $v = 0$ at distance 2 via $3 \to 4 \to 0$).
   - $(V \setminus Q_1) \cup \{0\} = \{0, 1, 4\}$ induces a directed $C_3$, and none of $\{0\}, \{1\}, \{4\}$ is a `T01-SQK` of $G_7^{K_1 K_2}$ for $v = 0$ ($\{0\}$ misses $5$; $\{1\}$ does not 1-dominate $0$; $\{4\}$ misses $2, 3, 6$).
   - $G_7^{K_1 K_2}$ still admits the size-2 `T01-SQK` $\{0, 3\}$.

---

## Section 4: Exact Remaining Open Cores

1. **Cograph `T01-SQK`:** Reduced via Theorems 1–4 (and Lane 93 Thms 1.1–1.4) to heavy cograph joins $H = L \bowtie S$ ($|S| \le \lfloor (m-1)/2 \rfloor$, $S_{\mathrm{all}} = \emptyset$, $L$ not an IS, $\mathrm{Src}(H[L]) \neq \emptyset$) in the two narrowed subcases:
   - $v \in S$ with $L_0 \neq \emptyset$ and $H[L]$ having no out-kernel of size $\le \lfloor m/2 \rfloor$;
   - $v \in L$ (where Theorem 2 gives a Covered-Source `T01-SQK` $Q_L \subseteq L$ of size $\le \lfloor m/2 \rfloor$ with $v \in N^+_{H[L]}[Q_L]$ 2-dominating $L \setminus \mathrm{Src}(H[L])$, leaving only the case where $Q_L$ fails to 2-dominate $S$ or $\mathrm{Src}(H[L])$).
2. **2-KP `T01-SQK`:** Still 0 counterexamples across all 28,373 random/sparse tests and 420,487 SA steps, but Theorem 5 proves that the $(V \setminus Q_1) \cup \{v\}$ complement route is refuted even on 1-KP + 1v; closing 2-KP `T01-SQK` requires a genuine non-complement mechanism (such as mixing vertices of $Q_1$ and $V \setminus Q_1$, as $\{0, 3\}$ does on $G_7^{K_1 K_2}$).
