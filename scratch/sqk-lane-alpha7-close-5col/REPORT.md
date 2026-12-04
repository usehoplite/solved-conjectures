# $\alpha(D) \le 7$ Global Blocker Structure & Complete Multipartite / 5-Colorable FSQK Report

Building directly on Lane 39 (`sc_39dfe0363974b207626bd4da936a7460ac597b32e4de5e27f82a3247bfd12e7d`), we prove two unconditional general theorems on complete multipartite digraphs (including digons), establish the **Global Blocker ($B_i^{**}$) Refinement** and **Global Blocker Arc-Restriction Lemma** for the remaining $\alpha(D) \le 7$ subcases $(1,3,3)$ and $(0,0,7)$, and sharpen the empirical picture for non-complete 5- and 6-colorable Out-KP / Bipartite Remainder. All proofs and witnesses are cross-checked with exact `Fraction` arithmetic in `verify_all.py`.

---

## 1. Target 2 — Unconditional Theorems on Complete Multipartite Digraphs (Including Digons)

### Theorem 2A (Complete 6-Partite Bipartite-Remainder & Pair-Split, Including Digons — Sharp at $k = 6$)
**Statement.** Let $H = C_1 \sqcup \dots \sqcup C_k$ be any finite loopless complete $k$-partite digraph with $k \le 6$ (every pair of vertices in distinct color classes has at least one arc; digons allowed). Then there exists a color class $C_{i^*} \in \mathcal{Q}(H)$ such that $V(H) \setminus N^+_H[C_{i^*}]$ intersects at most $2$ color classes, hence is **bipartite** and **out-KP**. Consequently, by Lemma B there exists $S_2 \in \mathcal{Q}(H)$ with $N^+_H[C_{i^*}] \cup N^+_H[S_2] = V(H)$ (**Pair-Split**), giving $\mathrm{WLQK}(H) \ge 1/2$. This bound is sharp at $k = 6$: $\mathrm{Paley}_7$ ($k = 7$) has no bipartite remainder and fails Pair-Split ($\max |N^+[S_1] \cup N^+[S_2]| = 6 < 7$).

**Proof.**
1. Define the directed graph $G$ on $\{1, \dots, k\}$ by $a \to_G b \iff C_b \not\subseteq N^+_H[C_a]$ (equivalently, $\exists v \in C_b$ with no in-neighbor in $C_a$).
2. *$G$ is oriented (no 2-cycles):* if $a \to_G b$ and $b \to_G a$, pick $v \in C_b \setminus N^+_H[C_a]$ and $u \in C_a \setminus N^+_H[C_b]$; then $u \not\to v$ and $v \not\to u$, contradicting completeness between $C_a$ and $C_b$.
3. Choose $i^* \in \{1, \dots, k\}$ minimizing $d^+_G(i^*)$. Since $G$ is oriented on $k \le 6$ vertices, $d^+_G(i^*) \le \lfloor (k-1)/2 \rfloor \le 2$.
4. *Claim: $C_{i^*} \in \mathcal{Q}(H)$.* Suppose for contradiction that some $w \in V(H) \setminus N^{++}_H[C_{i^*}]$ exists, say $w \in C_b$ ($b \ne i^*$). Since $w \notin N^+_H[C_{i^*}]$, we have $i^* \to_G b$. For every $x \in \{1, \dots, k\} \setminus (\{i^*\} \cup N^+_G(i^*))$, we have $C_x \subseteq N^+_H[C_{i^*}]$, so no vertex of $C_x$ has an arc to $w$ (else $w \in N^{++}_H[C_{i^*}]$); thus $w \in C_b \setminus N^+_H[C_x]$, giving $x \to_G b$. Hence $d^-_G(b) \ge 1 + (k - 1 - d^+_G(i^*)) = k - d^+_G(i^*)$. Since $G$ is oriented, $d^+_G(b) \le (k - 1) - d^-_G(b) \le d^+_G(i^*) - 1 < d^+_G(i^*)$, contradicting minimality of $i^*$.
5. Thus $C_{i^*} \in \mathcal{Q}(H)$ and $V(H) \setminus N^+_H[C_{i^*}] \subseteq \bigcup_{b \in N^+_G(i^*)} C_b$ is bipartite ($d^+_G(i^*) \le 2$), hence out-KP. Lemma B completes Pair-Split. $\blacksquare$

### Theorem 2B (Complete $k$-Partite Full FSQK for Arbitrary $k \ge 2$, Including Digons)
**Statement.** For every finite loopless source-free complete $k$-partite digraph $D = C_1 \sqcup \dots \sqcup C_k$ (for **every** $k \ge 2$, arbitrary part sizes, digons allowed),
```math
\mathrm{val}_{\mathrm{FSQK}}(D) \le \frac{1}{2}.
```
Specifically, for every nonempty independent set $Q \subseteq C_j$, either some other color class $C_m \in \mathcal{Q}(D)$ ($m \ne j$) satisfies $C_m \cap Q = \emptyset$ ($\mathrm{val}_Q(D) = 0$), or there exist two **disjoint** quasi-kernels $S_1, S_2 \in \mathcal{Q}(D)$ with $S_1 \sqcup S_2 = C_j$ ($\mu = \frac{1}{2}\delta_{S_1} + \frac{1}{2}\delta_{S_2}$ gives $\Pr[q \in F] = \frac{1}{2}$).

**Proof.**
Fix any nonempty independent set $Q$ of $D$; by completeness, $Q \subseteq C_j$ for some $j$. If $\exists m \ne j$ with $C_m \in \mathcal{Q}(D)$, then $\mu = \delta_{C_m}$ gives $\Pr[q \in F] = 0$. Assume $C_m \notin \mathcal{Q}(D)$ for all $m \ne j$.
1. *$M' := \{m \ne j : C_j \subseteq N^{++}_D[C_m]\} = \emptyset$:* Suppose $M' \ne \emptyset$ and choose $m^* \in M'$ minimizing $d^+_G(m^*)$ (with $G$ as in Theorem 2A). Since $C_{m^*} \notin \mathcal{Q}(D)$, pick $w \in V \setminus N^{++}_D[C_{m^*}]$. Because $C_j \subseteq N^{++}_D[C_{m^*}]$, $w \in C_b$ for some $b \ne j$. For every $q \in C_j$: if $q \in N^+_D[C_{m^*}]$ then $q \not\to w \implies w \to q \implies q \in N^+_D[C_b]$; if $q \in N^{++}_D[C_{m^*}] \setminus N^+_D[C_{m^*}]$ then $\exists x \in N^+_D[C_{m^*}]$ with $x \to q$ and $x \not\to w$, so either $x \in C_b$ ($q \in N^+_D[C_b]$) or $w \to x \to q$ ($q \in N^{++}_D[C_b]$). Hence $b \in M'$. By the exact same degree count as Theorem 2A Step 4, $d^+_G(b) \le d^+_G(m^*) - 1 < d^+_G(m^*)$, contradiction.
2. *QK characterization on $C_j$:* Define $A$ on $C_j$ by $q_1 \Rightarrow_A q_2$ ($q_1 \ne q_2$) iff $q_2 \in N^{++}_D[q_1]$. Any $S \subseteq C_j$ with $N^+_A[S] = C_j$ is in $\mathcal{Q}(D)$: if some $u \in C_a$ ($a \ne j$) lay outside $N^{++}_D[S]$, then $S \subseteq N^+_D[u]$ and every $q \in C_j \setminus S$ has $w \in N^+_D(S)$ with $w \to q$ and $w \not\to u$ (so $w \in C_a$ or $u \to w \to q$), giving $C_j \subseteq N^{++}_D[C_a]$ and $a \in M'$, contradiction.
3. *Disjoint dominating pair on $A$:* Let $S_1 \subseteq C_j$ be an inclusion-minimal out-dominating set of $A$, and set $S_2 := C_j \setminus S_1$. Suppose some $q_0 \in S_1$ lies outside $N^+_A[S_2]$. Since $D$ is source-free, $q_0$ has an in-neighbor $v \in V \setminus C_j$. Because $q_0 \notin N^+_A[S_2]$, no $q \in S_2$ has $q \to v$, so by completeness $v \to q$ for all $q \in S_2$. Since $M' = \emptyset$, $C_j \not\subseteq N^+_D[v]$, so $\exists q_1 \in C_j$ with $v \not\to q_1$; as $v \to q_0$ and $v \to S_2$, we must have $q_1 \in S_1 \setminus \{q_0\}$. By completeness $q_1 \to v$, so $q_1 \to v \to q_0$ and $q_1 \to v \to S_2$, making $S_1 \setminus \{q_0\}$ out-dominate $A$, contradicting minimality of $S_1$. Thus $S_1, S_2 \in \mathcal{Q}(D)$ are disjoint and $\frac{1}{2}\delta_{S_1} + \frac{1}{2}\delta_{S_2}$ achieves exact $1/2$. $\blacksquare$

### Non-Complete 5- and 6-Colorable Stress Tests
Across adversarial SA on **non-complete** 5-colorable ($n = 10, 12, 14$, $p \in \{65\%, 75\%, 80\%\}$, oriented & digons) and 6-colorable ($n = 10, 12$) digraphs (`probe_target2.cpp`, `test_target2_sparse.cpp`, `test_bipartite_and_complete.cpp`):
- **0 failures** for Pair-Split, **0 failures** for exact Out-KP Remainder, **0 failures** for **Bipartite Remainder** ($\exists S_1 \in \mathcal{Q}(H)$ with $V \setminus N^+_H[S_1]$ bipartite), and **0 failures** for Min-Remainder Out-KP.
- Proving Bipartite / Out-KP Remainder for *non-complete* 5-colorable digraphs remains open (our 10-vertex $\vec{C}_4 + 2\vec{C}_3$ gadget shows individual color classes can leave $\vec{C}_3$ remainders while off-coloring QKs $\{x_1, x_2\}$ still leave bipartite remainders).

---

## 2. Target 1 — $\alpha(D) \le 7$ Full FSQK: Global Blocker Refinement & Extremal Structure

For the remaining $\mathrm{Paley}_7 + Q + R_{\mathrm{clone}} \sqcup R_{\mathrm{in}}$ subcases $(1,3,3)$ and $(0,0,7)$:

### Lemma 1.1 (True Global Blocker Refinement $B_i^{**}$)
Because every $q \in Q \setminus E_i$ is a source of $D[X_i]$ (Source-Locking), any $T \in \mathcal{Q}(D[Y_i])$ contains $Q \setminus E_i$ and therefore covers all of $N^{++}_D[Q \setminus E_i]$ in the **full** digraph $D$ (not merely inside $D[X_i]$). Defining
```math
B_i^{**} := (X_i \cap N^-_D(u_i)) \setminus N^{++}_D[Q \setminus E_i],
```
any king $u_i \notin K_Q$ with $B_i^{**} = \emptyset$ immediately yields $F_i = \{u_i\} \cup T \in \mathcal{Q}(D)$ avoiding $E_i$.

### Lemma 1.2 (Global Blocker Arc-Restriction Lemma — Proved Unconditionally)
For any $a \ne b \in \mathbb{Z}_7$, $r \in B_a^{**}$, and $s \in B_b^{**}$, if $r \to s$ then every $q \in N^-_D(r) \cap Q$ creates a 2-step path $q \to r \to s$ in $D$, forcing $q \notin Q \setminus E_b$ (else $s \in N^{++}_D[Q \setminus E_b]$). Hence:
```math
r \to s \implies \emptyset \ne N^-_D(r) \cap Q \subseteq (E_a \setminus \{q_a\}) \cap E_b.
```
Across all 42 ordered pairs $(a, b)$ in $\mathrm{Paley}_7$, every $r \in B_a^{**}$ can have out-arcs into **at most $3$** other blocker classes $B_b^{**}$ when $|N^-_D(r) \cap Q| = 1$, **at most $1$** when $|N^-_D(r) \cap Q| = 2$, and **$0$** when $|N^-_D(r) \cap Q| = 3$.

### Corollary 1.3 (All-3-inQ Closure of $(0,0,7)$)
If $(0,0,7)$ holds with $R_{\mathrm{in}} = \bigsqcup_{i=0}^6 B_i^{**}$ and $|N^-_D(r) \cap Q| = 3$ for all $r \in R_{\mathrm{in}}$, then no arcs exist between distinct $B_a^{**}, B_b^{**}$. Taking $T_i \in \mathcal{Q}(D[B_i^{**}])$, the union $T = \bigcup_{i=0}^6 T_i$ is an independent set covering $U$ in $1$ step and $Q \cup R_{\mathrm{clone}}$ in $\le 2$ steps, so $T \in \mathcal{Q}(D)$ avoids **all $7$ vertices of $Q$** ($\mathrm{val}_Q(D) = 0$). Notably, on this 21-vertex witness (`test_all3_inQ.cpp` Case 3), **no $u_i$-containing QK avoids $\ge 4$ vertices of $Q$**, proving that closing general $(0,0,7)$ necessarily requires pure-$R_{\mathrm{in}}$ QKs (not only $U$-seeded QKs).

### Adversarial SA Floors (Under True $B_i^{**}$)
- **$(0,0,7)$ ($r = 7$, 2-flip SA, 50 runs × 500 steps):** `max_avoid_Q >= 6`, `avoidable_kings >= 6`, `cnt_av5 >= 21` (only `max_avoid_Q >= 5` or `avoidable_kings >= 2` is needed!).
- **$(1,3,3)$ ($r = 3, 4, 5$, sharp SA, 40 runs × 600 steps):** `max_avoid_Q >= 5`, `avoidable_kings >= 2`, `cnt_av5 >= 4` (with winning QKs combining $u_k$ and $r \in B_j^{**}$ or using the forced $K_Q$ back-arcs $q_6 \to u_1 \to q_1$, $q_5 \to u_2 \to q_2$, $q_3 \to u_4 \to q_4$ to drop $Q$-vertices).
- **Remaining gap to unconditionally close all $\alpha(D) \le 7$ Full FSQK:** Proving that arbitrary-size $R_{\mathrm{in}}$ in $(1,3,3)$ and $(0,0,7)$ (when $|N^-_D(r) \cap Q| \in \{1, 2\}$ permits bounded inter-$B_i^{**}$ arcs) always admits either a single QK avoiding $\ge 5$ vertices of $Q$ or $\ge 2$ avoidable kings.
