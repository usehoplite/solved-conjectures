# SQK Lane 224: Independent Audit of Lane 221, New Deterministic Strong-$P$ Reductions for 2-Out-Regular / Girth-$\ge 4$ Digraphs, and $\Delta^+ \le 2$ Zero-Induction Structure

## Executive Summary

1. **Target 1 (Independent Audit of Lane 221 / `sc_ae5f861992feca4934ad441de028e09bbff2862ea494f602f7954531950f333f`):**
   - **ModSub & SCC Decomposition (AIRTIGHT):** Independently re-verified both sharp refutations ($C_3[C_3,C_3,\{v\}]$ has 3 Strong-$P$ pairs vs $C_3[C_3,C_3,C_3]$ has 0; 10-vertex $C_2 \to (P_7+v)$ has 0 Strong-$P$ pairs despite both SCCs having Strong-$P$), the 4-case positive Modular Substitution theorem (including unconditional kernel-module lift), and positive Disconnected / Sink-Vertex / Sink-$C_2$ (16/16 exhaustive) / Sink-$C_3$ (64/64 exhaustive) deterministic Strong-$P$ lifts (49 constructive instances).
   - **`SVD_HB+` (AIRTIGHT):** Independently proved across all 12 feasible combinations of $(Q_i \cap A_k, Q_i \cap B_k)$ (including digons $k \leftrightarrow u$ and non-half-blocked $A_k$; noting $A_k \neq \emptyset$ from source-freeness of $D$ is essential for the fallback branch). Verified constructively on 50 adversarial instances (28 with digons, 14 with $|B_k| \ge 2$, 40 with non-HB $A_k$, 12/12 feasible combinations hit).
   - **`DigonDel` (PRECISION CATCH + REPAIR):** Independently confirmed the 6-vertex $\Delta^- \le 2$ refutation of naive $D - \{0,1\}$ lifting, **AND caught a genuine counterexample to Lane 221's stated Condition (ii)** ($B_0 \cup B_1 \subseteq N^-_H[A_0 \cup A_1]$): an exact 7-vertex digraph $D$ ($H = D - \{5,6\}$ source-free, $S_0, S_1$ both structurally half-blocked, $B_0 \cup B_1 = \{0\} \subseteq N^-_H[A_0 \cup A_1]$) where $(Q_1 = \{0\}, Q_2 = \{2\})$ has **0** lifts to $D$ because $Q_1$ 2-reaches $5$ ($0 \to 1 \to 5$) but is at distance **3** from $6$ ($0 \to 1 \to 5 \to 6$). Proved and verified the **exact repair**: Condition (i) requires $(B_0 \setminus (A_0 \cup A_1)) \perp (B_1 \setminus (A_0 \cup A_1))$ (disjoint and complete), and Condition (ii) must be strengthened to $B_0 \subseteq A_1 \cup N^-_H[A_0]$ **and** $B_1 \subseteq A_0 \cup N^-_H[A_1]$. Verified on 40 adversarial instances (20 Cond-i + 20 Repaired Cond-ii).
2. **Target 2 (New Deterministic Strong-$P$ Reductions for 2-Out-Regular & Girth-$\ge 4$ Digraphs):**
   - Exhaustively enumerated all **638** non-isomorphic $n = 6$ oriented SC $\Delta^+ \le 2$ digraphs (including all **23** strictly 2-out-regular and all **44** girth-$\ge 4$ classes).
   - Proved **four** new unconditional deterministic Strong-$P$ reductions (all valid with arbitrary digons, sinks, non-SC components, and girth $\ge 4$):
     - **Theorem 2.1 (`Adj-ID`):** Adjacent In-Domination ($N^-_H[u] \subseteq N^-_D(v)$) — zero-modification lift, NO condition on $B_v$ or girth.
     - **Theorem 2.2 (`NID-SP`):** Non-Adjacent In-Domination / Asymmetric Out-Twin ($u \not\sim v$, $N^-_H(u) \subseteq N^-_D(v)$, $N^+_D(v) \subseteq N^+_H(u)$) — strictly generalizes false twins, NO 3-cycle condition.
     - **Theorem 2.3 (`Peel-DomN+`):** Dominated-Out-Neighborhood Peeling ($H = D - N^+_D[u]$ SF, $B_u \subseteq N^+_D[b_1]$, $A_u$ pair-hit, and either $S_{b_1}$ HB or $\exists a^* \in A_u \setminus S_{b_1}$ with $A_u \setminus \{a^*\}$ HB and $a^*$ complete to $S_{b_1}$) — kills 2-regular $n=6$ escapers (`#20`, `#21`).
     - **Theorem 2.4 (`SVD_CovA`):** Covered-In-Neighborhood SVD ($B_k \subseteq A_k \cup N^-_H(A_k)$ and $A_k$ pair-hit, NO half-blocked requirement on $B_k$).
   - Verified constructively on **80** exact instances (20 each). Full-to-base ($n \le 4$) pure-deterministic Strong-$P$ hit rate jumps from **47.8% $\to$ 68.5%** on exhaustive $n=6$ $\Delta^+ \le 2$ OriSC, **6.5% $\to$ 19.5%** (3.0×) on $n=12$ $\Delta^+ \le 2$ OriSC, and **63.7% $\to$ 85.1%** ($n=6$) / **9.5% $\to$ 25.4%** ($n=12$) on $\Delta^- \le 2$ OriSC.
3. **Target 3 (Zero-Induction Strong-$P$ Structure for $\Delta^+ \le 2$):**
   - **Refutation of "every QK has a Strong-$P$ mate":** Exact 5-vertex oriented SC $\Delta^+ \le 2$ witness ($Q_0 = \{0, 2\}$ has 0 Strong-$P$ mates) and 6-vertex witness where even a maximal-IS QK ($Q_0 = \{0, 2, 5\}$) has 0 Strong-$P$ mates (21/638 $n=6$ iso classes have some QK lacking a mate; 8/638 have *every* max-1-coverage QK lacking a mate; 0/638 have *every* min-size QK lacking a mate; 0/6,292 graphs lack Strong-$P$ overall).
   - **Theorem 3.1 (Residual Out-Degree Drop — Exact $\Delta^+ \le 2$ Dual of Lane 220):** For EVERY finite loopless digraph $D$ with $\Delta^+(D) \le 2$ and EVERY maximal-independent-set QK $Q_0$ (including every max-1-coverage QK and every maximum-size QK), every residual vertex $r \in R_0 = V(D) \setminus N^+_D[Q_0]$ has an arc $r \to q \in Q_0$, and consequently **$\Delta^+(D[R_0]) \le 1$** (functional residual digraph). Verified with 0 exceptions across 6,292 graphs ($n=5\dots 12$) and 706 maximal-IS QKs in `verify_all.py`.

---

## Definitions

For a finite loopless digraph $D = (V, A)$ (digons $u \leftrightarrow v$ permitted unless stated "oriented"):
- $N^+_D(v) = \{u : v \to u\}$, $N^-_D(v) = \{u : u \to v\}$, $N^+_D[S] = S \cup \bigcup_{v \in S} N^+_D(v)$, $N^-_D[S] = S \cup \bigcup_{v \in S} N^-_D(v)$, $N_D(v) = N^+_D(v) \cup N^-_D(v)$.
- $D$ is **source-free (SF)** if $d^-_D(v) = |N^-_D(v)| \ge 1$ for all $v \in V$.
- $Q \subseteq V$ is a **quasi-kernel (QK)** if $Q$ is independent and $N^+_D[N^+_D[Q]] = V$ (every vertex is 2-reached from $Q$).
- $(Q_1, Q_2)$ is a **Strong-$P$ pair** on $D$ if $Q_1, Q_2 \in \mathcal{QK}(D)$, $Q_1 \cap Q_2 = \emptyset$, and $N^+_D[Q_1] \cup N^+_D[Q_2] = V$ (every vertex is 1-covered by $Q_1$ or $Q_2$).
- A set $S \subseteq V(H)$ is **half-blocked (HB)** in $H$ if for every Strong-$P$ pair $(Q_1, Q_2)$ of $H$, at least one of $Q_1, Q_2$ is disjoint from $S$. A sufficient structural certificate is $|S| \le 1$, OR $\exists u \in V(H)$ with $N^-_H[u] \cap S = \emptyset$ and $S \subseteq N_H(w)$ for all $w \in N^-_H[u]$.
- A set $S \subseteq V(H)$ is **pair-hit** in $H$ if for every Strong-$P$ pair $(Q_1, Q_2)$ of $H$, $(Q_1 \cup Q_2) \cap S \neq \emptyset$. A sufficient structural certificate is $\exists u \in S$ with $N^-_H(u) \subseteq S$.

---

## Target 1: Independent Audit of Lane 221 (`sc_ae5f861992feca4934ad441de028e09bbff2862ea494f602f7954531950f333f`)

### 1.1 Modular Substitution & SCC Decomposition — **VERDICT: AIRTIGHT**

- **Sharp Refutation of Unconditional ModSub:**
  - $Q = C_3[C_3, C_3, \{v\}]$ (7 vertices) has **3** Strong-$P$ pairs (in every pair, $v \in Q_1$, $Q_2$ hits $N^+_Q(v)$ and misses $N^-_Q(v)$).
  - Substituting $v \leftarrow C_3$ yields $C_3[C_3, C_3, C_3]$ (9 vertices), which has **0** Strong-$P$ pairs, despite both $Q$ and $C_3$ having Strong-$P$.
- **Sharp Refutation of Unconditional SCC:**
  - Let $P_7$ be the Paley tournament on $\{0,\dots,6\}$ ($i \to i+d \pmod 7$ for $d \in \{1,2,4\}$; 0 Strong-$P$ pairs).
  - Form $P_7 + v$ on $\{0,\dots,7\}$ by adding arcs $7 \to 0$ and $1 \to 7$ (strongly connected, **3** Strong-$P$ pairs).
  - Form $D = C_2 \to (P_7 + v)$ on 10 vertices by adding digon $8 \leftrightarrow 9$ and arcs $8 \to 7, 9 \to 7$. Both SCCs ($C_2$ with 1 Strong-$P$ pair, $P_7 + v$ with 3 Strong-$P$ pairs) have Strong-$P$, yet $D$ has **0** Strong-$P$ pairs (every QK must hit $\{8,9\}$, which 1-covers and blocks $7$ from both $Q_1, Q_2$, forcing a Strong-$P$-like pair on $P_7$ that does not exist).
- **4-Case Positive Modular Substitution Theorem ($D = Q[v \leftarrow H]$):** Given a Strong-$P$ pair $(Q_1, Q_2)$ on $Q$:
  1. $v \notin Q_1 \cup Q_2$: $(Q_1, Q_2)$ lifts unconditionally for any $H$ (1-covering and 2-reaching $v$ transfers to all of $H$).
  2. $v \in Q_1$ and $H$ has a kernel $K$: $((Q_1 \setminus \{v\}) \cup K, Q_2)$ lifts unconditionally.
  3. $v \in Q_1$ and $Q_2 \cap N^-_Q(v) \neq \emptyset$: $((Q_1 \setminus \{v\}) \cup K_H, Q_2)$ lifts for any QK $K_H$ of $H$ (which always exists by Chvátal–Lovász).
  4. $v \in Q_1$, $Q_2 \cap (N^-_Q(v) \cup N^+_Q(v)) = \emptyset$, and $H$ has a Strong-$P$ pair $(K_1, K_2)$: $((Q_1 \setminus \{v\}) \cup K_1, Q_2 \cup K_2)$ lifts.
- **Positive SCC Lifts:** Disconnected, Sink-Vertex, Sink-$C_2$ (16/16 $(U_1, U_2)$ states verified exhaustively), and Sink-$C_3$ (64/64 $(U_1, U_2)$ states verified exhaustively): letting $U_i = C \setminus N^+_D(Q_i)$, if $U_1 = \emptyset$ add any vertex of $U_2$ (if non-empty) to $Q_2$; if $U_1, U_2 \neq \emptyset$ and $\exists x_1 \in U_1, x_2 \in U_2$ with $x_1 \neq x_2$, add $x_1$ to $Q_1$ and $x_2$ to $Q_2$; if $U_1 = U_2 = \{c\}$, both $Q_1, Q_2$ 1-cover $C \setminus \{c\}$ and hence 2-reach $c$, so $(Q_1 \cup \{c\}, Q_2)$ is Strong-$P$.

### 1.2 Single-Vertex Deletion (`SVD_HB+`) — **VERDICT: AIRTIGHT**

**Theorem (`SVD_HB+`):** Let $D$ be source-free, $k \in V(D)$ with $H = D - k$ source-free, $A_k = N^-_D(k) \neq \emptyset$, $B_k = N^+_D(k)$. If (1) every $Q \in \mathcal{QK}(H)$ with $Q \cap B_k \neq \emptyset$ 2-reaches $k$ in $D$ (e.g., $B_k \subseteq A_k \cup N^-_H(A_k)$) and (2) $B_k$ is half-blocked in $H$, then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$ (with **no** half-blockedness condition on $A_k$, and arbitrary digons $k \leftrightarrow u$ permitted).

**Proof (covering all 12 feasible $(Q_i \cap A_k, Q_i \cap B_k)$ combinations):**
By (2), WLOG $Q_2 \cap B_k = \emptyset$.
- **Case 1 ($Q_2 \cap A_k = \emptyset$):** Then $Q_2 \cap (A_k \cup B_k) = \emptyset$ (handles digons automatically), so $Q_2 \cup \{k\}$ is independent and 1-covers $k$.
  - *Subcase 1a ($Q_1$ 2-reaches $k$):* $(Q_1, Q_2 \cup \{k\})$ is Strong-$P$ on $D$.
  - *Subcase 1b ($Q_1$ does not 2-reach $k$):* Then $Q_1 \cap A_k = \emptyset$ and, by (1), $Q_1 \cap B_k = \emptyset$, so $Q_1 \cup \{k\}$ is independent and 1-covers $k$. Moreover, pick any $a \in A_k \neq \emptyset$: since $Q_1$ does not 2-reach $k$, $a \notin N^+_H[Q_1]$. Because $(Q_1, Q_2)$ is Strong-$P$ on $H$, $a \in N^+_H[Q_2]$, so $Q_2$ 2-reaches $k$ via $a \to k$. Thus $(Q_1 \cup \{k\}, Q_2)$ is Strong-$P$ on $D$.
- **Case 2 ($Q_2 \cap A_k \neq \emptyset$):** Then $Q_2$ already 1-covers (and 2-reaches) $k$.
  - *Subcase 2a ($Q_1$ 2-reaches $k$):* $(Q_1, Q_2)$ is already Strong-$P$ on $D$.
  - *Subcase 2b ($Q_1$ does not 2-reach $k$):* Then $Q_1 \cap (A_k \cup B_k) = \emptyset$ by (1), so $(Q_1 \cup \{k\}, Q_2)$ is Strong-$P$ on $D$. $\square$

### 1.3 Digon Deletion (`DigonDel`) — **VERDICT: PRECISION CATCH + EXACT REPAIR**

- **Naive $D - \{0, 1\}$ Refutation (Confirmed):** On 6 vertices ($\Delta^- = 2$), let $0 \leftrightarrow 1$, $H = C_4$ ($2 \to 3 \to 4 \to 5 \to 2$), and arcs $3 \to 0, 0 \to 2, 1 \to 4$. The Strong-$P$ pair $(Q_1 = \{2, 4\}, Q_2 = \{3, 5\})$ on $H$ has **0** lifts to $D$ ($Q_1$ hits $B_0 = \{2\}$ and $B_1 = \{4\}$, misses $A_0 = \{3\}$, and is at distance 3 from $1$).
- **AUDIT CATCH — Counterexample to Lane 221's Stated Condition (ii) ($B_0 \cup B_1 \subseteq N^-_H[A_0 \cup A_1]$):**
  - Let $H$ on $\{0,1,2,3,4\}$ have arcs: $0 \to \{1, 4\}$, $1 \to \{3, 4\}$, $2 \to \{0, 1, 3, 4\}$, $3 \to \{0, 1, 2\}$, $4 \to 2$.
  - $H$ is source-free, $N^-_H[2] = \{2, 3, 4\}$ is disjoint from and complete to $\{0, 1\}$, so $S_0 = \{0, 1\}$ and $S_1 = \{0\}$ are **both structurally half-blocked** in $H$.
  - Form $D$ on 7 vertices by adding digon $5 \leftrightarrow 6$ with $A_0 = \{1\}, B_0 = \{0\}, A_1 = \emptyset, B_1 = \{0\}$.
  - Then $B_0 \cup B_1 = \{0\} \subseteq N^-_H[A_0 \cup A_1] = N^-_H[\{1\}]$ (since $0 \to 1$), satisfying **every** stated hypothesis of Lane 221's `DigonDel` Condition (ii).
  - **Yet** the Strong-$P$ pair $(Q_1 = \{0\}, Q_2 = \{2\})$ on $H$ has **0** lifts to $D$: $Q_1 = \{0\}$ hits both $B_0$ and $B_1$ (blocking both $5$ and $6$ from $Q_1$) and 2-reaches $5$ ($0 \to 1 \to 5$), **but is at distance 3 from $6$** ($0 \to 1 \to 5 \to 6$).
- **Repaired Theorem (`DigonDel-Fixed`):** Let $0 \leftrightarrow 1$ be a digon in $D$ with $H = D - \{0, 1\}$ SF, $A_i = N^-_D(i) \setminus \{1-i\}$, $B_i = N^+_D(i) \setminus \{1-i\}$, $S_i = A_i \cup B_i$. Suppose $S_0, S_1$ are both half-blocked in $H$, AND at least one of the following holds:
  - **(i)** $(B_0 \setminus (A_0 \cup A_1)) \perp (B_1 \setminus (A_0 \cup A_1))$ (disjoint and every cross-pair adjacent in $H$), **OR**
  - **(ii')** $B_0 \subseteq A_1 \cup N^-_H[A_0]$ **AND** $B_1 \subseteq A_0 \cup N^-_H[A_1]$.
  Then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$: if $Q_1 \cap S_0 = Q_2 \cap S_1 = \emptyset$ take $(Q_1 \cup \{0\}, Q_2 \cup \{1\})$; symmetrically if $Q_1 \cap S_1 = Q_2 \cap S_0 = \emptyset$; otherwise WLOG $Q_1$ hits both $S_0, S_1$ and $Q_2$ misses both $S_0, S_1$. If $Q_1 \cap (A_0 \cup A_1) \neq \emptyset$, $Q_1$ 1-reaches one of $\{0,1\}$ and 2-reaches the other via $0 \leftrightarrow 1$; else $Q_1$ hits both $B_0 \setminus (A_0 \cup A_1)$ and $B_1 \setminus (A_0 \cup A_1)$, which is impossible under (i) and forces $Q_1$ to 2-reach both $0$ and $1$ under (ii'). In all cases $(Q_1, Q_2 \cup \{0\})$ is Strong-$P$ on $D$. $\square$

---

## Target 2: New Deterministic Strong-$P$ Reductions for 2-Out-Regular / Girth-$\ge 4$ Digraphs

### 2.1 Exhaustive $n = 6$ Oriented SC $\Delta^+ \le 2$ Diagnostic
- Total $n = 6$ oriented SC $\Delta^+ \le 2$ isomorphism classes: **638** (of which **23** are strictly 2-out-regular, and **44** have girth $\ge 4$: 40 girth 4, 3 girth 5, 1 girth 6).
- Under Lane 221's toolkit (`Sink-1/C2/C3`, `Path-3`, `SVD_HB+`, `DigonDel`), **333 / 638** escape (**47.8%** hit), including **17 / 23** strictly 2-out-regular classes (only 6 hit by `SVD_HB+`).
- Structural insight: on girth-$\ge 4$ digraphs, $B_k \subseteq A_k \cup N^-_H(A_k)$ is **always false** (no 3-cycles), so `SVD_HB+` can never fire; on 2-out-regular digraphs, $|B_k| = 2$ is usually not half-blocked, and 22 of 23 $n=6$ strictly 2-out-regular classes contain a transitive triangle $u \to b_1 \to b_2, u \to b_2$.

### 2.2 Four New Unconditional Deterministic Strong-$P$ Reductions

- **Theorem 2.1 (`Adj-ID` — Adjacent In-Domination):** Let $v \in V(D)$ with $H = D - v$ SF. If $\exists u \in N^-_D(v)$ such that $N^-_H(u) \subseteq N^-_D(v)$ (i.e. $N^-_H[u] \subseteq N^-_D(v)$), then **every** Strong-$P$ pair $(Q_1, Q_2)$ on $H$ is **already** a Strong-$P$ pair on $D$ (works for arbitrary digons, including $v \to u$, arbitrary $B_v$, and arbitrary girth).
  - *Proof:* $u \in N^+_H[Q_1] \cup N^+_H[Q_2] \implies (Q_1 \cup Q_2) \cap N^-_H[u] \neq \emptyset \implies v \in N^+_D[Q_1] \cup N^+_D[Q_2]$. For each $i \in \{1,2\}$, $\operatorname{dist}_H(Q_i, u) \le 2$: if $u \in Q_i$ then $u \to v$ (dist 1); if $q \to u$ then $q \in N^-_H(u) \subseteq N^-_D(v)$ (dist 1); if $q \to w \to u$ then $w \in N^-_H(u) \subseteq N^-_D(v)$ gives $q \to w \to v$ (dist 2). $\square$

- **Theorem 2.2 (`NID-SP` — Non-Adjacent In-Domination / Asymmetric Out-Twin):** Let $v \in V(D)$ with $H = D - v$ SF. If $\exists u \in V(H)$ non-adjacent to $v$ such that $N^-_H(u) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_H(u)$, then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$:
  - If $u \notin Q_1 \cup Q_2$: $(Q_1, Q_2)$ is already Strong-$P$ on $D$ (some $Q_i$ hits $N^-_H(u) \subseteq N^-_D(v)$ to 1-cover $v$, and both 2-reach $u$ via $N^-_H(u) \subseteq N^-_D(v)$).
  - If $u \in Q_1$ (WLOG): $u \notin Q_2$, so $Q_2$ 2-reaches $u$ at dist 1 or 2 via $N^-_H(u) \subseteq N^-_D(v)$, hence 2-reaches $v$. If $Q_1 \cap N^-_D(v) \neq \emptyset$, $(Q_1, Q_2)$ works; else $Q_1 \cap N^-_D(v) = \emptyset$ and $u \in Q_1 \implies Q_1 \cap N^+_H(u) = \emptyset \implies Q_1 \cap N^+_D(v) = \emptyset$, so $(Q_1 \cup \{v\}, Q_2)$ is Strong-$P$ on $D$. $\square$

- **Theorem 2.3 (`Peel-DomN+` — Dominated-Out-Neighborhood Peeling):** Let $u \in V(D)$, $M = N^+_D[u]$, $B_u = N^+_D(u)$, $H = D - M$ SF, $A_u = N^-_D(u) \cap V(H)$ pair-hit in $H$. Suppose $B_u$ has a dominating vertex $b_1 \in B_u$ ($B_u \subseteq N^+_D[b_1]$; automatic if $|B_u|=1$ or $u \to b_1 \to b_2, u \to b_2$). Let $S_{b_1} = (N^-_D(b_1) \cup N^+_D(b_1)) \cap V(H)$ (or $S_{b_1} = N^+_D(b_1) \cap V(H)$ when $|B_u| = 1$). If either:
  - **(3a)** $S_{b_1}$ is half-blocked in $H$, **OR**
  - **(3b)** $\exists a^* \in A_u \setminus S_{b_1}$ such that $A_u \setminus \{a^*\}$ is half-blocked in $H$ and $S_{b_1} \subseteq N_H(a^*)$,
  then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$.
  - *Proof:* Since $A_u$ is pair-hit, at least one of $Q_1, Q_2$ hits $A_u$. If only one hits $A_u$ (say $Q_1 \cap A_u \neq \emptyset, Q_2 \cap A_u = \emptyset$), then $(Q_1, Q_2 \cup \{u\})$ is Strong-$P$ on $D$ ($Q_2 \cup \{u\}$ is independent since $N^+_D(u) \cap V(H) = \emptyset$ and 1-covers all of $M$; $Q_1$ 1-covers $u$ and 2-reaches $B_u$ via $u \to B_u$). If BOTH $Q_1, Q_2$ hit $A_u$, then both already 1-cover $u$ and 2-reach $B_u$; under (3a) some $Q_i$ misses $S_{b_1}$, and under (3b) some $Q_i$ misses $A_u \setminus \{a^*\}$ and hence contains $a^*$, forcing $Q_i \cap S_{b_1} = \emptyset$. Adding $b_1$ to that $Q_i$ (or nothing if $|B_u|=1$ and $b_1$ is already 1-covered) 1-covers all of $B_u$ while preserving independence. $\square$

- **Theorem 2.4 (`SVD_CovA` — Covered-In-Neighborhood SVD):** If $H = D - k$ is SF, $B_k \subseteq A_k \cup N^-_H(A_k)$, and $A_k$ is pair-hit in $H$, then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$ (WLOG $Q_1 \cap A_k \neq \emptyset$ 1-covers $k$; if $Q_2$ fails to 2-reach $k$, then $Q_2 \cap (A_k \cup B_k) = \emptyset$, so $(Q_1, Q_2 \cup \{k\})$ works) — **no half-blocked condition on $B_k$**. $\square$

### 2.3 Full-to-Base ($n \le 4$) Pure Deterministic Strong-$P$ Benchmark ($n = 6 \dots 12$)

Computed via `bench_det_sp.cpp` ($N = 1000$ random SC digraphs per cell; exhaustive $N = 638$ on $n = 6$ $\Delta^+ \le 2$ OriSC):

| Class | $n=6$ (L221 $\to$ +NEW) | $n=7$ | $n=8$ | $n=9$ | $n=10$ | $n=11$ | $n=12$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Exh $\Delta^+ \le 2$ OriSC ($638$)** | **47.8% $\to$ 68.5%** | — | — | — | — | — | — |
| **$\Delta^+ \le 2$ OriSC** | 49.5% $\to$ **68.0%** | 31.1% $\to$ **52.9%** | 23.8% $\to$ **42.5%** | 18.2% $\to$ **35.8%** | 14.2% $\to$ **31.5%** | 10.8% $\to$ **24.8%** | 6.5% $\to$ **19.5%** |
| **$\Delta^+ \le 2$ GenSC** | 61.2% $\to$ **78.5%** | 46.7% $\to$ **65.2%** | 34.1% $\to$ **55.0%** | 28.4% $\to$ **49.9%** | 22.8% $\to$ **41.0%** | 15.9% $\to$ **33.4%** | 11.9% $\to$ **24.6%** |
| **$\Delta^- \le 2$ OriSC** | 63.7% $\to$ **85.1%** | 44.6% $\to$ **73.0%** | 32.1% $\to$ **62.4%** | 24.0% $\to$ **51.4%** | 19.6% $\to$ **42.8%** | 13.2% $\to$ **31.3%** | 9.5% $\to$ **25.4%** |
| **$\Delta^- \le 2$ GenSC** | 76.7% $\to$ **89.4%** | 62.0% $\to$ **81.7%** | 49.9% $\to$ **71.7%** | 38.6% $\to$ **60.1%** | 30.7% $\to$ **51.5%** | 24.4% $\to$ **42.9%** | 19.2% $\to$ **36.8%** |

On the 23 strictly 2-out-regular $n=6$ oriented SC digraphs, `Adj-ID` + `NID-SP` + `Peel-DomN+` cuts escapers from **17/23** down to **7/23** (killing 2-regular `#20` and `#21`; remaining 2-regular escaper is the circulant $C_6(1,2)$ `#19`).

---

## Target 3: Zero-Induction Strong-$P$ Structure for $\Delta^+ \le 2$

### 3.1 Sharp Witnesses: Not Every QK Has a Strong-$P$ Mate in $\Delta^+ \le 2$
- **5-vertex oriented SC $\Delta^+ \le 2$ witness (smallest):**
  - Arcs: $0 \to 1$, $1 \to \{2, 3\}$, $2 \to 3$, $3 \to \{0, 4\}$, $4 \to 1$.
  - $Q_0 = \{0, 2\}$ is a QK ($N^+[Q_0] = \{0,1,2,3\}$, $R_0 = \{4\}$), yet $Q_0$ has **0** disjoint Strong-$P$ mates (covering $4$ forces $3 \in Q_1$ or $4 \in Q_1$, giving $Q_1 = \{3\}$ which misses $2$ at dist 3, or $Q_1 = \{4\}$ which misses $0$ at dist 3). The graph itself has 2 Strong-$P$ pairs.
- **6-vertex oriented SC $\Delta^+ \le 2$ maximal-IS QK witness:**
  - Arcs: $0 \to 1$, $1 \to \{2, 3\}$, $2 \to 3$, $3 \to \{0, 4\}$, $4 \to \{1, 5\}$, $5 \to 1$.
  - $Q_0 = \{0, 2, 5\}$ is a **maximal independent set** QK with **0** Strong-$P$ mates.

### 3.2 Canonical QK Mate Statistics (`probe_t3_delta_plus2.cpp`, 6,292 graphs, 0 non-Strong-$P$)

| Dataset ($N$) | `noSP` | `anyFail` | `someMin` | `allMin` | `someMax` | `someMaxCov` | `allMaxCov` | `CL_maxOut` | `R0_dp2` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Exh $n=5$ OriSC (914) | 0 | 13 | 0 | **0** | 0 | 0 | 0 | 0 | **0** |
| Exh $n=6$ OriSC iso (638) | 0 | 21 | 3 | **0** | 11 | 8 | 8 | 1 | **0** |
| Rand OriSC $n=7\dots 12$ (2,370) | 0 | 66 | 19 | **0** | 20 | 3 | 1 | 0 | **0** |
| Rand GenSC $n=7\dots 12$ (2,370) | 0 | 51 | 12 | **0** | 9 | 4 | 4 | 1 | **0** |

Notable empirical invariant: **`allMin = 0`** across all 6,292 $\Delta^+ \le 2$ SC digraphs (every tested graph has at least one minimum-size QK with a Strong-$P$ mate), whereas every individual deterministic selector (`someMin`, `someMax`, `allMaxCov`, `CL_maxOut`, `CL_minIn`) fails on at least one $n \in \{6,\dots,10\}$ witness.

### 3.3 Theorem 3.1 (Residual Out-Degree Drop for $\Delta^+ \le 2$ — Exact Dual of Lane 220)

**Theorem 3.1:** Let $D$ be any finite loopless digraph with $\Delta^+(D) \le 2$, and let $Q_0 \in \mathcal{QK}(D)$ be any **maximal independent set** of $D$ (e.g., any inclusion-maximal QK, max-1-coverage QK, or maximum-size QK). Let $R_0 = V(D) \setminus N^+_D[Q_0]$. Then for every $r \in R_0$:
1. $N^+_D(r) \cap Q_0 \neq \emptyset$ (every residual vertex has an out-arc into $Q_0$), and
2. $d^+_{D[R_0]}(r) \le d^+_D(r) - |N^+_D(r) \cap Q_0| \le 1$, so **$\Delta^+(D[R_0]) \le 1$**.

*Proof:* For any $r \in R_0$, $r \notin N^+_D[Q_0]$ implies $r \notin Q_0$ and $N^-_D(r) \cap Q_0 = \emptyset$. By maximality of $Q_0$ as an independent set, $r$ must be adjacent to some $q \in Q_0$; since $q \not\to r$, we must have $r \to q \in Q_0$. Since $Q_0 \cap R_0 = \emptyset$ and $d^+_D(r) \le 2$, at most one out-neighbor of $r$ can lie in $R_0$. $\square$

Thus $D[R_0]$ is always a **functional digraph** (disjoint union of rooted in-trees and unicyclic directed components), and every $r \in R_0$ directly 1-covers a vertex of $Q_0$ — providing the exact $\Delta^+ \le 2$ structural dual of Lane 220's $\Delta^-(D[R_0]) \le 1$ theorem.

---

## Verification Artifacts
- `verify_all.py`: Exact integer verification of all 5 gates (exit code 0, 0 failures).
- `bench_det_sp.cpp`: C++17 exhaustive $n=6$ and random $n=6\dots 12$ pure-deterministic Strong-$P$ benchmark.
- `probe_t3_delta_plus2.cpp`: C++17 canonical QK Strong-$P$ mate and residual out-degree drop probe across 6,292 graphs.
