# Lane 49 Report: Disjoint-QK & Full FSQK for ALL Source-Free Cographs and ALL Source-Free Quasi-Transitive Digraphs, plus 5-Colorable Out-Kernel Remainder Diagnostics

## Executive Summary

Building directly on Lanes 46 (`sc_e1f5220cfd459187a8cc0e033dd19cd12d87e199dbf086ecf242064ee9b5f622`) and 48 (`sc_63cea016ed919d4b7ab02d6bd82dcf848a10314552447b86e757ddcbbf93abb4`), we **unconditionally prove TWO of the three targets in an even stronger form (existence of two disjoint quasi-kernels, immediately implying Full FSQK $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$, digons included)**, and sharpen the boundary of Target 1:

1. **Target 2 CLOSED (Unconditional, Including Digons) — ALL Finite Loopless Source-Free Cographs:**
   - **Theorem 2A (Universal Complete-Join with $E_m$, Arbitrary $D_1$):** For *every* finite loopless source-free digraph $D = D_1 \vee E_m$ ($D_1$ completely arbitrary, digons allowed) with no $V_1$-QK, $D$ has two disjoint quasi-kernels $(B^*, E_m \setminus B^*)$ inside $E_m$. (Massively generalizes Lane 46 Theorem 3C by dropping all hypotheses on $D_1$.)
   - **Theorem 2B (Universal Two-Good-Max-Classes Theorem, Arbitrary $D_1, D_2$):** For *every* finite loopless digraph $D = D_1 \vee D_2$ (not even requiring source-free, digons allowed) with no $V_1$-QK, if the $V_1$-twin-class partial order $\prec$ on $V_2$ has $|M| \ge 2$ maximal classes, then at least **two** distinct maximal classes $B_1, B_2 \in M$ satisfy $\mathcal{Q}(D_2[B_1]) \subseteq \mathcal{Q}(D)$ and $\mathcal{Q}(D_2[B_2]) \subseteq \mathcal{Q}(D)$, yielding two disjoint quasi-kernels of $D$.
   - **Theorem 2 (Master Disjoint-QK & Full FSQK Theorem for ALL Cographs):** Every finite loopless source-free cograph $D$ (including digons) has **two disjoint quasi-kernels** $Q_1, Q_2 \in \mathcal{Q}(D)$, and hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. Proved via a self-contained inductive $B$-augmented family $\mathcal{Q}_B(G)$ that closes the non-hereditarily-source-free join gap left by Lane 46 Theorems 3B–3C. (We also note an exact $n=9$ counterexample showing why the naive stronger statement "$Q^* \in \mathcal{Q}(G[B^*])$ disjoint from $Q \in \mathcal{Q}(G)$" fails, and why $\mathcal{Q}_B(G)$ is the exact right invariant.)

2. **Target 3 CLOSED (Unconditional, Including Digons) — ALL Finite Loopless Source-Free Quasi-Transitive Digraphs:**
   - **Lemma 3.1 (Source-Free Semicomplete Disjoint-QK Theorem, Including Digons):** Every finite loopless source-free semicomplete digraph $H$ (allowing digons) has two distinct out-kings (disjoint singleton quasi-kernels), proved in 10 lines via universal-out digon-in-neighbor or the skew-symmetric bipartisan game $M_{ab} = \mathbf{1}[a \to b] - \mathbf{1}[b \to a]$.
   - **Theorem 3 (Master Disjoint-QK & Full FSQK Theorem for ALL Quasi-Transitive Digraphs):** Every finite loopless source-free quasi-transitive digraph $D$ (including digons) has **two disjoint quasi-kernels** $Q_1, Q_2 \in \mathcal{Q}(D)$, and hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. Proved via a self-contained Case A (non-strong transitive SCC quotient $H$ whose source set $Z$ is an out-kernel of $H$ with every $G_i$ ($i \in Z$) source-free) + Case B (strong Bang-Jensen–Huang semicomplete co-component quotient $H$ + Lemma 3.1 + Lexicographic Substitution lifting).

3. **Target 1 (5-Colorable Out-Kernel Remainder & Bipartite Remainder — Open, Sharpened Boundary):**
   - **Proved (4 lines, including digons):** **3-Colorable Bipartite Remainder** (via Richardson out-kernel $K$ of $(C_2 \cup C_3) \setminus N^+_H[C_1]$ and $S = K \cup (C_1 \setminus N^+_H(K))$).
   - **Refuted:** (i) The naive **10-pair 2-color-kernel greedy-CL family** fails Out-Kernel Remainder (`pair_ok = 0` at $n = 12$ oriented and $n = 15$ with digons) because evicting vertices of $K_{ab}$ exposes their out-neighbors across all 5 colors; (ii) **`max-|N^+[S]|` Out-Kernel Remainder** on 5-colorable digraphs is refuted by an explicit $n = 17$ oriented source-free 5-colorable digraph whose unique max-$|N^+[S]|$ QK $\{3\}$ ($|N^+[3]| = 14$) leaves $\vec{C}_3$ (while 219/403 QKs have out-kernel remainders).
   - **Remaining open status:** General **5-Colorable Bipartite Remainder** and **5-Colorable Out-Kernel Remainder** had **0 counterexamples** across all balanced and unbalanced anti-trap C++17 SA runs ($n = 11..20$, oriented and with digons), hitting hard floors `min_bip >= 2` (even at $n = 20$ with 179 QKs) and `min_outk >= 3`.

---

## 1. Proof of Target 2: ALL Finite Loopless Source-Free Cographs (Including Digons)

Throughout, $D = (V, A)$ is a finite loopless digraph (digons $u \leftrightarrow v$ allowed). A *quasi-kernel* $S \in \mathcal{Q}(D)$ is an independent set with $N^+_D[S] \cup N^+_D(N^+_D(S)) = V$. Let $Z(D) = \{v \in V : d^-_D(v) = 0\}$ denote the set of sources of $D$.

### 1.1 Universal Complete-Join Tools (Arbitrary $D_1, D_2$, Digons Allowed)

Let $D = D_1 \vee D_2$ be a complete join on $V_1 \sqcup V_2$ (every $u \in V_1, v \in V_2$ has at least one arc $u \to v$ or $v \to u$), and assume **no $S_1 \subseteq V_1$ lies in $\mathcal{Q}(D)$**.

- **Lane 46 Theorem 3B (Universal Join QK-Lifting):** $\mathcal{Q}(D_2) \subseteq \mathcal{Q}(D)$.
- **Lemma 2.1 (Fact 1 / Contrapositive):** For every $S_1 \in \mathcal{Q}(D_1)$ and every $v \in V_2$, if $S_1$ does not reach $v$ in $\le 2$ steps in $D$, then $\{v\}$ reaches all of $V_1$ in $\le 2$ steps in $D$.
  *Proof:* Since $v \notin N^+_D(N^+_{D_1}[S_1])$ and $D = D_1 \vee D_2$ is a complete join, $v \Rightarrow N^+_{D_1}[S_1]$ (distance $1$ from $v$). Since $S_1 \in \mathcal{Q}(D_1)$, $V_1 = N^+_{D_1}[S_1] \cup N^+_{D_1}(N^+_{D_1}(S_1))$, so $\{v\}$ reaches all of $V_1$ in $\le 2$ steps. $\square$
- **Lemma 2.2 (Targeted QK in Any Digraph):** For any finite loopless digraph $D_1$ and any $x \in V(D_1)$, there exists $S_1 \in \mathcal{Q}(D_1)$ with $x \in N^+_{D_1}[S_1]$.
  *Proof:* Let $Q \in \mathcal{Q}(D_1 - N^+_{D_1}[x])$ (with $Q = \emptyset$ if $N^+_{D_1}[x] = V(D_1)$). If $Q \cap N^-_{D_1}(x) \neq \emptyset$, then $S_1 = Q \in \mathcal{Q}(D_1)$ with $x \in N^+_{D_1}(S_1)$ (reaching $N^+_{D_1}(x)$ in $\le 2$ steps via $Q \to x \to N^+_{D_1}(x)$). Otherwise $Q \cap (N^+_{D_1}[x] \cup N^-_{D_1}(x)) = \emptyset$, so $S_1 = Q \cup \{x\} \in \mathcal{Q}(D_1)$ with $x \in S_1$. $\square$

**$V_1$-Twin-Class Partial Order on $V_2$:** For $u \in V_2$, let $N^+_1(u) = N^+_D(u) \cap V_1$ and $N^-_1(u) = N^-_D(u) \cap V_1$ (so $N^+_1(u) \cup N^-_1(u) = V_1$). Define the 2-step digraph $G_2$ on $V_2$ by $u \to_2 v \iff u \neq v$ and $N^+_1(u) \cap N^-_1(v) \neq \emptyset$. Note that
$$u \not\to_2 v \iff N^+_1(u) \cap N^-_1(v) = \emptyset \implies N^+_1(u) \subseteq V_1 \setminus N^-_1(v) \subseteq N^+_1(v) \text{ and } N^-_1(v) \subseteq V_1 \setminus N^+_1(u) \subseteq N^-_1(u).$$
Hence non-adjacency ($u \not\to_2 v$ and $v \not\to_2 u$) is an equivalence relation partitioning $V_2$ into exact $V_1$-twin classes $B_1, \dots, B_r$ (identical $N^+_1$ and $N^-_1$), and $B_i \prec B_j \iff B_i \not\to_2 B_j$ ($i \neq j$) is a **strict partial order** on $\{B_1, \dots, B_r\}$. Let $M$ be the set of $\prec$-maximal classes.

**Theorem 2B (Universal Two-Good-Max-Classes Theorem, Arbitrary $D_1, D_2$, Digons Allowed):**
Let $D = D_1 \vee D_2$ be any finite loopless digraph with no $S_1 \subseteq V_1$ in $\mathcal{Q}(D)$. If $|M| \ge 2$, then at least **two** distinct classes $B_1, B_2 \in M$ reach all of $V_1$ in $\le 2$ steps. Consequently, $\mathcal{Q}(D_2[B_1]) \subseteq \mathcal{Q}(D)$ and $\mathcal{Q}(D_2[B_2]) \subseteq \mathcal{Q}(D)$, giving two **disjoint** quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$.

*Proof:* Pick any $S_1 \in \mathcal{Q}(D_1)$; since $S_1 \notin \mathcal{Q}(D)$, $S_1$ misses some $v \in V_2$, so by Lemma 2.1 $\{v\}$ reaches all of $V_1$ in $\le 2$ steps. Choosing $B^* \in M$ with $v \preceq B^*$, we have $N^+_1(v) \subseteq N^+_1(B^*)$, so $B^*$ reaches all of $V_1$ in $\le 2$ steps. Suppose for contradiction that no other $B_i \in M \setminus \{B^*\}$ reaches all of $V_1$ in $\le 2$ steps. Since $|M| \ge 2$, pick $B_2 \in M \setminus \{B^*\}$; by maximality $B_2 \to_2 B^*$, so $N^-_1(B^*) \neq \emptyset$. Fix $x \in N^-_1(B^*)$. By Lemma 2.2, choose $S_1 \in \mathcal{Q}(D_1)$ with $x \in N^+_{D_1}[S_1]$. Then:
1. $S_1$ reaches all of $V_1$ in $\le 2$ steps.
2. For every $v \in V_2$ with $v \preceq B^*$, $N^-_1(B^*) \subseteq N^-_1(v)$ gives $x \to v$, so $S_1$ reaches $v$ in $\le 2$ steps via $x \in N^+_{D_1}[S_1]$.
3. For every $v \in V_2$ with $v \not\preceq B^*$, there exists $B_i \in M \setminus \{B^*\}$ with $v \preceq B_i$, so $N^+_1(v) \subseteq N^+_1(B_i)$ implies $\{v\}$ does not reach all of $V_1$ in $\le 2$ steps; by Lemma 2.1, $S_1$ reaches $v$ in $\le 2$ steps.
Thus $S_1 \in \mathcal{Q}(D)$ with $S_1 \subseteq V_1$, contradiction. Hence at least two distinct $B_1, B_2 \in M$ reach all of $V_1$ in $\le 2$ steps. For each $k \in \{1, 2\}$ and any $Q_k \in \mathcal{Q}(D_2[B_k])$, $Q_k$ is independent, reaches $B_k$ in $\le 2$ steps inside $D_2[B_k]$, reaches $V_2 \setminus B_k$ in $2$ steps (since $B_k \in M \implies B_k \to_2 B_j$ for all $j \neq k$), and reaches $V_1$ in $\le 2$ steps. Thus $Q_k \in \mathcal{Q}(D)$ and $Q_1 \cap Q_2 = \emptyset$. $\square$

**Corollary (Theorem 2A — Universal $D_1 \vee E_m$ Disjoint-QK Theorem):** If $D = D_1 \vee E_m$ is source-free (arbitrary $D_1$, digons allowed) and has no $V_1$-QK, then $|M| \ge 2$ (if $M = \{B^*\}$, then $N^-_1(B^*) = \emptyset$ as below, contradicting source-free on $E_m$), so Theorem 2B immediately yields two disjoint QKs in $E_m$ (and in fact $(B^*, E_m \setminus B^*)$ are disjoint QKs).

**Lemma 2.3 ($|M| = 1$ Structure & $\mathcal{Q}_B$-Lifting):**
For any digraph $G$ and any $B \subseteq V(G)$, define $\mathcal{Q}_B(G)$ to be the family of independent sets $S \subseteq V(G)$ such that *either* $S \in \mathcal{Q}(G)$, *or* ($S \cap B \neq \emptyset$ and $S$ reaches every vertex of $B$ in $\le 2$ steps inside $G$).
If $D = D_1 \vee D_2$ has no $S_1 \subseteq V_1$ in $\mathcal{Q}(D)$ and $M = \{K^*\}$ ($|M| = 1$), then:
1. $N^-_1(K^*) = \emptyset$ (so $K^* \Rightarrow V_1$ one-way) and every $v \in V_2 \setminus K^*$ has $N^-_1(v) \neq \emptyset$.
   *Proof:* Since $v \prec K^*$ for all $v \in V_2 \setminus K^*$, $Y = N^-_1(K^*)$ satisfies $Y \Rightarrow V_2$ and $V_1 = Y \cup N^+_D(V_2)$ (any $w \in V_1 \setminus N^+_D(V_2)$ has $w \Rightarrow V_2$, hence $w \in Y$). If $Y \neq \emptyset$, any $S_1 \in \mathcal{Q}(D[Y])$ reaches $Y$ ($\le 2$ steps), $V_2$ ($1$ step), and $V_1 \setminus Y$ ($2$ steps via $V_2$), giving $S_1 \in \mathcal{Q}(D)$, contradiction. Thus $Y = \emptyset$; any $v \in V_2$ with $N^-_1(v) = \emptyset$ has $N^+_1(v) = V_1$, so $v \in K^*$. $\square$
2. $\mathcal{Q}_{K^*}(D_2) \subseteq \mathcal{Q}(D)$.
   *Proof:* If $S \in \mathcal{Q}(D_2)$, then $S \in \mathcal{Q}(D)$ by Theorem 3B. Otherwise $S \cap K^* \neq \emptyset$ and $S$ reaches $K^*$ in $\le 2$ steps inside $D_2$; any $u \in S \cap K^*$ reaches $V_1$ in $1$ step and $V_2 \setminus K^*$ in $2$ steps via $V_1$, so $S \in \mathcal{Q}(D)$. $\square$

### 1.2 Master Disjoint-QK & Full FSQK Theorem for ALL Cographs

**Theorem 2 (Master Disjoint-QK Theorem for ALL Finite Loopless Cographs, Including Digons):**
Let $G$ be any finite loopless cograph (digons allowed) and let $B \subseteq V(G)$ satisfy $B \cap Z(G) = \emptyset$ and either $B \neq \emptyset$ or $Z(G) = \emptyset$. Then $\mathcal{Q}_B(G)$ contains **two disjoint sets** $Q_1, Q_2 \in \mathcal{Q}_B(G)$.
In particular, taking $B = \emptyset$ for any finite loopless **source-free** cograph $G$, $\mathcal{Q}_\emptyset(G) = \mathcal{Q}(G)$ contains two disjoint quasi-kernels $Q_1, Q_2$, so $\mathrm{val}_{\mathrm{FSQK}}(G) \le 1/2$.

*Proof by induction on $|V(G)|$:*
$|V(G)| = 1$ is impossible since $Z(G) = V(G)$. For $|V(G)| \ge 2$, $G$ is either a disjoint union $A \sqcup C$ or a complete join $A \vee C$ ($A, C \neq \emptyset$).

- **Case 1 ($G = A \sqcup C$):** Note $Z(G) = Z(A) \sqcup Z(C)$, so $B_A = B \cap A$ avoids $Z(A)$ and $B_C = B \cap C$ avoids $Z(C)$.
  - If $B = \emptyset$: $Z(A) = Z(C) = \emptyset$; induction on $(A, \emptyset)$ and $(C, \emptyset)$ gives disjoint $Q_A^{(1)}, Q_A^{(2)} \in \mathcal{Q}(A)$ and disjoint $Q_C^{(1)}, Q_C^{(2)} \in \mathcal{Q}(C)$, so $Q_A^{(1)} \cup Q_C^{(1)}$ and $Q_A^{(2)} \cup Q_C^{(2)}$ are disjoint in $\mathcal{Q}(G)$.
  - If $B_A \neq \emptyset, B_C = \emptyset$: induction on $(A, B_A)$ gives disjoint $Q_A^{(1)}, Q_A^{(2)} \in \mathcal{Q}_{B_A}(A)$. Pick any $Q_C \in \mathcal{Q}(C)$.
    - If both $Q_A^{(1)}, Q_A^{(2)}$ intersect $B_A$, both already lie in $\mathcal{Q}_B(G)$.
    - If exactly one (say $Q_A^{(1)}$) intersects $B_A$, then $Q_A^{(2)} \in \mathcal{Q}(A)$, so $Q_A^{(1)} \in \mathcal{Q}_B(G)$ and $Q_A^{(2)} \cup Q_C \in \mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$ are disjoint.
    - If neither intersects $B_A$, then $Q_A^{(1)} \in \mathcal{Q}(A)$ avoids $B$, so any $Q_B \in \mathcal{Q}(A[B]) \subseteq \mathcal{Q}_B(G)$ and $Q_A^{(1)} \cup Q_C \in \mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$ are disjoint.
    (Symmetrically if $B_A = \emptyset, B_C \neq \emptyset$.)
  - If $B_A \neq \emptyset, B_C \neq \emptyset$: induction on $(A, B_A)$ and $(C, B_C)$ gives disjoint $Q_A^{(1)}, Q_A^{(2)} \in \mathcal{Q}_{B_A}(A)$ and disjoint $Q_C^{(1)}, Q_C^{(2)} \in \mathcal{Q}_{B_C}(C)$. Then $Q_k = Q_A^{(k)} \cup Q_C^{(k)}$ ($k = 1, 2$) are disjoint independent sets in $G$; each $Q_k$ either lies in $\mathcal{Q}(G)$ (if both factors are full QKs) or intersects $B$ and reaches $B_A \cup B_C = B$ in $\le 2$ steps, hence lies in $\mathcal{Q}_B(G)$.

- **Case 2 ($G = A \vee C$):**
  - If both $A$ and $C$ contain a QK of $G$, those two QKs are disjoint in $\mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$.
  - Otherwise, WLOG no $S \subseteq A$ lies in $\mathcal{Q}(G)$, so $\mathcal{Q}(C) \subseteq \mathcal{Q}(G)$ by Theorem 3B. Let $M_G$ be the maximal $A$-twin classes of $C$.
    - If $|M_G| \ge 2$: by Theorem 2B, $\mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$ contains two disjoint QKs.
    - If $|M_G| = 1$, say $M_G = \{K^*\}$: by Lemma 2.3, $K^* \Rightarrow A$, every $v \in C \setminus K^*$ has $N^-_A(v) \neq \emptyset$, and $\mathcal{Q}_{K^*}(C) \subseteq \mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$. Let $B' = B \cap K^*$.
      - If $B' \neq \emptyset$: any $z \in B' \cap Z(C)$ has $N^-_A(z) = \emptyset$ (as $z \in K^*$) and $N^-_C(z) = \emptyset$, so $z \in Z(G)$, contradicting $B \cap Z(G) = \emptyset$. Thus $B' \cap Z(C) = \emptyset$, and induction on $(C, B')$ gives two disjoint sets $Q_1, Q_2 \in \mathcal{Q}_{B'}(C)$. Every $S \in \mathcal{Q}_{B'}(C)$ lies in $\mathcal{Q}_B(G)$: if $S \in \mathcal{Q}(C)$ then $S \in \mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$; otherwise pick $u \in S \cap B' \subseteq K^*$, which reaches $A$ (hence $B \cap A$) in $1$ step and $C \setminus K^*$ (hence $B \cap (C \setminus K^*)$) in $2$ steps via $A$, while $S$ reaches $B'$ in $\le 2$ steps inside $C$.
      - If $B' = \emptyset$ and $B \neq \emptyset$: any $Q_1 \in \mathcal{Q}(C[K^*]) \subseteq \mathcal{Q}(G) \subseteq \mathcal{Q}_B(G)$ and any $Q_2 \in \mathcal{Q}(G[B]) \subseteq \mathcal{Q}_B(G)$ are disjoint (since $K^* \cap B = \emptyset$).
      - If $B' = \emptyset$ and $B = \emptyset$: then $Z(G) = \emptyset$, so $K^* \cap Z(C) = \emptyset$ (as $K^* \cap Z(C) \subseteq Z(G)$), and induction on $(C, K^*)$ gives two disjoint sets in $\mathcal{Q}_{K^*}(C) \subseteq \mathcal{Q}(G) = \mathcal{Q}_B(G)$. $\square$

---

## 2. Proof of Target 3: ALL Finite Loopless Source-Free Quasi-Transitive Digraphs (Including Digons)

**Lemma 3.1 (Source-Free Semicomplete Disjoint-QK Theorem, Including Digons):**
Every finite loopless source-free semicomplete digraph $H$ (allowing digons) has two distinct out-kings (disjoint singleton quasi-kernels $\{u\}, \{v\} \in \mathcal{Q}(H)$), and hence $\mathrm{val}_{\mathrm{FSQK}}(H) \le 1/2$.

*Proof:*
1. If some $u \in V(H)$ satisfies $u \to v$ for all $v \neq u$, then since $H$ is source-free, $u$ has an in-neighbor $x \to u$ (a digon $x \leftrightarrow u$). Then $\{u\}$ reaches all of $H$ in $\le 1$ step and $\{x\}$ reaches all of $H$ in $\le 2$ steps via $x \to u \to v$, so $\{u\}, \{x\} \in \mathcal{Q}(H)$ are disjoint.
2. Otherwise, every $u \in V(H)$ has some $y_u \in V(H)$ with $y_u \to u$ and $u \not\to y_u$. Consider the skew-symmetric zero-sum game $M_{ab} = \mathbf{1}[a \to b] - \mathbf{1}[b \to a]$ (with $0$ on digons and diagonal), which has value $0$ and an optimal strategy $\pi \in \Delta(V(H))$ satisfying $\sum_a \pi(a) M_{ab} \ge 0$ for all $b \in V(H)$ (and equality for $b \in \mathrm{supp}(\pi)$).
   - Every $u \in \mathrm{supp}(\pi)$ is an out-king of $H$: if $w \notin N^+_H[u] \cup N^+_H(N^+_H(u))$, then by semicompleteness every $v \in N^+_H[u]$ has $w \to v, v \not\to w$ ($M_{wv} = +1 \ge M_{uv}$, with strict inequality $M_{wu} = +1 > 0 = M_{uu}$), while every $v \notin N^+_H[u]$ has $v \to u, u \not\to v$ ($M_{uv} = -1 \le M_{wv}$). Multiplying by $\pi(v)$ and summing gives $\sum_v M_{wv} \pi(v) > \sum_v M_{uv} \pi(v) = 0$, so $\sum_v \pi(v) M_{vw} < 0$, contradiction.
   - For every $u \in \mathrm{supp}(\pi)$, $M_{u, y_u} = -1$ gives $0 \le \sum_a \pi(a) M_{a, y_u} \le -\pi(u) + (1 - \pi(u)) = 1 - 2\pi(u)$, so $\pi(u) \le 1/2$. Hence $|\mathrm{supp}(\pi)| \ge 2$, yielding two distinct out-kings $\{u\}, \{v\} \in \mathcal{Q}(H)$. $\square$

**Theorem 3 (Master Disjoint-QK & Full FSQK Theorem for ALL Quasi-Transitive Digraphs, Including Digons):**
Every finite loopless source-free quasi-transitive digraph $D$ (allowing digons) has **two disjoint quasi-kernels** $Q_1, Q_2 \in \mathcal{Q}(D)$, and hence $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

*Proof by induction on $|V(D)|$:*
$|V(D)| = 1$ is impossible (loopless, source-free); $|V(D)| = 2$ forces $D = \overleftrightarrow{K}_2$ with disjoint QKs $\{0\}, \{1\}$. For $|V(D)| \ge 3$:

- **Case A ($D$ is not strongly connected):** Let $G_1, \dots, G_k$ ($k \ge 2$) be the strong components of $D$. By quasi-transitivity, $D = H[G_1, \dots, G_k]$ where $H$ is a transitive oriented DAG (if $u \to v$ with $u \in G_i, v \in G_j$, $i \neq j$, then no arc goes $G_j \to G_i$; backwards induction along directed paths inside $G_i$ and forwards induction inside $G_j$ using quasi-transitivity forces $G_i \Rightarrow G_j$; transitivity of $H$ follows immediately since $H$ is acyclic). Let $Z = Z(H) \neq \emptyset$ be the set of sources of $H$. Because $H$ is a finite transitive DAG, $Z$ is an **out-kernel** of $H$ (independent, and every $j \notin Z$ has a path from some $i \in Z$, hence an arc $i \to_H j$). Since $D$ is source-free and $G_i$ ($i \in Z$) receives no incoming arcs from outside $G_i$, each $G_i$ ($i \in Z$) is a strictly smaller source-free quasi-transitive digraph. By induction, each $G_i$ ($i \in Z$) has two disjoint QKs $Q_i^{(1)}, Q_i^{(2)} \in \mathcal{Q}(G_i)$. Then $Q_1 = \bigcup_{i \in Z} Q_i^{(1)}$ and $Q_2 = \bigcup_{i \in Z} Q_i^{(2)}$ are two disjoint quasi-kernels of $D$ (independent since $Z$ is independent in $H$; each $Q_r$ reaches $\bigcup_{i \in Z} V(G_i)$ in $\le 2$ steps internally and every $V(G_j)$ ($j \notin Z$) in $1$ step since $Z$ is an out-kernel of $H$).

- **Case B ($D$ is strongly connected):** By the Bang-Jensen & Huang Canonical Decomposition Theorem (J. Graph Theory 20, 1995; Bang-Jensen & Gutin, *Digraphs*, Thm 7.5.1), $D = H[G_1, \dots, G_k]$ where $k \ge 2$ (the co-components of the underlying undirected graph), $H$ is a strongly connected (hence source-free) semicomplete digraph (possibly with digons), and each $G_i$ is nonempty. By Lemma 3.1, $H$ has two distinct out-kings $a \neq b$. Picking any $Q_a \in \mathcal{Q}(G_a)$ and $Q_b \in \mathcal{Q}(G_b)$ (by Chvátal–Lovász), both $Q_a$ and $Q_b$ lift to quasi-kernels of $D$ (Lane 46 Theorem 3A) and are disjoint ($V(G_a) \cap V(G_b) = \emptyset$). $\square$

---

## 3. Target 1: 3-Colorable Bipartite Remainder Proof & 5-Colorable Out-Kernel Remainder Diagnostics

1. **Unconditional Proof of 3-Colorable Bipartite Remainder (4 lines, including digons):**
   Let $H$ be 3-colorable with $V(H) = C_1 \sqcup C_2 \sqcup C_3$. Let $R = (C_2 \cup C_3) \setminus N^+_H[C_1]$; since $H[R]$ is bipartite, by Richardson's Theorem $H[R]$ has an out-kernel $K$. Set $S_1 = K \cup (C_1 \setminus N^+_H(K))$. Since $K \subseteq R$ has no in-neighbors in $C_1$, $S_1$ is independent; $S_1$ reaches $R$ ($\le 1$ step via $K$), $C_1$ ($\le 1$ step via $S_1 \cup N^+_H(K)$), and $(C_2 \cup C_3) \setminus R \subseteq N^+_H(C_1)$ ($\le 2$ steps via $C_1 \subseteq N^+_H[S_1]$). Thus $S_1 \in \mathcal{Q}(H)$ and $H - N^+_H[S_1] \subseteq C_2 \cup C_3$ is **bipartite** (yielding Pair-Split & Plain WLQK via Lane 46 Lemma B).

2. **Refutations of Candidate 5-Colorable Mechanisms:**
   - **Naive 10-pair 2-color-kernel greedy-CL family REFUTED:** Evicting $K_{ab} \cap N^+_H(Q')$ exposes out-neighbors across all 5 colors; `probe_target1_5col.cpp` found `pair_ok = 0` at $n = 12$ (oriented) and $n = 15$ (digons).
   - **`max-|N^+[S]|` Out-Kernel Remainder on 5-colorable digraphs REFUTED:** Explicit $n = 17$ oriented source-free 5-colorable digraph ($\vec{C}_3 = \{0 \to 1 \to 2 \to 0\} \to 3 \to 4 \to \vec{C}_3$ plus three disjoint 4-vertex tournaments $T_4$ with $\max |N^+[t]| = 3$ and $3 \to T_4^{(1)} \cup T_4^{(2)} \cup T_4^{(3)}$) has 403 QKs and a **unique** max-$|N^+[S]|$ QK $\{3\}$ ($|N^+[3]| = 14$) whose remainder is $\vec{C}_3$ (no out-kernel), while 219/403 other QKs have out-kernel remainders.

3. **5-Colorable Bipartite & Out-Kernel Remainder Status (Open):**
   Across balanced and unbalanced anti-trap C++17 SA runs ($n = 11..20$, oriented and with digons, banning the `all_qks=1` local-minimum trap), **0 counterexamples** were found:
   - Balanced anti-trap SA (`sa_target1_notrap.cpp`, $n = 13..20$): hard floor `min_bip = 2` (at $n = 20$, `2/137` QKs), `min_outk = 3..4` (at $n = 20$, `4/22` QKs).
   - Unbalanced anti-trap SA (`sa_target1_unbalanced.cpp`, $n = 14..20$): hard floor `min_bip = 2` (at $n = 18$, `2/32` QKs; at $n = 20$, `3/179` QKs).

---

## 4. Verification Receipt

`python3 scratch/sqk-lane-cograph-qt-5col/verify_all.py` (exit 0):
- **Suite 1 (Target 2):** Verified constructive Theorem 2 algorithm on **2,701** source-free cographs, **10,547** general `(G, B)` cographs (including digons and the exact $n = 9$ Strong-2C counterexample), and arbitrary non-cograph joins for Theorem 2B, all with exact `Fraction(1, 2)` disjoint-QK certificates (`0` failures).
- **Suite 2 (Target 3):** Verified constructive Theorem 3 algorithm on **5,284** random source-free quasi-transitive digraphs (Case A = 658, Case B = 4,626, including digons) + **200** composite quasi-transitive digraphs, all with exact `Fraction(1, 2)` disjoint-QK certificates (`0` failures).
- **Suite 3 (Target 1):** Verified 3-colorable Bipartite Remainder + Lemma B Pair-Split on **400** digraphs (including digons) and verified the exact $n = 17$ oriented source-free 5-colorable counterexample refuting `max-|N^+[S]|` Out-Kernel Remainder.
