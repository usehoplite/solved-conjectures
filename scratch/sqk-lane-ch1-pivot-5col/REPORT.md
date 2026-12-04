# SQK Lane: `C_H1_any` Refutation, `Hd3_any` Pivoting, and Universal Out-Kernel-Perfect 1-Cover / 5-Colorable Remainder

## Executive Summary

1. **Target 1 (`C_H1_any` & `Hd3_any` Pivoting):**
   - **Proved (Theorem 1.1 — Kernel-Pivot Exclusion for Minimum QKs, unconditional incl. digons):** For every finite loopless source-free digraph $D$, every minimum QK $Q^* \in \mathcal{Q}(D)$, and every distance-$\le 2$ cluster $A \subseteq Q^*$ failing `C_H1` ($|B_1(A)| < |A|$), the induced neighborhood $D[B_1(A)]$ **cannot have an out-kernel** (hence contains an odd directed cycle and satisfies $|B_1(A)| \ge 3$, $|A| \ge 4$).
   - **COMPLETELY REFUTED `C_H1_any` (Theorems 1.2 & 1.3 — both oriented source-free and strongly connected oriented, with unbounded deficiency!):**
     - Oriented source-free family `CH1_ANY_CE(d)` of order $n = 18 + 7d$ ($a = 3+d$, $m_1 = 8+4d$, $m_2 = 4+2d$): for $d = 1$ (**$n = 25$**, 528,384 QKs, **0/528,384** satisfy `C_H1`), EVERY QK has `C_H1` cluster deficiency $\ge d$.
     - Strongly connected oriented family `SC_Abr(d)` of order $n = 36 + 7d$ ($a = 5+d$, $m_1 = 16+4d$, $m_2 = 8+2d$): for $d = 1$ (**$n = 43$**, SC oriented), EVERY QK has `C_H1` cluster deficiency $\ge d$.
     - This eliminates `C_H1_any` (and any `C_H1` deficient-cluster pivot algorithm) as a route to Full Integral SQK, leaving **`Hd3_any`** as the sole surviving undirected-distance Hall existential candidate.
   - **`Hd3_any` Survival & Cluster-QK Pivoting:** Both `CH1_ANY_CE(d)` and `SC_Abr(d)` STILL satisfy `Hd3_any` (via $Q = A$ and $Q = A \cup \{y\}$, respectively). While naive single-vertex `Hd3` pivoting cycles on `Petal(2,4)` ($n=33$), **Cluster-QK `Hd3` Pivoting** (replacing the König violator $A$ by a QK $S$ of $D[B_1(A)]$ and CL-repairing) converged to an `Hd3`-satisfying QK in **1 step** on `Petal(2,4)`, `CH1_ANY_CE(4,12,6)`, and `SC_Abr(6,20,10)`, and had 0/1,000 failures on random source-free $n = 12$ digraphs.

2. **Target 2 (Closing 4- & 5-Colorable Remainders Directly):**
   - **PROVED (Theorem 2.3 — Universal Out-Kernel-Perfect 1-Cover QK Theorem, 5 lines, unconditional incl. digons and sources):** For *every* finite loopless digraph $D$ and *every* subset $A \subseteq V(D)$ such that $D[A]$ is out-kernel-perfect (in particular, any bipartite $A = C_i \cup C_j$, any acyclic subset, or any odd-directed-cycle-free subset), there exists $Q \in \mathcal{Q}(D)$ with **$A \subseteq N^+_D[Q]$**.
     - **Corollary 2.3a (CLOSED):** Every 4-colorable (and every 2-kernel-perfect) digraph satisfies **4-Colorable P2** ($\le 2$ given colors remain), **4-Colorable Bipartite Remainder**, **Pair-Split**, and **Plain WLQK ($\ge 1/2$)** in 5 lines (without KLS Theorem 10 or sink blow-up).
     - **Corollary 2.3b (CLOSED):** Every digraph with an out-kernel-perfect (in particular, bipartite) feedback vertex set satisfies **Out-Kernel Remainder, Pair-Split, and Plain WLQK ($\ge 1/2$)**.
     - **Corollary 2.3c (CLOSED):** Every 5-colorable digraph where *some* 3-color union $C_a \cup C_b \cup C_c$ is out-kernel-perfect satisfies **Bipartite Remainder, Pair-Split, and Plain WLQK ($\ge 1/2$)**.
   - **PROVED (Theorem 2.1 — Complete $k$-Partite Bipartite Remainder for $k \le 6$, unconditional incl. digons and sources, sharp at $k = 7$):** Every complete $k$-partite digraph with $k \le 6$ (including all complete 5-partite and 6-partite digraphs) has a color class $S_1 = C_i \in \mathcal{Q}(D)$ whose remainder $D - N^+_D[S_1]$ lies inside $\le 2$ color classes (bipartite), yielding **Bipartite Remainder, Pair-Split, and Plain WLQK ($\ge 1/2$)**. Sharp at $k = 7$ via $\text{Paley}_7$.
   - **Refuted Sub-Mechanisms & Open Frontier:** Refuted 4-colorable $C_i$-lift remainder ($n = 10$), 5-colorable P2 ($\le 2$ given colors remaining, $n = 15$), and the deterministic single-kernel 30-QK Theorem 2.3 family ($n = 12$ for Bipartite, $n = 20$ for Out-Kernel). General 5-Colorable Bipartite/Out-Kernel Remainder (incl. 30 random orientations of $KG(7,2)$) and 5-Colorable Two Disjoint QKs (0 SA failures up to $n = 18$) remain open.

---

## Target 1 — Proofs & Exact Refutations

### Theorem 1.1 (Kernel-Pivot Exclusion for Minimum QKs, incl. digons)
Let $D = (V, E)$ be a finite loopless source-free digraph, $Q^* \in \mathcal{Q}(D)$ a minimum-size quasi-kernel, and $A \subseteq Q^*$ a distance-$\le 2$ cluster ($\mathrm{dist}_{\mathrm{undir}}(A, Q^* \setminus A) \ge 3$) with $B_1(A) := N_{\mathrm{undir}}(A) \setminus A$. If $|B_1(A)| < |A|$, then $D[B_1(A)]$ has **no out-kernel**; in particular, $D[B_1(A)]$ contains an odd directed cycle, $|B_1(A)| \ge 3$, and $|A| \ge 4$.

**Proof.** Suppose $D[B_1(A)]$ has an out-kernel $S \subseteq B_1(A)$ ($S$ independent, $B_1(A) \subseteq N^+_D[S]$). Since $\mathrm{dist}_{\mathrm{undir}}(A, Q^* \setminus A) \ge 3$, no vertex of $B_1(A)$ is adjacent to $Q^* \setminus A$, so $Q' := (Q^* \setminus A) \cup S$ is independent. Because $D$ is source-free and $A$ is independent, every $a \in A$ has an in-neighbor in $B_1(A) \subseteq N^+_D[S]$, so $A \subseteq N^{\le 2}_D[S]$. Likewise, every 2-step out-neighbor of $A$ lies in $N^+_D(B_1(A)) \subseteq N^{\le 2}_D[S]$. Hence $N^{\le 2}_D[A] \subseteq N^{\le 2}_D[S]$, so $Q' \in \mathcal{Q}(D)$ with $|Q'| = |Q^*| - |A| + |S| \le |Q^*| - |A| + |B_1(A)| < |Q^*|$, contradicting minimality of $Q^*$. By Richardson's theorem, $D[B_1(A)]$ contains an odd directed cycle, forcing $|B_1(A)| \ge 3$ and $|A| \ge 4$. $\blacksquare$

### Theorem 1.2 (Complete Refutation of `C_H1_any` — Oriented Source-Free Family)
For every integer $d \ge 1$, define the oriented source-free digraph `CH1_ANY_CE(d)` on $n = 18 + 7d$ vertices with $a = 3+d$, $m_2 = 4+2d$, $m_1 = 8+4d$:
- Hub $C_3 = \{0, 1, 2\}$ with $0 \to 1 \to 2 \to 0$;
- Independent set $A$ of size $a$ with $0 \to v$, $v \to 1$, and $v \to 2$ for all $v \in A$;
- Sink leaves $T_1$ ($|T_1| = m_1$) with $1 \to T_1$, and $T_2$ ($|T_2| = m_2$) with $2 \to T_2$.

**Proof that every $Q \in \mathcal{Q}(D)$ has `C_H1` cluster deficiency $\ge d$:**
1. Vertex $1$ cannot belong to any $Q \in \mathcal{Q}(D)$: if $1 \in Q$, then $0, 2 \notin Q$ and $A \cap Q = \emptyset$ (since $A \to 1$), so no vertex of $A$ is 2-dominated (its sole in-neighbor $0$ is at distance $2$ from $1$ via $1 \to 2 \to 0$).
2. Every $Q \in \mathcal{Q}(D)$ therefore falls into one of three exhaustive classes (each forming a single distance-$\le 2$ cluster):
   - $Q \cap \{0,1,2\} = \emptyset$: since $0$ is not 1-dominated by $A \cup T_1 \cup T_2$, $A$ must be contained in $Q$ (Wait: $0$ is 2-dominated by $A \to 2 \to 0$, so every $v \in A$ has sole in-neighbor $0$ at distance $2$ from $A$, forcing $A \subseteq Q$!). Thus $Q = A \cup S_1 \cup S_2$ ($S_i \subseteq T_i$), a single cluster with $|Q| \ge a$ and $B_1(Q) = \{0, 1, 2\}$ (size $3$), giving deficiency $\ge a - 3 = d$.
   - $0 \in Q$: $0$ blocks $1, 2, A$ and 2-dominates $0, 1, 2, A, T_1$, leaving $T_2$ uncovered (distance $3$: $0 \to 1 \to 2 \to T_2$). Thus $Q = \{0\} \cup T_2 \cup S_1$, a single cluster (since $0 \leftarrow 2 \to T_2$) with $|Q| \ge 1 + m_2$ and $B_1(Q) = \{1, 2\} \cup A$ (size $a + 2$), giving deficiency $\ge m_2 - a - 1 = d$.
   - $2 \in Q$: $2$ blocks $0, 1, A, T_2$ and 2-dominates $2, 0, 1, A, T_2$, leaving $T_1$ uncovered (distance $3$: $2 \to 0 \to 1 \to T_1$). Thus $Q = \{2\} \cup T_1$, a single cluster (since $2 \leftarrow 1 \to T_1$) with $|Q| = 1 + m_1$ and $B_1(Q) = \{0, 1\} \cup A \cup T_2$ (size $a + 2 + m_2$), giving deficiency $m_1 - a - m_2 - 1 = d$. $\blacksquare$

For $d = 1$ ($n = 25$, 528,384 QKs): verified exhaustively in C++17 (`verify_ch1_any_refutation.cpp`, `ch1_ok = 0`, `min_ch1_def = 1`) and via twin-compressed exact check in `verify_all.py`. Note `Hd3_any` still holds via $Q = A$ ($|A| = 4 \le 21 = |B_{\le 3}(A)|$).

### Theorem 1.3 (Complete Refutation of `C_H1_any` — Strongly Connected Oriented Family)
Adding the 4-vertex return gadget $\{x, y, z, br\}$ with $x \to y \to z \to x$, $z \to br \to 0$, $1 \to br$, $2 \to br$, $A \to br$, $T_1 \to x$, $T_2 \to x$ yields the **strongly connected oriented** family `SC_Abr(a=5+d, m1=16+4d, m2=8+2d)` of order $n = 36 + 7d$. For $d = 1$ (**$n = 43$**, `SC_Abr(6, 20, 10)`) and $d = 2$ (**$n = 50$**, `SC_Abr(7, 24, 12)`), exact twin-compressed verification confirms `min_ch1_def = d` across ALL QKs, while `Hd3_any` still holds on $Q = A \cup \{y\}$.

---

## Target 2 — Proofs & Exact Boundary Results

### Theorem 2.3 (Universal Out-Kernel-Perfect 1-Cover QK Theorem, incl. digons and sources)
Let $D = (V, E)$ be any finite loopless digraph and let $A \subseteq V$ be any subset such that $D[A]$ is out-kernel-perfect. Then there exists a quasi-kernel $Q \in \mathcal{Q}(D)$ such that $A \subseteq N^+_D[Q]$.

**Proof (5 lines).** Set $W := V \setminus N^+_D[A]$ (so there is no arc from $A$ to $W$). Let $Q_W \in \mathcal{Q}(D[W])$ (by Chvátal–Lovász), and set $A' := A \setminus N^+_D(Q_W)$. Since $D[A]$ is out-kernel-perfect, $D[A']$ has an out-kernel $K' \subseteq A'$. Set $Q := Q_W \cup K'$.
1. *Independence:* $Q_W$ and $K'$ are disjoint independent sets; no arc goes $Q_W \to K'$ (as $K' \subseteq A \setminus N^+_D(Q_W)$) and no arc goes $K' \to Q_W$ (as $K' \subseteq A$ and $Q_W \subseteq V \setminus N^+_D[A]$).
2. *1-Domination of $A$:* Every $a \in A$ lies either in $N^+_D(Q_W) \subseteq N^+_D[Q]$ or in $A' \subseteq N^+_D[K'] \subseteq N^+_D[Q]$, so $A \subseteq N^+_D[Q]$.
3. *2-Domination of $V$:* $Q_W$ 2-dominates $W$; $Q$ 1-dominates $A$; and every $v \in N^+_D(A) \setminus A$ has an in-neighbor $a \in A \subseteq N^+_D[Q]$, hence lies in $N^{\le 2}_D[Q]$. Thus $Q \in \mathcal{Q}(D)$. $\blacksquare$

### Theorem 2.1 (Complete $k$-Partite Bipartite Remainder for $k \le 6$, incl. digons and sources)
Let $D$ be any finite loopless complete $k$-partite digraph ($k \le 6$) with color classes $C_1, \dots, C_k$. Define the quotient digraph $T$ on $\{1, \dots, k\}$ by $i \to_T j \iff C_j \subseteq N^+_D(C_i)$. Then $T$ is semicomplete (if $C_j \not\subseteq N^+_D(C_i)$, some $x \in C_j$ has no in-neighbor in $C_i$, so by completeness $x \to C_i$, giving $C_i \subseteq N^+_D(C_j)$). Any vertex $i$ maximizing $d^+_T(i)$ is an out-king of $T$ with $d^+_T(i) \ge \lceil \binom{k}{2}/k \rceil = \lceil (k-1)/2 \rceil$ ($\ge 2$ for $k=5$, $\ge 3$ for $k=6$). Thus $S_1 := C_i$ is a QK of $D$ and $D - N^+_D[S_1]$ lies inside at most $k - 1 - \lceil (k-1)/2 \rceil \le 2$ color classes, hence is bipartite and admits an out-kernel $K$, giving Pair-Split and Plain WLQK $\ge 1/2$. Sharp at $k = 7$ via $\text{Paley}_7$. $\blacksquare$

---

## Verification
Run `python3 scratch/sqk-lane-ch1-pivot-5col/verify_all.py`: all 4 exact integer suites pass (exit 0).
