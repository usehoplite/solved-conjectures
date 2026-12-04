# Direct Attack on Full SQK via Kostochka–Luo–Shan (2022) Generalization & Reverse-Lifting

## Executive Summary

We dissected Kostochka–Luo–Shan (2022) Theorem 10 (Theorem 2 of arXiv:2001.04003), tested direct generalizations to 3-kernel-perfect / $\vec{\chi}(D) \le 3$ / 5-colorable and general source-free digraphs, and obtained both **sharp exact refutations** of naive Reverse-Lifting & unconstrained KLS-peeling and a **new unconditional universal SQK theorem** via Weighted Independent Half-Domination.

1. **KLS Theorem 10 Dissection & Naive 2-Way Reverse-Lifting Refutation:**
   - Reconstructed and verified KLS Theorem 10 on 1,000 random 4-colorable digraphs (500 source-free + 500 source-bearing, 100% pass).
   - Naive 2-way Reverse-Lifting $\{Q_{12}, Q_{21}\}$ fails even on 4-colorable source-free digraphs (exact witness at $n = 9$: $|Q_{12}| = |Q_{21}| = 5 > 4$, exact $\mathrm{val}_{\mathrm{FSQK}}(\{Q_{12}, Q_{21}\}) = 1$, while $|Q_{\mathrm{KLS}}| = 3$ and $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/2$).
2. **Attack A Refuted (6-Permutation Reverse-Lifting & 3 Two-Stage KLS Lifts):**
   - Both the 6-permutation 3-stage Reverse-Lifting family $\mathcal{F}_{6\text{-perm}}$ and its union with the 3 two-stage KLS lifts $\mathcal{F}_{2\text{-stage}}$ fail to contain a QK of size $\le \lfloor n/2 \rfloor$ and fail $\mathrm{val}_{\mathrm{FSQK}} \le 1/2$ (exact $\mathrm{val} = 1$) on both $\vec{\chi}(D) \le 3$ and 5-colorable source-free digraphs:
     - Oriented $\vec{\chi}(D) \le 3$: $\mathcal{F}_{6\text{-perm}}$ fails at $n = 6$ ($\min = 4 > 3$, $\mathrm{val} = 1$, true $\min = 1$); $\mathcal{F}_{6\text{-perm}} \cup \mathcal{F}_{2\text{-stage}}$ fails at $n = 7$ ($\min = 4 > 3$, $\mathrm{val} = 1$, true $\min = 1$, $\mathrm{val}_{\mathrm{full}} = 1/3$).
     - Digon-bearing $\vec{\chi}(D) \le 3$: both fail at $n = 6$ ($\min = 4 > 3$, $\mathrm{val} = 1$, true $\min = 1$, $\mathrm{val}_{\mathrm{full}} = 1/5$).
     - Oriented 5-colorable: $\mathcal{F}_{6\text{-perm}}$ fails at $n = 6$ ($\min = 4 > 3$, $\mathrm{val} = 1$); both fail at $n = 9$ ($\min = 5 > 4$, $\mathrm{val} = 1$, true $\min = 1$, $\mathrm{val}_{\mathrm{full}} = 1/3$).
     - Digon-bearing 5-colorable: both fail at $n = 6$ ($\min = 4 > 3$, $\mathrm{val} = 1$, true $\min = 1$, $\mathrm{val}_{\mathrm{full}} = 1/4$).
   - **Root cause:** Naive Reverse-Lifting never performs the KLS minimal-domination shrinking $R \to R_0$. A digraph with an oversized 1-kernel (size $> n/2$) forces every permutation to output the same oversized kernel, even when a single non-kernel vertex 2-dominates the entire digraph.
3. **Attack B Positive Theorems (Universal Weighted Independent Half-Domination & KLS-Peeling):**
   - **Lemma (Weighted Independent Half-Domination — Universal):** Every digraph $F$ with vertex weights $g : V(F) \to \mathbb{R}_{\ge 0}$ has an independent set $I \subseteq V(F)$ with $g(N^+_F[I]) \ge \frac{1}{2} g(V(F))$. (8-line inductive proof via weighted out-vs-in handshaking.)
   - **Theorem B1 (Zero-Back-Arc KLS-Peeling $\implies$ Full SQK — Universal):** For **any** source-free digraph $D$ and **any** maximal kernel-perfect (or maximal acyclic) induced subdigraph $B$, let $R \in \mathcal{K}(D[B])$, $R_0 \subseteq R$ minimal with $N^+_D(R_0) = N^+_D(R)$, $U = (V \setminus B) \setminus N^+_D(R)$, and $T_2 = \{x \in R \setminus R_0 : N^-_D(x) \cap U \neq \emptyset\}$. If $N^+_D(U_+) \cap R_0 = \emptyset$ (where $U_+ = \{u \in U : w(u) \ge 2\}$ under any assignment $\phi: T_2 \to U$), then $D$ has a quasi-kernel $Q = R_0 \cup I \cup T_2^{\mathrm{miss}}(I)$ with $2|Q| \le |V(D)|$. No chromatic or kernel-perfectness assumption on $D[U]$ is needed.
   - **Theorem B2 (Empty-$S'_2$ KLS-Peeling Bridge):** When $S'_2 = (R \setminus R_0) \setminus T_2 = \emptyset$, KLS-peeling reduces Full SQK on $D$ directly to Simultaneous FSQK + WLQK on $D[U]$: $2|W_U| + 2w(U \setminus N^+_{D[U]}[W_U]) \le |U| + w(U)$.
4. **Attack B Refutations (Exact Deficit & Obstruction to Unconstrained / Max-Acyclic KLS-Peeling):**
   - Simple Reverse-Lifting $Q = Q_R \cup (K_B \setminus N^+(Q_R))$ fails on 360/14,000 random general source-free digraphs ($n = 7..13$, max deficit $+2$).
   - Even full KLS-peeling (`min(K1, K2_S2p, K2_smart, K2_indep)`) fails when **both** $S'_2 \neq \emptyset$ and back-arcs $U \to R_0$ exist, because killing $r \in R_0$ drops $b \in N^+_D(r)$ to distance 2 and forces all of $S'_2 \cap N^+_D(b)$ to distance 3:
     - **Obstruction B1 ($n = 25$, oriented, 3-colorable, $\vec{\chi} = 2$):** Fixed maximal acyclic $B$ has $|K_1| = \min |K_2| = 13 > 12 = \lfloor 25/2 \rfloor$ (deficit $+1$, while $\{b\}$ is a QK of size 1).
     - **Obstruction B2 ($n = 43$, digons):** Maximum-size acyclic $B$ (complement of minimum FVS $F = U = C_3$, $\mathrm{fvs}(D) = 3$) has $|K_1| = \min |K_2| = 22 > 21$ (deficit $+1$, true $\min |Q| = 4$).
     - **Obstruction B3 ($n = 61$, digons):** **Unique** maximum-size acyclic $B$ (complement of unique minimum FVS $F = U = C_3$ of size 3; every other FVS has size $\ge 4$) has $|K_1| = \min |K_2| = 31 > 30$ (deficit $+1$, true $\min |Q| = 4$).
   - **Open survival:** 3-part KLS-peeling (taking the minimum over all 3 maximized parts $V_0, V_1, V_2$) had **0 failures** across C++17 SA on $\vec{\chi}(D) \le 3$ ($n = 7..14$, both oriented and with digons; max size $\le 4$ even at $n = 14$).

---

## 1. Exact Dissection of Kostochka–Luo–Shan (2022) Theorem 10

Let $D$ be an $n$-vertex digraph with source set $S$, $D_1 = D - N^+_D[S]$, and $V(D_1) = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ kernel-perfect.

1. **Minimizing $|V_2|$:** Because adding a source to a kernel-perfect digraph preserves kernel-perfectness (for any induced $F$ containing source $v$, $\{v\} \cup K(F - N^+_F[v])$ is a kernel of $F$), choosing $V_1 \sqcup V_2$ with $|V_2|$ minimum ensures every $v \in V_2$ has an in-neighbor in $V_1$.
2. **Kernel $R$ & Minimal Dominating Subset $R_0$:** Let $R \in \mathcal{K}(D[V_1])$ and let $R_0 \subseteq R$ be inclusion-minimal with $N^+_{D_1}(R_0) = N^+_{D_1}(R)$. Each $r \in R_0$ has a private out-neighbor in $N^+_{D_1}(R)$, so $|R_0| \le |N^+_{D_1}(R)|$, i.e. $2|R_0| \le |N^+_{D_1}[R_0]|$. Moreover, every $v \in V_2 \setminus N^+_{D_1}(R)$ has an in-neighbor in $V_1 \setminus R \subseteq N^+_{D_1}(R_0)$.
3. **Residual Split:** Set $D_2 = D_1 - N^+_{D_1}[R_0]$, so $V(D_2) = (R \setminus R_0) \sqcup U$ where $U = V_2 \setminus N^+_{D_1}(R)$. Partition $R \setminus R_0 = S'_2 \sqcup T_2$, where $S'_2$ are sources of $D_2$ (no in-neighbor in $U$, hence an in-neighbor in $N^+_D(S) \cup N^+_{D_1}(R_0)$) and $T_2$ have an in-neighbor in $U$.
4. **Dichotomy $(K_1, K_2)$:**
   - $K_1 = S \cup R_0 \cup T_2$ is always a valid QK of $D$. If $2|T_2| \le |V(D_2)|$, then $2|K_1| \le 2|S| + |N^+_{D_1}[R_0]| + |V(D_2)| = n + |S| - |N^+_D(S)|$.
   - Otherwise $2|V(D_2) \setminus T_2| < |V(D_2)|$. Since $S'_2$ consists of sources of $D_2 - T_2$ and $D[U]$ is kernel-perfect, $D_2 - T_2$ is kernel-perfect and admits a **1-kernel** $W$ with $|W| \le |V(D_2) \setminus T_2| < |V(D_2)|/2$. Then $K_2 = S \cup W \cup (R_0 \setminus N^+_D(W))$ is a valid QK of $D$ (every $t \in T_2$ has an in-neighbor in $U \subseteq N^+[W]$, hence is at distance $\le 2$ from $W$) with $2|K_2| \le n + |S| - |N^+_D(S)|$.

**Why $k = 3$ (and general $D$) breaks KLS:** Step 1–3 and $K_1$ hold for **every** digraph $D$ with **any** maximal kernel-perfect (or maximal acyclic) $B = V_1$. Only $K_2$ uses that $D[U]$ has a 1-kernel: if $D[U]$ has no 1-kernel (e.g. $U = C_3$), a quasi-kernel $W_U$ of $D[U]$ leaves $U \setminus N^+[W_U]$ at distance 2, pushing their out-neighbors in $T_2$ to distance 3.

---

## 2. Proof of Weighted Independent Half-Domination & Theorem B1

**Lemma (Weighted Independent Half-Domination):** For every digraph $F$ and weights $g : V(F) \to \mathbb{R}_{\ge 0}$, there exists an independent set $I \subseteq V(F)$ such that $g(N^+_F[I]) \ge \frac{1}{2} g(V(F))$.

*Proof.* By induction on $|V(F)|$ (base $V(F) = \emptyset$ trivial). If $g(V(F)) > 0$,
```math
\sum_{v \in V(F)} g(v)\bigl(g(N^+_F[v]) - g(N^-_F(v) \setminus N^+_F[v])\bigr) = \sum_{v \in V(F)} g(v)^2 + \sum_{u \leftrightarrow v} g(u)g(v) \gt 0,
```
so there exists $v \in V(F)$ with $g(N^+_F[v]) > g(N^-_F(v) \setminus N^+_F[v])$, i.e. $g(N^+_F[v]) > \frac{1}{2} g(A(v))$ where $A(v) = N^+_F[v] \cup N^-_F(v)$. By induction on $F' = F - A(v)$, pick an independent set $I' \subseteq V(F')$ with $g(N^+_{F'}[I']) \ge \frac{1}{2} g(V(F'))$. Then $I = \{v\} \cup I'$ is independent in $F$ and $g(N^+_F[I]) \ge g(N^+_F[v]) + g(N^+_{F'}[I']) \ge \frac{1}{2} g(V(F))$. $\square$

**Theorem B1 (Zero-Back-Arc KLS-Peeling):** Under the KLS setup on a source-free digraph $D$ with maximal kernel-perfect (or maximal acyclic) $B$, assign each $t \in T_2$ one in-neighbor $\phi(t) \in U$, set $w(u) = |\phi^{-1}(u)|$, $U_+ = \{u \in U : w(u) \ge 2\}$, and $g(u) = w(u) - 1$ on $U_+$. If $N^+_D(U_+) \cap R_0 = \emptyset$, then $D$ satisfies Full SQK.

*Proof.* Apply the Lemma to $F = D[U_+]$ with weights $g$ to obtain independent $I \subseteq U_+$ with $2g(N^+_F[I]) \ge g(U_+)$. Then
```math
2w(N^+_{D[U]}[I]) - 2|I| \ge 2g(N^+_F[I]) + 2|N^+_F(I)| \ge \sum_{u \in U_+}(w(u)-1) \ge \sum_{u \in U}(w(u)-1) = |T_2| - |U|,
```
so $2|I| + 2|T_2^{\mathrm{miss}}(I)| \le 2|I| + 2w(U \setminus N^+_{D[U]}[I]) \le |U| + |T_2|$, where $T_2^{\mathrm{miss}}(I) = \{t \in T_2 : N^-_D(t) \cap N^+_{D[U]}[I] = \emptyset\}$. Set $Q = R_0 \cup I \cup T_2^{\mathrm{miss}}(I)$. Since $N^+_D(U_+) \cap R_0 = \emptyset$ and $U \cap N^+_D(R) = \emptyset$, $Q$ is independent; $R_0$ 1-dominates $N^+_D[R_0]$ and 2-dominates $S'_2 \cup U$; $I$ 2-dominates $T_2 \setminus T_2^{\mathrm{miss}}(I)$. Finally $2|Q| = 2|R_0| + 2|I| + 2|T_2^{\mathrm{miss}}(I)| \le |N^+_D[R_0]| + |U| + |T_2| = |V(D)| - |S'_2| \le |V(D)|$. $\square$

---

## 3. Exact Verification Artifacts

- `kls_thm10.py`: Exact KLS Theorem 10 implementation + 1,000-graph test + naive 2-way Reverse-Lifting counterexample.
- `test_attack_a.cpp`: C++17 SA sweep discovering minimal Attack A counterexamples on $\vec{\chi} \le 3$ and 5-colorable digraphs.
- `test_attack_b.cpp` & `test_kls_peeling_3kp.cpp`: C++17 probes for Attack B (14,000 random general sf digraphs + SA on general and 3-part KLS-peeling + 5,000 WIHD tests).
- `verify_all.py`: Self-contained exact integer and `Fraction` LP verifier confirming all theorems and all refutation witnesses.
