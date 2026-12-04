# SQK Lane Report: Extending the 2-KP Disjoint Pair-Covering Theorem to Complete $k$-Partite ($k \le 6$), 5-Colorable Digraphs, and the Exact Chromatic Threshold ($\chi = 5, 6, 7$)

## Executive Summary

1. **PROVED Unconditionally (Theorem 1 — Complete $k$-Partite Disjoint Pair-Covering, $k \le 6$, incl. digons, arbitrary non-uniform orientations, sharp at $k = 6$):** Every finite loopless source-free complete $k$-partite digraph $D$ with $2 \le k \le 6$ admits two disjoint quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$ (hence Two Disjoint QKs, Full FSQK $\le 1/2$, Full Integral SQK, and Plain WLQK $\ge 1/2$).
   - **Proof (15 lines):** The class-domination digraph $T$ ($i \Rightarrow j \iff C_j \subseteq N^+_D(C_i)$) is automatically semicomplete. If $T$ is source-free, the 6-line Semicomplete $n \le 6$ Disjoint Pair-Covering lemma gives two distinct kings $u, x$ with $N^+_T[u] \cup N^+_T[x] = V(T)$, yielding $Q_1 = C_u, Q_2 = C_x$ (this branch works for *any* sparse $k$-colorable digraph with source-free semicomplete $T$!). If $T$ has a source $s$ (valid for **all** $k \ge 2$), then $N^+_D[C_s] = V(D)$: if $M' = \{m \neq s : C_s \subseteq N^+_D(C_m) \cup N^{++}_D(C_m)\} \neq \emptyset$, any king $m^*$ of $T[M']$ gives $Q_2 = C_{m^*} \in \mathcal{Q}(D)$; if $M' = \emptyset$, the 2-step digraph $A$ on $C_s$ is the complement of the in-neighborhood inclusion preorder $u' \preceq u \iff N^-_D(u') \subseteq N^-_D(u)$, which has $\ge 2$ minimal equivalence classes, so any minimal class $B_1$ and $C_s \setminus B_1$ are disjoint QKs covering $V(D)$.
   - **Sharpness:** Fails at $k = 7$ on Paley $P_7$ (0 covering pairs).
   - **Constructive Verification:** 55,919/55,919 random & adversarial instances in C++17 (`test_complete_kpartite.cpp`: Branch 1 = 35,368; Branch 2 = 20,156; Branch 3 = 395; 0 failures) + exact Python verification in `verify_all.py`.

2. **PROVED Exact Structural Barrier (Theorem 2 — 2-Acyclic + 1 Independent Set Fails at $n = 7$):**
   - Paley $P_7$ partitions as $V(P_7) = A_1 \sqcup A_2 \sqcup R$ with $A_1 = \{1, 2, 3\}$ acyclic ($T_3$), $A_2 = \{4, 5, 6\}$ acyclic ($T_3$), and $R = \{0\}$ a singleton independent set, where $0$ lies on a $C_3$ in both $A_1 \cup \{0\}$ and $A_2 \cup \{0\}$ (so 3-Way OKP Shift is stuck) and $\max_{Q_1, Q_2} |N^+[Q_1] \cup N^+[Q_2]| / 7 = 6/7 < 1$ (0 covering pairs).
   - Moreover, $P_7^+$ ($n = 14$) is also **(2-Acyclic + 1 singleton IS)** ($A_1' = \{1,2,3,1',2',3',0'\}$, $A_2' = \{4,5,6,4',5',6'\}$, $R = \{0\}$) with **56 QKs and 0 disjoint QK pairs**.
   - **Consequence:** Any proof of 5-colorable Disjoint Pair-Covering *cannot* rely solely on "$A_1, A_2$ are OKP (or acyclic) and $R$ is independent"; it must genuinely exploit that $A_1, A_2$ are bipartite (or use multiple 2+2+1 splits). In contrast, $P_7$ is **not** (Bipartite + OKP + IS), since every 4-vertex subtournament of $P_7$ contains a $C_3$ (0/35 OKP 4-subsets).

3. **PROVED Unconditionally (Theorem 3 — 4-Way Bipartite-OKP Shift Lemma & Corollary 3.1, 6 lines, incl. digons):**
   - For disjoint independent sets $C_1, C_2, R$, shifting all $x \in R$ satisfying *any* of (i) $N(x) \cap C_1 = \emptyset$, (ii) $N(x) \cap C_2 = \emptyset$, (iii) $N^-(x) \cap (C_1 \cup C_2) = \emptyset$, or (iv) $N^+(x) \cap (C_1 \cup C_2) = \emptyset$ into $C_1 \cup C_2$ always preserves OKP (verified on 20,000/20,000 exact all-subsets C++17 checks + 200 exact Python checks, ori & digons).
   - **Corollary 3.1:** Any source-free 5-colorable digraph with a color class $C_5$ where every $x \in C_5$ satisfies at least one of $\deg(x) \le 3$, $\min(d^-(x), d^+(x)) \le 1$, missing some color $C_i$ ($i \le 4$), or having zero in- or out-degree into $C_1 \cup C_2$ or $C_3 \cup C_4$ is **2-KP**, hence admits Disjoint Pair-Covering by Lane 68's Theorem 1. Across 15 splits, Theorem 3 reduces **99.4%** ($p=0.35$), **86.5%** ($p=0.50$), **62.4%** ($p=0.65$), **36.1%** ($p=0.80$) of random 5-colorable digraphs and **143/143 (100%)** of tested source-free orientations/digons of Mycielski(Grötzsch) ($n = 23$) directly to 2-KP.

4. **Target 2 — Chromatic Threshold Hunt ($\chi = 5, 6$ vs $7$, Calibrated & Out-Kernel-Free SA):**
   - Calibrated SA (verified to hit $P_7$ on **16/16** restarts on $K_7$ and on general 7-colorable $n = 7$) AND out-kernel-free (`ok = 0`) + near-regular (`max_imb <= 2..3`) SA found **0 counterexamples** to Disjoint Pair-Covering or Pair-Covering across:
     - **$\chi = 6$ fixed graphs:** $\overline{\text{Chvátal}}$ ($n = 12, \alpha = 2$: `min_dpc(ok=0) = 4`), $\overline{\text{Grötzsch}}$ ($n = 11, \alpha = 2$: `4`), $\overline{C_{11}}$ ($n = 11, \alpha = 2$: `3`), $\overline{C_{12}}$ ($n = 12, \alpha = 2$: `3`), $C_5 \vee C_5$ ($n = 10, \alpha = 2$: `4`), $C_5 \vee K_3$ ($n = 8, \alpha = 2$: `3`), $\overline{C_6 \sqcup C_5}$ ($n = 11, \alpha = 2$: `12`), $K_{2^6} - C_6$ ($n = 12$), and **Paley-17 graph $QR(17)$** ($n = 17, \alpha = 3, \chi = 6$: exhaustive 16 circulant orientations `min_dpc = 459`, `noOK` SA `min_dpc = 5`).
     - **$\chi = 5$ fixed graphs:** **Paley-13 graph $QR(13)$** ($n = 13, \alpha = 3, \chi = 5$: exhaustive 8 circulant orientations `min_dpc = 169`, `noOK` SA `min_dpc = 9`), $\overline{\text{Petersen}}$ ($n = 10, \alpha = 2$: `3`), $\overline{C_9}$ ($n = 9, \alpha = 2$), $\overline{C_{10}}$ ($n = 10, \alpha = 2$), $C_5 \vee K_2$ ($n = 7, \alpha = 2$).
     - **General $\chi = 6$ (`n = 8..16`, ori & digons, balanced & unbalanced, plus $P_7 - e + k$ for $k = 1..5$), General $\chi = 5$ (`n = 8..15`), and Bipartite + Acyclic + IS (`n = 7..13`):** **0 counterexamples** (`min_dpc(ok=0) >= 3` on all $\chi = 5, 6$, and `>= 2` on `Bip(1,1)+Acyc(4)+IS(1)` $n = 7$).
   - **Conclusion on Chromatic Threshold:** All evidence points to $\chi = 7$ ($P_7$) being the **exact sharp chromatic threshold** for Disjoint Pair-Covering and Pair-Covering (with $\chi \le 4$ proved unconditionally, complete $k$-partite $k \le 6$ proved unconditionally, and non-complete $\chi = 5, 6$ having 0 counterexamples across all tested structured, circulant, and `noOK` SA families).

---

## Section 1 — Theorem 1: Complete $k$-Partite ($k \le 6$) Disjoint Pair-Covering

### Theorem 1 (Complete $k$-Partite Disjoint Pair-Covering, $k \le 6$, incl. digons)
Let $D = (V, A)$ be a finite loopless source-free complete $k$-partite digraph ($2 \le k \le 6$, digons allowed, arbitrary non-uniform orientations between parts) with color classes $C_1, \dots, C_k$. Then there exist $Q_1, Q_2 \in \mathcal{Q}(D)$ with $Q_1 \cap Q_2 = \emptyset$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V$.

### Proof
Define the class-domination digraph $T$ on $\{1, \dots, k\}$ by $i \Rightarrow j$ iff $C_j \subseteq N^+_D(C_i)$ ($i \neq j$).

1. **$T$ is semicomplete:** If $i \not\Rightarrow j$, there exists $v \in C_j \setminus N^+_D(C_i)$. Since $D$ is complete $k$-partite, $v \to u$ for all $u \in C_i$, so $C_i \subseteq N^+_D(v) \subseteq N^+_D(C_j)$, giving $j \Rightarrow i$.
2. **Case 1 ($T$ is source-free):** Let $u \in V(T)$ maximize $d^+_T(u)$, and let $W = V(T) \setminus N^+_T[u]$. Then $u$ is a king of $T$. Since $T$ is semicomplete on $k \le 6$ vertices, $d^+_T(u) \ge \lceil (k-1)/2 \rceil$, so $|W| = k - 1 - d^+_T(u) \le \lfloor (k-1)/2 \rfloor \le 2$.
   - If $W = \emptyset$, pick any $x \in N^-_T(u)$ (nonempty since $T$ is source-free); since $x \to u$ and $N^+_T[u] = V(T)$, $x$ is a king of $T$.
   - If $1 \le |W| \le 2$, pick $x \in W$ maximizing $d^+_{T[W]}(x)$. Then $N^+_T[x] \supseteq W$, and $x \Rightarrow u$ (since $x \notin N^+_T[u]$ and $T$ is semicomplete), so $x$ is a king of $T$ with $N^+_T[u] \cup N^+_T[x] = V(T)$.
   In both subcases, $Q_1 = C_u$ and $Q_2 = C_x$ are disjoint independent sets, both in $\mathcal{Q}(D)$ (since $a \Rightarrow b \Rightarrow c$ implies $C_c \subseteq N^+_D(C_b) \subseteq N^{++}_D(C_a)$), with $N^+_D[C_u] \cup N^+_D[C_x] = V$.
   *(Remark: Case 1 holds without complete $k$-partiteness for any $k$-colorable digraph $k \le 6$ whose class-domination digraph $T$ is source-free and semicomplete.)*
3. **Case 2 ($T$ has a source $s$; holds for ALL $k \ge 2$):** Since $T$ is semicomplete and $d^-_T(s) = 0$, we have $s \Rightarrow j$ for all $j \neq s$, so $N^+_D[C_s] = V$ and $C_s \in \mathcal{Q}(D)$. Let
   ```math
   M' = \{m \neq s : C_s \subseteq N^+_D(C_m) \cup N^{++}_D(C_m)\}.
   ```
   - **Subcase 2a ($M' \neq \emptyset$):** Let $m^* \in M'$ be a king of the nonempty semicomplete digraph $T[M']$. We claim $C_{m^*} \in \mathcal{Q}(D)$. Every $z \in C_s$ is covered in $\le 2$ steps since $m^* \in M'$, and every $z \in C_\ell$ ($\ell \in M'$) is covered since $m^*$ is a king of $T[M']$. Suppose for contradiction some $z \in C_\ell$ ($\ell \notin M' \cup \{s\}$) is not in $N^+_D(C_{m^*}) \cup N^{++}_D(C_{m^*})$. Then for every $w \in N^+_D(C_{m^*}) \setminus C_\ell$, $w \not\to z$, so by complete $k$-partiteness $z \to w$. Hence every $u \in C_s \cap N^+_D(C_{m^*})$ satisfies $z \to u$ ($u \in N^+_D(C_\ell)$), and every $u \in C_s \cap N^{++}_D(C_{m^*})$ has $w \in N^+_D(C_{m^*})$ with $w \to u$, giving $u \in N^+_D(C_\ell)$ (if $w \in C_\ell$) or $z \to w \to u$ (if $w \notin C_\ell$). Thus $C_s \subseteq N^+_D(C_\ell) \cup N^{++}_D(C_\ell)$, contradicting $\ell \notin M'$. Taking $Q_1 = C_s, Q_2 = C_{m^*}$ finishes Subcase 2a.
   - **Subcase 2b ($M' = \emptyset$):** Define the 2-step digraph $A$ on $C_s$ by $u \to_A u'$ ($u \neq u'$) iff $u' \in N^{++}_D(u)$. Since $D$ is complete $k$-partite, $u \not\to_A u' \iff N^+_D(u) \cap N^-_D(u') = \emptyset \iff N^-_D(u') \subseteq N^-_D(u)$. Thus $\bar{A}$ is the inclusion preorder $u' \preceq u \iff N^-_D(u') \subseteq N^-_D(u)$. If $(C_s, \preceq)$ had a unique minimal equivalence class $B_1$, then any $w \in N^-_D(b)$ ($b \in B_1$, nonempty since $D$ is source-free, say $w \in C_m$) would lie in $N^-_D(u)$ for all $u \in C_s$, giving $m \Rightarrow s$, contradicting that $s$ is a source in $T$. Hence there are at least two minimal equivalence classes $B_1, B_2$. Let $Q_1 = B_1$ and $Q_2 = C_s \setminus B_1$. Then $Q_1 \cap Q_2 = \emptyset$, $Q_1 \cup Q_2 = C_s \implies N^+_D[Q_1] \cup N^+_D[Q_2] = N^+_D[C_s] = V$, and both $Q_1$ (via any $b_1 \in B_1$) and $Q_2$ (via any $b_2 \in B_2 \subseteq Q_2$) out-dominate $A$. Finally, any out-dominating set $S \subseteq C_s$ of $A$ is in $\mathcal{Q}(D)$: it reaches $C_s$ in $\le 2$ steps by definition of $A$, and if some $v \in C_m$ ($m \neq s$) were not in $N^+_D(S) \cup N^{++}_D(S)$, then $v \to u$ for all $u \in S$ and for every $u' \in C_s \setminus S$ with $u \to w \to u'$ ($u \in S$), either $w \in C_m$ ($u' \in N^+_D(C_m)$) or $v \to w \to u'$ ($u' \in N^{++}_D(C_m)$), giving $m \in M'$, contradicting $M' = \emptyset$. $\blacksquare$

---

## Section 2 — Theorem 2 (Exact $P_7$ Barrier) & Theorem 3 (4-Way Bipartite-OKP Shift)

### Theorem 2 (Exact Barrier for 2-Acyclic + 1 Independent Set)
Both Pair-Covering and Disjoint Pair-Covering fail on **(2-Acyclic + 1 Independent Set)** at $n = 7$: in Paley $P_7$ ($\mathbb{Z}_7$, $QR = \{1, 2, 4\}$), $A_1 = \{1, 2, 3\}$ and $A_2 = \{4, 5, 6\}$ are transitive tournaments $T_3$, $R = \{0\}$ is a singleton independent set, $0$ lies on directed triangles in both $A_1 \cup \{0\}$ and $A_2 \cup \{0\}$, and $\max_{Q_1, Q_2} |N^+[Q_1] \cup N^+[Q_2]| = 6 < 7$. Its sink-leaf extension $P_7^+$ ($n = 14$) is also (2-Acyclic + 1 singleton IS) with 56 QKs and 0 disjoint QK pairs. In contrast, $P_7$ is **not** (Bipartite + OKP + IS) because all $\binom{7}{4} = 35$ 4-vertex subtournaments of $P_7$ contain a $C_3$.

### Theorem 3 (4-Way Bipartite-OKP Shift Lemma, incl. digons)
Let $D = (V, A)$ be a finite loopless digraph with disjoint independent sets $C_1, C_2, R$. Define
```math
S_{\not\sim 1} = \{x \in R : N(x) \cap C_1 = \emptyset\},\quad S_{\not\sim 2} = \{x \in R : N(x) \cap C_2 = \emptyset\},
```
```math
S^- = \{x \in R : N^-(x) \cap (C_1 \cup C_2) = \emptyset\},\quad S^+ = \{x \in R : N^+(x) \cap (C_1 \cup C_2) = \emptyset\}.
```
Then $A^* = C_1 \sqcup C_2 \sqcup (S_{\not\sim 1} \cup S_{\not\sim 2} \cup S^- \cup S^+)$ is **OKP**.

### Proof
First, $B = (C_1 \cup S_{\not\sim 1}) \sqcup (C_2 \cup (S_{\not\sim 2} \setminus S_{\not\sim 1}))$ is bipartite (since $R$ is independent), hence OKP by Richardson's Theorem. For any induced subdigraph $H \subseteq D[A^*]$, let $H_- = V(H) \cap (S^- \setminus B)$, $H_B = V(H) \cap B$, and $H_+ = V(H) \cap (S^+ \setminus (B \cup S^-))$. Since $R$ is independent and there are no arcs from $C_1 \cup C_2$ to $S^-$ (nor within $R$), $H_-$ has no incoming arcs in $H$. Let $K_B$ be an out-kernel of $H[H_B \setminus N^+_H(H_-)]$ (exists since $B$ is OKP), and let $H_+' = H_+ \setminus N^+_H(K_B)$. Since $R$ is independent and there are no arcs from $S^+$ to $C_1 \cup C_2$ (nor within $R$), $K = H_- \cup K_B \cup H_+'$ is independent and out-dominates $H$. $\blacksquare$

---

## Section 3 — Computational Evidence & Files

| File | Purpose | Key Result |
|------|---------|------------|
| `test_complete_kpartite.cpp` | Constructive Theorem 1 stress test ($k = 2..6$, ori & digons) | **55,919 / 55,919** passed (Branch 1: 35,368; Branch 2: 20,156; Branch 3: 395; 0 failures) |
| `test_5col_shift_and_structure.cpp` | Exact all-subsets OKP check of Theorem 3 + 15-split 5-col & Mycielski(Grötzsch) | **20,000 / 20,000** exact OKP; **99.4% / 86.5% / 62.4% / 36.1%** 5-col & **143/143** Mycielski(Grötzsch) reduced to 2-KP |
| `attack_chi6_and_chi5_graphs.cpp` | Exhaustive circulants + initial orientation SA on $\chi = 5, 6$ | 0 CEs on $QR(13)$ (8 circ), $QR(17)$ (16 circ), $\overline{C_9}, \overline{C_{11}}, \overline{C_{12}}$, $\overline{\text{Grötzsch}}, \overline{\text{Chvátal}}, \overline{\text{Petersen}}$ |
| `attack_calibrated.cpp` | Calibrated SA (16/16 hits on $K_7$!) + `attack_eulerian_chi6_chi5.cpp` + `attack_general_nook.cpp` | **0 CEs** across all $\chi = 5, 6$ fixed graphs, general $\chi = 5, 6$ ($n \le 16$), $P_7 - e + k$, & `Bip+Acyc+IS` ($n \le 13$), even with `ok = 0` & near-regularity |
| `verify_all.py` | Self-contained exact integer/`Fraction` verifier (4 suites) | **ALL 4 SUITES PASS** (exit 0) |
