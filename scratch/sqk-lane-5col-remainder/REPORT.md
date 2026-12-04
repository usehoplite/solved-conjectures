# SQK Lane 45 — 5-/6-Colorable Remainders, Sharp Refutations at $\chi = 6$, & Full FSQK Closure Theorems

All witnesses, exact chromatic numbers, and exact `Fraction` certificates are independently verified in `scratch/sqk-lane-5col-remainder/verify_all.py` (all 7 sub-suites pass). No tracked or Lean files were modified.

---

## Executive Summary

1. **Refuted 6-Colorable Bipartite Remainder (Sharp Separation from Complete 6-Partite):**
   - **Witness `G13`** ($n = 13$, $|A| = 60$, oriented, exact $\chi(G_{13}) = 6$): enumerating all $27$ out-quasi-kernels ($12$ maximal), **$0/27$** leave a bipartite remainder (all remainders contain triangles), whereas $11/27$ leave an out-KP remainder, $12/27$ leave an out-kernel remainder, and Pair-Split holds.
   - Contrast with Lane 44 Theorem 2A: *complete* 6-partite digraphs always have a bipartite remainder (via a color class), while *non-complete* 6-colorable digraphs fail already at $n = 13$.

2. **Refuted 6-Colorable Out-KP Remainder (and Maximal-QK Out-Kernel Remainder):**
   - **Witness `G18_okp`** ($n = 18$, $|A| = 117$, oriented, exact $\chi = 6$): across all $56$ out-quasi-kernels ($19$ maximal), **$0/56$** leave a $\vec{C}_3$-free remainder, hence **$0/56$** leave an out-KP remainder (while $2/56$ leave an out-kernel remainder and Pair-Split holds).
   - **Witness `G18_outk0`** ($n = 18$, $|A| = 122$, oriented, exact $\chi = 6$): across all $52$ out-quasi-kernels ($18$ maximal), **$0/52$** are $\vec{C}_3$-free (0 out-KP) and **$0/18$ maximal QKs** have an out-kernel remainder — yet **$1/52$ non-maximal QK** still has an out-kernel remainder (highlighting non-hereditariness of out-kernel existence), and **Pair-Split** still holds ($18$ pairs).
   - Across all SA pushes on 6-colorable digraphs, **Pair-Split** survived with 0 failures (reaching a floor of $1$ pair).

3. **5-Colorable Bipartite Remainder & Out-KP Remainder — 0 Failures Across All Stress Tests:**
   - Across adversarial C++17 SA on $n \in \{7, 8, 9, 10, 12, 14, 15, 16, 18, 20\}$, $p \in \{0.25, 0.40, 0.55, 0.70, 0.80, 0.85, 0.90, 0.92, 1.0\}$, oriented and with digons, $\vec{C}_5^+[E_3]$-seeded SA, Grötzsch $M_4$ ($500$ orientations), Mycielski $M_5$ ($n=23$, $50$ orientations), and $KG(7,2)$ ($n=21$, $100$ orientations), we observed **0 failures** for **5-Colorable Bipartite Remainder** (and hence Out-KP Remainder, Out-Kernel Remainder, and Pair-Split).
   - **Lemma B Sharpened (Out-Kernel Remainder $\implies$ Pair-Split, 3-Line Proof):** Any $S_1 \in \mathcal{Q}(H)$ whose remainder $R = V(H) \setminus N^+_H[S_1]$ merely *has* an out-kernel $K$ (not necessarily out-KP) yields $S_2 := K \cup (S_1 \setminus N^+_H(K)) \in \mathcal{Q}(H)$ with $N^+_H[S_1] \cup N^+_H[S_2] = V(H)$.
   - **10-Pair 2-Color-Kernel QK Family (5-Colorable):** Across $9{,}000$ random 5-colorable digraphs ($n \in \{10, 12, 15\}$, $p \in \{0.4, 0.7, 0.9\}$), taking $S_{ab} = T \cup (K_{ab} \setminus N^+_H(T))$ for an out-kernel $K_{ab}$ of $C_a \cup C_b$ had **0/9,000 failures** for Out-Kernel Remainder (though a single arbitrary CL choice of $T$ occasionally misses Bipartite/Out-KP Remainder at $p = 0.9$).

4. **Target 3 — Unconditional Full FSQK Closure & Generalization Theorems (All Including Digons):**
   - **Theorem 3A (Arbitrary Lexicographic Substitution Closure):** If $H$ is source-free with $\mathrm{val}_{\mathrm{FSQK}}(H) \le 1/2$ and $G_1, \dots, G_k$ are arbitrary nonempty digraphs (even with internal sources), then $D = H[G_1, \dots, G_k]$ satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.
   - **Theorem 3B (Universal Join QK-Lifting Theorem):** In any join $D = D_1 \vee D_2$ (at least one arc between every $x \in V_1, y \in V_2$, digons allowed), if no independent set $S_1 \subseteq V_1$ lies in $\mathcal{Q}(D)$, then **every** $S_2 \in \mathcal{Q}(D_2)$ lies in $\mathcal{Q}(D)$.
   - **Corollary 3B.1 (Disjoint-Union & Source-Free Join Closure):** $\mathcal{F}_{1/2} = \{D \text{ source-free} : \mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2\}$ is closed under disjoint union $D_1 \sqcup D_2$, arbitrary-orientation join $D_1 \vee D_2$, and lexicographic substitution $H[G_1, \dots, G_k]$. In particular, every hereditarily source-free cograph satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.
   - **Theorem 3C (Generalized Theorem 2B — Out-KP / Complete-Multipartite $\vee E_m$):** If $D = D_1 \vee E_m$ is source-free where $D_1$ is source-free with $\mathrm{val}_{\mathrm{FSQK}}(D_1) \le 1/2$ and $D_1$ is either out-KP (in particular, any source-free bipartite digraph!) or complete $r$-partite, then $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.
   - **Sharpness Witness $D_8 = (E_1 \sqcup \vec{C}_3) \vee E_4$:** Explicit 8-vertex source-free cograph with $0$ QKs in $V_1$ where the inclusion-minimal out-dominating set $\{s\}$ of the 2-step digraph $A(E_4)$ fails to dominate $E_1$ (showing the out-KP / complete-multipartite hypothesis in Theorem 3C's 2-step lifting step is sharp), while $D_8$ itself still satisfies $\mathrm{val}_{\mathrm{FSQK}}(D_8) = 1/2$ via disjoint QKs $\{s, v_1\}$ and $\{v_2\}$.

---

## Section 1: Proofs of Target 3 Theorems (Including Digons)

### Lemma B (Out-Kernel Remainder $\implies$ Pair-Split, Including Digons)
Let $H$ be any finite loopless digraph, $S_1 \in \mathcal{Q}(H)$, and $R := V(H) \setminus N^+_H[S_1]$. If $H[R]$ has an out-kernel $K$ ($K \subseteq R$ independent, $R \subseteq N^+_H[K]$), then $S_2 := K \cup (S_1 \setminus N^+_H(K))$ satisfies $S_2 \in \mathcal{Q}(H)$ and $N^+_H[S_1] \cup N^+_H[S_2] = V(H)$.

*Proof.* $S_2$ is independent because $K$ and $S_1 \setminus N^+_H(K)$ are independent, no arc goes from $S_1$ to $K \subseteq R = V(H) \setminus N^+_H[S_1]$, and no arc goes from $K$ to $S_1 \setminus N^+_H(K)$. Every $v \in R$ lies in $N^+_H[K] \subseteq N^+_H[S_2]$, giving $N^+_H[S_1] \cup N^+_H[S_2] = V(H)$. Every $v \in N^+_H[S_1]$ lies either in $N^+_H[S_1 \setminus N^+_H(K)] \subseteq N^+_H[S_2]$, or in $S_1 \cap N^+_H(K) \subseteq N^+_H[S_2]$, or in $N^+_H(S_1 \cap N^+_H(K)) \subseteq N^{++}_H[K] \subseteq N^{++}_H[S_2]$. Hence $S_2 \in \mathcal{Q}(H)$. $\blacksquare$

### Theorem 3A (Arbitrary Lexicographic Substitution Closure of Full FSQK)
Let $H = (\{1,\dots,k\}, E)$ be a finite loopless source-free digraph with $\mathrm{val}_{\mathrm{FSQK}}(H) \le 1/2$, and let $G_1, \dots, G_k$ be arbitrary nonempty finite loopless digraphs (possibly with internal sources and digons). Then $D = H[G_1, \dots, G_k]$ is source-free and satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

*Proof.* For each $i \in \{1,\dots,k\}$, fix any $K_i \in \mathcal{Q}(G_i)$ (nonempty by Chvátal–Lovász). For any $S \in \mathcal{Q}(H)$, set $\widehat{S} := \bigcup_{i \in S} K_i$. Then $\widehat{S}$ is independent in $D$ (each $K_i$ is independent, and $S$ is independent in $H$). Every $v \in V(G_i)$ with $i \in S$ lies in $N^{++}_{G_i}[K_i] \subseteq N^{++}_D[\widehat{S}]$. Every $v \in V(G_r)$ with $r \notin S$ is reached in $\le 2$ steps from any $u \in K_i$ where $i \in S$ reaches $r$ in $\le 2$ steps in $H$. Thus $\widehat{S} \in \mathcal{Q}(D)$. Pushing forward an optimal distribution $\mu$ on $\mathcal{Q}(H)$ via $S \mapsto \widehat{S}$ gives $\Pr[v \in \widehat{S}] = \mathbf{1}_{v \in K_i} \Pr_{S \sim \mu}[i \in S] \le 1/2$ for all $v \in V(G_i)$. $\blacksquare$

### Theorem 3B (Universal Join QK-Lifting Theorem, Including Digons)
Let $D = D_1 \vee D_2$ be any finite loopless digraph with vertex partition $V_1 \sqcup V_2$ such that every pair $(x, y) \in V_1 \times V_2$ has at least one arc ($x \to y$ or $y \to x$, digons allowed). If no independent set $S_1 \subseteq V_1$ belongs to $\mathcal{Q}(D)$, then $\mathcal{Q}(D_2) \subseteq \mathcal{Q}(D)$.

*Proof.* Suppose for contradiction that $S_2 \in \mathcal{Q}(D_2) \setminus \mathcal{Q}(D)$. Define $W := V_1 \setminus N^+_D(N^+_{D_2}[S_2])$.
1. Since $V_2 \subseteq N^{++}_{D_2}[S_2] \subseteq N^{++}_D[S_2]$ and $S_2 \notin \mathcal{Q}(D)$, there exists $x \in V_1 \setminus N^{++}_D[S_2] \subseteq W$, so $W \neq \emptyset$.
2. By definition of $W$, no $y \in N^+_{D_2}[S_2]$ has an arc to any $w \in W$; since $D = D_1 \vee D_2$, every $w \in W$ satisfies $N^+_{D_2}[S_2] \subseteq N^+_D(w)$.
3. Consequently, for every $w \in W$: (a) $V_2 \subseteq N^{++}_{D_2}[S_2] = N^+_{D_2}[N^+_{D_2}[S_2]] \subseteq N^{++}_D[w]$, and (b) every $u \in V_1 \setminus W = V_1 \cap N^+_D(N^+_{D_2}[S_2])$ has an in-neighbor $y \in N^+_{D_2}[S_2]$, giving $w \to y \to u$ and hence $u \in N^{++}_D[w]$.
4. Let $S_1 \in \mathcal{Q}(D[W])$ (nonempty by Chvátal–Lovász). Then $S_1 \subseteq W \subseteq V_1$ is independent in $D$, covers $W$ in $\le 2$ steps internally, and (via any $w \in S_1$) covers $V_2 \cup (V_1 \setminus W)$ in $\le 2$ steps. Thus $S_1 \in \mathcal{Q}(D)$, contradiction. $\blacksquare$

### Corollary 3B.1 (Source-Free Join & Disjoint-Union Closure of Full FSQK)
If $D_1, D_2$ are source-free digraphs with $\mathrm{val}_{\mathrm{FSQK}}(D_1), \mathrm{val}_{\mathrm{FSQK}}(D_2) \le 1/2$, then both $D_1 \sqcup D_2$ and any join $D = D_1 \vee D_2$ (digons allowed) satisfy $\mathrm{val}_{\mathrm{FSQK}} \le 1/2$.

*Proof.* Disjoint union follows from the product distribution on $\mathcal{Q}(D_1) \times \mathcal{Q}(D_2)$. For $D = D_1 \vee D_2$, let $w$ be any probability distribution on $V_1 \sqcup V_2$; WLOG $w(V_1) \le 1/2$. If $\exists S_1 \subseteq V_1$ with $S_1 \in \mathcal{Q}(D)$, then $w(S_1) \le w(V_1) \le 1/2$. Otherwise, by Theorem 3B, $\mathcal{Q}(D_2) \subseteq \mathcal{Q}(D)$, so by $\mathrm{val}_{\mathrm{FSQK}}(D_2) \le 1/2$ there exists $S_2 \in \mathcal{Q}(D_2) \subseteq \mathcal{Q}(D)$ with $w(S_2) \le \frac{1}{2} w(V_2) \le 1/2$. By LP duality, $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$. $\blacksquare$

### Theorem 3C (Generalized Theorem 2B — Out-KP / Complete-Multipartite $\vee E_m$)
Let $D = D_1 \vee E_m$ be a finite loopless source-free digraph (digons allowed), where $E_m$ is an independent set ($m \ge 1$), $D_1$ is source-free with $\mathrm{val}_{\mathrm{FSQK}}(D_1) \le 1/2$, and $D_1$ is either out-KP (e.g., any source-free bipartite digraph) or complete $r$-partite. Then $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$.

*Proof.* Let $w$ be any probability distribution on $V_1 \sqcup E_m$.
- **Case 1: $w(E_m) < 1/2$.** If $E_m \in \mathcal{Q}(D)$, then $w(E_m) < 1/2$ and we are done. Otherwise $E_m \notin \mathcal{Q}(D)$, so no subset of $E_m$ lies in $\mathcal{Q}(D)$; by Theorem 3B (with $E_m, D_1$ swapped), $\mathcal{Q}(D_1) \subseteq \mathcal{Q}(D)$, giving $S_1 \in \mathcal{Q}(D_1) \subseteq \mathcal{Q}(D)$ with $w(S_1) \le \frac{1}{2} w(V_1) \le 1/2$.
- **Case 2: $w(V_1) \le 1/2$.** If $\exists S_1 \subseteq V_1$ with $S_1 \in \mathcal{Q}(D)$, then $w(S_1) \le 1/2$. Otherwise no $S_1 \subseteq V_1$ lies in $\mathcal{Q}(D)$. Define the 2-step bridge digraph $A$ on $E_m$ by $x \Rightarrow y \iff x \neq y \text{ and } \exists u \in V_1,\, x \to_D u \to_D y$.
  1. *$A$ is source-free:* For any $v \in E_m$, since $D$ is source-free, $\exists u \in V_1$ with $u \to_D v$. Let $S_1 \in \mathcal{Q}(D_1)$ with $u \in N^+_{D_1}[S_1]$. Since $S_1 \notin \mathcal{Q}(D)$, $\exists y \in E_m \setminus N^{++}_D[S_1]$. Then $y \neq v$ (as $v \in N^{++}_D[S_1]$) and $y \to_D u$ (as $u \in N^+_{D_1}[S_1]$ and $D = D_1 \vee E_m$), so $y \Rightarrow v$.
  2. *Every out-dominating set $S \subseteq E_m$ of $A$ belongs to $\mathcal{Q}(D)$:* Suppose $U := V_1 \setminus N^{++}_D[S] \neq \emptyset$. Let $T_U \in \mathcal{Q}(D[U])$ (nonempty), $Z := V_1 \cap N^+_D(S) = N^+_D(S)$, and $Z' := Z \setminus N^+_D[T_U]$. Every $x \in T_U$ dominates $S$, and no arc goes from $Z$ to $U$ (else $U \cap N^{++}_D[S] \neq \emptyset$), so there are no arcs between $T_U$ and $Z'$. By hypothesis on $D_1$, $D_1[Z']$ has an out-kernel $K_Z$ (if $D_1$ is out-KP, immediate; if $D_1$ is complete $r$-partite, picking $x \in T_U$, every $z \in Z'$ is non-adjacent to $x$, hence lies in $x$'s color class, so $K_Z = Z'$). Then $S_1 := T_U \cup K_Z \subseteq V_1$ is independent, covers $U$ in $\le 2$ steps via $T_U$, covers $Z$ in $\le 1$ step via $T_U \cup K_Z$, and hence covers $(V_1 \setminus (U \cup Z)) \cup (E_m \setminus S) \subseteq N^+_D(Z)$ in $\le 2$ steps and $S \subseteq N^+_D(T_U)$ in $1$ step. Thus $S_1 \in \mathcal{Q}(D)$, contradiction.
  3. *Disjoint complement:* Let $S' \subseteq E_m$ be an inclusion-minimal out-dominating set of $A$, and set $S'' := E_m \setminus S'$. For any $x \in S'$, if $x$ has no in-neighbor in $S'$, then since $A$ is source-free it has an in-neighbor in $S''$. Otherwise let $y \in S'$ satisfy $y \to u' \to x$ ($u' \in V_1$). By minimality of $S'$, $x$ is the unique dominator in $S'$ of some $v \in S''$. In $D = D_1 \vee E_m$, either $v \to u'$ (giving $v \Rightarrow x$ with $v \in S''$) or $u' \to v$ (giving $y \Rightarrow v$, contradicting uniqueness of $x$). Thus $S''$ also out-dominates $A$. By (2), $S', S'' \in \mathcal{Q}(D)$ are disjoint with $S' \cup S'' = E_m$, so $\min(w(S'), w(S'')) \le \frac{1}{2} w(E_m) \le 1/2$. $\blacksquare$

---

## Section 2: Summary of Experimental & Exact Verification Evidence

| Script | Scope | Key Outcome |
|---|---|---|
| `sa_target1.cpp` | 5- & 6-col SA ($n=10..16$, $p=0.25..0.85$, oriented & digons) + $M_4, M_5, KG(7,2)$ | 0 failures for all properties in random-density regime |
| `sa_hard_attack.cpp` | Hard SA ($k=4,5,6$, $n=7..14$, $p=0.55..1.0$) | **Found `G14` ($n=14, \chi=6$, 0/16 bipartite)** |
| `sa_attack_bip_outkp.cpp` | $k=7$ sanity check ($\mathrm{Paley}_7$) + targeted $k=5,6$ SA | Found $\mathrm{Paley}_7$ (5/20); found `G15` ($n=15, \chi=6$, 0/17 bip) |
| `sa_push_5col_6col.cpp` | Near-complete SA ($p_0=0.90$, $k=5,6$, $n=10..18$) | **Found `G13` ($n=13, \chi=6$, 0/27 QKs bipartite)**; 0 fails for 5-col |
| `sa_c3free_attack.cpp` | Fast $\vec{C}_3$-free SA ($k=5,6$, $n=10..18$, incl. $\mathrm{Paley}_7$-init) | **Found `G18_okp` ($n=18, \chi=6$, 0/56 QKs $\vec{C}_3$-free / out-KP)**; 0 fails for 5-col |
| `sa_push_6col_outk_ps.cpp` / `sa_push_both.cpp` | Push `G18_okp` toward `outk=0, ps=0`; 5-col $n=20$ & $\vec{C}_5^+[E_3]$-seeded | **Found `G18_outk0` ($n=18, \chi=6$, 0/18 max-QK outk, 1/52 all-QK outk, 18 ps pairs)**; `ps` floor = 1; **0/160** 5-col BIP fails |
| `test_target2_and_cograph.cpp` | 5-col 10-pair 2-color-kernel QK (9,000 graphs) + Cograph FSQK + Join lift | 0/9,000 10-pair Out-Kernel fails; 0/1,454 join-lift fails |
| `verify_all.py` | Independent exact Python + `Fraction` verifier | **ALL 7 SUITES PASSED** (Lemma B, `G13`, `G18_okp`, `G18_outk0`, $D_8$, Thms 3A/3B/3C) |
