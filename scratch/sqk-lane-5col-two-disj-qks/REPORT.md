# Lane 112 Report: Audit of Lane 109 Theorem 1/1', Absorption & $N^+$-Cover Equivalence Theorems, and Exact Refutations of Naive Case-2 5-Colorable Lift Routes

## Executive Summary

1. **Target 1 — Independent Line-by-Line Audit of Lane 109 Theorem 1 & Theorem 1': 100% AIRTIGHT.**
   Every step of Lane 109 Theorem 1 (Case-1 2-OKP + Independent Set Two Disjoint QKs) and Theorem 1' (Case-2 Extension Criterion) is verified unconditionally, including all edge cases (arbitrary digons, arbitrary sinks, $R_1 = \emptyset$, $U = \emptyset$, $X = A_2$, $S_I \cap A_2 \neq \emptyset$, $A_1 = \emptyset$, $I = \emptyset$).
2. **Target 2 — New Unconditional Theorems (Arbitrary Digons & Sinks Allowed):**
   - **Theorem A (Simultaneous Two-Sided Independent-Set Absorption into 2-OKP + IS):** For any 2-OKP + IS partition $V(D) = A_1 \sqcup A_2 \sqcup I$, partitioning $I$ into $Z_1^{\mathrm{in}}, Z_1^{\mathrm{out}}, Z_2^{\mathrm{in}}, Z_2^{\mathrm{out}}, I_{\mathrm{rem}}$ (where $N^-(Z_j^{\mathrm{in}}) \cap A_j = \emptyset$ and $N^+(Z_j^{\mathrm{out}}) \cap A_j = \emptyset$) keeps BOTH $A_1^* := A_1 \cup Z_1^{\mathrm{in}} \cup Z_1^{\mathrm{out}}$ and $A_2^* := A_2 \cup Z_2^{\mathrm{in}} \cup Z_2^{\mathrm{out}}$ **unconditionally OKP**.
     - **Corollary A.1:** Every source-free 5-colorable digraph in which some color class $C_i$ has $\min(d^-_D(r), d^+_D(r)) \le 1$ for all $r \in C_i$ is **2-OKP**, hence admits a **2-Disjoint-QK $N^+$-Cover**, Two Disjoint QKs, and Full Integral SQK. More generally, if every $s \in \mathrm{Src}(D - C_i)$ has an in-neighbor $r \in C_i$ absorbed into $A_1^*$ or $A_2^*$ for some pairing, then $D - I_{\mathrm{rem}}$ is source-free and Theorem 1 yields **Two Disjoint QKs**.
     - **Corollary A.2:** Every source-free **4-colorable + 1v** digraph $D = C_1 \sqcup C_2 \sqcup C_3 \sqcup C_4 \sqcup \{r\}$ with $\min(d^-_D(r), d^+_D(r)) \le 2$ is **2-OKP**, hence admits a **2-Disjoint-QK $N^+$-Cover**, Two Disjoint QKs, and Full Integral SQK.
     - **Corollary A.3 (Sharpened Open Core):** Any remaining Case-2 5-colorable obstruction must have, for every color class $C_i$ and every pairing $(A_1, A_2)$ of the other 4 colors, a source $s \in \mathrm{Src}(D - I_{\mathrm{rem}})$ whose in-neighbors all lie in $I_{\mathrm{rem}}$, where every $r \in I_{\mathrm{rem}}$ has both an in-neighbor and an out-neighbor in $A_1$ and in $A_2$ (hence $d^-(r), d^+(r) \ge 2$, and $\ge 3$ if $r$ resists absorption in all 3 pairings).
   - **Theorem B (Exact Equivalence of Sink-Bearing 5-Colorable Two Disjoint QKs and 5-Colorable 2-Disjoint-QK $N^+$-Cover):** For any finite loopless source-free 5-colorable digraph $K$, attaching one private sink $s_v$ ($N^-(s_v) = \{v\}$, $d^+(s_v) = 0$) to each $v \in V(K)$ produces a finite loopless source-free 5-colorable digraph $K^+$ such that $K^+$ admits two disjoint QKs **if and only if** $K$ admits a 2-disjoint-QK $N^+$-cover $(Q_1, Q_2)$ ($Q_1 \cap Q_2 = \emptyset$ and $N^+_K[Q_1] \cup N^+_K[Q_2] = V(K)$).
3. **Target 2 — Sharp Refutations of the Naive Case-2 Proof Routes (Explicit Verified Witnesses):**
   - **Refutation 1 (30-Choice & 120-Choice Fixed-Coloring Theorem 1' — `D24`):** Explicit 24-vertex sink-free All-Case-2 5-colorable digraph $D_{24} = D_{12}^{(1)} \sqcup D_{12}^{(2)}$ (with colors shifted by $+2 \bmod 5$ on the second copy) achieves **0 / 120** succeeding Theorem 1' choices (disproving Lane 109's empirical $\ge 11/30$ hypothesis).
   - **Refutation 2 (Fixed-$Q_1^*$ / Route B Repair on Single Case-2 Choice — `D8`):** Explicit 8-vertex, 10-arc oriented Case-2 5-colorable digraph $D_8$ where $Q_1^* = \{2, 4, 5, 6\}$ is a valid QK of $D_8$, yet **$D_8 - Q_1^*$ contains ZERO quasi-kernels of $D_8$** — proving that NO $Q_2$-only repair (including `R_force` variants B1/B2) can close single Case-2 2-OKP + IS choices.
   - **Refutation 3 (Universal Case-1 2-OKP + IS Partitionability):** For any 5-colorable digraph $K$ with $\chi_{\mathrm{OKP}}(K) = 3$, attaching one private vertex $s_v$ with $N^-(s_v) = \{v\}$ to each $v \in V(K)$ yields a source-free 5-colorable digraph with **ZERO** Case-1 2-OKP + IS partitions $V = A_1 \sqcup A_2 \sqcup I$.
4. **Finite Search Evidence (Not Proof):**
   - **0 / 710,000+** counterexamples to **5-colorable 2-Disjoint-QK $N^+$-Cover** (exact uncapped enumeration over 640,000 random $n=5 \dots 12$ + 70,167 adversarial SA evals $n=7 \dots 13$, oriented & digons).
   - **0 / 68,480** SA counterexamples to **5-colorable Two Disjoint QKs** (oriented & digons, sink-free & sink-bearing, $n=5 \dots 14$; `min_disj_pairs = 1`).

---

## 1. Independent Line-by-Line Audit of Lane 109 Theorem 1 & Theorem 1'

Let $D = (V, E)$ be a finite loopless source-free digraph (digons and arbitrary sinks allowed) with partition $V(D) = A_1 \sqcup A_2 \sqcup I$, where $D[A_1], D[A_2]$ are out-kernel-perfect (OKP) and $I$ is an independent set. Let $H := D - I = D[A_1 \cup A_2]$ and $S_I := \mathrm{Src}(H) = \{v \in V(H) : N^-_H(v) = \emptyset\}$.

1. **Shift $\tilde{A}_1 = A_1 \cup X$, $\tilde{A}_2 = A_2 \setminus X$ with $X := \{x \in A_2 : N^-_H(x) \cap A_1 = \emptyset\}$:**
   - *$\tilde{A}_1$ is OKP:* For any $S \subseteq \tilde{A}_1$, let $K_X := \mathrm{OK}(D[S \cap X])$ (exists since $X \subseteq A_2$ is OKP) and $K_1 := \mathrm{OK}(D[(S \cap A_1) \setminus N^+_D(K_X)])$ (exists since $A_1$ is OKP). By definition of $X$, there are no arcs from $A_1$ to $X$ (in particular, no digons between $A_1$ and $X$), and by definition of $K_1$ there are no arcs from $K_X$ to $K_1$. Hence $K_X \cup K_1$ is independent and 1-dominates $S$.
   - *$\tilde{A}_2$ is OKP:* $\tilde{A}_2 \subseteq A_2$ is hereditary OKP.
   - *Every $y \in \tilde{A}_2$ has $N^-_H(y) \cap A_1 \neq \emptyset$:* Immediate from the definition of $X$. Since $A_1 \subseteq \tilde{A}_1$, every $y \in \tilde{A}_2$ has an in-neighbor in $\tilde{A}_1$. In particular, **$S_I \cap \tilde{A}_2 = \emptyset$**, so $S_I \subseteq U$.
2. **Construction of $Q_1^*$:**
   Set $U := \tilde{A}_1 \setminus N^+_H(\tilde{A}_2)$, $R_1 := \{r \in I : N^-_D(r) \cap (U \cup \tilde{A}_2) = \emptyset\}$, $K_U^* := \mathrm{OK}(D[U \setminus N^+_D(R_1)])$, $K_{W'}^* := \mathrm{OK}(D[\tilde{A}_2 \setminus (N^+_D(R_1) \cup N^+_D(K_U^*))])$, and $Q_1^* := R_1 \cup K_U^* \cup K_{W'}^*$.
   - *Independence:* $R_1 \subseteq I$, $K_U^*$, $K_{W'}^*$ are each independent; no arcs $R_1 \to K_U^* \cup K_{W'}^*$ or $K_U^* \to K_{W'}^*$ by deletion; no arcs $U \cup \tilde{A}_2 \to R_1$ by definition of $R_1$; no arcs $\tilde{A}_2 \to U$ by definition of $U$.
   - *2-domination of all $v \in V(D)$:* $R_1 \cup U \cup \tilde{A}_2$ is **1-dominated** by $Q_1^*$. Every $v \in \tilde{A}_1 \setminus U = \tilde{A}_1 \cap N^+_H(\tilde{A}_2)$ has an in-neighbor in $\tilde{A}_2$ (1-dominated), hence is 2-dominated. Every $r \in I \setminus R_1$ has an in-neighbor in $U \cup \tilde{A}_2$ (1-dominated), hence is 2-dominated. Thus $Q_1^*$ is **always** a valid QK of $D$ (even when $S_I \neq \emptyset$).
3. **Construction of $Q_2^{**}$:**
   Set $B_1^{**} := \tilde{A}_1 \setminus K_U^*$, $Y_0^{**} := \tilde{A}_2 \setminus N^+_H(B_1^{**})$, $R_2^{**} := \{r \in I \setminus R_1 : N^-_D(r) \cap (Y_0^{**} \cup B_1^{**}) = \emptyset\}$, $K_{Y_0}^{**} := \mathrm{OK}(D[Y_0^{**} \setminus N^+_D(R_2^{**})])$, $K_{B_1}^{**} := \mathrm{OK}(D[B_1^{**} \setminus (N^+_D(R_2^{**}) \cup N^+_D(K_{Y_0}^{**}))])$, and $Q_2^{**} := R_2^{**} \cup K_{Y_0}^{**} \cup K_{B_1}^{**}$.
   - *Independence:* Same 3-layer argument using $N^-_D(R_2^{**}) \cap (Y_0^{**} \cup B_1^{**}) = \emptyset$ and $N^-_H(Y_0^{**}) \cap B_1^{**} = \emptyset$.
   - *Disjointness $Q_1^* \cap Q_2^{**} = \emptyset$:* $R_2^{**} \subseteq I \setminus R_1$ and $K_{B_1}^{**} \subseteq B_1^{**} = \tilde{A}_1 \setminus K_U^*$. For $y \in Y_0^{**} \subseteq \tilde{A}_2$, we proved $y$ has an in-neighbor in $\tilde{A}_1 = K_U^* \cup B_1^{**}$; since $y \notin N^+_H(B_1^{**})$, $y$ must have an in-neighbor in $K_U^*$, so $Y_0^{**} \subseteq N^+_H(K_U^*)$, which is disjoint from $K_{W'}^*$. Hence $Q_1^* \cap Q_2^{**} = \emptyset$.
   - *2-domination of $V(D) \setminus (K_U^* \cap S_I)$:*
     - $R_2^{**} \cup Y_0^{**} \cup B_1^{**}$ is **1-dominated** by $Q_2^{**}$.
     - $\tilde{A}_2 \setminus Y_0^{**} \subseteq N^+_H(B_1^{**})$ and $I \setminus (R_1 \cup R_2^{**}) \subseteq N^+_D(Y_0^{**} \cup B_1^{**})$ are 2-dominated.
     - Every $r \in R_1$ has an in-neighbor in $D$ (source-free!), which cannot lie in $I$ (independent) or $U \cup \tilde{A}_2$ (def of $R_1$), hence lies in $\tilde{A}_1 \setminus U \subseteq \tilde{A}_1 \setminus K_U^* = B_1^{**}$, so $R_1$ is 2-dominated.
     - Every $u \in K_U^* \setminus S_I$ has an in-neighbor in $H = \tilde{A}_1 \cup \tilde{A}_2$, which cannot lie in $\tilde{A}_2$ ($u \in U$) or $K_U^*$ (independent), hence lies in $\tilde{A}_1 \setminus K_U^* = B_1^{**}$, so $K_U^* \setminus S_I$ is 2-dominated.
     - Every $s \in K_U^* \cap S_I$ has $\emptyset \neq N^-_D(s) \subseteq I \setminus R_1$, so $s$ is 2-dominated by $Q_2^{**}$ iff $N^-_D(s) \cap (R_2^{**} \cup N^+_D(Q_2^{**})) \neq \emptyset$.
4. **Edge Cases:** Digons, sinks, $R_1 = \emptyset$, $U = \emptyset$, $X = A_2$ ($\tilde{A}_2 = \emptyset$), $S_I \cap A_2 \neq \emptyset$ (shifts into $X \subseteq U$), $A_1 = \emptyset$, and $I = \emptyset$ all hold verbatim with no exceptions.

---

## 2. New Unconditional Theorems

### Theorem A (Simultaneous Two-Sided Independent-Set Absorption)
Let $D$ be a finite loopless digraph (arbitrary digons and sinks allowed) with partition $V(D) = A_1 \sqcup A_2 \sqcup I$, where $D[A_1], D[A_2]$ are OKP and $I$ is an independent set. Partition $I = Z_1^{\mathrm{in}} \sqcup Z_1^{\mathrm{out}} \sqcup Z_2^{\mathrm{in}} \sqcup Z_2^{\mathrm{out}} \sqcup I_{\mathrm{rem}}$ such that for each $j \in \{1, 2\}$, $N^-_D(Z_j^{\mathrm{in}}) \cap A_j = \emptyset$ and $N^+_D(Z_j^{\mathrm{out}}) \cap A_j = \emptyset$. Then $A_1^* := A_1 \cup Z_1^{\mathrm{in}} \cup Z_1^{\mathrm{out}}$ and $A_2^* := A_2 \cup Z_2^{\mathrm{in}} \cup Z_2^{\mathrm{out}}$ are both OKP.

**Proof.** Fix $j \in \{1, 2\}$ and any $S \subseteq A_j^*$. Since $Z_j^{\mathrm{in}} \cup Z_j^{\mathrm{out}} \subseteq I$ is independent, set:
- $K_{\mathrm{in}} := S \cap Z_j^{\mathrm{in}}$,
- $K_j := \mathrm{OK}(D[(S \cap A_j) \setminus N^+_D(K_{\mathrm{in}})])$,
- $K_{\mathrm{out}} := (S \cap Z_j^{\mathrm{out}}) \setminus N^+_D(K_j)$.

Then $K := K_{\mathrm{in}} \cup K_j \cup K_{\mathrm{out}}$ is independent (no arcs inside $I$; no arcs $K_{\mathrm{in}} \to K_j$ or $K_j \to K_{\mathrm{out}}$ by deletion; no arcs $K_j \to K_{\mathrm{in}}$ since $N^-_D(Z_j^{\mathrm{in}}) \cap A_j = \emptyset$; no arcs $K_{\mathrm{out}} \to K_j$ since $N^+_D(Z_j^{\mathrm{out}}) \cap A_j = \emptyset$) and 1-dominates all of $S$. $\square$

**Corollaries A.1–A.3:**
- If $D = C_1 \sqcup \dots \sqcup C_5$ is source-free 5-colorable and some $C_i$ has $\min(d^-(r), d^+(r)) \le 1$ for every $r \in C_i$, then for ANY pairing $(A_1, A_2)$ of the other 4 colors, every $r \in C_i$ misses either $N^-(r) \cap A_1$, $N^-(r) \cap A_2$, $N^+(r) \cap A_1$, or $N^+(r) \cap A_2$, so $I_{\mathrm{rem}} = \emptyset$ and $D$ is **2-OKP** (admitting a 2-disjoint-QK $N^+$-cover by Lane 104 Thm 2).
- If $D = C_1 \sqcup C_2 \sqcup C_3 \sqcup C_4 \sqcup \{r\}$ is source-free 4-colorable + 1v with $\min(d^-(r), d^+(r)) \le 2$, then $N^-(r)$ (or $N^+(r)$) hits at most 2 of $\{C_1, C_2, C_3, C_4\}$; pairing those 2 colors into $A_1$ puts $r \in Z_2^{\mathrm{in}}$ (or $Z_2^{\mathrm{out}}$), so $D$ is **2-OKP**.
- In any remaining Case-2 5-colorable obstruction, after absorption every $r \in I_{\mathrm{rem}}$ must have an in-neighbor and out-neighbor in both $A_1$ and $A_2$ ($d^-(r), d^+(r) \ge 2$, and $\ge 3$ to resist all 3 pairings).

### Theorem B (Exact Equivalence of Sink-Bearing 5-Colorable Two Disjoint QKs and 2-Disjoint-QK $N^+$-Cover)
Let $K$ be any finite loopless source-free 5-colorable digraph, and let $K^+$ be obtained by attaching one private sink $s_v$ ($N^-_{K^+}(s_v) = \{v\}$, $d^+_{K^+}(s_v) = 0$) to each $v \in V(K)$. Then $K^+$ is finite, loopless, source-free, and 5-colorable, and:
$$K^+ \text{ admits two disjoint QKs} \iff K \text{ admits a 2-disjoint-QK } N^+\text{-cover } (Q_1, Q_2).$$

**Proof.** Coloring each $s_v$ with any color different from $\mathrm{col}(v)$ preserves 5-colorability.
($\Leftarrow$) Given disjoint QKs $(Q_1, Q_2)$ of $K$ with $N^+_K[Q_1] \cup N^+_K[Q_2] = V(K)$, set $Q_i' := Q_i \cup \{s_v : v \notin N^+_K[Q_i]\}$ ($i = 1, 2$). Each $Q_i'$ is independent (no out-arcs from $s_v$, and $v \notin Q_i$ when $s_v \in Q_i'$), 2-dominates $V(K^+)$, and $Q_1' \cap Q_2' = (Q_1 \cap Q_2) \cup \{s_v : v \notin N^+_K[Q_1] \cup N^+_K[Q_2]\} = \emptyset$.
($\Rightarrow$) Given disjoint QKs $(Q_1', Q_2')$ of $K^+$, set $Q_i := Q_i' \cap V(K)$. Since sinks have no out-arcs, $Q_1, Q_2$ are disjoint QKs of $K$. For every $v \in V(K)$, $s_v$ cannot belong to both $Q_1'$ and $Q_2'$; if $s_v \notin Q_i'$, then 2-domination of $s_v$ by $Q_i'$ forces $v \in N^+_K[Q_i]$. Thus $N^+_K[Q_1] \cup N^+_K[Q_2] = V(K)$. $\square$

---

## 3. Explicit Refutations of Naive Case-2 Lift Routes

1. **Refutation of Fixed-$Q_1^*$ / Route B Repair (`D8`, $n = 8$, 10 arcs, oriented 5-colorable):**
   - Colors: `col = [0, 1, 2, 3, 4, 0, 1, 4]`.
   - Arcs: `(0,1),(0,6),(1,2),(1,7),(2,3),(3,4),(4,0),(5,1),(7,0),(7,5)`.
   - For $(A_1, A_2, I) = (C_0 \cup C_1, C_2 \cup C_3, C_4)$, Theorem 1' gives $Q_1^* = \{2, 4, 5, 6\}$, and exhaustive search confirms **$D_8 - Q_1^*$ contains 0 quasi-kernels of $D_8$** (even though $D_8$ itself admits disjoint QKs).
2. **Refutation of 30-Choice & 120-Choice Fixed-Coloring Theorem 1' (`D24`, $n = 24$, sink-free All-Case-2 5-colorable):**
   - Component $D_{12}$ (`col1 = [0,1,2,3,4,0,4,0,0,2,4,1]`, 26 arcs, sink-free) fails all 24/24 Theorem 1' orientations on `C0`, `C1`, and `C4` (`per_col = [0, 0, 8, 24, 0]`).
   - Disjoint union $D_{24} = D_{12}^{(1)} \sqcup D_{12}^{(2)}$ (colors shifted by $+2 \bmod 5$ on copy 2, failing on `C2`, `C3`, `C1`) achieves **0 / 120** succeeding Theorem 1' choices.
3. **Refutation of Universal Case-1 2-OKP + IS Partitionability:**
   - Let $K$ be any 5-colorable digraph with $\chi_{\mathrm{OKP}}(K) = 3$, and attach a private vertex $s_v$ with $N^-(s_v) = \{v\}$ to every $v \in V(K)$. In any 2-OKP + IS partition $V = A_1 \sqcup A_2 \sqcup I$, $I \cap V(K) \neq \emptyset$; for any $v \in I \cap V(K)$, independence of $I$ forces $s_v \notin I$, making $s_v \in \mathrm{Src}(D - I)$.

---

## 4. Verification & Reproducibility

- `verify_all.py`: exact Python verification of all 4 suites (exit code 0).
- C++17 search sources saved in this directory: `probe_5col_and_routeB.cpp`, `sa_deep_30choice.cpp`, `probe_b1_and_variants.cpp`, `probe_disj_qk_5col.cpp`, `find_smallest_5col_no_disj_qk.cpp`, `sa_5col_np_cover.cpp`, `sa_5col_two_disj_qk.cpp`, `sa_absorption_thm1.cpp`, `extract_witnesses.cpp`.
- Zero tracked repository files were modified.
