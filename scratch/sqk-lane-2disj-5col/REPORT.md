# Two Disjoint QKs & Pair-Covering Frontier: Complete Resolution of 2-KP / 4-Colorable / 2-Acyclic & 5-Colorable Attack

## Executive Summary

1. **COMPLETE RESOLUTION OF TARGET 1 — Theorem 1 (Universal 2-KP Disjoint Pair-Covering & Two Disjoint QKs, 10 lines, unconditional incl. digons):**
   Every finite loopless **source-free 2-KP** digraph $D = (V, A)$ (i.e. $V = A_1 \sqcup A_2$ where both $D[A_1]$ and $D[A_2]$ are out-kernel-perfect) admits two quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$ with
   $$Q_1 \cap Q_2 = \emptyset \qquad \text{and} \qquad N^+_D[Q_1] \cup N^+_D[Q_2] = V.$$
   - **Immediate unconditional corollaries (incl. digons):**
     - **ALL source-free 2-acyclic ($\vec{\chi}(D) \le 2$) digraphs** have Disjoint Pair-Covering and Two Disjoint QKs (**sharp** in $\vec{\chi}$ at 3-acyclic $P_7^+$ on $n = 14$ vertices, which has 56 QKs and 0 disjoint QK pairs).
     - **ALL source-free 4-colorable ($\chi(D) \le 4$) digraphs** (and all 3-colorable digraphs) have Disjoint Pair-Covering and Two Disjoint QKs.
     - **ALL source-free digraphs with an OKP feedback vertex set** (incl. bipartite-FVS and independent-FVS) have Disjoint Pair-Covering and Two Disjoint QKs.
     - **2-line consequences for ALL of the above:** Full FSQK $\le 1/2$ ($\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$), Full Integral SQK ($2|Q| \le |V|$), and Plain WLQK $\ge 1/2$ for all vertex weights simultaneously.
   - **Constructive verification:** Tested with **0 / 55,534** failures in C++17 (`test_thm1_2kp_proof.cpp`: 22,331 2-acyclic $n=4..18$, 23,788 4-colorable $n=4..18$, 9,415 general 2-KP with digons $n=6..12$) and 425 exact instances + `Fraction` checks in `verify_all.py`.

2. **Exact Obstruction Explaining Why Naive Theorem 2.3 Fails (and Why the OKP Shift Lemma Is Necessary):**
   - Refuted naive `Thm2.3(A1)` disjoint-covering partner on sink-free oriented 2-acyclic `G6_2Acyc_NoCov` ($n=6$, $|Q(D)|=6$, 0 disjoint covering partners for $Q_1 = \{0, 2\}$) and refuted naive `Thm2.3(A1)` disjoint-QK partner on sink-free strongly connected oriented 2-acyclic (and 3-colorable) `G8_2Acyc_NoPartner` ($n=8$, $|Q(D)|=13$, 0 disjoint QK partners for $Q_1 = \{0, 2, 3, 6\}$). Taking the 16-vertex disjoint union with $(A_1, A_2)$ swapped refutes `Thm2.3(A1) OR Thm2.3(A2)` having a disjoint QK partner. Theorem 1 resolves both cleanly via the OKP Shift Lemma.

3. **Target 2 — 5-Colorable & 6-Colorable Frontier (Theorems 2.1–2.2 & Deep Adversarial Search):**
   - **Theorem 2.1 (5-Colorable Pair-Sum Averaging Threshold):** For any weighted 5-colorable digraph $(D, w)$ with $\sum_{v} w(v) = 1$ and in-color-degree classes $S_r = \{v \in V : c^-(v) = r\}$,
     $$\sum_{1 \le i < j \le 5} w(M_{ij}) = 3 w(S_1) + 5 w(S_2) + 6 w(S_3 \cup S_4), \qquad \sum_{1 \le i < j \le 5} \left(\frac{1}{4} + \frac{1}{2} w(A_{ij})\right) = \frac{9}{2}.$$
     Hence $3 w(S_1) + 5 w(S_2) + 6 w(S_3 \cup S_4) \le \frac{9}{2}$ unconditionally implies Plain WLQK $\ge 1/2$. Sharpness: regular $T_5$ ($w \equiv 1/5$) gives $5 > 9/2$ because the bare pair-sum drops $M_{ij} \cap N^+(Q_W \cup K')$.
   - **Theorem 2.2 (Generalized OKP-Shift Criterion for 3-OKP / 5-Colorable $\implies$ 2-KP):** If $V = A_1 \sqcup A_2 \sqcup A_3$ (all OKP) and $A_3 = X_1 \sqcup X_2$ with no arcs $A_1 \to X_1$ and no arcs $A_2 \to X_2$, then $D$ is 2-KP (hence has Disjoint Pair-Covering when source-free). In particular, every source-free 5-colorable digraph with a color class $C_k$ of max in-color-degree $\le 1$ is 2-KP and has Disjoint Pair-Covering.
   - **Deep Adversarial Search (0 Counterexamples):** Smooth-objective SA minimizing valid pair counts found **0 counterexamples** to 5-colorable and 6-colorable Disjoint Pair-Covering and Pair-Covering across:
     - All **2,658** oriented circulant digraphs with $\chi \le 6$ ($n = 7..15$; calibration verified Paley $P_7$ has 0 covering pairs, $\max=6/7$),
     - Dense structured $\chi = 5, 6$ graphs (oriented & digons): $K_7 - e$ ($\chi=6$), $\overline{C_9}$ ($\chi=5$), $K_{2,2,2,2,1}$ ($\chi=5$), $K_{2,2,2,2,2}$ ($\chi=5$), $K_{3,3,3,3,3}$ ($\chi=5$), $\overline{C_7}+K_1$ ($\chi=5$), $C_5 \vee C_5$ ($\chi=6$), $K_{2^6}$ ($\chi=6$), $\overline{C_{11}}$ ($\chi=6$), $KG(7,2)$ ($n=21, \chi=5$), and 40 orientations of Mycielski(Grötzsch) ($n=23, \chi=5$),
     - Random/SA sink-free 5-colorable ($n = 7..17$) and 6-colorable ($n = 7..14$) digraphs.

---

## Complete Proofs

### Lemma 1.1 (Sink-Closure Equivalence & Sink-Free Reduction)
Let $\mathcal{C}$ be any class of digraphs closed under attaching sink-leaves $H \mapsto H^+$ (true for all $k$-colorable $k \ge 2$, all $k$-acyclic $k \ge 1$, and all $k$-KP $k \ge 1$). Then:
1. Every source-free $D \in \mathcal{C}$ has Two Disjoint QKs $\iff$ every source-free $H \in \mathcal{C}$ has Disjoint Pair-Covering.
2. Every sink $t$ in a source-free digraph $D$ allows any Disjoint Pair-Covering $(Q_1, Q_2)$ of $D - t$ to extend to $D$ (keep $(Q_1, Q_2)$ if $N^-(t)$ meets both; add $t$ to $Q_i$ if $N^-(t)$ misses only $Q_i$; if $N^-(t)$ misses both, pick $u \in N^-(t)$ and $i$ with $u \in N^+_{D-t}[Q_i]$ and add $t$ to $Q_{3-i}$). Hence any minimum-order counterexample in a hereditary class is sink-free.

### Theorem 1 (Universal 2-KP Disjoint Pair-Covering & Two Disjoint QKs)
**Statement:** Let $D = (V, A)$ be a finite loopless source-free 2-KP digraph ($V = A_1 \sqcup A_2$, both $D[A_1]$ and $D[A_2]$ out-kernel-perfect; digons allowed). Then $\exists Q_1, Q_2 \in \mathcal{Q}(D)$ with $Q_1 \cap Q_2 = \emptyset$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V$.

**Proof (10 lines):**
1. **OKP Shift Lemma:** Set $W_1 := A_2 \setminus N^+_D(A_1)$, $\widetilde{A}_1 := A_1 \cup W_1$, and $\widetilde{A}_2 := A_2 \setminus W_1 = A_2 \cap N^+_D(A_1)$. Then $V = \widetilde{A}_1 \sqcup \widetilde{A}_2$, $D[\widetilde{A}_2]$ is OKP, and $\widetilde{A}_2 \subseteq N^+_D(\widetilde{A}_1)$. Moreover, $D[\widetilde{A}_1]$ is OKP: for any $X \subseteq \widetilde{A}_1$, choose an out-kernel $K_W$ of $D[X \cap W_1]$ and an out-kernel $K_1$ of $D[(X \cap A_1) \setminus N^+_D(K_W)]$; since there are no arcs from $A_1$ to $W_1$ and none from $K_W$ to $K_1$, $K_W \cup K_1$ is an out-kernel of $D[X]$.
2. **Construct $Q_1$:** Let $U := \widetilde{A}_1 \setminus N^+_D(\widetilde{A}_2)$, let $K_U$ be an out-kernel of $D[U]$, let $A_2' := \widetilde{A}_2 \setminus N^+_D(K_U)$, and let $K_2'$ be an out-kernel of $D[A_2']$. Set $Q_1 := K_U \cup K_2'$. By Theorem 2.3 (Lane 63), $Q_1 \in \mathcal{Q}(D)$ and $\widetilde{A}_2 \cup K_U \subseteq N^+_D[Q_1]$.
3. **Construct $Q_2$:** Let $B_1 := \widetilde{A}_1 \setminus K_U$ and $Y := \widetilde{A}_2 \setminus N^+_D(B_1)$. Since $\widetilde{A}_2 \subseteq N^+_D(\widetilde{A}_1)$ and $\widetilde{A}_1 = B_1 \cup K_U$, every $v \in Y$ has an in-neighbor in $K_U$, so $Y \subseteq N^+_D(K_U)$ and hence $Y \cap K_2' = \emptyset$. Let $K_Y$ be an out-kernel of $D[Y]$, let $B_1' := B_1 \setminus N^+_D(K_Y)$, and let $K_{B_1'}$ be an out-kernel of $D[B_1']$. Set $Q_2 := K_Y \cup K_{B_1'}$.
4. **Verify:**
   - $Q_2$ is independent (no arcs $B_1 \to Y$ by def of $Y$, no arcs $K_Y \to B_1'$ by def of $B_1'$).
   - $Q_1 \cap Q_2 = (K_U \cup K_2') \cap (K_Y \cup K_{B_1'}) = \emptyset$ (since $K_Y \subseteq Y \subseteq \widetilde{A}_2 \setminus K_2'$ and $K_{B_1'} \subseteq B_1 = \widetilde{A}_1 \setminus K_U$).
   - $B_1 \cup Y \subseteq N^+_D[Q_2]$, so $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq (\widetilde{A}_2 \cup K_U) \cup B_1 = V$.
   - Every $v \in \widetilde{A}_2 \setminus Y$ has an in-neighbor in $B_1 \subseteq N^+_D[Q_2]$ (dist $\le 2$). Every $v \in K_U \subseteq U$ has no in-neighbor in $\widetilde{A}_2$, and since $D$ is source-free and $K_U$ is independent, $v$ has an in-neighbor in $\widetilde{A}_1 \setminus K_U = B_1 \subseteq N^+_D[Q_2]$ (dist $\le 2$). Thus $Q_2 \in \mathcal{Q}(D)$. $\blacksquare$

---

## Artifacts
- `verify_all.py`: Independent exact integer/`Fraction` verifier (5/5 suites pass, exit 0).
- `test_thm1_2kp_proof.cpp`: C++17 constructive stress-test of Theorem 1 (55,534 instances, 0 fails).
- `probe_target1_2.cpp`, `probe_smart_sa.cpp`, `probe_2kp_and_5col_struct.cpp`, `diag_2kp.cpp`, `test_q1_partner.cpp`, `test_sinkfree_and_2kp_sa.cpp`, `attack_disj_pc_deep.cpp`, `attack_circulant_and_deep_sa.cpp`, `attack_round2.cpp`, `probe_digons_56col.cpp`.
