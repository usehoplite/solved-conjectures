# SQK Lane: Exploiting Universal OKP 1-Cover QK (Theorem 2.3) on 5-Colorable & 3-Acyclic Digraphs

All theorems and counterexamples below are verified with exact integer/`Fraction` arithmetic in `scratch/sqk-lane-5col-3acyclic/verify_all.py` (all 5 suites pass, exit 0).

---

## 1. New Unconditional Theorems (All incl. Digons & Sources unless noted)

### Theorem 1.1 — Inductive OKP Reduction & Singleton Forced-Domination for Plain WLQK >= 1/2
Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs, and let $(D, w)$ ($w \in \Delta(V)$) be a minimum-order counterexample in $\mathcal{C}$ to Plain WLQK $\ge 1/2$. Then for **every** nonempty out-kernel-perfect (OKP) subset $A \subseteq V(D)$, setting $M(A) = N^+_D(A) \setminus A$ and $W(A) = V(D) \setminus N^+_D[A]$:
1. $W(A) \ne \emptyset$ and $w(M(A)) > w(A)$.
2. For every $Q_W \in \mathcal{Q}(D[W(A)])$ with $w(N^+_{D[W(A)]}[Q_W]) \ge \frac{1}{2} w(W(A))$ and every out-kernel $K'$ of $D[A \setminus N^+_D(Q_W)]$,
   $$w\bigl(M(A) \setminus N^+_D(Q_W \cup K')\bigr) > w(A) + w\bigl(M(A) \cap N^+_D(Q_W \cup K')\bigr).$$
3. **Corollary 1.1A (Singleton Forced-Domination):** For every $v \in V(D)$, $W(v) = V \setminus N^+_D[v] \ne \emptyset$, every $\ge \frac{1}{2}$-WLQK $Q_W$ of $D[W(v)]$ must 1-dominate $v$ ($v \in N^+_D(Q_W)$), and in particular $v$ has at least one unmatched (non-digon) in-neighbor in $D$ (so $D$ is source-free and has no dominating vertex).

*Proof (5 lines).* Since $|W(A)| < |V(D)|$ and $\mathcal{C}$ is hereditary, induction gives $Q_W \in \mathcal{Q}(D[W(A)])$ with $w(N^+_{D[W(A)]}[Q_W]) \ge \frac{1}{2} w(W(A))$. By Lane 63 Theorem 2.3, $Q = Q_W \cup K' \in \mathcal{Q}(D)$ satisfies $N^+_D[Q] \supseteq A \sqcup (M(A) \cap N^+_D(Q)) \sqcup N^+_{D[W(A)]}[Q_W]$. Using $w(W(A)) = 1 - w(A) - w(M(A))$,
$$w(N^+_D[Q]) \ge w(A) + w(M(A) \cap N^+_D(Q)) + \frac{1}{2} w(W(A)) = \frac{1}{2} + \frac{1}{2}\Bigl(w(A) + w(M(A) \cap N^+_D(Q)) - w\bigl(M(A) \setminus N^+_D(Q)\bigr)\Bigr).$$
Since $w(N^+_D[Q]) < 1/2$, (2) and (1) follow immediately. For $A = \{v\}$, if $v \notin N^+_D(Q_W)$ then $K' = \{v\}$, so $M(v) \subseteq N^+_D(Q)$ and $M(v) \setminus N^+_D(Q) = \emptyset$, forcing $w(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2} w(N^+_D[v]) \ge \frac{1}{2}$, contradiction. $\square$

### Theorem 1.2 — 3-OKP / 3-Acyclic / 5- & 6-Colorable Exact Out-Boundary WLQK >= 1/2 Thresholds
1. **3-OKP Threshold (all 3-acyclic, 5-colorable, and 6-colorable digraphs):** If $V(D) = A_1 \sqcup A_2 \sqcup A_3$ with each $D[A_i]$ OKP and there exists $i$ with $w(N^+_D(A_i) \setminus A_i) \le w(A_i)$, then $D$ satisfies Plain WLQK $\ge 1/2$ (since $D[W(A_i)]$ is 2-OKP, hence satisfies Plain WLQK $\ge 1/2$ unconditionally by Lane 63 Theorem 2.3).
2. **5-Colorable Sharpened Threshold:** If $V(D) = C_1 \sqcup \dots \sqcup C_5$ and there exists a pair $(i, j)$ ($A_{ij} = C_i \cup C_j$, $M_{ij} = N^+_D(A_{ij}) \setminus A_{ij}$) with
   $$w(M_{ij}) \le \frac{1}{4} + \frac{1}{2} w(A_{ij}),$$
   then $D$ satisfies Plain WLQK $\ge 1/2$ (since $D[W_{ij}]$ is 3-colorable, hence satisfies Plain WLQK $\ge 2/3$ by Theorem 1.3, yielding $w(N^+_D[Q]) \ge w(A_{ij}) + \frac{2}{3} w(W_{ij}) = \frac{2}{3} + \frac{1}{3} w(A_{ij}) - \frac{2}{3} w(M_{ij}) \ge \frac{1}{2}$).
3. **OKP-Remainder => Pair-Covering => Plain WLQK >= 1/2:** If $D$ has a QK $Q_1$ whose remainder $R = V(D) \setminus N^+_D[Q_1]$ is OKP, Theorem 2.3 applied to $A = R$ yields $Q_2 \in \mathcal{Q}(D)$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$, immediately implying Plain WLQK $\ge 1/2$ for all $w \in \Delta(V)$ simultaneously.

### Theorem 1.3 — Unconditional Quantitative Plain WLQK Bounds (k-OKP & k-Colorable)
By applying Lane 63 Theorem 2.3 to the heaviest OKP class (or heaviest bipartite pair $C_i \cup C_j$):
- Every $k$-OKP digraph ($k \ge 1$, incl. every $k$-acyclic digraph) satisfies $\mathrm{WLQK}(D) \ge 1/k$ (for 3-acyclic: $\ge 1/3$).
- Every $k$-colorable digraph ($k \ge 2$) satisfies $\mathrm{WLQK}(D) \ge 2/k$ (for 3-colorable: $\ge 2/3$, sharp at $C_3$; for 4-colorable: $\ge 1/2$, sharp at $C_4$; for 5-colorable: $\ge 2/5$).

### Theorem 1.4 — Semicomplete n <= 6 Disjoint Pair-Covering (T^+ Two Disjoint QKs), Sharp at 3-Acyclic P_7^+
Every finite loopless source-free semicomplete digraph $T$ on $n \le 6$ vertices (incl. digons) has two distinct kings $u, x$ with $N^+_T[u] \cup N^+_T[x] = V(T)$ — equivalently, the sink-leaf extension $T^+$ has Two Disjoint QKs.

*Proof (6 lines).* Let $u$ maximize $d^+_T(u)$. Then $u$ is a king and $d^+_T(u) \ge \lceil (n-1)/2 \rceil$, so $R = V(T) \setminus N^+_T[u]$ has $|R| \le \lfloor (n-1)/2 \rfloor \le 2$. If $R = \emptyset$, Lane 49 Lemma 3.1 gives a second king $x \ne u$. If $R = \{x\}$, then $x \to u$ (semicomplete), so $x$ reaches $V(T)$ in $\le 2$ steps via $u$ and $N^+_T[u] \cup N^+_T[x] = V(T)$. If $R = \{x, y\}$ with $x \to y$, then $x \to u$ and $x \to y$, so $x$ is a king with $N^+_T[u] \cup N^+_T[x] = V(T)$. $\square$

**Sharpness ($n = 7$, 3-acyclic):** The Paley tournament $P_7$ has no two kings covering $V(P_7)$, and its 14-vertex sink-leaf extension $P_7^+$ (Gutin–Koh–Tay–Yeo 2004) is **oriented, source-free, and 3-acyclic** ($\vec{\chi}(P_7^+) = 3$ via $\{0,1,2\} \sqcup \{3,4,5\} \sqcup \{6, y_0, \dots, y_6\}$) with **0 disjoint QK pairs** (56 total QKs).

---

## 2. Sharp Refutations of Candidate Proof Routes

| # | Refuted Candidate | Exact Witness | Exact Value / Failure |
|---|---|---|---|
| **2.1** | 5-col Optimal-Thm-2.3 Family $\mathcal{F}_{2.3}$ for Full FSQK $\le 1/2$ & IS-FSQK $\le 1/2$ | `G12_Opt23_FSQK` ($n=12$, 5-col oriented sf) | $\|\mathcal{F}_{2.3}\| = 6$ (**0 disjoint pairs** vs 90 in $\mathcal{Q}(D)$); on IS-QK $Q_0 = \{0,6,8\}$, $\min_{Q \in \mathcal{F}_{2.3}} w(Q \cap Q_0) = \mathbf{2/3 > 1/2}$ |
| **2.2** | 5-col Optimal-Thm-2.3 Family $\mathcal{F}_{2.3}$ for Plain WLQK $\ge 1/2$ | `G15_Opt23_WLQK` ($n=15$, ori) & `G20_Opt23_WLQK_SF` ($n=20$, ori sf) | $\|\mathcal{F}_{2.3}\| = 10$; $\max_{Q \in \mathcal{F}_{2.3}} w(N^+[Q]) = \mathbf{2/5 < 1/2}$ (while ALL-QK achieves $1$) |
| **2.3** | 3-OKP Theorem 2.3 Family for 3-Acyclic Plain WLQK $\ge 1/2$ | `G7_3Acyc_Thm23` ($n=7$, 3-acyclic ori sf) | On $C_3$ $\{0,1,5\}$, $\max_{Q \in \mathcal{F}_{3\text{-OKP}}} w(N^+[Q]) = \mathbf{1/3 < 1/2}$ (while ALL-QK achieves $1$) |
| **2.4** | 5-Colorable Max-OKP-Weight $\ge 1/2$ | $K_{3,3,3,3,3}$ orientation ($n=15$, 5-col ori sf) | Exact max $C_3$-free (hence $\ge$ max OKP) subset size is $\mathbf{7}$ ($\mathbf{7/15 < 1/2}$; $K_{5^5}$ hits $10/25 = 2/5$) |
| **2.5a** | 3-Acyclic Two Disjoint QKs & Pair-Covering | $P_7^+$ ($n=14$, 3-acyclic ori sf) & $P_7$ ($n=7$) | **0 disjoint QK pairs** in $P_7^+$ (56 QKs); **0 pair-covering pairs** in $P_7$ |
| **2.5b** | 3-Colorable Arbitrary-Minimal-QK Disjointness | `G8_3Col_MinQK` ($n=8$, 3-col ori sf) | Contains a **minimal QK** with **0 disjoint QKs** in $\mathcal{Q}(D)$ (while $\mathcal{Q}(D)$ has 6 other disjoint pairs) |

---

## 3. Surviving Open Frontiers (0 Counterexamples Across All Probes)

- **5-Colorable Two Disjoint QKs** & **5-/6-Colorable $H^+$ Disjoint Pair-Covering** ($\exists$ disjoint $Q_1, Q_2 \in \mathcal{Q}(H)$ with $N^+[Q_1] \cup N^+[Q_2] = V(H)$): **0 counterexamples** across balanced/unbalanced SA ($n \le 16$, $|V(H^+)| \le 28$, oriented & digons), 40 source-free orientations of $KG(7, 2)$ ($|V(H^+)| = 42$, `min_good_hplus = 3,888`), and 40 source-free orientations of Mycielski(Grötzsch) ($n = 23$, triangle-free, $|V(H^+)| = 46$).
- **2-Acyclic ($\vec{\chi} \le 2$) Two Disjoint QKs & $H^+$**: **0 counterexamples** across SA up to $|V(H)| = 12$ ($|V(H^+)| = 24$, oriented & digons).
- **5-Colorable Pair-Covering** (incl. sources), **5-Colorable Plain WLQK $\ge 1/2$**, and **3-Acyclic Plain WLQK $\ge 1/2$**: **0 counterexamples** across all random and SA tests (SA min WLQK $\ge 0.6000$).
