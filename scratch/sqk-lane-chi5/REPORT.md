# Lane Report: Weighted LQK for 5-Colorable Digraphs ($\chi(G(D)) \le 5$)

## Executive Summary

We investigated Weighted LQK (and SQK) for 5-colorable digraphs ($\chi(G(D)) \le 5$) via the 30-QK family $\mathcal{Q}_{30}(D; I_1,\dots,I_5)$, its single-color-class enrichment $\mathcal{Q}_{\mathrm{single}}$, maximal-KP extensions of color-class pairs, and KP-Exp$_0$ feasibility. **Full Weighted LQK for $\chi(G(D)) \le 5$ remains open**, and we establish two sharp, exact-certified obstructions that cleanly separate fixed-coloring approaches from full $\mathcal{Q}_{\mathrm{maxKP}}$ / off-coloring approaches:

1. **Exact Refutation of All Fixed-Coloring Pair/Singleton/MaxKP-Pair Lifts ($D_{15}^{\mathrm{SC}}$, $D_{20}^{\mathrm{SC}}$, and $D_{4k}^{\mathrm{SC}}$ for all $k \ge 5$):**
   - We construct an explicit **15-vertex** strongly connected, oriented, **uniquely 5-colorable** digraph $D_{15}^{\mathrm{SC}}$ (and a **20-vertex** strengthening $D_{20}^{\mathrm{SC}}$) on which:
     - Every color class $I_a$ is inclusion-maximal independent (**0 valid 1-shifts**),
     - Every pair $I_a \cup I_b$ is inclusion-maximal bipartite,
     - The 5-coloring is **unique up to color permutation** (immune to all Kempe swaps and all 5-recolorings),
     - On $D_{15}^{\mathrm{SC}}$: **all** pair-lifts $S = I_a \cup I_b$ (using *all* QKs of $H = D - N^+[S]$ and *all* 1-kernels of $S'$) achieve exact minimax value **$2/5 < 1/2$**, and **all** singleton-lifts $S = I_a$ (using *all* QKs of the 4-colorable $H$) achieve **$1/5 < 1/2$** (strictly positive weights give $23/50 < 1/2$).
     - On $D_{20}^{\mathrm{SC}}$: **even adding all inclusion-maximal KP extensions $M \supseteq I_a \cup I_b$** (and all their 1-kernels $K(M)$) still yields exact primal/dual LP minimax value **$2/5 < 1/2$** (strictly positive weights give $89/200 < 1/2$).
     - The construction generalizes identically to a $4k$-vertex strongly connected, uniquely $k$-colorable oriented digraph $D_{4k}^{\mathrm{SC}}$ for every $k \ge 5$ (exact-verified for $k = 5, 6, 7$), driving all fixed-$k$-coloring pair/singleton/maxKP-pair lifts to exact value **$2/k \to 0$**.
   - **What closes the gap on $D_{20}^{\mathrm{SC}}$:** Independent sets / KP sets *outside* the 5-coloring. Lifting $Q_H = \{y_0\}$ to the independent set $S = \{h_0, \dots, h_4\}$ (which touches all 5 color classes) yields the 2-vertex QK $Q = \{h_0, y_0\}$ covering weight **$1$**.

2. **Exact Certification of 5-Colorable KP-Exp$_0$ Feasibility ($K_{2,2,2,2,1}^*$, $n = 9$):**
   - Pure KP-Subset Coverage ($\max_{M \text{ KP}} f(M) \ge 1/2$, which gives a 2-line proof of Weighted LQK for $\chi \le 4$) **fails** for $\chi \le 5$.
   - We exhibit an explicit **9-vertex** complete 5-partite oriented digraph $K_{2,2,2,2,1}^*$ with **zero 5-vertex KP subsets**, certifying KP-Exp$_0$ under **uniform** weights $f = 1/9$ with exact $\max_{M \text{ KP}} f(M) = 4/9 < 1/2$.
   - Combined with Lane 5's uniqueness of $\mathrm{Paley}_7$ ($\chi = 7$) at $n = 7$, no 5-colorable digraph on $n \le 7$ satisfies KP-Exp$_0$; SA on $n = 8$ ($K_{2,2,2,1,1}$) hit a floor of $1/2$. Asymptotically, random orientations of $K_{m,m,m,m,m}$ drive $\max_{M \text{ KP}} |M|/(5m) \to 2/5$.
   - **What closes the gap on $K_{2,2,2,2,1}^*$ and $K_{2,2,2,2,2}^*$:** Full $\mathcal{Q}_{\mathrm{maxKP}}(D)$ (1-kernels of all maximal KP sets, including boundary coverage $N^+(K(M)) \setminus M$) achieves exact value **$3/4$** on $K_{2,2,2,2,2}^*$, and survived all SA stress tests on $n = 8, 9, 10$ oriented 5-colorable digraphs (minimum observed $3/5$).

---

## 1. Benchmark of $\mathcal{Q}_{30}$ and Enriched Families (`test_chi5.cpp`)

| Benchmark Class | $\min \mathrm{val}(\mathcal{Q}_{30})$ | $\min \mathrm{val}(\mathcal{Q}_{30} + \mathcal{Q}_{\mathrm{single}})$ | Notes |
| --- | --- | --- | --- |
| All 1,024 labeled $T_5$ | $3/5$ (`0.600000`) | $3/5$ (`0.600000`) | Pure boundary $\min(f(S) + \frac{2}{3} f(H)) = 28/55 > 1/2$ |
| Random oriented $n = 6..12$ (2,100 trials) | $3/5$ (`0.600000`) | $5/8$ (`0.625000`) | 0 failures |
| Random 2-cycles $n = 6..12$ (2,100 trials) | $2/3$ (`0.666667`) | $2/3$ (`0.666667`) | 0 failures |
| Complete 5-partite $n = 10, 15$ (400 trials) | $5/8$ (`0.625000`) | $5/8$ (`0.625000`) | 0 failures |
| $M(K_4)$ ($n=9$, 200 orients) | $3/5$ (`0.600000`) | $3/5$ (`0.600000`) | 0 failures |
| $M(\text{Grötzsch})$ ($n=23$, 100 orients) | $3/5$ (`0.600000`) | $2/3$ (`0.666667`) | 0 failures |
| $KG(7,2)$ ($n=21$, 100 orients) | $5/7$ (`0.714286`) | $3/4$ (`0.750000`) | 0 failures |
| SA oriented $n = 8, 10, 12, 15$ | $1/2$ at $n=12$ | $5/9$ at $n=10$ | Random SA stalled at $1/2$; structured trap breaks to $2/5$ |

Random and SA screens did not dip below $1/2$ because breaking $\mathcal{Q}_{30}$ requires a sparse, structured 3-layer trap ($z \to y \to h$) where external $z$-vertices survive into $Q_H$ and strip the dominating $y$-vertices out of $S' = S \setminus N^+(Q_H)$.

---

## 2. Theorem 1: Universal Refutation of Fixed-$k$-Coloring Lifts ($D_{4k}^{\mathrm{SC}}$, $k \ge 5$)

### Construction of $D_{4k}^{\mathrm{SC}}$ ($n = 4k$, $k \ge 5$)
Partition $V = I_0 \sqcup \dots \sqcup I_{k-1}$ where each color class $I_c = \{h_c, y_c, z_c, u_c\}$ has 4 vertices. Add only the following oriented arcs (between distinct colors, zero 2-cycles):
1. $y_a \to h_b$, $h_a \to u_b$, $u_a \to y_b$, and $z_a \to y_b$ for all $a \ne b$;
2. Any tournament $T_k$ on $\{y_0, \dots, y_{k-1}\}$ (e.g., regular $T_5$ for $k = 5$, or transitive $y_a \to y_b$ for $a < b$);
3. The directed $k$-cycle $z_a \to z_{(a+1)\bmod k}$ and the arcs $h_a \to z_{(a+1)\bmod k}$ for all $a \in \mathbb{Z}_k$.

### Proof of Properties (verified with exact `Fraction` arithmetic in `verify_all.py` for $k = 5, 6, 7$)
1. **Strongly connected & oriented:** Every arc goes between distinct colors with no opposite arc; $h_a \to u_b \to y_c \to h_d$ and $h_a \to z_{a+1} \to y_c$ yield full strong connectivity.
2. **Uniquely $k$-colorable ($\chi = k$):** $\{y_0, \dots, y_{k-1}\}$ is a $K_k$, forcing $k$ distinct colors on $y_0, \dots, y_{k-1}$. Every $h_c, z_c, u_c$ is adjacent to all $k - 1$ vertices $y_a$ ($a \ne c$), forcing $\mathrm{color}(h_c) = \mathrm{color}(z_c) = \mathrm{color}(u_c) = \mathrm{color}(y_c)$. Hence $D_{4k}^{\mathrm{SC}}$ has 0 valid 1-shifts and admits no nontrivial Kempe swap or $k$-recoloring.
3. **All external $h_c, y_c, u_c$ are blocked from maximal-KP extensions of $I_a \cup I_b$:** For any pair $\{a, b\}$ and any $c \notin \{a, b\}$, the triples $(h_c, u_a, y_b)$, $(y_c, h_a, u_b)$, and $(u_c, y_a, h_b)$ are oriented directed 3-cycles, so no KP superset $M \supseteq I_a \cup I_b$ can contain any external $h_c, y_c$, or $u_c$.
4. **Exact value $2/k$ under $f(h_c) = 1/k$ (and $0$ elsewhere):**
   - For any pair $S = I_a \cup I_b$, $N^+_D(S)$ contains all external $h_c, y_c, u_c$ plus $z_{(a+1)\bmod k}$ and $z_{(b+1)\bmod k}$, leaving $H = D - N^+_D[S] \subseteq \{z_c : c \notin \{a, b\}\}$ nonempty (since $k \ge 5$, $|H| \ge k - 4 \ge 1$). Every QK $Q_H$ of $H$ is nonempty and contains some $z_c$, which beats both $y_a$ and $y_b$. Thus $S' = S \setminus N^+_D(Q_H)$ contains neither $y_a$ nor $y_b$, and every 1-kernel $K_S$ of $D[S']$ contains $\{h_a, h_b\}$ (whose only out-neighbors are $u$- and $z$-vertices of weight 0) and no $y$-vertices. Hence $f(N^+_D[Q_H \cup K_S]) = 2/k$.
   - The same holds for every maximal-KP extension $M \supseteq I_a \cup I_b$: $M \subseteq (I_a \cup I_b) \cup \{z_c : c \notin \{a,b\}\}$, and on $D_{20}^{\mathrm{SC}}$ exhaustive verification over all subsets of external $z_c$'s confirms all 10 maximal-KP extensions yield exact weight $2/5$.
   - For any singleton $S = I_a$, $H = \{z_c : c \notin \{a, a+1\}\}$ has $|H| = k - 2 \ge 3$, every QK $Q_H$ kills $y_a$, and every lifted QK covers only $\{h_a\}$ of weight $1/k$.
   - With strictly positive weights $f_\varepsilon(h_c) = \frac{1}{k} - 3\varepsilon$, $f_\varepsilon(y_c) = f_\varepsilon(z_c) = f_\varepsilon(u_c) = \varepsilon$, for $k = 5$ and $\varepsilon = 1/200$ the maximum coverage is $89/200 < 1/2$.
5. **Gap closure:** Taking the independent set $S = \{h_0, \dots, h_{k-1}\}$ (outside the $k$-coloring) gives $H = D - N^+_D[S] = \{y_0, \dots, y_{k-1}\}$, and lifting $Q_H = \{y_0\}$ yields $Q = \{h_0, y_0\} \in \mathcal{Q}(D_{4k}^{\mathrm{SC}})$ with $f(N^+_D[Q]) = 1$.

*(Note: omitting the $u$-layer yields the 15-vertex $D_{15}^{\mathrm{SC}}$, which already refutes all pair-lifts and singleton-lifts at exact value $2/5$, while maximal-KP extensions of pairs jump to $19/25$ on $D_{15}^{\mathrm{SC}}$.)*

---

## 3. Theorem 2: 5-Colorable KP-Exp$_0$ Feasibility ($K_{2,2,2,2,1}^*$, $n = 9$)

On $n = 9$ vertices with 5-coloring $\mathrm{color}(v) = (v + 1) \bmod 5$ (part sizes $2, 2, 2, 2, 1$), the complete 5-partite oriented digraph $K_{2,2,2,2,1}^*$ (obtained by deleting vertex $0$ from the SA-discovered $K_{2,2,2,2,2}^*$) has **0 five-vertex KP subsets** (exhaustively verified over all $\binom{9}{5} = 126$ subsets in `verify_all.py`). Hence under uniform weights $f = 1/9$:
$$\max_{M \text{ KP}} f(M) = \frac{4}{9} < \frac{1}{2}.$$
Thus no proof of Weighted LQK for $\chi \le 5$ can rely solely on finding a kernel-perfect subset of weight $\ge 1/2$.

---

## 4. Implications for Proving Weighted LQK for $\chi(G) \le 5$

Our two obstructions bracket the remaining proof space for $\chi(G) \le 5$:
- **Fixed-coloring lifting fails** ($2/5$ on $D_{20}^{\mathrm{SC}}$) because zero-weight gadgets can lock the unique 5-coloring while hiding a large independent set on the support of $f$.
- **Pure KP-subset weight fails** ($4/9$ on $K_{2,2,2,2,1}^*$, $\to 2/5$ on $K_{m,m,m,m,m}$) because dense 5-partite orientations destroy all large KP subsets.
- **Surviving candidate for $\chi(G) \le 5$:** Full $\mathcal{Q}_{\mathrm{maxKP}}(D)$ (1-kernels of *all* maximal KP sets, not restricted to extending color-class pairs) achieved $1$ on $D_{20}^{\mathrm{SC}}$, $3/4$ on $K_{2,2,2,2,2}^*$, and $\ge 3/5$ across all SA runs on $n = 8, 9, 10$ oriented 5-colorable digraphs. Determining whether $\mathrm{val}(\mathcal{Q}_{\mathrm{maxKP}}(D)) \ge 1/2$ holds for all $\chi(G) \le 5$ (despite failing on the $\chi = 36$ tournament $T_{36}$) — or whether a weight-support-aware recoloring/peeling argument works — is the natural next step.

---

## 5. Reproducible Artifacts in `scratch/sqk-lane-chi5/`
- `test_chi5.cpp`: C++ minimax LP benchmark & SA for $\mathcal{Q}_{30}$ and $\mathcal{Q}_{30} + \mathcal{Q}_{\mathrm{single}}$ across $T_5$, random $n \le 12$, complete 5-partite, $M(K_4)$, $M(\text{Grötzsch})$, and $KG(7,2)$.
- `probe_kp_exp_chi5.cpp`: C++ search discovering 5-colorable KP-Exp$_0$ digraphs $K_{2,2,2,2,2}^*$ and $K_{2,2,2,2,1}^*$.
- `check_n8_and_qmaxkp.cpp`: C++ SA on $n = 8$ 5-colorable KP-Exp$_0$ and $\mathcal{Q}_{\mathrm{maxKP}}$ for $\chi \le 5$.
- `verify_d15.py`, `check_extensions.py`, `verify_d20.py`, `verify_all.py`: Exact `Fraction` verifiers for all claims and certificates.
