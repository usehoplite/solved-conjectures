# SQK Lane Report: $\alpha(H) \le 2$ `Weighted-Hall-IS` & Depth-$\ge 3$ Cograph `Plain-WLQK` / `WH-WLQK`

All scripts, C++17 probes, and the exact integer/exhaustive Python verifier live under `scratch/sqk-lane-alpha2-whis-cograph/`. No tracked repository or Lean files were modified.

## Executive Summary

| Result | Status | Scope / Witness | Verification |
|---|---|---|---|
| **Theorem 1** (Universal Source-Deletion Reduction) | **PROVED** | ALL finite loopless digraphs (incl. digons): `Plain-WLQK >= 1/2`, `WH-WLQK`, `WH-IS` | 4-line proof + 150/150 exact checks (`verify_all.py` Suite 1) |
| **Theorem 2** (Singleton-Disjoint-Violator Augmentation + Biclique Characterization + Max-Biclique Sufficiency + Averaging Dichotomy) | **PROVED** | ALL $\alpha(H) \le 2$ digraphs (incl. digons & sources): if any $s \in V$ has max-deficit violator $A$ with $s \notin N_U(A)$, $\{s, a^*\}$ unconditionally passes `WH-IS` | 10-line proof + 1,045 exhaustive augmentations & 367 max-biclique checks (`verify_all.py` Suite 2) |
| **Theorem 3** ($H_{24,\mathrm{BP}}$) | **SHARP REFUTATION** | Refutes 1-step Local Biclique-Pair $\{a^*, k^*\}$ Engine on oriented $\alpha(H) = 2$ ($n = 24$, $w(V) = 291$, unique `maxcov_IS` $\{22\}$ fails with `def = 19`; all 25 optimal local $\{a^*, k^*\}$ fail with `cov = 121 < 145.5, def = 49`; global-best $\{5, 9\} \in A \times K$ passes with `cov = 191`) | Exact max-flow & exhaustive IS enumeration (`verify_all.py` Suite 3) |
| **Theorem 4** ($H_{7,\mathrm{part}}$) | **SHARP REFUTATION** | Refutes Part-QK Global-Coverage Engine on depth-3 cograph joins ($n = 7$, oriented, $\alpha = 2$, $w(V) = 144$: all 3 part-QKs in $\bigcup_i \mathcal{Q}(D_i)$ have `cov <= 71 < 72`, while non-part $H$-QKs $\{6\}$ (`142`) and $\{0, 6\}$ (`143`) pass `WH-WLQK`) | Exact exhaustive $2^{|U|}$ verification (`verify_all.py` Suite 4) |
| **Theorem 5** ($H_{15,\mathrm{B2}}$) | **SHARP REFUTATION** | Refutes Case-B Subcase B2 ($\max_{Q \in \mathcal{Q}(H)} m(N^+_H[Q]) < m(V_1)$) lifting solely from $\mathrm{WH\text{-}WLQK}(D_1)$ on $H_{15,\mathrm{B2}} = (T_7 \sqcup \{7\}) \bowtie T_7'$ ($n = 15$, oriented, $w(V) = 218$, $w(V_1) = 148$, $\max_Q \mathrm{cov} = 146 < 148$; all 7 `WH-WLQK(D_1)` have $Z_2 = \emptyset$ and `cov = 105 < 109`, while all 7 $\{v\} \in D_2$ pass `WH-WLQK(H)` with `cov = 146`) | Exact max-flow & exhaustive QK enumeration (`verify_all.py` Suite 5) |
| **Empirical Frontier** | **0 CEs** | 0 `WH-IS` CEs across 250k+ $\alpha \le 2$ (incl. SA) & $\chi \ge 5$ non-2-KP SA; 0 `WH-WLQK` CEs across 52k+ depth-$\ge 3$ cographs; 0 `cov >= m(V)/2` `Hall-Violator Swap` cycles on 72k+ $\alpha \le 2$ digraphs | C++17 Dinic Max-Flow / SA probes |

---

## 1. Unconditional Theorems

### Theorem 1 (Universal Source-Deletion Reduction)
Let $H = (V, A)$ be any finite loopless digraph (digons allowed) with weights $m : V \to \mathbb{R}_{\ge 0}$, and suppose $v \in V$ is a source ($N^-_H(v) = \emptyset$). Let $H' = H - N^+_H[v]$. If $Q'$ is a `Weighted-Hall-WLQK` (resp. `Plain-WLQK >= 1/2`, `Weighted-Hall-IS`) of $(H', m|_{V(H')})$, then $Q = \{v\} \cup Q'$ is a `Weighted-Hall-WLQK` (resp. `Plain-WLQK >= 1/2`, `Weighted-Hall-IS`) of $(H, m)$.

**Proof.**
Since $N^-_H(v) = \emptyset$ and $Q' \subseteq V \setminus N^+_H[v]$, there are no arcs in either direction between $v$ and $Q'$, so $Q = \{v\} \cup Q'$ is an independent set of $H$. Every vertex in $N^+_H[v]$ is at distance $\le 1$ from $v$, and every vertex in $V(H')$ is at distance $\le 2$ from $Q'$ in $H'$ (hence in $H$), so $Q$ is a QK of $H$ whenever $Q'$ is a QK of $H'$. Moreover, $C := N^+_H[Q] = N^+_H[v] \sqcup C'$ where $C' = N^+_{H'}[Q']$, and $U := V \setminus C = V(H') \setminus C' = U'$. Thus $m(C) = m(N^+_H[v]) + m(C') \ge m(N^+_H[v]) + \frac{1}{2} m(V(H')) \ge \frac{1}{2} m(V)$, and for every $A \subseteq U = U'$, $m(A) \le m(N_{U(H')}(A) \cap C') \le m(N_U(A) \cap C)$. $\square$

---

### Theorem 2 (Singleton-Disjoint-Violator Augmentation & Biclique Structure for ALL $\alpha(H) \le 2$)
Let $H = (V, A)$ be any finite loopless digraph (digons and sources allowed) with $\alpha(H) \le 2$ and weights $m : V \to \mathbb{R}_{\ge 0}$, and let $G = \overline{U(H)}$ (which is triangle-free).

1. **(Exact Biclique Characterization)** An independent set $S \in \mathcal{I}(H)$ with $C = N^+_H[S]$, $U = V \setminus C$ satisfies `Weighted-Hall-IS(H, m)` if and only if $m(C) \ge \frac{1}{2} m(V)$ and there is no biclique $(A, K)$ in $G$ (nonempty disjoint $A \subseteq U, K \subseteq C$ with no edges between $A$ and $K$ in $U(H)$) satisfying $m(A) + m(K) > m(C)$.
2. **(Max-Biclique Sufficiency)** Let $\beta^*(H, m) := \max \{m(X) + m(Y) : X, Y \neq \emptyset,\ X \times Y \subseteq E(G)\}$. If $\beta^*(H, m) \le \max_{S \in \mathcal{I}(H)} m(N^+_H[S])$, then every `maxcov_IS` $S^*$ unconditionally satisfies `Weighted-Hall-IS(H, m)`.
3. **(Singleton-Disjoint-Violator Augmentation — Unconditional 1-Step Closure)** Let $s \in V$ be **any** vertex (no lower bound on $m(N^+_H[s])$ needed!). Let $C = N^+_H[s]$, $U = V \setminus C$. If $\{s\}$ fails `Weighted-Hall-IS(H, m)`, let $A \subseteq U$ be a maximum-deficit Hall violator (maximizing $m(B) - m(N_U(B) \cap C)$ over all $B \subseteq U$). **If $s \notin N_U(A)$** (i.e., $A$ contains no in-neighbor of $s$), then $H[A]$ is a clique in $U(H)$, and for **any** $a^* \in A$ with $m(N^+_{H[A]}[a^*]) \ge \frac{1}{2} m(A)$, the size-2 independent set **$S' = \{s, a^*\}$ unconditionally satisfies `Weighted-Hall-IS(H, m)`**.
4. **(Complete-Remainder Biclique-Pair Averaging Dichotomy)** If `maxcov_IS` $S^*$ fails `Weighted-Hall-IS(H, m)` on violator biclique $(A, K)$ with remainder $R = V \setminus (A \cup K)$, then every $r \in R$ is completely adjacent in $U(H)$ to $A$ or to $K$ ($R = R_A \sqcup R_K \sqcup R_{AK}$). When $R = R_{AK}$, letting $\alpha_r = m(N^+_H(r) \cap A)/m(A)$ and $\kappa_r = m(N^+_H(r) \cap K)/m(K)$,
   $$\mathbb{E}_{a \sim A, k \sim K}[m(N^+_H[\{a, k\}])] > \frac{1}{2}(m(A) + m(K)) + \sum_{r \in R} m(r)(1 - \alpha_r \kappa_r),$$
   so either $\max_{(a, k) \in A \times K} m(N^+_H[\{a, k\}]) > \frac{1}{2} m(V)$ or there exists $r \in R$ with $\alpha_r \kappa_r \ge \frac{1}{2}$ (hence $\alpha_r > \frac{1}{2}$ and $\kappa_r > \frac{1}{2}$ simultaneously).

**Proof of (3).**
Since $s \notin N_U(A)$, every vertex of $A$ is non-adjacent to $s$ in $U(H)$. If $a_1, a_2 \in A$ were non-adjacent, $\{s, a_1, a_2\}$ would be an independent set of size 3, contradicting $\alpha(H) \le 2$; thus $H[A]$ is a semicomplete digraph (clique in $U(H)$). By weighted out-degree averaging on the semicomplete digraph $H[A]$, $\sum_{a \in A} m(a) m(N^+_{H[A]}[a]) \ge \frac{1}{2} m(A)^2$, so there exists $a^* \in A$ with $W_0 := N^+_{H[A]}[a^*]$ satisfying $m(W_0) \ge \frac{1}{2} m(A)$. Since $s \notin N_U(A)$, $S' = \{s, a^*\}$ is an independent set. Let $C' = N^+_H[S']$ and $U' = V \setminus C'$. Note that $C \cap W_0 = \emptyset$ (as $W_0 \subseteq A \subseteq U$) and $C \sqcup W_0 \subseteq C'$.

Take any subset $D \subseteq U'$, and partition $D = D_1 \sqcup D_2$ with $D_1 = D \cap A$ and $D_2 = D \setminus A$. Since $D_2 \subseteq U \setminus A$, max-deficit maximality of $A$ over all subsets of $U$ gives
$$m(A) + m(D_2) - m(N_U(A \cup D_2) \cap C) \le m(A) - m(N_U(A) \cap C) \implies m(D_2) \le m((N_U(D_2) \cap C) \setminus N_U(A)) \le m(N_U(D) \cap C).$$
If $D_1 = \emptyset$, then $m(D) = m(D_2) \le m(N_U(D) \cap C) \le m(N_U(D) \cap C')$. If $D_1 \neq \emptyset$, then $D_1 \subseteq A \setminus W_0$ implies $m(D_1) \le m(A) - m(W_0) \le m(W_0)$, and since $H[A]$ is a clique and $D_1 \cap W_0 = \emptyset$, every vertex of $W_0$ is adjacent in $U(H)$ to $D_1$, so $W_0 \subseteq N_U(D) \cap C'$. Because $W_0$ and $N_U(D) \cap C$ are disjoint subsets of $N_U(D) \cap C'$,
$$m(D) = m(D_1) + m(D_2) \le m(W_0) + m(N_U(D) \cap C) \le m(N_U(D) \cap C').$$
Hence $S' = \{s, a^*\}$ satisfies `Weighted-Hall-IS(H, m)`. $\square$

**Consequence.** In any hypothetical counterexample to `Weighted-Hall-IS(H, m)` with $\alpha(H) \le 2$, *every* vertex $s \in V$ must satisfy $s \in N_U(A_s)$ for every max-deficit violator $A_s$ of $\{s\}$ (in particular $N^-_H(s) \setminus N^+_H(s) \neq \emptyset$).

---

## 2. Sharp Refutations & Obstructions

### Theorem 3 (Sharp 24v Oriented $\alpha(H) = 2$ Refutation $H_{24,\mathrm{BP}}$ of Local Biclique-Pair $\{a^*, k^*\}$)
Let $H_{24,\mathrm{BP}} = (s \to r) \bowtie (T_9 \sqcup T_{13})$ with $A = T_9 = \{0, \dots, 8\}$ (regular tournament, $w = 10$ each, $m(A) = 90$), $K = T_{13} = \{9, \dots, 21\}$ (regular tournament, $w = 10$ each, $m(K) = 130$), $s = 22$ ($w(s) = 1$), $r = 23$ ($w(r) = 70$), total $m(V) = 291$. Orient cross-arcs: $s \to K \cup \{r\}$, $A \to s$, $r \to \{0..4\} \cup \{9..13\}$, and $\{5..8\} \cup \{14..21\} \to r$.
- $H_{24,\mathrm{BP}}$ is purely oriented (digon-free) with $\alpha(H_{24,\mathrm{BP}}) = 2$.
- The unique `maxcov_IS` is $S = \{22\}$ (`cov = 201`), which fails Hall with violator $A = \{0..8\}$ ($m(A) = 90 > 71 = m(\{22, 23\})$, `def = 19`), $K = \{9..21\}$.
- Every $a \in A$ has identical internal out-weight $50$ in $H[A]$ and every $k \in K$ has identical internal out-weight $70$ in $H[K]$. All 25 optimal local pairs $\{a^*, k^*\} \in \{0..4\} \times \{9..13\}$ fail `Weighted-Hall-IS` with `cov = 121 < 145.5 = m(V)/2` and `def = 49`.
- Meanwhile, the global-best pair in $A \times K$ (e.g., $\{5, 9\}$ with $5 \to r$) covers `191 >= 145.5` and passes `Weighted-Hall-IS`.

*(Note: Asymptotically, even 1-step global-best pair in $A \times K$ can fail when $m(A) = 0.35, m(K) = 0.35, m(R) = 0.30$ and $r \in R$ beats $0.714$ of $A$ and $0.714$ of $K$ randomly, since $\mathbb{E}_{a,k}[\mathrm{cov}] \approx 0.497 < 0.500$; in that regime, $\{r\}$ for $r \in R$ passes `Weighted-Hall-IS`.)*

### Theorem 4 (Sharp 7v Oriented Depth-3 Cograph Refutation $H_{7,\mathrm{part}}$ of Part-QK Global-Coverage)
Let $H_{7,\mathrm{part}} = (\{0\} \sqcup (4 \to 6)) \bowtie \{1\} \bowtie (\{2\} \sqcup (3 \to 5))$ with $w = (1, 11, 33, 25, 1, 5, 68)$ ($m(V) = 144$) and cross-arcs $1 \to \{0, 2, 3, 4\}$, $2 \to \{0, 4\}$, $3 \to \{0, 4\}$, $5 \to \{0, 1, 4\}$, $6 \to \{1, 2, 3, 5\}$.
- $H_{7,\mathrm{part}}$ is a purely oriented depth-3 cograph ($\alpha = 2$).
- There are 3 part-QKs in $\bigcup_{i=1}^3 \mathcal{Q}(D_i)$: $\{0, 4\}$ (`cov = 70`), $\{1\}$ (`cov = 71`), and $\{2, 3\}$ (`cov = 65`). **Every** part-QK satisfies $m(N^+_H[Q]) \le 71 < 72 = m(V)/2$.
- Non-part $H$-QKs $\{6\}$ (`cov = 142`, reaching $4$ via $6 \to 1 \to 4$) and $\{0, 6\}$ (`cov = 143`) both pass `Weighted-Hall-WLQK`.

### Theorem 5 (Sharp 15v Oriented Depth-3 Cograph Refutation $H_{15,\mathrm{B2}}$ of Case-B Subcase B2 `WH-WLQK(D_1)` Lifting)
Let $H_{15,\mathrm{B2}} = (T_7 \sqcup \{7\}) \bowtie T_7'$ where $V_1 = \{0..6\} \sqcup \{7\}$ ($T_7$ regular tournament with $w = 21$ each, $w(7) = 1$, $m(V_1) = 148$) and $V_2 = \{8..14\}$ ($T_7'$ regular tournament with $w = 10$ each, $m(V_2) = 70$; $m(V) = 218$, $m(V)/2 = 109$). Cross-arcs: $V_2 \to 7$, and for $i, j \in \{0..6\}$, $i \to 8+j$ iff $(j - i) \bmod 7 \in \{0, 3\}$ (otherwise $8+j \to i$).
- Every QK of $H_{15,\mathrm{B2}}$ satisfies $m(N^+_H[Q]) \le 146 < 148 = m(V_1)$ (Subcase B2).
- All 7 QKs $Q_1 = \{i, 7\} \in \mathrm{WH\text{-}WLQK}(D_1)$ have $Z_2(Q_1) = \emptyset$ (every $Q_1$ is an $H$-QK!) and `cov = 105 < 109`, failing `Plain-WLQK >= 1/2` and `WH-WLQK`.
- All 7 QKs $Q_2 = \{8+j\} \in \mathcal{Q}(D_2)$ cover `146` and pass `Weighted-Hall-WLQK(H)` (because each $8+j$ covers $5/7$ of $T_7$ and all of $\{7\}$, satisfying Hall inside $D_1$ directly!).

---

## 3. Large-Scale Computational Probes & Open Frontier
- **$\alpha(H) \le 2$ `Weighted-Hall-IS`:** 0/250,000+ failures across random/structured/SA probes; `global-best pair in (A, K)` passed 2,143/2,143 SA `maxcov_IS` failures; `Hall-Violator Swap` had 0 cycles with `cov >= m(V)/2` across 50,000 random + 22,371 $C_3$-symmetric ($n = 6, 9$) $\alpha \le 2$ digraphs (129 cycles on $n = 9$ all dropped below $m(V)/2$).
- **Co-bipartite ($V = K_1 \sqcup K_2$):** Half-half IS refuted (3/30,000 fails); `any v in A1 U A2 with {v} or {v, b*}` had 0/50,000 fails.
- **Universal `Weighted-Hall-IS` ($\chi \ge 5$, non-2-KP):** 0 counterexamples across 220 SA restarts ($n = 8..13$, incl. $C_5 \bowtie C_5$ and $K_5$ + sparse attachments; min passing IS count = 1).
- **Depth-$\ge 3$, $\omega \ge 5$ Cographs:** 0 counterexamples across 52k+ random & SA instances.
- **Open Frontier:** (1) Closing the $s \in N_U(A_s)$ case of $\alpha(H) \le 2$ `Weighted-Hall-IS` (e.g., via global LP/minimax or `cov >= m(V)/2`-preserving swap); (2) Proving `Plain-WLQK >= 1/2` and `WH-WLQK` for all depth-$\ge 3$ cographs using non-part $H$-QKs (as required by $H_{7,\mathrm{part}}$) and cross-part Hall coverage (as illustrated by $H_{15,\mathrm{B2}}$).
