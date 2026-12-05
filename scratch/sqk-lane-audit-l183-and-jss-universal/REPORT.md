# SQK Lane 186 Report: Independent Audit of Lane 183 & Universal $\mathrm{JointStrongSim}$ for Quasi-Transitive / Semicomplete Compositions

## Executive Summary

1. **Target 1 — Independent Audit of Lane 183 (`sc_af6982a3e708dcf85b1d5a2e4496f3a7195a33ea1810b8ab83cbd0cd6ae3bdd3`): 100% VERIFIED (with a sharpened zero refutation).**
   - **Exhaustive $n = 7$ Oriented SC Certification:** Independently proved that every 6-vertex induced subdigraph $D - v$ of an oriented strongly connected digraph $D$ on $n = 7$ is automatically isolate-free (and noted the oriented hypothesis is essential: a digon-pendant can become isolated). Independently wrote and ran `exh_n7_ori_sc.cpp`: verified OEIS A001174 ($2, 7, 42, 582, 21480$; $20{,}898$ isolate-free 6-vertex oriented classes), exact $4{,}412{,}129$ SC extensions ($1{,}990{,}378$ with $\Delta^- \le 3$), $4{,}412{,}128 / 4{,}412{,}129$ Strong $P(D)$, and Paley $P_7$ as the **unique** non-Strong-$P$ oriented SC digraph on $n = 7$, with exact `Fraction` $\mathrm{JointStrongSim}(P_7)$ ($\Pr[v \in Q] = 1/7 \le 1/2$, $\Pr[v \in N^+[Q]] = 4/7 \ge 1/2$).
   - **Strict Heavy-IS-Free $\alpha(D) \le 2$ Refutations:** Independently constructed and exact-verified `W10_L186_Zero` ($n = 10$, oriented, SC, $\alpha(D) = 2$, $W = 2388$, strict HIS margin $\ge 4/2388 > 0$, unique max-weight IS $I^* = \{2,3\}$, $B(I^*) = \{7\}$), which has **0 singleton QKs and 0 $B(I^*)$-hitting QKs**, giving $\Phi_{1\mathrm{QK}} = 0$ and $B(I^*)_{\mathrm{hit}} = 0$ (strengthening Lane 183's $1/4$ and $4/9$ refutations to the absolute minimum $0$, while Plain WLQK $= 1$).
   - **Lane 179 Theorem 2.2 Precision Catch ($|C| = 1$ Sink-Deletion Caveat):** Independently confirmed via an explicit 5-vertex SC digraph $D_0$ whose bare $\mathrm{WSQK}$ distribution $\mu_0 = \frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{1\}}$ satisfies $\Pr[4 \in N^+[Q_0]] = 0$, so attaching a sink $z$ with $4 \to z$ forces $\Pr[z \in Q] = 1 > 1/2$.

2. **Target 2 — New Universal $\mathrm{JointStrongSim}$ Theorems (Unbounded $n, \alpha, \vec{\chi}, \Delta^\pm$, Arbitrary Digons):**
   - **Theorem 2.1 (Half-Diagonal Semicomplete Lottery):** Every finite loopless source-free semicomplete digraph $S$ (arbitrary digons) admits $p \in \Delta(\mathrm{Kings}(S))$ with $p_i \le 1/2$ and $\frac{1}{2} p_j + \sum_{i \in N^-_S(j)} p_i \ge 1/2$ for all $i, j \in V(S)$.
   - **Theorem 2.2 (Semicomplete Composition Closure):** For any source-free semicomplete $S$ ($k \ge 2$, arbitrary digons) and any nonempty fibres $H_1, \dots, H_k$ satisfying $\mathrm{StrongSim}(H_i)$ (allowing sources, sinks, digons, or disconnected fibres), $D = S[H_1, \dots, H_k]$ satisfies $\mathrm{JointStrongSim}(D)$.
   - **Corollary 2.3 (Unconditional $\mathrm{JointStrongSim}$ for ALL Source-Free Quasi-Transitive Digraphs):** Combining Theorem 2.2, Source-Peeling for $\mathrm{StrongSim}$, Lane 177 Cor 2.3 (SCC reduction), and Bang-Jensen–Huang (1995), **every** finite loopless source-free quasi-transitive digraph (and every extended semicomplete digraph, arbitrary digons) satisfies $\mathrm{JointStrongSim}(D)$.
   - **Theorem 2.4 (Kernel + Sub-Kernel Strong $P$ & Kernel-Boost Lemma):** Proved Strong $P(D)$ for all source-free digraphs with out-kernel $K$ whose complement $D - K$ has an out-kernel $K'$ (unbounded $\vec{\chi}(D)$), and proved the general Kernel-Boost Lemma ($\mu = \frac{1-2\alpha}{2(1-\alpha)}\delta_K + \frac{1}{2(1-\alpha)}\mu'$).
   - **Theorem 2.5 (3-OKP 6-Permutation Backward-Lift Refutation):** Proved the 6-permutation backward-lift always produces 6 valid QKs in any 3-OKP digraph, but refuted its sufficiency for $\mathrm{JointStrongSim}$ on $P_7$ (exact Farkas minimax $= 1/3 < 1/2$; fails on 347/1,000 random 3-acyclic SC digraphs).

3. **Target 3 — $n = 8$ Oriented $\Delta^- \le 3$ & Kernel-Bearing Frontier:**
   - Bounded C++17 search: **100,127 / 100,127** $n = 8$ oriented $\Delta^- \le 3$ SC digraphs satisfy Strong $P(D)$ (0 non-Strong-$P$, 0 JSS fails).
   - Bounded C++17 search: **78,526 / 78,526** dense-$H$ kernel-bearing SC digraphs ($n = 7..12$, oriented & digons) satisfy Strong $P(D)$ (0 non-Strong-$P$, 0 JSS fails), including the adversarial 14-vertex SC $P_7 + K_7$ (113 QKs, 0 disjoint from $K$, exact Strong $P$).

---

## Section 1: Independent Audit of Lane 183 (`sc_af6982a3e708dcf85b1d5a2e4496f3a7195a33ea1810b8ab83cbd0cd6ae3bdd3`)

### 1.1 Exhaustive $n = 7$ Oriented Strongly Connected Certification

**Lemma 1.1 (Automatic Isolate-Freeness of Vertex Deletions in Oriented SC Digraphs).**
*Let $D$ be a finite loopless oriented strongly connected digraph on $n \ge 2$ vertices. Then for every $v \in V(D)$, the induced subdigraph $D - v$ has no isolated vertex.*

*Proof.* Since $D$ is strongly connected and $n \ge 2$, every vertex $u \in V(D)$ has $d^+_D(u) \ge 1$ and $d^-_D(u) \ge 1$, so its total degree satisfies $d_D(u) = d^+_D(u) + d^-_D(u) \ge 2$. Because $D$ is oriented, there is at most one arc between $u$ and $v$. Deleting $v$ therefore reduces $d(u)$ by at most $1$, yielding $d_{D-v}(u) \ge d_D(u) - 1 \ge 1$ for every $u \in V(D) \setminus \{v\}$. $\square$

*Remark (Sharpness of Oriented Hypothesis).* If digons are allowed, a vertex $u$ with $d^+_D(u) = d^-_D(u) = 1$ forming a digon with $v$ becomes isolated in $D - v$. Thus Lemma 1.1 is specific to oriented digraphs.

By Lemma 1.1, extending every isolate-free 6-vertex oriented isomorphism class by a 7th vertex $v_6$ across all $3^6 = 729$ oriented adjacency patterns and filtering to strongly connected digraphs covers **100%** of all $n = 7$ oriented SC digraphs. Moreover, a 6-vertex oriented digraph with an isolated vertex is uniquely an isolated vertex disjoint-union a 5-vertex oriented digraph, so the number of isolate-free 6-vertex classes is $|A001174(6)| - |A001174(5)| = 21{,}480 - 582 = 20{,}898$.

Running our independent C++17 enumerator `exh_n7_ori_sc.cpp` confirms every count in Lane 183 identically:

| $n$ | Total oriented classes (OEIS A001174) | Isolate-free classes |
|---:|---:|---:|
| 2 | 2 | 1 |
| 3 | 7 | 5 |
| 4 | 42 | 35 |
| 5 | 582 | 540 |
| 6 | 21,480 | 20,898 |

- **$n = 7$ SC extensions:** $4{,}412{,}129$ (of which $\Delta^- \le 3$: $1{,}990{,}378$).
- **Strong $P(D)$:** $4{,}412{,}128 / 4{,}412{,}129$.
- **Non-Strong-$P$:** exactly $1$ extension, isomorphic to Paley $P_7$ ($0$ others).
- **$\mathrm{JointStrongSim}(P_7)$:** $\mathcal{QK}(P_7) = \{\{v\} : v \in \mathbb{Z}_7\}$. Uniform $\mu(\{v\}) = 1/7$ gives $\Pr[v \in Q] = 1/7 \le 1/2$ and $\Pr[v \in N^+[Q]] = 4/7 \ge 1/2$ (verified in exact `Fraction`).

### 1.2 Exact Refutation of Strict Heavy-IS-Free $B(I^*)_{\mathrm{hit}}$ and $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}})$

We independently constructed and verified `W10_L186_Zero`:
- $n = 10$, oriented, loopless, strongly connected, $\alpha(D) = 2$.
- Out-neighborhood bitmasks: `out = [328, 649, 33, 288, 398, 17, 910, 4, 546, 45]`.
- Positive integer weights: `w = [23, 446, 6, 597, 1, 12, 211, 1, 589, 502]`, total weight $W = 2388$.
- **Strict Heavy-IS-free:** $\min_{S \in \mathcal{IS}(D) \setminus \{\emptyset\}} (w(N^+(S)) - w(S)) = 4 > 0$.
- **Unique max-weight IS:** $I^* = \{2, 3\}$ with $w(I^*) = 603$, and $B(I^*) = V \setminus N^{++}[I^*] = \{7\} \ne \emptyset$.
- **Exact QK statistics:** $|\mathcal{QK}(D)| = 7$, with **0 singleton QKs** and **0 QKs intersecting $B(I^*)$**.
- Therefore $\Phi_{1\mathrm{QK}} = 0$, $B(I^*)_{\mathrm{hit}} = 0$, and $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}}) = 0 < W/2$ (while Plain $\mathrm{WLQK} = 2388/2388 = 1 \ge 1/2$).

### 1.3 Precision Catch on Lane 179 Theorem 2.2 ($|C| = 1$ Sink-Deletion Caveat)

Consider the 5-vertex SC digraph $D_0$ with arcs $0 \leftrightarrow 1$, $0 \to 2 \to 4 \to 0$, $1 \to 3 \to 4 \to 1$. The distribution $\mu_0 = \frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{1\}}$ certifies bare $\mathrm{WSQK}(D_0)$ ($\Pr[v \in Q_0] \le 1/2$ for all $v$), yet $\Pr_{\mu_0}[4 \in N^+_{D_0}[Q_0]] = 0$. Attaching a sink $z = 5$ with unique in-neighbor $4$ ($4 \to 5$) forces every $Q_0 \in \mathrm{supp}(\mu_0)$ to lift to $Q_0 \cup \{5\}$, giving $\Pr[5 \in Q] = 1 > 1/2$. Because $(D_0)^+$ has $2(n-1) > n$ vertices for $n \ge 3$, eliminating $|C|=1$ sinks in vertex-minimal induction requires $\mathrm{StrongSim}$ (or sink-free $\mathrm{WSQK}$), confirming Lane 183's exact catch.

---

## Section 2: New Universal $\mathrm{JointStrongSim}$ Theorems

### 2.1 Theorem 2.1 (Half-Diagonal Semicomplete Lottery — Arbitrary Digons)

**Theorem 2.1.** *Let $S$ be any finite loopless source-free semicomplete digraph on $k \ge 2$ vertices (arbitrary digons allowed). Then there exists a probability distribution $p \in \Delta(\mathrm{Kings}(S))$ supported on singleton quasi-kernels (kings) of $S$ such that:*
1. *$\forall i \in V(S),\ p_i \le \frac{1}{2}$, and*
2. *$\forall j \in V(S),\ \frac{1}{2} p_j + \sum_{i \in N^-_S(j)} p_i \ge \frac{1}{2}$.*

*Proof.*
- **Case 1: $S$ has a universal out-vertex $u$ ($N^+_S[u] = V(S)$).** Since $S$ is source-free, $u$ has an in-neighbor $v \in N^-_S(u)$. Both $u$ and $v$ are kings of $S$: $u$ 1-reaches $V(S)$, and $v \to u \to w$ 2-reaches every $w \notin \{u, v\}$. Setting $p_u = p_v = \frac{1}{2}$ gives $p_i \le \frac{1}{2}$ for all $i$; for $j \in \{u, v\}$, $\frac{1}{2} p_j + \sum_{i \in N^-_S(j)} p_i \ge \frac{1}{4} + \frac{1}{2} = \frac{3}{4} \ge \frac{1}{2}$; for $j \notin \{u, v\}$, $u \in N^-_S(j)$ gives $\sum_{i \in N^-_S(j)} p_i \ge p_u = \frac{1}{2}$.
- **Case 2: $S$ has no universal out-vertex.** Choose any spanning tournament $T \subseteq S$ by keeping one arc from each digon. We claim $T$ is source-free: if $s$ were a source of $T$, then since $T$ is a tournament, $N^+_T[s] = V(S)$, hence $N^+_S[s] = V(S)$, contradicting Case 2. Define the $k \times k$ matrix $M$ by $M_{ii} = \frac{1}{2}$, $M_{ij} = 1$ if $i \to_T j$, and $M_{ij} = 0$ if $j \to_T i$. Because $M - \frac{1}{2} J$ is skew-symmetric, von Neumann's Minimax Theorem yields $p \in \Delta(V(T))$ with $\sum_i p_i M_{ij} = \frac{1}{2} p_j + \sum_{i \in N^-_T(j)} p_i \ge \frac{1}{2}$ for all $j$, with equality on $\mathrm{supp}(p)$, and $\sum_j M_{ij} p_j \le \frac{1}{2}$ for all $i$, with equality on $\mathrm{supp}(p)$.
  - *King support:* If $i \in V(T)$ is not a king of $T$, there exists $j \in V(T)$ with $j \to_T i$ and $j \to_T N^+_T(i)$, so $M_{jr} \ge M_{ir}$ for all $r$ and $M_{ji} = 1 > \frac{1}{2} = M_{ii}$. If $p_i > 0$, then $\sum_r M_{jr} p_r > \sum_r M_{ir} p_r = \frac{1}{2}$, a contradiction. Thus $\mathrm{supp}(p) \subseteq \mathrm{Kings}(T) \subseteq \mathrm{Kings}(S)$.
  - *Upper bound $p_i \le \frac{1}{2}$:* Since $T$ is source-free, every $i$ has an in-neighbor $j \in N^-_T(i)$, so $M_{ij} = 0$. Then $\frac{1}{2} \le \sum_r p_r M_{rj} \le \sum_{r \ne i} p_r = 1 - p_i$, giving $p_i \le \frac{1}{2}$.
  - Finally, $N^-_T(j) \subseteq N^-_S(j)$ preserves inequality (2) for $S$. $\square$

### 2.2 Theorem 2.2 (Semicomplete Composition Closure) & Corollary 2.3 (All Quasi-Transitive Digraphs)

**Theorem 2.2 (Semicomplete Composition Closure of $\mathrm{JointStrongSim}$).**
*Let $S$ be a finite loopless source-free semicomplete digraph on $k \ge 2$ vertices (arbitrary digons), and for each $i \in V(S)$ let $H_i$ be any nonempty finite loopless digraph (allowing sources, sinks, digons, or disconnected components) satisfying $\mathrm{StrongSim}(H_i)$. Then the lexicographic composition $D = S[H_1, \dots, H_k]$ satisfies $\mathrm{JointStrongSim}(D)$.*

*Proof.* Let $p \in \Delta(\mathrm{Kings}(S))$ be the distribution from Theorem 2.1, and for each $i \in V(S)$ let $\nu_i \in \Delta(\mathcal{QK}(H_i))$ satisfy $\Pr_{Q_i \sim \nu_i}[v \in N^+_{H_i}[Q_i]] \ge \frac{1}{2}$ for all $v \in V(H_i)$. Define $\mu$ by sampling $i \sim p$, then $Q_i \sim \nu_i$, and outputting $Q_i \subseteq V(H_i) \subseteq V(D)$.
1. *Validity:* Each $i \in \mathrm{supp}(p)$ is a king of $S$ and $Q_i \ne \emptyset$ is a QK of $H_i$. Thus $Q_i$ is independent in $D$, 2-dominates $V(H_i)$ inside $H_i$, 1-dominates $V(H_j)$ for all $j \in N^+_S(i)$, and 2-dominates $V(H_j)$ for all $j \in N^{++}_S(i) \setminus N^+_S[i]$ via $Q_i \to V(H_r) \to V(H_j)$. Hence $Q_i \in \mathcal{QK}(D)$.
2. *Inclusion bound:* For every $v \in V(H_j)$, $\Pr_\mu[v \in Q] = p_j \Pr_{\nu_j}[v \in Q_j] \le p_j \le \frac{1}{2}$.
3. *1-Coverage bound:* For every $v \in V(H_j)$,
   $$\Pr_\mu[v \in N^+_D[Q]] = p_j \Pr_{\nu_j}[v \in N^+_{H_j}[Q_j]] + \sum_{i \in N^-_S(j)} p_i \ge \frac{1}{2} p_j + \sum_{i \in N^-_S(j)} p_i \ge \frac{1}{2}. \quad \square$$

**Corollary 2.3 (Unconditional $\mathrm{JointStrongSim}$ for All Quasi-Transitive & Extended Semicomplete Digraphs).**
*Every finite loopless source-free quasi-transitive digraph $D$ (arbitrary digons, unbounded order, $\alpha$, $\vec{\chi}$, and $\Delta^\pm$) satisfies $\mathrm{JointStrongSim}(D)$. Consequently, every finite loopless source-free extended semicomplete digraph also satisfies $\mathrm{JointStrongSim}(D)$.*

*Proof.* We prove by strong induction on $|V|$ that (A) every source-free quasi-transitive digraph satisfies $\mathrm{JointStrongSim}$, and (B) every (possibly source-bearing) quasi-transitive digraph $H$ satisfies $\mathrm{StrongSim}(H)$.
- *Base case $|V| = 1$:* (A) is vacuous; (B) holds via $Q = \{v\}$.
- *Step (A)$_{\le n} \implies$ (B)$_n$:* If $H$ is source-free, (A) gives $\mathrm{JointStrongSim}(H) \implies \mathrm{StrongSim}(H)$. Otherwise let $S_0 \ne \emptyset$ be the set of sources of $H$ and $R = V(H) \setminus N^+_H[S_0]$. If $R = \emptyset$, $\delta_{S_0}$ certifies $\mathrm{StrongSim}(H)$. If $R \ne \emptyset$, $H[R]$ is quasi-transitive (hereditary) with $|R| < n$, so (B) gives $\nu_R$ on $\mathcal{QK}(H[R])$; since no arcs cross between $S_0$ and $R$, pushing forward $Q_R \mapsto S_0 \cup Q_R$ certifies $\mathrm{StrongSim}(H)$.
- *Step (A)$_{<n},$ (B)$_{<n} \implies$ (A)$_n$:* If $D$ is not strongly connected, every SCC $C$ is quasi-transitive with $|C| < n$, so (A) applies to every non-trivial SCC and Lane 177 Cor 2.3 yields $\mathrm{JointStrongSim}(D)$. If $D$ is strongly connected ($n \ge 2$), the Bang-Jensen–Huang Canonical Decomposition Theorem (1995) expresses $D = S[H_1, \dots, H_k]$ with $S$ strong semicomplete ($k \ge 2$) and each $H_i$ a nonempty quasi-transitive digraph of order $< n$. By (B), each $H_i$ satisfies $\mathrm{StrongSim}(H_i)$, and Theorem 2.2 yields $\mathrm{JointStrongSim}(D)$. $\square$

### 2.3 Theorem 2.4 (Kernel + Sub-Kernel Strong $P$ & Kernel-Boost Lemma)

**Theorem 2.4.**
1. *(Kernel + Sub-Kernel $\implies$ Strong $P$):* If $D$ is a finite loopless source-free digraph with an out-kernel $K$ such that $D - K$ has an out-kernel $K'$, then $(K, K')$ are two disjoint QKs of $D$ with $N^+_D[K] = V(D)$, certifying Strong $P(D)$ and $\mathrm{JointStrongSim}(D)$. (Unlike 2-OKP, $D$ can have arbitrarily large dichromatic number $\vec{\chi}(D)$.)
2. *(Kernel-Boost Lemma):* If $D$ has an out-kernel $K$ and admits $\mu' \in \Delta(\mathcal{QK}(D))$ and $\alpha \in [0, 1/2]$ with $\Pr_{\mu'}[k \in Q] \le \alpha$ ($\forall k \in K$), $\Pr_{\mu'}[v \in Q] \le 1 - \alpha$ ($\forall v \notin K$), and $\Pr_{\mu'}[v \in N^+[Q]] \ge \alpha$ ($\forall v \in V$), then $\mu = \frac{1-2\alpha}{2(1-\alpha)}\delta_K + \frac{1}{2(1-\alpha)}\mu'$ certifies $\mathrm{JointStrongSim}(D)$.

*Proof.* (1) $K \cap K' = \emptyset$, $K'$ is independent and 1-reaches $V \setminus K$; since $D$ is source-free and $K$ is independent, every $k \in K$ has an in-neighbor in $V \setminus K = N^+_{D-K}[K']$, so $K'$ 2-reaches $K$. (2) Set $p = \frac{1-2\alpha}{2(1-\alpha)} \in [0, 1/2]$, $1-p = \frac{1}{2(1-\alpha)}$: for $k \in K$, $\Pr_\mu[k \in Q] \le p + (1-p)\alpha = \frac{1}{2}$; for $v \notin K$, $\Pr_\mu[v \in Q] \le (1-p)(1-\alpha) = \frac{1}{2}$; for all $v \in V$, $\Pr_\mu[v \in N^+[Q]] \ge p + (1-p)\alpha = \frac{1}{2}$. $\square$

### 2.4 Theorem 2.5 (3-OKP 6-Permutation Backward-Lift Refutation)

For any 3-OKP partition $V = A_0 \sqcup A_1 \sqcup A_2$ and permutation $\pi \in S_3$, taking an out-kernel $K_{\pi(2)}$ of $A_{\pi(2)}$, a 2-OKP QK $Q_R$ of $D[V \setminus N^+[K_{\pi(2)}]] \subseteq A_{\pi(0)} \cup A_{\pi(1)}$, and lifting $Q_\pi^* = Q_R \cup (K_{\pi(2)} \setminus N^+(Q_R))$ always yields a valid QK of $D$ (1,000/1,000 random 3-acyclic SC digraphs). However, on $P_7$ with 3-acyclic partition $A_0 = \{0,1,2\}, A_1 = \{3,4,5\}, A_2 = \{6\}$, the 6 permutations yield only $\{\{2\}, \{5\}, \{6\}\}$, whose exact $\mathrm{JointStrongSim}$ minimax value is $1/3 < 1/2$ (Farkas dual $P = \{1, 4, 5\}, M = \emptyset$, uniform weights). On 1,000 random 3-acyclic SC digraphs, this 6-QK family alone achieves $\mathrm{JointStrongSim}$ on only 653/1,000.

---

## Section 3: Target 3 Frontier ($n = 8$ Oriented $\Delta^- \le 3$ & Kernel-Bearing SC)

- **Bounded $n = 8$ Oriented $\Delta^- \le 3$ SC Search (`probe_t3_n8_and_kernel.cpp`):** 100,127/100,127 satisfy Strong $P(D)$ (0 non-Strong-$P$, 0 JSS fails).
- **Bounded Kernel-Bearing SC Search ($n = 7..12$, dense $H$, oriented & digons):** 78,526/78,526 satisfy Strong $P(D)$ (0 non-Strong-$P$, 0 JSS fails). Even the adversarial 14-vertex SC $P_7 + K_7$ (113 QKs, 0 disjoint from $K$) satisfies Strong $P(D)$ (exact certificate verified in `verify_all.py`).
- **Open Next Targets:** (i) Universal $\mathrm{JointStrongSim}$ / Strong $P$ for all kernel-bearing source-free digraphs; (ii) Universal $\mathrm{JointStrongSim}$ for oriented $\Delta^- \le 3$ (or 3-acyclic) SC digraphs.

---

## Verification Receipt

All exact integer / `fractions.Fraction` checks live in `verify_all.py` (3/3 suites PASS, exit 0). Zero tracked repository or Lean files were modified.
