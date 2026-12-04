# Attacking the 15-Split-Irreducible 5-Colorable Core & 4-Colorable + 1 Vertex

## Executive Summary

We attacked the **15-split-irreducible 5-colorable core** left by Lane 71's 4-Way Bipartite-OKP Shift Lemma, together with **4-colorable + 1 vertex** ($|C_5| = 1$) and **Bipartite + Acyclic + IS**. All theorems and exact counterexamples are verified in `verify_all.py` (4/4 exact suites, exit 0) and C++17 probes.

### Proved Unconditional Theorems (All Incl. Digons)

1. **Theorem 1 (Universal Prescribed-1-Cover QK Lemma & Singleton Out-Kernel Disjoint Pair-Covering — 6 lines, ALL finite loopless digraphs, arbitrary $\chi$):**
   - **Lemma 1.1:** For every finite loopless digraph $H$ (even with sources and digons) and every vertex $u \in V(H)$, there exists $Q \in \mathcal{Q}(H)$ with $u \in N^+_H[Q]$.
     - *Proof:* Let $Q' \in \mathcal{Q}(H - N^+_H[u])$ (Chvátal–Lovász). If $u \in N^+_H(Q')$, then $N^+_H(u) \subseteq N^{++}_H[Q']$, so $Q = Q' \in \mathcal{Q}(H)$ with $u \in N^+_H[Q]$. Otherwise $Q'$ has no arcs to or from $u$, so $Q = \{u\} \cup Q' \in \mathcal{Q}(H)$ with $u \in Q \subseteq N^+_H[Q]$. $\blacksquare$
   - **Corollary 1.2:** Every finite loopless source-free digraph $D$ having a universal out-dominating vertex $k$ ($N^+[k] = V$, i.e. singleton out-kernel) admits **Disjoint Pair-Covering**: set $Q_1 = \{k\}$, pick any $u \in N^-(k)$, and take $Q_2 \in \mathcal{Q}(D - k)$ with $u \in N^+_{D-k}[Q_2]$ (so $k \in N^{++}_D[Q_2]$ and $N^+[Q_1] = V$). Verified on 300 Lemma 1.1 + 200 Corollary 1.2 + $k \to P_7$ ($n=8, \chi=8$) + $k \to P_7^+$ ($n=15, \chi=8$).
   - **Corollary 1.3 (Sparse $k$-Colorable Semicomplete Class-Domination Quotient, $k \le 6$):** Any sparse $k$-colorable source-free digraph ($k \le 6$) whose class-domination digraph $T$ ($i \Rightarrow j \iff C_j \subseteq N^+(C_i)$) is semicomplete admits Disjoint Pair-Covering whenever $T$ is source-free (Lane 71 Branch 1), OR $T$ has a source $s$ with $|C_s| = 1$ (Corollary 1.2), OR $T$ has a source $s$ with some $C_m \in \mathcal{Q}(D)$ ($m \neq s$).

2. **Theorem 2 (Two-Stage Bipartite + Fixed-Condensation-Order OKP Shift Theorem — 8 lines, strictly extending Lane 71 Theorem 3):**
   Let $B = C_1 \sqcup C_2$ be bipartite and $R \subseteq V \setminus B$ be an independent set.
   - **Stage 1:** Absorb $S_{12} = \{x \in R : N(x) \cap C_1 = \emptyset \text{ or } N(x) \cap C_2 = \emptyset\}$ into $B$, forming the bipartite (hence OKP) set $B' = B \cup S_{12}$.
   - **Stage 2:** Fix any topological ordering $\pi = (A^{(1)}, \dots, A^{(t)})$ of the strongly connected components of $D[B']$ (so no arc goes from $A^{(j)}$ to $A^{(i)}$ for $j > i$), and absorb
     $$S_{\text{cond}}(\pi) = \left\{x \in R \setminus S_{12} : \max\{i : N^-(x) \cap A^{(i)} \neq \emptyset\} < \min\{j : N^+(x) \cap A^{(j)} \neq \emptyset\}\right\}$$
     into $B'$ (with $\max \emptyset = 0$, $\min \emptyset = t+1$).
   - **Claim:** $D[B' \cup S_{\text{cond}}(\pi)]$ is **always OKP** (strictly containing Lane 71's $B \cup S_1 \cup S_2 \cup S_3 \cup S_4$, since $S_3$ has $\max = 0$ and $S_4$ has $\min = t+1$).
   - *Proof:* Partition $S_{\text{cond}}(\pi) = R_0 \sqcup \dots \sqcup R_t$ by $k(x) = \max\{i : N^-(x) \cap A^{(i)} \neq \emptyset\}$. In the sequence $R_0, A^{(1)}, R_1, \dots, A^{(t)}, R_t$, there are zero backward arcs (since $\pi$ is topological and $R$ is independent), and every block is OKP (each $R_k$ is independent; each $A^{(i)} \subseteq B'$ is bipartite). An acyclic union of OKP digraphs is OKP. $\blacksquare$
   - **Verification & Impact:** **20,000/20,000** exact all-subsets OKP checks passed in C++17 (3,553 strictly beyond Lane 71) + 300/300 in Python. On random 5-colorable digraphs ($n=12, 15$), 15-split Theorem 2 closes **87% of Lane 71's irreducible core at $n=15, p=0.65$ (274/315; total 80.9% $\to$ 97.5%)** and **57% at $n=15, p=0.80$ (631/1115; total 41.3% $\to$ 74.5%)**, reducing them unconditionally to 2-KP $\implies$ Disjoint Pair-Covering.
   - **Corollary 2.1 (4-Colorable + 1 Vertex Acyclic-Pair Closure):** Any source-free 4-colorable + 1 vertex digraph ($|C_5|=1$) where $r$ lies on no directed cycle in $D[C_i \cup C_j \cup \{r\}]$ for at least one of the 6 pairs $\{i, j\}$ is 2-KP $\implies$ Disjoint Pair-Covering.

3. **Theorem 3 (Exact Sharpness of Theorem 2 — Two Minimal $n = 5$ $C_5$ Counterexamples):**
   - **CE 3A (Simultaneous No-Odd-Cycle Shift & Stage-Order Conflict):** $C_1 = \{0, 1\}, C_2 = \{2\}, S = \{3, 4\} \subseteq C_5$ with arcs $3 \to 0 \to 4 \to 1 \to 2 \to 3$. Both $D[B \cup \{3\}]$ and $D[B \cup \{4\}]$ are acyclic (0 odd cycles, OKP; $4 \in S_2$ and $3$ has no cycle in $B \cup \{3\}$), yet $D[B \cup \{3, 4\}]$ is the induced directed $C_5$ (0 out-kernels, NOT OKP). This refutes simultaneous "no odd cycle through $x$" shifting and shows Stage 1 ($S_{12}$) must precede Stage 2 ($S_{\text{cond}}$).
   - **CE 3B (Incomparable-SCC Conflict):** $B = \{0, 1, 2\}$ with single arc $0 \to 1$ (SCCs $\{0\} \to \{1\}$ and incomparable $\{2\}$), $S = \{3, 4\}$ with $1 \to 3 \to 2 \to 4 \to 0$. Both $D[B \cup \{3\}]$ and $D[B \cup \{4\}]$ are acyclic (OKP), yet $D[B \cup \{3, 4\}]$ is induced directed $C_5$ (NOT OKP). Proves fixing a single topological ordering $\pi$ of the condensation DAG is strictly necessary.

### Structural Anatomy, Negative Boundaries & Deep SA Results

- **Minimal Non-2-KP 4-Colorable + 1 Vertex & 5-Colorable Digraphs:** Exact $2^n$-subset DP (`check_4col1_is_2kp.cpp`) showed every tested `ok=0` 4-colorable + 1v ($n \le 8$, 9,969 instances) and 5-colorable ($n \le 8$, 6,787 instances) digraph was 2-KP, while **non-2-KP** instances first appear at **$n = 9$** (explicit verified $D_9$ in `verify_all.py`: 4-colorable + 1v, `ok=0`, NOT 2-KP, 14 QKs, 22 disjoint covering pairs). Thus 4-colorable + 1v cannot be closed solely by proving 2-KP membership.
- **2-KP-Lift & `r`-Swap Repair:**
  - On 1,978/1,978 random non-complete 15-split-irreducible `ok=0` 5-colorable digraphs ($n = 8..13$), both 30-way Lane 68 direct lift from $D - C_m$ and singleton/bipartite-pair kernel QKs succeeded 100%.
  - On 4,988/4,988 random 3-split-irreducible `ok=0` 4-colorable + 1v digraphs ($n = 6..12$, including non-source-free $D - r$), 6-way Lane 68 + `r`-swap repair ($\tilde{Q}_i = \{r\} \cup (Q_i \setminus N^+(r))$ when $N^-(r) \cap Q_i = \emptyset$) succeeded 100%.
  - However, exact adversarial SA proved **sharp limitations** of naive lifting: (i) `r_in_neither` fails at $n=6$; (ii) all-kernels 6-way direct Lane 68 lift from $D - r$ fails at $n = 7$ (explicit $D_7$ in `verify_all.py`, repaired by `r`-swap to $\{0\}$ & $\{4\}$); and (iii) adversarial SA breaks 6-way Lane 68 + `r`-swap on sparse 3-split-irreducible 4-col+1v starting at $n = 10$ (1/50 at $n=10$, 6/50 at $n=13$).
- **Deep SA — Zero Counterexamples Across All Surviving Classes:**
  - **Bipartite + Acyclic + IS** ($n = 7..18$, ori & dig, 466 SA restarts, calibrated on $K_7 \to P_7$): **0 CEs** (hits `min_pairs = 1` at $n = 8, 10..15$).
  - **4-Colorable + 1 Vertex** ($n = 6..14$, ori & dig, 272 SA restarts): **0 CEs** (`min_disj_pc_pairs >= 2`).
  - **Source-Free Digraphs with an Out-Kernel $K$** ($n = 5..12$, general $V \setminus K$, 240 SA restarts): **0 CEs** (and 40,000/40,000 sparse $k=5,6$ semicomplete-$T$ with source $s$ passed, even when $C_s$ has no disjoint QK).
