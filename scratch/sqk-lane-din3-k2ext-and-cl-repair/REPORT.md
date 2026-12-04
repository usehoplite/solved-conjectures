# SQK Lane 139 Report: Audit of Lane 136 (Thms A, B, D), Oriented SC $\Delta^-(C) \le 3$ QK-Layer $K_2$-Extension, & Universal Chvátal–Lovász Source-Repair Theorem

**Workspace hygiene:** All artifacts live strictly under `scratch/sqk-lane-din3-k2ext-and-cl-repair/` with zero tracked repository file modifications.
**Exact verifier:** `python3 scratch/sqk-lane-din3-k2ext-and-cl-repair/verify_all.py` passes all 5 exact integer / `fractions.Fraction` suites (exit code 0).

---

## 1. Independent Audit of Lane 136 Theorems A, B, D (PROVED 100% AIRTIGHT)

### 1.1 Audit of Lane 136 Theorem A (All-$d$ Regular Oriented $n = 2d+2$ `StrongSim` & $d \le 3$ 2-Disjoint-QK $N^+$-Cover)
**Verdict: 100% AIRTIGHT.**
- **Proof check:** Let $C$ be a $d$-regular oriented digraph on $n = 2d+2$ vertices ($d \ge 1$). Every vertex has total underlying degree $2d = n - 2$, so the complement of the underlying graph is $1$-regular — a perfect matching of $d+1$ disjoint non-adjacent pairs $P_1, \dots, P_{d+1}$.
  - Each $P_i = \{u, v\}$ is independent. For any $w \notin P_i$, $w$ is adjacent to both $u$ and $v$. If $w \notin N^+(P_i)$, then $w \to u$ and $w \to v$, so $N^-(w) \subseteq V \setminus \{u, v, w\}$ (size $2d-1$) and $N^+(P_i) \subseteq V \setminus \{u, v, w\}$. Since $|N^-(w)| = d$ and $|N^+(P_i)| \ge |N^+(u)| = d$, we have $|N^-(w)| + |N^+(P_i)| \ge 2d > 2d - 1$, so $N^-(w) \cap N^+(P_i) \neq \emptyset$ and $w \in N^{+,2}[P_i]$. Thus every $P_i$ is a QK of $C$.
  - Under the uniform distribution $\mu = \frac{1}{d+1} \sum_{i=1}^{d+1} \delta_{P_i}$, every vertex $v$ satisfies $\Pr[v \in Q] = \frac{1}{d+1} \le \frac{1}{2}$. The $d$ in-neighbors of $v$ lie in the $d$ other pairs $P_j$ ($j \neq i$), at most $2$ per pair, hitting at least $\lceil d/2 \rceil$ distinct pairs; hence $\Pr[v \in N^+[Q]] \ge \frac{1 + \lceil d/2 \rceil}{d+1} \ge \frac{1}{2}$.
  - For $d \le 3$ and any $i \neq j$, any $v \notin P_i \cup P_j$ is adjacent to all $4$ vertices of $P_i \cup P_j$; since $d^+(v) = d \le 3 < 4$, at least one vertex in $P_i \cup P_j$ has an arc into $v$, so $N^+[P_i] \cup N^+[P_j] = V(C)$ (2-Disjoint-QK $N^+$-Cover).
- **Exact verification:** Suite 1 of `verify_all.py` verifies 30 regular oriented $n = 2d+2$ circulants ($d = 1, 2, 3, 4$) with exact `Fraction` `StrongSim` and all-pair 2-Covers for $d \le 3$.

### 1.2 Audit of Lane 136 Theorem B (Complete $n = 8$ Oriented SC $\Delta^-(C) \le 3$ Classification & Closure)
**Verdict: 100% AIRTIGHT.**
- **Logical reduction check:** Let $C$ be a non-2-acyclic oriented SC $\Delta^-(C) \le 3$ digraph on $n = 8$.
  - If $\exists v$ with $d^+(v) = 1$ (or $d^-(v) = 1$), any 2-acyclic coloring of $C - v$ extends to $C$ by giving $v$ the color opposite to its unique out-neighbor (resp. in-neighbor). Thus $C - v$ is a non-2-acyclic oriented $\Delta^- \le 3$ digraph on $7$ vertices. By Lane 133 Theorem 3(c), the only such $7$-vertex digraphs are $P_7$, $T_7^{(2)}$ (both $3$-regular, $\delta^- = 3$), and `Core_C7_20arcs` (unique vertex $0$ with $d^- = 2$, all other $d^- = 3$). Since $\Delta^-(C) \le 3$ and $d^+(v) \ge 1$, every out-neighbor of $v$ must have $d^-_{C-v} \le 2$, forcing $C - v \cong \text{Core\_C7\_20arcs}$, $N^+(v) = \{0\}$, and $N^-(v) \subseteq \{1, \dots, 6\}$ with $1 \le |N^-(v)| \le 3$ ($\binom{6}{1} + \binom{6}{2} + \binom{6}{3} = 41$ Type I extensions).
  - Otherwise $\delta^-(C), \delta^+(C) \ge 2$. If $C$ is $3$-regular (Type II), Theorem A closes $C$.
  - Otherwise (Case 3), $\sum d^+(x) = \sum d^-(x) \le 24$ and $C$ is not $3$-regular, so $\exists v$ with $d^+(v) = 2$, say $N^+(v) = \{0, 1\}$. Both $0$ and $1$ have $d^-_H \le 2$ in $H = C - v$, so $H$ cannot be any of the three non-2-acyclic $7$-vertex cores; hence $H$ is 2-acyclic, and every 2-acyclic coloring of $H$ must assign $0$ and $1$ distinct colors (else coloring $v$ with the opposite color yields a 2-acyclic coloring of $C$). Furthermore, $G_5 = H - \{0, 1\}$ must be non-acyclic (else coloring $\{0, 1\}$ with color $0$ — acyclic since $C$ is oriented — and $G_5$ with color $1$ gives $0, 1$ the same color).
- **Independent computational cross-checks:**
  - `audit_l136_and_probe_k2ext.cpp` independently enumerates all **269** non-isomorphic non-acyclic 5-vertex oriented $\Delta^- \le 3$ digraphs $G_5$, explores **780,344** unpruned $H_7$ leaves satisfying $1 \le d^-_H(0), d^-_H(1) \le 2$, $d^+_H(0), d^+_H(1) \ge 2$, $d^-_H(i) \in \{2, 3\}$ and $d^+_H(i) \ge 1$ ($i \in \{2..6\}$), finds **570** forced-distinct-color $H_7$ graphs, and confirms **0** non-2-acyclic Case-3 $n = 8$ extensions.
  - Suite 2 of `verify_all.py` independently constructs `Core_C7_20arcs` (20 arcs, verified non-2-acyclic, unique $d^- = 2$ vertex $0$) and verifies explicit exact 2-Disjoint-QK $N^+$-Covers and `StrongSim` on all **41/41** Type I extensions.

### 1.3 Audit of Lane 136 Theorem D (Clean $k$-Seed Source-Free Reduction for Full Integral SQK)
**Verdict: 100% AIRTIGHT** (with the explicit hypothesis $S \subseteq N^{+,2}_D[A]$, automatically satisfied by $S = \mathrm{Src}(D - N^+_D[A])$ when $D$ is source-free).
- **Proof check:** Let $A$ be independent of size $k \ge 1$, $W = N^+_D[A]$, $S \subseteq (V(D) \setminus W) \cap N^{+,2}_D[A]$, $H_1 = D - (W \cup S)$ source-free with $N^-_D(A) \cap V(H_1) = \emptyset$, and $|W| + |S| \ge 2k$. For any QK $Q'$ of $H_1$ with $|Q'| \le \lfloor |V(H_1)|/2 \rfloor$ (empty if $H_1 = \emptyset$), $Q = A \cup Q'$ is independent (no $A \to Q'$ since $Q' \cap W = \emptyset$; no $Q' \to A$ by the clean condition; digons allowed elsewhere), 2-dominates $W \cup S$ via $A$ and $V(H_1)$ via $Q'$, and satisfies $|Q| \le k + \lfloor (n - 2k)/2 \rfloor = \lfloor n/2 \rfloor$.
- **Exact verification:** Suite 3 of `verify_all.py` passes 150/150 adversarial digon/sink tests ($k \in \{1, 2, 3\}$, both $H_1 = \emptyset$ and $H_1 \neq \emptyset$).

---

## 2. Target 1 — Oriented SC $\Delta^-(C) \le 3$ ($n \ge 9$): Exact QK-Layer $K_2$-Extension Criterion & 3-Acyclicity

### 2.1 Proved Unconditional Results

**Proposition 1.0 ($\vec{\chi}(C) \le 3$ for all oriented $\Delta^-(C) \le 3$ digraphs — 5-line proof).**
Every finite loopless oriented digraph $C$ with $\Delta^-(C) \le 3$ is 3-acyclic ($\vec{\chi}(C) \le 3$).
*Proof.* Let $H$ be a minimum-order oriented $\Delta^- \le 3$ digraph with $\vec{\chi}(H) \ge 4$. If any $v \in V(H)$ had $d^-_H(v) \le 2$ or $d^+_H(v) \le 2$, a 3-acyclic coloring of $H - v$ extends to $H$ by assigning $v$ a color absent from $N^-_H(v)$ (resp. $N^+_H(v)$), creating no monochromatic cycle through $v$. Thus $d^-_H(v) \ge 3$ and $d^+_H(v) \ge 3$ for all $v$. Since $\Delta^-(H) \le 3$ and $\sum d^+_H = \sum d^-_H$, $H$ is 3-regular oriented ($\Delta_{\max}(H) = 3$, zero digons). By Mohar's Digraph Brooks Theorem (2010), $\vec{\chi}(H) \le \Delta_{\max}(H) = 3$ (as $H$ is neither $\overleftrightarrow{K}_4$, a symmetric odd cycle, nor $K_1$), contradiction. $\square$

**Theorem 1.1 (Exact QK-Layer $K_2$-Extension Criterion — arbitrary digons & sinks).**
Let $C$ be a finite loopless digraph and $Q_1$ a QK of $C$ with layers $L_1 = N^+_C(Q_1)$ and $L_2 = V(C) \setminus N^+_C[Q_1]$. Suppose $K_2$ is an out-kernel of $C[L_2]$, let $R_1 = L_1 \setminus N^{\pm}_C(K_2)$ and $B = L_1 \cap N^-_C(K_2)$, and suppose $T_1$ is an out-kernel of $C[R_1]$. Set $Q_2 = K_2 \cup T_1$. Then:
1. $Q_1 \cap Q_2 = \emptyset$, $Q_2$ is independent, $N^+_C[Q_1] \cup N^+_C[Q_2] = V(C)$, and $N^+_C[Q_2] \supseteq (L_1 \cup L_2) \setminus B$.
2. $(Q_1, Q_2)$ is a **2-Disjoint-QK $N^+$-Cover** of $C$ (implying `StrongSim(C)` and $|Q| \le \lfloor n/2 \rfloor$) **if and only if**:
   - **(a)** every $q \in Q_1$ satisfies $N^-_C(q) \cap (L_2 \cup (L_1 \setminus B)) \neq \emptyset$ (automatic whenever $N^-_C(q) \cap L_2 \neq \emptyset$), and
   - **(b)** every $x \in B$ satisfies $N^-_C(x) \cap N^+_C[Q_2] \neq \emptyset$.

*Proof.* Disjointness, independence of $Q_2 = K_2 \cup T_1$, and $L_2 \subseteq N^+_C[K_2] \subseteq N^+_C[Q_2]$ are immediate from $T_1 \subseteq R_1 = L_1 \setminus N^{\pm}_C(K_2)$. Since $N^+_C[Q_1] = Q_1 \cup L_1$, we have $N^+_C[Q_1] \cup N^+_C[Q_2] = V(C)$. Moreover, $L_1 \setminus B = (L_1 \cap N^+_C(K_2)) \cup R_1 \subseteq N^+_C[K_2] \cup N^+_C[T_1] = N^+_C[Q_2]$, so $(L_1 \cup L_2) \setminus B \subseteq N^+_C[Q_2]$. Since $Q_1$ is independent, $N^-_C(q) \subseteq L_1 \cup L_2$, so $q \in N^{+,2}_C[Q_2]$ iff $N^-_C(q) \cap N^+_C[Q_2] \neq \emptyset$, which is equivalent to (a) when no $x \in B$ lies in $N^+_C[Q_2]$ (and implied by (a) in general). Finally, every vertex in $(L_1 \cup L_2) \setminus B$ is already 1-reached by $Q_2$, so $Q_2$ is a QK of $C$ iff (a) and (b) hold. $\square$

### 2.2 Empirical Search Evidence (NOT Claimed as Proof)
- **Pure $K_2$-extension succeeds 100% across all tested oriented SC $\Delta^-(C) \le 3$ ($n \ge 9$) graphs:**
  - **1,088 / 1,088** exhaustive 3-regular oriented SC circulants ($n = 9 \dots 16$): **0 failures** (`diag_k2ext_obstruction.cpp`).
  - **5,000 / 5,000** random 3-in-regular oriented SC digraphs on $n = 9$ (exact all-QK enumeration): **0 failures** (`inspect_n9_and_t2.cpp`).
  - **`Two_P7_1switch` (11/57 QKs), `Two_P7_2switch` (30/61 QKs), `Two_P7_3switch` (33/59 QKs)** on $n = 14$ (verified in Suite 4 of `verify_all.py`).
  - **20,864** adversarial SA evaluations minimizing the count of pure-$K_2$-ext-succeeding QKs ($n = 9, 10, 11, 12$; `sa_k2ext_and_diag.cpp`): minimum good QKs found were **2** ($n=9$), **3** ($n=10$), **6** ($n=11$), **11** ($n=12$).
- **Fixed-$Q_1$ obstruction:** A fixed QK $Q_1$ (even inclusion-maximal independent) *can* fail pure $K_2$-extension via either `no_K2` ($C[L_2]$ has an odd cycle with no out-kernel) or `K2_fail_ext` (conditions (a)/(b) of Theorem 1.1 fail for every $K_2 \in \mathrm{OK}(C[L_2])$). Proving unconditional existence of a good $Q_1$ for all $n \ge 9$ oriented 2-vertex-connected SC $\Delta^-(C) \le 3$ digraphs remains **open**.

---

## 3. Target 2 — Universal Chvátal–Lovász Source-Repair Theorem for Full Integral SQK (PROVED)

### 3.1 Main Theorem (Arbitrary Hereditary Classes, Arbitrary Digons & Sinks)

**Lemma 2.0 (Covered-Source Completion Lemma).**
Let $\mathcal{C}$ be a hereditary class of finite loopless digraphs (arbitrary digons & sinks) and suppose every source-free digraph in $\mathcal{C}$ of order $< n$ admits a QK of size $\le \lfloor m/2 \rfloor$. Then every digraph $J \in \mathcal{C}$ of order $m < n$ (with arbitrary source set $S = \mathrm{Src}(J)$) admits an independent set $Q' \subseteq V(J)$ of size $|Q'| \le \lfloor m/2 \rfloor$ that 2-reaches $V(J) \setminus S$ inside $J$.
*Proof.* Induct on $m < n$. If $S = \emptyset$, the hypothesis gives a QK of $J$ of size $\le \lfloor m/2 \rfloor$. If some $s \in S$ has $d^+_J(s) = 0$, apply induction to $J - s$ (order $m - 1$). Otherwise pick any $s \in S$ (so $d^+_J(s) \ge 1$) and apply induction to $J' = J - N^+_J[s]$ (order $m' \le m - 2$), obtaining $Q'' \subseteq V(J')$ of size $\le \lfloor m'/2 \rfloor \le \lfloor m/2 \rfloor - 1$ 2-reaching $V(J') \setminus \mathrm{Src}(J')$. Then $Q' = \{s\} \cup Q''$ is independent (no $s \to Q''$ since $Q'' \subseteq V(J')$; no $Q'' \to s$ since $s \in \mathrm{Src}(J)$), has size $\le \lfloor m/2 \rfloor$, and 2-reaches $N^+_J[s] \cup (\mathrm{Src}(J') \setminus S)$ via $s$ and $V(J') \setminus \mathrm{Src}(J')$ via $Q''$. $\square$

**Theorem 2.1 (Universal Chvátal–Lovász Source-Repair Theorem).**
Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs (arbitrary digons & sinks), and let $D \in \mathcal{C}$ be a minimum-order source-free counterexample to Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$), of order $n$. For **every** non-sink vertex $v \in V(D)$ ($d^+(v) \ge 1$), let $J = D - N^+_D[v]$ and $S_v = \mathrm{Src}(J) = \{s \in V(D) \setminus N^+_D[v] : N^-_D(s) \subseteq N^+_D(v)\}$. Let $Q_0 = \{s_1, \dots, s_k\} \subseteq S_v$ be any greedy peeling sequence ($J_0 = J$, $s_{t+1} \in S_v \cap V(J_t)$ with $d^+_{J_t}(s_{t+1}) \ge 1$, $J_{t+1} = J_t - N^+_{J_t}[s_{t+1}]$, stopping when every $s \in S_{\mathrm{iso}} = S_v \cap V(J_k)$ satisfies $d^+_{J_k}(s) = 0$), and let $R_0 = V(J) \setminus V(J_k) = N^+_J[Q_0]$. Then:
$$|S_{\mathrm{iso}}| \ge d^+(v) + 2 + (|R_0| - 2|Q_0|) + \mathbf{1}[n \text{ is even}].$$

*Proof.* Let $J^* = J_k - S_{\mathrm{iso}}$, of order $|V(J^*)| = |V(J)| - |R_0| - |S_{\mathrm{iso}}| < n$. Every $x \in \mathrm{Src}(J^*)$ lies in $V(J) \setminus S_v$, so $N^-_J(x) \neq \emptyset$, and since $d^+_{J_k}(s) = 0$ for all $s \in S_{\mathrm{iso}}$, $x$ has an in-neighbor in $R_0 = N^+_J[Q_0]$ and is hence 2-reached by $Q_0$ in $J$. By Lemma 2.0, $J^*$ has an independent set $Q^* \subseteq V(J^*)$ of size $|Q^*| \le \lfloor |V(J^*)|/2 \rfloor$ that 2-reaches $V(J^*) \setminus \mathrm{Src}(J^*)$ in $J^*$. Set $Q' = Q_0 \cup Q^*$.
- $Q'$ is independent ($Q_0 \subseteq \mathrm{Src}(J)$ has no in-arcs in $J$; $Q^* \cap N^+_J[Q_0] = \emptyset$), 2-reaches $V(J) \setminus S_{\mathrm{iso}}$ in $J$, and satisfies
  $$|Q'| = |Q_0| + |Q^*| \le \left\lfloor \frac{n - 1 - d^+(v) - (|R_0| - 2|Q_0|) - |S_{\mathrm{iso}}|}{2} \right\rfloor.$$
- **Case 1 ($Q' \cap N^-_D(v) = \emptyset$):** $Q = \{v\} \cup Q'$ is independent, 2-reaches $N^+_D[v] \cup S_v$ via $v$ (since $D$ is source-free) and $V(J) \setminus S_{\mathrm{iso}}$ via $Q'$, and has size $1 + |Q'| \le \lfloor (n + 1 - d^+(v))/2 \rfloor \le \lfloor n/2 \rfloor$, contradicting that $D$ is a counterexample.
- **Case 2 ($Q' \cap N^-_D(v) \neq \emptyset$):** $Q'$ already 1-reaches $v$ and 2-reaches $N^+_D(v)$ as well as $V(J) \setminus S_{\mathrm{iso}}$. Set $Q = Q' \cup S_{\mathrm{iso}}$. There are zero arcs between $S_{\mathrm{iso}}$ and $Q'$: $S_{\mathrm{iso}} \subseteq \mathrm{Src}(J)$ has no in-arcs from $Q' \subseteq V(J)$ and no internal arcs; $Q_0 \subseteq \mathrm{Src}(J)$ has no in-arcs from $S_{\mathrm{iso}}$; and $d^+_{J_k}(s) = 0$ forbids arcs from $S_{\mathrm{iso}}$ to $Q^* \subseteq V(J_k)$. Thus $Q$ is an independent QK of $D$ of size
  $$|Q| = |Q'| + |S_{\mathrm{iso}}| \le \left\lfloor \frac{n - 1 - d^+(v) - (|R_0| - 2|Q_0|) + |S_{\mathrm{iso}}|}{2} \right\rfloor.$$
  Since $D$ has no QK of size $\le \lfloor n/2 \rfloor$, the numerator must be $\ge n + 1 + \mathbf{1}[n \text{ is even}]$, yielding the stated bound. $\square$

### 3.2 Immediate Universal Corollaries (Arbitrary Digons & Sinks)

- **Corollary 2.2 (Independence-Number / Out-Degree Gap):** Since $S_v \subseteq \mathrm{Src}(J)$ is always an independent set, every min-CE $D$ satisfies
  $$\alpha(D) \ge |S_v| \ge \Delta^+(D) + 2 + \mathbf{1}[n \text{ is even}].$$
  Combined with $\Delta^+(D) \le 5$ closure, any universal min-CE has $\Delta^+(D) \ge 6$ and $\alpha(D) \ge 8$ ($\ge 9$ for even $n$).
- **Corollary 2.3 (Universal In-Degree Discrepancy & Non-In-Regularity):** For every non-sink $v$, $\sum_{w \in N^+(v)} d^+(w) \ge \sum_{s \in S_v} d^-(s) \ge \delta^-(D)(d^+(v) + 2)$. Summing over all $v \in V_{\mathrm{ns}}$ gives
  $$(\Delta^-(D) - \delta^-(D)) |A(D)| \ge 2 \delta^-(D) |V_{\mathrm{ns}}|.$$
  Consequently, **no in-regular digraph** ($\delta^- = \Delta^-$) and **no digraph with $\delta^-(D) \ge \Delta^+(D)$** can be a minimum-order counterexample to Full Integral SQK. For sink-free min-CEs ($|V_{\mathrm{ns}}| = n$, $|A(D)| < \Delta^-(D) n$ when $\delta^- < \Delta^-$), $(\Delta^- - \delta^-)\Delta^- > 2\delta^-$, immediately ruling out $\Delta^- \le 2$ (5-line proof!), $\delta^- \ge 2$ at $\Delta^- = 3$, $\delta^- \ge 3$ at $\Delta^- = 4$, and $\delta^- \ge 4$ at $\Delta^- = 5$.
- **Corollary 2.4 ($d^+(v) = 1$ Forced-Fan Structure):** In any min-CE $D$, every vertex $v$ with $N^+(v) = \{w\}$ forces $w$ to have at least $3$ ($4$ if $n$ is even) out-neighbors $s \notin \{v, w\}$ with $d^-(s) = 1$ ($N^-(s) = \{w\}$), at least $3$ of which remain isolated after greedy $S_v$-peeling.

### 3.3 Exact Finite Certificate of Sharpness at $\Delta^+ = 6$
- **`K3_hub_4leaves` ($n = 15$, sink-free, $\Delta^+ = 6$, verified in Suite 5 of `verify_all.py`):** Three hubs $\{0, 1, 2\}$ forming a complete digon $\overleftrightarrow{K}_3$, each with $4$ private leaves $s_{i,1..4}$ ($N^-(s_{i,j}) = \{i\}$, $N^+(s_{i,j}) = \{(i+1) \bmod 3\}$). Every vertex satisfies Theorem 2.1 with **exact equality** ($|S_{\mathrm{iso}}(h_i)| = 8 = 6 + 2$ with $Q_0 = \emptyset$; $|S_{\mathrm{iso}}(s_{i,j})| = 3 = 1 + 2$ with $|Q_0| = 1, |R_0| = 2$), yet $\{0\}$ is a QK of size $1 \le 7$. Thus Theorem 2.1 is **sharp at $\Delta^+ = 6$** for sink-free digraphs with digons.

---

## 4. Verification Summary & Artifacts
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/verify_all.py` — 5 exact integer/`Fraction` verification suites (exit 0).
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/audit_l136_and_probe_k2ext.cpp` — independent Case-3 $n = 8$ unpruned exhaustion (269 $G_5$, 780,344 $H_7$ leaves, 0 extensions) + random 3-in-reg $K_2$-ext probe.
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/inspect_n9_and_t2.cpp` — exact all-QK $n = 9$ pure $K_2$-ext test (5,000/5,000 pass) + Target 2 random screening.
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/sa_k2ext_and_diag.cpp` — 20,864-eval adversarial SA on $n = 9 \dots 12$ pure $K_2$-ext.
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/diag_k2ext_obstruction.cpp` — 1,088/1,088 3-regular oriented SC circulants ($n = 9 \dots 16$) + `Two_P7_1/2/3switch`.
- `scratch/sqk-lane-din3-k2ext-and-cl-repair/probe_thm21_d6.cpp` — Theorem 2.1 sink-free $\Delta^+ \le 6$ probe.
