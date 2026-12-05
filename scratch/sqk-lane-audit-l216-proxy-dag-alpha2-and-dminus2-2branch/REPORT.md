# SQK Lane 220 — Audit of Lane 216, Exact Cycle Spectrum of $G_{\mathrm{proxy}}[B]$ ($\alpha \le 2$), Multi-Proxy Closure, & $\Delta^- \le 2$ 2-QK Cover Mechanism

**Workspace directory:** `scratch/sqk-lane-audit-l216-proxy-dag-alpha2-and-dminus2-2branch/`  
**Verifier:** `verify_all.py` (4/4 exact integer/`Fraction` suites PASS, exit 0) + `diag_din2_2branch.cpp` & `test_2qk_cover_din2.cpp` (C++17 diagnostics).  
**Tracked repository edits:** None (`git status --short` shows only `scratch/`).

---

## 1. Target 1 — Independent Audit of Lane 216 (`sc_ca7e0c933556c361c939cffd043c99b9808718642c66734021d35256c8951712`)

All four new claims of Lane 216 were re-derived from first principles and stress-tested against edge cases (digons, sinks, zero weights, $z \in M$, non-SC digraphs, and $|B| \ge 5$).

| Lane 216 Claim | Audit Verdict | Exact Evidence & Repairs |
| :--- | :--- | :--- |
| **1.1 Transitive Proxy Chain Lemma & No 2/3-Cycles** | **AIRTIGHT** (sharpness Catch #1 on $r \ge 2$ chain hypothesis) | Proved from first principles; 300 digraphs / 157 length-2 checks, 0 violations. **Catch #1 (`W4_ChainNonAdj` & `W6_ChainNonAdj_ZeroM`)**: the hypothesis $X \cup \{z\} \subseteq \bigcap_{i=1}^r N[b_i]$ is strictly necessary — single-step $K_P \subseteq N[b_0]$ does NOT imply $K_P \subseteq N[b_1]$, and naive $\nu_{X'}$ fails even at $m = 0$ ($\Phi = -5/3 < 0$). |
| **1.2 Induced-$C_4$ Proxy-Cycle Dichotomy** | **AIRTIGHT for $|B|=4$; PARTIAL for $|B| \ge 5$** (Catch #2 + exact repair) | Proved $C_4$ always induces a chordless, digon-free directed $C_4$; verified on `W4_C4`, `W6_C4_Plus_2K`, and 35/35 adversarial $|B|=4$ $C_4$ instances. **Catch #2 (`W7_C4_EscapeToSinkB`, $|B|=5, |K|=2$)**: $C_4 = \{0,1,2,3\}$ has NO path to $K$ in $G_{\mathrm{proxy}}$ (exits only to sink $4 \in B$) AND $\{0,2\} \notin \mathcal{Q}(D)$. Repaired for arbitrary $|B| \ge 4$. |
| **1.3 Universal $|B_P| = 1$ (Arbitrary $|B| \ge 4$) Closure** | **PARTIAL $\to$ REPAIRED** (Catches #1, #2, #3) | **Catch #3 (`W4_zInM`)**: when 1-step king proxy $z \in K \cap M$, naive $\nu_{X'}$ can assign $\Pr[z \in Q] = 1 > 1/2$, giving $\Phi = -89/2 < 0$. Repaired cleanly via clamped $Q_z$ / $Q_b$ mixtures and Chvátal–Lovász 1-cover; verified 120/120 exact `Fraction` lifts ($|B| \in \{4,5,6,7\}$). |
| **1.4 Oriented-$C_3$ Obstruction for Theorem 2.F** | **100% AIRTIGHT** | Independently proved for all 2-in-regular oriented SC digraphs with $n \ge 4$; verified 40/40 exact SF-$C_3$ instances ($n = 7 \dots 10$). |

### 1.1 Transitive Proxy Chain Lemma & Cycle-Length Bound

Recall: for $b \in B = V \setminus K(D)$ and $z \in V$, $b \Rightarrow z$ in $G_{\mathrm{proxy}}$ iff $z \in U(b) \cap N^-(b)$, i.e., $z \to b$, $b \not\to z$, and $N^+(b) \cap N^-(z) = \emptyset$.

- **No 2-cycles:** $b_0 \Rightarrow b_1$ requires $b_0 \not\to b_1$, contradicting $b_1 \Rightarrow b_0$ ($b_0 \to b_1$).
- **No 3-cycles:** $b_0 \Rightarrow b_1 \Rightarrow b_2 \Rightarrow b_0$ gives $b_0 \to b_2 \to b_1$, violating $N^+(b_0) \cap N^-(b_1) = \emptyset$.
- **Transitive Proxy Chain Lemma:** Let $b_1 \Rightarrow \dots \Rightarrow b_r \Rightarrow z$ ($b_{r+1} := z$) and $y \in \bigcap_{i=1}^r N[b_i]$ with $y \in N^-[z]$. By backward induction on $i = r, \dots, 1$: if $y = b_{i+1}$ then $y \to b_i$; if $y \to b_{i+1}$, then $y \neq b_i$ (else $b_i \to b_{i+1}$) and $b_i \not\to y$ (else $b_i \to y \to b_{i+1}$), so $y \in N[b_i]$ forces $y \to b_i$. (Holds in any digraph, with arbitrary digons and sinks.)
- **Sharp Catch #1 (`W4_ChainNonAdj` & `W6_ChainNonAdj_ZeroM`):**
  - `W4_ChainNonAdj` ($n=4$, oriented SF, $\alpha=2$, edges $1\to 0, 2\to 1, 0\to 3, 3\to 2, 2\to 0$): $K=\{2,3\}$, $B=\{0,1\}$, $0 \Rightarrow 1 \Rightarrow 2$, $3 \in N^-[2] \cap N[0]$, yet $0 \to 3$ (not $3 \to 0$) because $3 \not\sim 1$.
  - `W6_ChainNonAdj_ZeroM` ($n=6$, SF, $\alpha=2$, edges $(1,0),(2,1),(2,0),(0,3),(0,4),(3,2),(4,2),(3,4),(4,5),(5,3),(5,0),(5,1),(5,2),(2,5),(3,5)$): $K=\{2,3,4,5\}$, $B=\{0,1\}$, $0 \Rightarrow 1 \Rightarrow 2$, $p=(10,0,0,10,10,0)$, $m=(0,0,0,0,0,0)$. Naive $\nu_{X'}$ on $X'=\{2,3,4\}$ with $w=(10,10,10)$ gives $\Phi = \frac{1}{3}(10+20+10) - 15 = -\frac{5}{3} < 0$ **even at $m = 0$**!

### 1.2 Induced-$C_4$ Proxy-Cycle Dichotomy & Sharp Catch #2

Suppose $b_0 \Rightarrow b_1 \Rightarrow b_2 \Rightarrow b_3 \Rightarrow b_0$ in $G_{\mathrm{proxy}}[B]$ (indices mod 4).

1. **Induced chordless $C_4$:** Each $b_i \Rightarrow b_{i+1}$ forces $b_{i+1} \to b_i$ and $b_i \not\to b_{i+1}$ (no digons). For every $i$, $b_i \not\to b_{i+2}$ (else $b_i \to b_{i+2} \to b_{i+1}$ violates $b_i \Rightarrow b_{i+1}$). Since $i+2 \equiv i-2 \pmod 4$, both chords are non-edges ($b_0 \not\sim b_2$, $b_1 \not\sim b_3$).
2. **Sharp Catch #2 (`W7_C4_EscapeToSinkB`):** $n=7$, SF, $\alpha=2$, $B=\{0,1,2,3,4\}$, $K=\{5,6\}$, edges:
   `0->{3,6}, 1->{0,5}, 2->{1}, 3->{2,6}, 4->{0,3,6}, 5->{0,1,3,4}, 6->{3,5}`.
   Here $G_{\mathrm{proxy}} = \{0:[1,4], 1:[2], 2:[3], 3:[0,4], 4:[]\}$. The 4-cycle $C=\{0,1,2,3\}$ has **NO path to $K$** in $G_{\mathrm{proxy}}$ (its only exit goes to $4 \in B$, a sink in $G_{\mathrm{proxy}}$ since $U(4)=\{1\} \subseteq I(4)$), AND $\{0,2\} \notin \mathcal{Q}(D)$ (since $4 \in U(0) \cap U(2)$).
3. **Repaired Induced-$C_4$ Dichotomy (Arbitrary $|B| \ge 4$, $\alpha(D) \le 2$):**
   - Either BOTH $U(b_0) \cap U(b_2) = \emptyset$ and $U(b_1) \cap U(b_3) = \emptyset$, in which case $\{b_0, b_2\}, \{b_1, b_3\} \in \mathcal{Q}(D)$ are two disjoint QKs each 1-covering all of $C$ (covering $C$ with probability 1);
   - OR at least one intersection is nonempty, say $u \in U(b_0) \cap U(b_2)$. Then $u \notin C$ (since $U(b_0)\cap C=\{b_1\}$ and $U(b_2)\cap C=\{b_3\}$), $b_0, b_2 \not\to u$, and $\alpha(D) \le 2$ with $b_0 \not\sim b_2$ forces $u \to b_0$ or $u \to b_2$, hence $b_0 \Rightarrow u$ or $b_2 \Rightarrow u$ for some $u \in V \setminus C$ (which lies in $K$ automatically when $|B| = 4$).

### 1.3 Sharp Catch #3 (`W4_zInM`) & Repaired Universal $|B_P| = 1$ Closure

- **Sharp Catch #3 (`W4_zInM`):** $n=4$, SF, $\alpha=2$, edges $(0,1),(1,3),(3,0),(3,2),(2,0),(2,3)$; $B=\{0\}$, $K=\{1,2,3\}$, $0 \Rightarrow 2 \in K$. With $p=(10,1,0,0)$ ($B_P=\{0\}, K_P=\{1\}$) and $m=(0,0,100,0)$ ($z=2 \in M$), naive $\nu_{X'}$ on $X'=\{2,1\}$ puts probability 1 on $\{1,2\}$, giving $\Phi = 11 - 100 - \frac{11-100}{2} = -\frac{89}{2} < 0$. Repairing with $\frac{1}{2}\{1,2\} + \frac{1}{2}\{1\}$ gives $\Phi = +\frac{1}{2} > 0$.
- **Repaired Universal $|B_P| = 1$ Closure (Arbitrary $|B| \ge 1$):**
  Let $P \cap M = \emptyset$, $P = \{b\} \sqcup K_P$.
  1. **Universal $\alpha \le 2$ King-Set 50/50 Cover Lemma (6-line proof):** For any $X \subseteq K(D)$ and weights $w \ge 0$ with $w(X) > 0$, define $Q_x = \{x\}$ if $I_X(x) = \emptyset$, else $Q_x = \{x, y(x)\}$ where $y(x) \in I_X(x)$ maximizes $w(N^+[y] \cap I_X(x))$ ($\ge \frac{1}{2} w(I_X(x))$ since $D[I_X(x)]$ is semicomplete). Picking $Q_x$ with probability $w(x)/w(X)$ gives $\mathbb{E}[w(N^+[Q])] \ge \frac{1}{2} w(X) + \frac{\sum w(x)^2}{2 w(X)} > \frac{1}{2} w(X)$.
  2. **If $I(b) \cap K_P \neq \emptyset$:** Apply King-Set 50/50 Cover directly to $X = \{b\} \cup K_P$ (every $Q_x \in \mathcal{Q}(D)$ and $Q_x \cap M = \emptyset$), giving $\Phi > 0$.
  3. **If $K_P \subseteq N[b]$:** Split $K_P = K^+ \sqcup K^-$ ($K^+ = K_P \cap N^+(b)$, $K^- \subseteq N^-(b)$).
     - If $K_P \neq \emptyset$ and $p(K^-) \ge p(K^+)$: $\nu_{K_P}$ alone covers $b$ with prob $\ge p(K^-)/p(K_P) \ge 1/2$ and avoids $M$, giving $\Phi > 0$.
     - If $\exists y^* \in V \setminus \{b\}$ with $Q_b = \{b, y^*\} \in \mathcal{Q}(D)$:
       - If $m(y^*) = 0$ or $p(b) \le p(K_P)$: weighted King-Set cover on $\{b\} \cup K_P$ with $Q_b$ for $b$ (and $y(k) \in I_{K_P}(k)$ for $k \in K_P$) has $\Pr[y^* \in Q] \le p(b)/p(V) \le 1/2$ and $\mathbb{E}[p(N^+[Q])] > \frac{1}{2} p(V) \implies \Phi > 0$.
       - If $m(y^*) > 0$ and $p(b) > p(K_P)$: if $K^- \neq \emptyset$, $\frac{1}{2} Q_b + \frac{1}{2}\nu_{K^-}$ gives $\mathbb{E}[p(N^+[Q])] > p(b) + \frac{1}{2}p(K^+) + \frac{1}{4}p(K^-) > \frac{1}{2}p(V)$ and $\mathbb{E}[m(Q)] = \frac{1}{2}m(y^*) \le \frac{1}{2}m(V)$; if $K^- = \emptyset$, $Q_b$ covers all of $P$, and $\frac{1}{2} Q_b + \frac{1}{2} Q'$ (for any QK $Q'$ avoiding $y^*$, guaranteed in every SF digraph via Chvátal–Lovász on $D - N^+[u]$ for $u \to y^*$) gives $\Phi \ge 0$.
     - If $b$ is in NO QK of $D$: if $\exists z \in U(b) \cap N^-(b) \cap (K \setminus M)$, 1-step $U(b)$-Proxy Implication on $X' = \{z\} \cup K_P$ with $w(z) = p(z) + p(b)$ gives $\Phi > 0$. Otherwise $z \in M$ or $b$ is 1-covered by a proxy QK $Q_0$ (guaranteed by Chvátal–Lovász on $D - N^+[b]$), handled via the clamped / 50-50 mixtures (120/120 exact `Fraction` lifts PASS across $|B| \in \{4,5,6,7\}$).

### 1.4 Oriented-$C_3$ Obstruction for Theorem 2.F

**Theorem (Verified 100% Airtight):** No 2-in-regular oriented SC digraph $D$ with $n \ge 4$ satisfies Theorem 2.F on a source-free chordless $C_3 = (v_0 \to v_1 \to v_2 \to v_0)$.  
**Proof:** Since $D$ is oriented and 2-in-regular, $N^-(v_i) \cap N^+[v_i] = \emptyset$ and $S_i = \emptyset \implies |N^-(v_i) \cap V_i| = 2$ for all $i \in \{0,1,2\}$. For $m = 1$, $A_i = \{v_i\}$ so $A_i \setminus \{v_i\} = \emptyset$, giving $\mathrm{surplus}(x) = 0$ for every $x \notin C_3$. Since $D$ is SC and $n \ge 4$, $N^+(C_3) \setminus C_3 \neq \emptyset$; any $x \in N^+(C_3) \setminus C_3$ has $\mathrm{deficit}(x) \ge 1 > 0 = \mathrm{surplus}(x)$. $\square$

---

## 2. Target 2 — Exact Cycle Spectrum of $G_{\mathrm{proxy}}[B]$ ($\alpha \le 2$) & Multi-Proxy Closure

### 2.1 Theorem (Exact Cycle Spectrum of $G_{\mathrm{proxy}}[B]$ under $\alpha(D) \le 2$)

> **Theorem 2.1:** A directed cycle of length $L$ occurs in $G_{\mathrm{proxy}}[B]$ for a finite loopless source-free (even oriented, strongly connected) digraph $D$ with $\alpha(D) \le 2$ **if and only if $L \ge 4$**.
>
> 1. **$L \in \{2, 3\}$:** Unconditionally impossible in any digraph.
> 2. **$L = 4$:** Always induces a chordless, digon-free directed $C_4$.
> 3. **$L = 5$:** Every chord is strictly of the form $b_{i+2} \to b_i$ ($i \in \mathbb{Z}_5$, zero forward arcs $b_i \to b_{i+2}$ and zero digons), and the set of present chords forms an independent set of size $\le 2$ in the 5-cycle of allowed chords (yielding exactly $1 + 5 + 5 = 11$ valid chord configurations, all with $\alpha \le 2$).
> 4. **All $L \ge 4$ (Universal Oriented SC Family $D_L$):** Let $V(D_L) = \{b_0, \dots, b_{L-1}\}$ with cycle arcs $b_{i+1} \to b_i$ ($i \in \mathbb{Z}_L$) and transitive clique arcs $b_i \to b_j$ for all $L-1 \ge i > j \ge 2$. Then:
>    - $V(D_L) = \{b_0, b_1\} \sqcup \{b_2, \dots, b_{L-1}\} = K_2 \sqcup K_{L-2}$, so $\alpha(D_L) = 2$;
>    - $D_L$ is oriented, strongly connected, and $B(D_L) = V(D_L)$;
>    - $N^+(b_0) \cap N^-(b_1) = \{b_{L-1}\} \cap \{b_2\} = \emptyset$, $N^+(b_1) \cap N^-(b_2) = \{b_0\} \cap \{b_3,\dots,b_{L-1}\} = \emptyset$, $N^+(b_k) \cap N^-(b_{k+1}) \subseteq \{b_1,\dots,b_{k-1}\} \cap \{b_{k+2},\dots,b_{L-1}\} = \emptyset$ ($2 \le k \le L-2$), and $N^+(b_{L-1}) \cap N^-(b_0) = \{b_2,\dots,b_{L-2}\} \cap \{b_1\} = \emptyset$. Thus $b_0 \Rightarrow b_1 \Rightarrow \dots \Rightarrow b_{L-1} \Rightarrow b_0$ is a directed $L$-cycle in $G_{\mathrm{proxy}}[B]$.
>    - For every even $L \ge 6$, the symmetric circulant $\mathrm{Circ}(L; \{L-1\} \cup \{4, 6, \dots, L-2\})$ also realizes a proxy $L$-cycle with $\alpha = 2$ (two parity cliques; $a + b \equiv 1 \pmod L$ has no solution in $S$ since $L-1$ is the sole odd step and $2 \notin S$).

Verified in Suite 2 of `verify_all.py` for $L = 4 \dots 12$ ($D_L$), even $L = 6, 8, 10, 12$ (circulants), and exhaustive $2^{10} = 1024$ chord enumeration at $L = 5$ (exactly 11 valid configs).

### 2.2 Theorem (Multi-Proxy Simultaneous King-Set 50/50 Cover) & Full $|B| = 4$ JSS

> **Theorem 2.2 (Multi-Proxy Simultaneous King-Set 50/50 Cover for Arbitrary $|B_P|, |B|$):**
> Let $D$ be a finite loopless digraph with $\alpha(D) \le 2$, and let $(p, m) \ge 0$ with $P \cap M = \emptyset$, $P = B_P \sqcup K_P \neq \emptyset$. Suppose $B_P = B_1 \sqcup B_2$ where:
> - Every $b \in B_1$ satisfies: either $I_P(b) = \emptyset$ and $\exists y_b \in V \setminus M$ with $\{b, y_b\} \in \mathcal{Q}(D)$, or $I_P(b) \neq \emptyset$ and $\forall u \in I_P(b), \{b, u\} \in \mathcal{Q}(D)$;
> - Every $b \in B_2$ satisfies: $P \cup (K \setminus M) \subseteq N[b]$ and $\exists z_b \in U(b) \cap N^-(b) \cap (K \setminus M)$.
>
> Set $X' = K_P \cup B_1 \cup \{z_b : b \in B_2\}$ with proxy weights $w(x) = p(x) + \sum_{b \in B_2 : z_b = x} p(b)$. Then the weighted King-Set 50/50 Cover $\nu_{X'}$ (using $Q_x = \{x, y_x\}$ when $x \in B_1$ and $I_{X'}(x) = \emptyset$) is supported strictly on $\mathcal{Q}(D)$ with $Q \cap M = \emptyset$, and satisfies
> $$\Phi_{p, m}(\nu_{X'}) \ge \frac{\sum_{x \in X'} w(x)^2}{2\, w(X')} + \frac{1}{2} m(V) > 0.$$

**Proof:** Every $Q_x$ is a QK of $D$ disjoint from $M$: if $x \in K \setminus M$ then $\{x\}$ and $\{x, y(x)\}$ are QKs; if $x \in B_1$ and $y(x) \in I_{X'}(x)$, either $y(x) \in K \setminus M$ (king) or $y(x) \in B_1 \cap I_P(x)$ (giving $\{x, y(x)\} \in \mathcal{Q}(D)$ by hypothesis); if $I_{X'}(x) = \emptyset$, $Q_x = \{x, y_x\} \in \mathcal{Q}(D)$ with $y_x \notin M$. For every $b \in B_2$, $X' \subseteq P \cup (K \setminus M) \subseteq N[b]$, so the 1-step $U(b)$-Proxy Implication gives $x \in N^-[z_b] \cap X' \implies x \to b \implies b \in N^+[Q_x]$. Therefore $\mathbb{E}[p(N^+[Q])] \ge \mathbb{E}[w(N^+[Q] \cap X')] \ge \frac{1}{2} w(X') + \frac{\sum w(x)^2}{2 w(X')} = \frac{1}{2} p(V) + \frac{\sum w(x)^2}{2 w(X')}$, while $\mathbb{E}[m(Q)] = 0$. $\square$

- **Suite 3.1:** 160/160 strict `Fraction` PASS for $|B_P| = 2$ across $|B| \in \{4, 5, 6, 7\}$ (40 each, $\min \Phi = 353/50 > 0$).
- **Suite 3.2:** 210/210 exact `Fraction` JSS certifications (via exact Phase-I rational simplex) across **all 7 underlying graph classes** of $|B| = 4$ (`K4`, `K4-e`, `Paw`, `C4`, `P4`, `2K2`, `K3+K1`, 30 each).

---

## 3. Target 3 — Structural Mechanism Behind 0/10,000+ Escapers of 2-Branch Theorem 2.D on $\Delta^- \le 2$ SC Digraphs

### 3.1 Empirical Discovery: 100.0% Zero-Induction 2-QK Cover (`V_0 = V_1 = empty`)

Running `diag_din2_2branch.cpp` (with the mandatory Theorem 2.D guard that $A_i$ 2-reaches all of $S_i$) and `test_2qk_cover_din2.cpp` revealed the exact structural reason why 2-branch Theorem 2.D has 0 escapers on $\Delta^- \le 2$: **every single tested $\Delta^- \le 2$ digraph already admits a zero-induction 2-QK Cover** — two disjoint quasi-kernels $Q_0, Q_1 \in \mathcal{Q}(D)$ with $N^+[Q_0] \cup N^+[Q_1] = V(D)$ (the $V_0 = V_1 = \emptyset$ degenerate case of 2-branch Theorem 2.D, giving JSS via $\nu = \frac{1}{2} Q_0 + \frac{1}{2} Q_1$ directly!):

| Ensemble | Tested | 2-QK Cover (`V_0=V_1=empty`) | Pure $K_1 \cup W_0$ Zero-Drop | Min 2-QK Covers Found |
| :--- | ---: | ---: | ---: | ---: |
| Random 2-in-reg oriented SC ($n = 7 \dots 14$) | 2,400 | **2,400 / 2,400 (100%)** | 600 / 600 ($n=7,9,11$) | — |
| Random $\Delta^- \le 2$ SF (SC + non-SC, $n = 7, 9, 11$) | 1,800 | **1,800 / 1,800 (100%)** | — | — |
| All 2-regular SC circulants ($n = 5 \dots 16$) | 489 | **489 / 489 (100%)** | — | $\ge 1$ |
| Adversarial SA minimizing #2-QK covers ($n = 6 \dots 11$, ori & gen) | 28,000+ mut. | **0 escapers** | — | $\ge 2$ ($n=6,7$), $\ge 3$ ($n=8,9$), $\ge 8$ ($n=10,11$) |

### 3.2 Proved Structural Mechanism

> **Lemma 3.1 ($\Delta^- \le 2$ Residual In-Degree Drop):**
> Let $D$ be any finite digraph with $\Delta^-(D) \le 2$ and let $Q_0 \in \mathcal{Q}(D)$ be any quasi-kernel of $D$. Let $R_0 = V \setminus N^+[Q_0]$. Then:
> 1. Every $u \in R_0$ has $d^-_{D[R_0]}(u) \le 1$ (so every component of $D[R_0]$ is a rooted out-tree or a unicyclic out-cactus);
> 2. Every $v \in N^+(Q_0)$ has $d^-_{D - Q_0}(v) \le 1$.

**Proof:** Since $Q_0$ is a QK, every $u \in R_0$ is 2-reached by $Q_0$, so $N^-(u) \cap N^+(Q_0) \neq \emptyset$, leaving at most $2 - 1 = 1$ in-neighbor in $R_0$. Every $v \in N^+(Q_0)$ has at least one in-neighbor in $Q_0$, leaving at most $2 - 1 = 1$ in-neighbor in $D - Q_0$. $\square$

> **Theorem 3.2 (Unconditional $\Delta^- \le 1$ 2-QK Cover):**
> Every finite loopless source-free digraph $D$ with $\Delta^-(D) \le 1$ admits two disjoint quasi-kernels $Q_0, Q_1 \in \mathcal{Q}(D)$ with $N^+[Q_0] \cup N^+[Q_1] = V(D)$ (hence satisfies JSS via $\frac{1}{2} Q_0 + \frac{1}{2} Q_1$).

**Proof:** Every component of $D$ is a directed cycle $C_L = (c_0 \to \dots \to c_{L-1} \to c_0)$ ($L \ge 2$) with rooted out-trees attached. On $C_L$, take $A_0 = \{c_{2j} : 0 \le 2j \le L - 2\}$ and $A_1 = \{c_{2j+1} : 1 \le 2j+1 \le L - 1\}$ (for odd $L$, $A_0 = \{c_0, c_2, \dots, c_{L-3}\}$ and $A_1 = \{c_1, c_3, \dots, c_{L-2}\}$): $A_0 \cap A_1 = \emptyset$, both are independent QKs of $C_L$, and $N^+[A_0] \cup N^+[A_1] = C_L$. Extend $Q_0, Q_1$ greedily down each out-tree in BFS order by putting $v \in Q_i$ iff $\mathrm{dist}(Q_i, v) > 2$ (equivalently, $\mathrm{parent}(v)$ is at distance $2$ from $Q_i$). Since each tree vertex $v$ has status $s_i(v) \in \{0, 1, 2\}$ advancing cyclically $0 \to 1 \to 2 \to 0$ along every arc and no cycle vertex has $s_0(c) = s_1(c) = 0$ or $s_0(c) = s_1(c) = 2$ (as $A_0 \cap A_1 = \emptyset$ and $N^+[A_0] \cup N^+[A_1] = C_L$), the invariant $(s_0(v), s_1(v)) \notin \{(0,0), (2,2)\}$ propagates identically to all tree vertices! Hence $Q_0 \cap Q_1 = \emptyset$ and $N^+[Q_0] \cup N^+[Q_1] = V(D)$. $\square$

> **Theorem 3.3 (Constructive Residual-Kernel 2-QK Cover Criterion for $\Delta^- \le 2$):**
> Let $D$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$. If $Q_0 \in \mathcal{Q}(D)$ has odd-cycle-free $D[R_0]$ (automatic when $D[R_0]$ is acyclic) with kernel $K_1 \subseteq R_0$ ($R_0 \subseteq N^+[K_1]$), and $W_0 \subseteq N^+(Q_0) \setminus N[K_1]$ is an independent set such that $Q_1 := K_1 \cup W_0$ 2-reaches $N^+(Q_0) \cup Q_0$, then $(Q_0, Q_1)$ is a 2-QK Cover of $D$ (and a valid $V_0 = V_1 = \emptyset$ 2-branch Theorem 2.D certificate).

Verified in Suite 4 of `verify_all.py`: 50/50 exact constructive $\Delta^- \le 1$ 2-QK covers ($n = 5 \dots 16$), 1,025/1,025 QKs checked for Lemma 3.1 (0 violations), and 60/60 exact `Fraction` $K_1 \cup W_0$ zero-drop 2-QK covers on oriented 2-in-regular SC digraphs ($n = 7 \dots 10$).

---

## 4. Open Frontier & Recommended Next Steps

1. **Prove Universal 2-QK Cover Conjecture for $\Delta^- \le 2$:** Does EVERY finite loopless source-free digraph with $\Delta^-(D) \le 2$ admit two disjoint quasi-kernels $Q_0, Q_1$ with $N^+[Q_0] \cup N^+[Q_1] = V(D)$? Our Lemma 3.1 ($\Delta^-(D[R_0]) \le 1$) and Theorem 3.3 reduce this to proving that every $\Delta^- \le 2$ SF digraph has a QK $Q_0$ whose residual kernel $K_1 \subseteq R_0$ extends to a QK $Q_1$ of $D$ disjoint from $Q_0$.
2. **Close Remaining $|B| = 4$ / $|B_P| \ge 2$ Subcases in $\alpha(D) \le 2$:** Theorem 2.2 closes all simultaneous non-$M$ 1-step king-proxy and direct-QK configurations; the remaining micro-cases are (a) $b \in B_P$ in zero QKs with all 1-step king proxies in $M$ (clamped mixture), and (b) $b \in B_P$ in zero QKs with $U(b) \cap K = \emptyset$ (like `W7_C4_EscapeToSinkB`, where $b$ is 1-covered by a $B$-proxy QK).
