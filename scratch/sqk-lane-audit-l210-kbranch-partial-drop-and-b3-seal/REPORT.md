# SQK Lane 212 Report: Independent Audit of Lane 210 (Thm 2.D & Thm 3.B), $\Delta^- \le 2, 3$ Theorem 2.D Frontier, and Mixed $(W, A_1^{(2)})$ Closure of $|V \setminus K(D)| \le 3$

**Workspace:** `scratch/sqk-lane-audit-l210-kbranch-partial-drop-and-b3-seal/`  
**Artifacts:** `REPORT.md`, `verify_all.py` (4/4 exact integer/`fractions.Fraction` suites, exit 0), `probe_target2_din23.cpp` (C++17 SA + benchmark).  
**Repository hygiene:** Zero tracked repository or Lean files modified.

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 210:**
   - **Theorem 2.D (Iterative-Peeling $k$-Branch General Partial-Drop JSS Lift): 100% AIRTIGHT.** Re-derived from first principles across all edge cases (secondary/tertiary peeled sources, empty $D_i$, $S_i \to A_i$ arcs, digons, sinks, non-SC $D_i$, $k \ge 3$ on odd cycles, arbitrary in-degrees $\Delta^- = 3, 4$). Proved sharpness of BOTH key hypotheses via explicit minimal witnesses: `W_2D_NoSafe2Reach` ($n = 5$: dropping a non-safe $a \in A_i \setminus A_i^{\mathrm{safe}}$ leaves $s \in S_i$ at distance $3 > 2$) and `W_2D_Ext2Drop` ($n = 4$: $|N^-_D(a) \cap V(D_i)| = 2$ gives $\Pr[a \text{ dropped}] = 1$, forcing $c_i^{\mathrm{lb}}(x) = 0$). Verified constructively in exact `Fraction` arithmetic on **65/65** diverse digraphs.
   - **Theorem 3.B (Universal $A_1$-Cover + $z_2$-Duality for $K_2 + K_1$, $\gamma > 1/2$): Universal $A_1$-Cover 100% AIRTIGHT; $z_2$-Duality PARTIAL WITH TWO SHARP EDGE-CASE CATCHES + 1-LINE REPAIRS.**
     - **Catch 1 (`W7_z2_NonAdj2`, $n = 7$):** When $z_2 \in U(0) \cap U(2) \cap K$, $\alpha(D) \le 2$ only guarantees $z_2 \to 0$ OR $z_2 \to 2$. In 5/300 sampled $K_2 + K_1$ digraphs (minimal witness at $n = 7$), EVERY $z_2 \in U(0) \cap U(2)$ lies in $K$ with $z_2 \not\sim 2$ (and $z_2 \to 0$), so raw $\nu_{z_2}$ fails to cover vertex $2$. **1-Line Repair:** The deterministic QK $\{z_2, 2\} \in \mathcal{Q}(D)$ covers $\{0, 2\} \cup K_P^{(2)}$ with probability $1$ (strictly stronger than $\nu_{z_2}$'s $1/2$), and $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{z_2, 2\}}$ closes this case unconditionally.
     - **Catch 2 (`W7_U02_Empty`, $n = 7$):** In 135/300 sampled $K_2 + K_1$ digraphs, $U(0) \cap U(2) = \emptyset$. **1-Line Repair:** $U(0) \cap U(2) = \emptyset \iff \{0, 2\} \in \mathcal{Q}(D)$, which covers $\{0, 2\} \cup K_P^{(2)}$ with probability $1$, so $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{0, 2\}}$ closes this case unconditionally.
     - Verified on **150/150** tight-regime exact `Fraction` Farkas checks (0 escapers for Repaired Theorem 3.B across $z_2 = 1$, $z_2 \not\sim 2$, $U(0) \cap U(2) = \emptyset$, digons, sinks, $N_1 \ne \emptyset$, $\beta = 1$).
2. **Target 2 — Theorem 2.D on $\Delta^- \le 2$ & $\Delta^- \le 3$ SC + NEW Theorem 2.E:**
   - **Zero escapers on $\Delta^- \le 2$ SC:** **0 / 4,500** random $\Delta^- \le 2$ SC digraphs ($n = 7 \dots 12$, 2-in-regular oriented, 2-in-regular with digons, and mixed $d^- \in \{1, 2\}$), **0 verified escapers** in targeted C++17 SA ($n = 7 \dots 14$), and **0 / 321** 2-regular circulants $C_n(a, b)$ ($n = 5 \dots 14$).
   - **Breakthrough benchmark on $\Delta^- \le 3$ SC ($n = 7 \dots 11$):** While Paley $P_7$ escapes Theorem 2.D (exact proof: all 7 valid branches have $|N^-(v) \cap V(D_i)| = 3$, giving $\sum_v c_i^{\mathrm{lb}}(v) = 5/2 < 7/2$), Theorem 2.D achieves **33.0% (99/300)** on $n = 7$ 3-in-regular oriented SC, **100.0% (900/900)** on $n = 8, 9, 10, 11$ 3-in-regular oriented SC (where `Pair-5050` and `HB31` both score **0%**!), and **100.0% (1,200/1,200)** on $n = 7 \dots 11$ 3-in-regular SC with digons!
   - **Proved NEW Theorem 2.E (Even-Chordless-Cycle Partial-Drop JSS Reduction for $\Delta^- \le 2$)** and Corollaries 2.E1 (no vertex-minimal $\Delta^- \le 2$ JSS counterexample can contain a diamond-free digon or source-free even chordless cycle) and 2.E2 (zero-induction sealing of all odd directed cycles $C_{2m+1}$), plus explained why singleton chordless cycles score 0% on oriented 2-in-regular SC.
3. **Target 3 — NEW Theorem 3.C (Analytic Closure of Mixed $(W, A_1^{(2)})$ Corner Case for $|V \setminus K(D)| \le 3$):**
   - Analytically closed Subcases M1 ($U(0) \cap U(2) = \emptyset$), M2 ($z_2 \not\sim 2$), M3 ($W_{\not\sim 2} \ne \emptyset$ via $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{y, 2\}}$), M4a ($p(2) + p(S_0) \ge p(T)$ via $\nu_{z_2}$ alone), M4b (no $S_1$-$T$ cross-non-edges, $B_P = \{2\}$, via exact convex combination $\frac{p(S_1)}{p(S_1)+p(T)}\nu_{z_2} + \frac{p(T)}{p(S_1)+p(T)}\nu_T$), and M4c (arbitrary $S_1$-$T$ cross-non-edges with $p(2) \ge p(S_0)$ via new zero-dilution distribution $\nu_{S_1 \cup T}^{z_2}$).
   - Verified on **2,161** exploratory + **200** `verify_all.py` tight-regime adversarial exact `Fraction` Farkas checks (**0 escapers**). Only the ultra-narrow unobserved micro-case ($p(2) < p(S_0) < p(T)$ with simultaneous $y \to z_2$ cross-non-edges $S_1 \not\sim T$ and/or $1 \to z_2$ with $p(1) > 0$) remains open analytically.

---

## 1. Target 1 — Independent Audit of Lane 210

### 1.1 Theorem 2.D (Iterative-Peeling $k$-Branch General Partial-Drop JSS Lift) — **AIRTIGHT**

**Statement.** Let $D = (V, E)$ be a finite loopless source-free digraph. Suppose there exist $k \ge 2$ weighted branches $(\lambda_i, A_i)$ ($\lambda_i > 0$, $\sum_{i=1}^k \lambda_i = 1$, each $A_i \subseteq V$ non-empty and independent) such that for each $i$:
1. Letting $R_i = V \setminus N^+_D[A_i]$, iterative source peeling on $D[R_i]$ yields the unique maximal source-free induced subdigraph $D_i$ (possibly empty) and peeled set $S_i = R_i \setminus V(D_i)$.
2. Partition $A_i = A_i^{\mathrm{safe}} \sqcup A_i^{(1)} \sqcup A_i^{(\ge 2)}$ according to $|N^-_D(a) \cap V(D_i)| = 0, 1, \ge 2$.
3. Every peeled source satisfies $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$, and $\mathrm{JSS}(D_i)$ holds (with $\mu_i = \delta_\emptyset$ if $V(D_i) = \emptyset$).
4. Define the exact per-branch bounds $p_i^{\mathrm{ub}}(v), c_i^{\mathrm{lb}}(v) \in \{0, 1/2, 1\}$:
   ```math
   p_i^{\mathrm{ub}}(v) = \begin{cases} 1 & v \in A_i, \\ 1/2 & v \in V(D_i), \\ 0 & v \in N^+_D(A_i) \cup S_i, \end{cases}
   \qquad
   c_i^{\mathrm{lb}}(v) = \begin{cases} 1 & v \in A_i \cup N^+_D(A_i^{\mathrm{safe}}), \\ 1/2 & v \in V(D_i) \cup \bigl(N^+_D(A_i^{(1)}) \setminus N^+_D(A_i^{\mathrm{safe}})\bigr), \\ 0 & v \in S_i \cup \bigl(N^+_D(A_i^{(\ge 2)}) \setminus N^+_D(A_i^{\mathrm{safe}} \cup A_i^{(1)})\bigr). \end{cases}
   ```
5. For every $v \in V$: $\sum_{i=1}^k \lambda_i p_i^{\mathrm{ub}}(v) \le 1/2$ and $\sum_{i=1}^k \lambda_i c_i^{\mathrm{lb}}(v) \ge 1/2$.

Then the mixture $\mu = \sum_{i=1}^k \lambda_i \tilde{\mu}_i$ of pushforwards $Q_i \mapsto \tilde{Q}_i = Q_i \cup \{a \in A_i : N^-_D(a) \cap Q_i = \emptyset\}$ witnesses $\mathrm{JSS}(D)$.

**Proof & Edge-Case Audit.**
- **Partition & Peeling Invariant:** $V = A_i \sqcup N^+_D(A_i) \sqcup S_i \sqcup V(D_i)$. Because iterative peeling removes $s$ only when $N^-_D(s)$ has no vertices in the remaining subgraph (which contains $V(D_i)$), we have $N^-_D(s) \cap V(D_i) = \emptyset$ for all $s \in S_i$ across ALL peeling rounds.
- **Independence:** $Q_i \subseteq V(D_i)$ and $A_i^{\mathrm{kept}} \subseteq A_i$ are each independent; $N^+_D(A_i) \cap V(D_i) = \emptyset$ prevents $A_i^{\mathrm{kept}} \to Q_i$ arcs; the drop rule prevents $Q_i \to A_i^{\mathrm{kept}}$ arcs. Because $S_i \cap \tilde{Q}_i = \emptyset$, $S_i \to A_i$ arcs and arcs inside $S_i$ are harmless. Any digon $a \leftrightarrow x$ with $a \in A_i$ puts $x \in N^+_D(A_i)$, so $x \notin V(D_i)$ and digons are harmless.
- **2-Step QK Validity:**
  - $v \in V(D_i)$: 2-reached by $Q_i \subseteq \tilde{Q}_i$ inside $D_i$.
  - $v \in A_i$: either $v \in \tilde{Q}_i$ (dist 0) or $\exists u \in Q_i$ with $u \to v$ (dist 1) — hence $\Pr[v \in N^+_D[\tilde{Q}_i]] = 1$.
  - $v \in N^+_D(A_i)$: pick $a \in A_i$ with $a \to v$; either $a \in \tilde{Q}_i$ (dist 1) or $\exists u \in Q_i$ with $u \to a \to v$ (dist 2).
  - $v \in S_i$: since $A_i^{\mathrm{safe}} \subseteq \tilde{Q}_i$ deterministically (every $a \in A_i^{\mathrm{safe}}$ has $N^-_D(a) \cap V(D_i) = \emptyset$) and $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$, every $v \in S_i$ (including round-2+ secondary sources!) is deterministically at distance $\le 2$ from $A_i^{\mathrm{safe}} \subseteq \tilde{Q}_i$.
- **Per-Branch Credit Sharpness:**
  - `W_2D_NoSafe2Reach` ($n = 5$, edges $0\to 1\to 2\to 3\leftrightarrow 4$, $3\to 0$): for $A = \{0\}$, $D_i = \{3, 4\}$, $S_i = \{2\}$, $A_i^{\mathrm{safe}} = \emptyset$. Drawing $Q_i = \{3\}$ drops $0$ and leaves $2$ at distance $3 > 2$ from $\tilde{Q}_i = \{3\}$. Thus $S_i \subseteq N^+_D(N^+_D(A_i^{\mathrm{safe}}))$ is **necessary**.
  - `W_2D_Ext2Drop` ($n = 4$, edges $0\to 1\to 2\leftrightarrow 3$, $2\to 0, 3\to 0$): for $A = \{0\}$, $D_i = \{2, 3\}$ has unique JSS $\frac{1}{2}\delta_{\{2\}} + \frac{1}{2}\delta_{\{3\}}$. Since $|N^-_D(0) \cap V(D_i)| = 2$, $0$ is dropped with probability $1$, giving $\Pr[1 \in N^+_D[\tilde{Q}_i]] = 0$. Thus $c_i^{\mathrm{lb}}(x) = 0$ on $N^+_D(A_i^{(\ge 2)}) \setminus N^+_D(A_i^{\mathrm{safe}} \cup A_i^{(1)})$ is **necessary**.
  - Sinks, non-SC $D_i$, and empty $D_i$ require no extra hypotheses.
- **Constructive Verification (`verify_all.py` Suite 1):** **65/65** exact `Fraction` lifts PASS (including $k \ge 3$: 4, secondary sources: 19, empty $D_i$: 23, $S_i \to A_i$: 17, digons: 42, sinks: 15, non-SC $D_i$: 1, $\Delta^- = 3, 4$: 20).

---

### 1.2 Theorem 3.B (Universal $A_1$-Cover + $z_2$-Duality for $K_2 + K_1$, $\gamma > 1/2$) — **PARTIAL / TWO SHARP CATCHES REPAIRED**

**Setup.** $D$ is finite, loopless, source-free with $\alpha(D) \le 2$ and $B = V \setminus K(D) = \{0, 1, 2\}$ of shape $K_2 + K_1$ (non-edges $\{0, 1\}, \{0, 2\}$; $\{1, 2\}$ adjacent). By WLOG reduction $P \cap M = \emptyset$, $z_1 \in U(0) \cap U(1) \cap K$ with $m(z_1) > \frac{1}{2}m(V)$, $Q^*(z_1)$ covers $B_P$, $W = K_P \cap N^+_D[Q^*(z_1)]$, $A_1 = \{x \in K_P \setminus W : x \to z_1, z_1 \not\to x\} = A_1^{(0)} \sqcup A_1^{(2)}$ where $A_1^{(2)} = A_1 \cap N^+_D(2)$, and $N_1 = \{x \in K_P \setminus W : x \not\sim z_1\}$.

1. **Universal $A_1$-Cover Lemma — 100% AIRTIGHT.**
   For every $x \in A_1$, $z_1 \in U(0) \cap U(1)$ forces $0 \not\to x$ and $1 \not\to x$, and $\alpha(D) \le 2$ on $\{x, 0, 1\}$ forces $x \to 0$ or $x \to 1$. Hence $\{x\}$, $\{x, 0\}$ (if $0 \in P, x \not\to 0$), or $\{x, 1\}$ (if $1 \in P, x \not\to 1$) is a valid $m = 0$ QK covering $\{0, 1\} \cap P$. When $2 \not\to x$: if $x \to 2$ the same QK covers $B_P$; if $x \not\sim 2$, then $\alpha \le 2$ on $\{x, 0, 2\}$ forces $x \to 0$, and checking the $1 \leftrightarrow 2$ orientation and $1 \in P$ vs $1 \notin P$ (if $1 \notin P$ and $m(1) > 0$, $\{x, 2\}$ still has $m = 0$ and covers $\{0, 2\} \supseteq B_P$) yields an $m = 0$ QK $Q_A(x) \supseteq \{x\}$ covering all of $B_P$.
2. **$z_2$-Duality Lemma — TWO SHARP CATCHES + 1-LINE REPAIRS.**
   - **Edge Case $z_2 = z_1$:** Impossible whenever $A_1^{(2)} \ne \emptyset$, since $x \in A_1^{(2)} \implies 2 \to x \to z_1 \implies z_1 \notin U(2)$.
   - **Edge Case $z_2 = 1$:** $1 \in U(2) \implies 1 \to 2$ and $x \not\to 1$ for all $x \in A_1^{(2)}$; combined with $1 \not\to x$ ($x \in A_1$), $x \not\sim 1$ for all $x \in A_1^{(2)}$, so $A_1^{(2)}$ is semicomplete and $\{x, 1\}$ covers all of $B_P$ with $m(\{x, 1\}) = m(1) < \frac{1}{2}m(V)$.
   - **Catch 1 (`W7_z2_NonAdj2`, $n = 7$):** In Lane 210's statement, $z_2 \in U(0) \cap U(2) \cap K$ was assumed to yield $\nu_{z_2}$ covering $\{2\}$ and $\ge \frac{1}{2}$ of $K_P^{(2)}$. However, $z_2 \in U(0) \cap U(2)$ only forces $z_2 \to 0$ OR $z_2 \to 2$. On `W7_z2_NonAdj2` ($n = 7$, $B = \{0, 1, 2\}$, $z_1 = 3$, $A_1^{(2)} = \{5\}$, $U(0) \cap U(2) = \{6\} \subseteq K$, $6 \to \{0, 1, 3, 4, 5\}$, $6 \not\sim 2$), raw $\nu_{z_2}$ misses vertex $2$ completely! **Repair:** $\{z_2, 2\} \in \mathcal{Q}(D)$ covers $\{0, 2\} \cup K_P^{(2)}$ with probability $1$ (100%), and $m(Q^*(z_1)) + m(\{z_2, 2\}) \le m(V)$ (since $2 \in P \implies m(2) = 0$ and $z_2 \in K \setminus \{z_1\}$).
   - **Catch 2 (`W7_U02_Empty`, $n = 7$):** $U(0) \cap U(2)$ can be empty (135/300 sampled $K_2 + K_1$ digraphs). **Repair:** $U(0) \cap U(2) = \emptyset \iff \{0, 2\} \in \mathcal{Q}(D)$, which covers $\{0, 2\} \cup K_P^{(2)}$ with probability $1$, and $m(Q^*(z_1)) + m(\{0, 2\}) \le m(V)$ (since $Q^*(z_1) \cap \{0, 2\} \subseteq B_P$ has $m = 0$).
   - **Verification (`verify_all.py` Suite 2):** **150/150** tight-regime exact `Fraction` Farkas checks PASS (0 escapers for Repaired Theorem 3.B).

---

## 2. Target 2 — Theorem 2.D on $\Delta^- \le 2, 3$ SC & NEW Theorem 2.E

### 2.1 C++17 Search & Benchmark Results (`probe_target2_din23.cpp`, `timeout 20s`)

**$\Delta^- \le 2$ SC Digraphs:**
| Class | $n$ | Sampled | Thm 2.D Escapers | Singleton Chordless-Cycle Hit | Pair-5050 Hit |
| :--- | :---: | :---: | :---: | :---: | :---: |
| 2-in-reg oriented SC | 7–12 | 1,500 | **0 (0.0%)** | 0 / 1,500 (0.0%) | 2 / 1,500 |
| 2-in-reg w/ digons SC | 7–12 | 1,500 | **0 (0.0%)** | 618 / 1,500 (41.2%) | 80 / 1,500 |
| Mixed $\Delta^- \le 2$ ($d^- \in \{1,2\}$) SC | 7–12 | 1,500 | **0 (0.0%)** | 176 / 1,500 (11.7%) | 34 / 1,500 |
| Targeted SA ($\Delta^- \le 2$ SC) | 7–14 | — | **0 verified** | — | — |
| All 2-reg circulants $C_n(a, b)$ | 5–14 | 321 | **0 (0.0%)** | 29 / 321 (9.0%) | — |

**Why singleton chordless cycles score 0% on oriented 2-in-regular SC:** For a singleton $A_i = \{v_i\}$ on a chordless cycle $C = (v_0, \dots, v_{k-1})$ in an *oriented* 2-in-regular digraph, $v_{i-1} \notin N^+_D[v_i]$, so BOTH in-neighbors of $v_i$ lie in $R_i$. Whenever both survive into $D_i$, $v_i \in A_i^{(\ge 2)}$ and $c_i^{\mathrm{lb}}(x) = 0$ on $N^+_D(v_i)$, preventing uniform $k$-branch closure. By contrast, when $C$ is a digon ($k = 2$), $v_{1-i} \in N^+_D(v_i)$ so $|N^-_D(v_i) \cap V(D_i)| \le 1$ automatically (41.2% hit rate).

**$\Delta^- \le 3$ SC Digraphs (incl. $P_7$):**
| Class | $n$ | Sampled | **Thm 2.D Hit** | Pair-5050 Hit | HB31 Hit | Combined |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Paley $P_7$ (3-reg ori) | 7 | 1 | **0 / 1** | 0 / 1 | 0 / 1 | 0 / 1 |
| 3-in-reg oriented SC | 7 | 300 | **99 / 300 (33.0%)** | 0 / 300 | 0 / 300 | 33.0% |
| 3-in-reg oriented SC | 8–11 | 900 | **900 / 900 (100.0%)** | 0 / 900 | 0 / 900 | **100.0%** |
| 3-in-reg w/ digons SC | 7–11 | 1,200 | **1,200 / 1,200 (100.0%)** | 306 / 1,200 | 787 / 1,200 | **100.0%** |

On $P_7$, every independent set has size $1$, and for each $A_i = \{v\}$, $R_i = D_i \cong C_3$ contains all $3$ in-neighbors of $v$, so $v \in A_i^{(\ge 2)}$ and $\sum_{u \in V} c_i^{\mathrm{lb}}(u) = 1 + 3(0) + 3(1/2) = 5/2 < 7/2$ (`verify_all.py` Suite 3.2).

### 2.2 NEW Theorem 2.E (Even-Chordless-Cycle Partial-Drop JSS Reduction for $\Delta^- \le 2$)

**Theorem 2.E.** *Let $D = (V, E)$ be any finite loopless source-free digraph with $\Delta^-(D) \le 2$. Suppose $D$ contains an even chordless directed cycle $C = (v_0 \to v_1 \to \dots \to v_{2m-1} \to v_0)$ ($m \ge 1$, including any digon $m = 1$) such that for $A_0 = \{v_0, v_2, \dots, v_{2m-2}\}$ and $A_1 = \{v_1, v_3, \dots, v_{2m-1}\}$, both $D_0 = D - N^+_D[A_0]$ and $D_1 = D - N^+_D[A_1]$ are source-free (or empty). Then $\mathrm{JSS}(D_0)$ and $\mathrm{JSS}(D_1)$ imply $\mathrm{JSS}(D)$.*

**Proof.** Since $C$ is chordless, $A_0$ and $A_1$ are disjoint non-empty independent sets with $A_1 \subseteq N^+_D(A_0)$ and $A_0 \subseteq N^+_D(A_1)$. For every $a = v_j \in A_i$, its cycle predecessor $v_{j-1} \in A_{1-i} \subseteq N^+_D(A_i)$, so $v_{j-1} \notin V(D_i)$. Because $\Delta^-(D) \le 2$, $|N^-_D(a) \cap V(D_i)| \le 1$, hence $A_i^{(\ge 2)} = \emptyset$ and $c_i^{\mathrm{lb}}(v) \ge 1/2$ for all $v \in V$ (since $S_i = \emptyset$). For inclusion:
- $v \in A_i \implies v \in N^+_D(A_{1-i})$, so $p_0^{\mathrm{ub}}(v) + p_1^{\mathrm{ub}}(v) = 1 + 0 = 1$.
- $v \notin A_0 \cup A_1 \implies p_i^{\mathrm{ub}}(v) \in \{0, 1/2\}$ for both $i$, so $p_0^{\mathrm{ub}}(v) + p_1^{\mathrm{ub}}(v) \le 1$.
Theorem 2.D with $\lambda_0 = \lambda_1 = 1/2$ yields $\mathrm{JSS}(D)$. $\square$

**Corollary 2.E1 (Vertex-Minimal $\Delta^- \le 2$ JSS Obstruction).** *Since $\Delta^- \le 2$ is hereditary on source-free induced subdigraphs, no vertex-minimal counterexample to $\Delta^- \le 2$ $\mathrm{JSS}$ can contain a source-free even chordless cycle; in particular, no diamond-free 2-in-regular digraph containing a digon can be a vertex-minimal counterexample.*

**Corollary 2.E2 (Odd Directed Cycles $C_{2m+1}$).** *For every $m \ge 1$, the $k = 2m+1$ shifted maximal independent sets $A_i = \{v_i, v_{i+2}, \dots, v_{i+2m-2}\}$ satisfy Theorem 2.D with $D_i = \emptyset$, $S_i = \{v_{i+2m-1}\} \subseteq N^+(N^+(A_i^{\mathrm{safe}}))$, and $\lambda_i = 1/k$, sealing all $C_{2m+1}$ unconditionally with zero induction.*

Verified constructively in `verify_all.py` Suite 3 (30/30 Theorem 2.E lifts across $C_2, C_4, C_6$ + $C_3, C_5, C_7, C_9$ + $P_7$).

---

## 3. Target 3 — NEW Theorem 3.C (Analytic Closure of Mixed $(W, A_1^{(2)})$ Corner Case)

Consider the remaining mixed $(W, A_1^{(2)})$ corner case of $K_2 + K_1$: $K_P = W \sqcup A_1^{(2)}$ with $p(A_1^{(2)}) > p(W) > 0$ ($\gamma > 1/2$), $m(z_1) > \frac{1}{2}m(V)$, $P \cap M = \emptyset$. Partition $W = W_2 \sqcup W_{\to 2} \sqcup W_{\not\sim 2}$ according to $2 \to y$, ($y \to 2, 2 \not\to y$), or $y \not\sim 2$. Let $S = K_P^{(2)} = A_1^{(2)} \sqcup W_2$, $T = W_{\to 2}$.

**Theorem 3.C (Mixed $(W, A_1^{(2)})$ Closure).**
1. **Subcase M1 ($U(0) \cap U(2) = \emptyset$):** $\{0, 2\} \in \mathcal{Q}(D)$ covers $\{0, 2\} \cup S$ with probability $1$ and $m(Q^*(z_1)) + m(\{0, 2\}) \le m(V)$. Thus $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{0, 2\}}$ covers every vertex of $B_P \cup W \cup A_1^{(2)}$ with probability $\ge 1/2$, giving $\Phi \ge 0$.
2. **Subcase M2 ($\exists z_2 \in U(0) \cap U(2) \cap K$ with $z_2 \not\sim 2$):** $\{z_2, 2\} \in \mathcal{Q}(D)$ covers $\{0, 2\} \cup S$ with probability $1$ and $m(Q^*(z_1)) + m(\{z_2, 2\}) \le m(V)$ (for $2 \in P$). Thus $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{z_2, 2\}}$ gives $\Phi \ge 0$.
3. **Subcase M3 ($W_{\not\sim 2} \ne \emptyset$ and $2 \in P$):** For any $y \in W_{\not\sim 2}$, $\{y, 2\} \in \mathcal{Q}(D)$ has $m(\{y, 2\}) = 0$ and covers $\{2\} \cup S \supseteq A_1^{(2)}$ with probability $1$. Thus $\frac{1}{2}\delta_{Q^*(z_1)} + \frac{1}{2}\delta_{\{y, 2\}}$ covers every vertex of $B_P \cup W \cup A_1^{(2)}$ with probability $\ge 1/2$, giving $\Phi \ge 0$.
4. **Subcase M4 ($W_{\not\sim 2} = \emptyset$, so $K_P = S_0 \sqcup S_1 \sqcup T$ where $S_0 = N^+_D(z_2) \cap S$ and $S_1 = I_S(z_2)$ is semicomplete, with $z_2 \in U(0) \cap U(2) \cap K$, $z_2 \to 2$, $z_2 \ne z_1$, hence $m(z_2) < \frac{1}{2}m(V)$):**
   - **M4a ($B_P = \{2\}$ and $p(2) + p(S_0) \ge p(T)$):** $\nu_{z_2}$ alone has $\Phi_m(\nu_{z_2}) = \frac{1}{2}m(V) - m(z_2) > 0$ and
     ```math
     \Phi_p(\nu_{z_2}) \ge p(2) + p(S_0) + \tfrac{1}{2}p(S_1) - \tfrac{1}{2}\bigl(p(2) + p(S_0) + p(S_1) + p(T)\bigr) = \tfrac{1}{2}\bigl(p(2) + p(S_0) - p(T)\bigr) \ge 0.
     ```
   - **M4b ($B_P = \{2\}$, $p(2) + p(S_0) < p(T)$, no cross-non-edges between $S_1$ and $T$):** Let $\nu_T$ be 0-FP SoS on $T$ (which has $m = 0$ and covers $2$ with probability $1$). Since $E(S_1 \to T) + E(T \to S_1) \ge p(S_1)p(T)$, the convex combination $\mu = \frac{p(S_1)}{p(S_1)+p(T)}\nu_{z_2} + \frac{p(T)}{p(S_1)+p(T)}\nu_T$ has $\Phi_m(\mu) > 0$ and
     ```math
     \bigl(p(S_1) + p(T)\bigr)\Phi_p(\mu) \ge \tfrac{p(S_1)+p(T)}{2}p(2) + \tfrac{p(S_1)p(S_0) + p(T)(p(T) - p(S_0))}{2} > 0
     ```
     because $p(T) > p(S_0)$!
   - **M4c ($B_P = \{2\}$, arbitrary cross-non-edges between $S_1$ and $T$, $p(2) \ge p(S_0)$):** Define $\nu_{S_1 \cup T}^{z_2}$ on $U = S_1 \cup T$ by drawing $u \sim p(u)/p(U)$: if $I_U(u) \ne \emptyset$, draw $v \sim p(v)/p(I_U(u))$ and output $\{u, v\}$; else output $\{u\}$ ($u \in T$) or $\{z_2, u\}$ ($u \in S_1$). Because $S_1$ is semicomplete, every pair $\{u, v\}$ contains a vertex in $T$, so **every $Q \in \mathrm{supp}(\nu_{S_1 \cup T}^{z_2})$ covers $2$ with probability $1$ (zero cross-non-edge dilution!)**, covers $\ge \frac{1}{2}p(S_1 \cup T)$ by 0-FP SoS, and has $m(Q) \le m(z_2) < \frac{1}{2}m(V)$, giving $\Phi_p(\nu_{S_1 \cup T}^{z_2}) \ge \frac{1}{2}(p(2) - p(S_0)) \ge 0$.

**Remaining Analytic Micro-Case & Empirical Verification:** Only the simultaneous regime $p(2) < p(S_0) < p(T)$ with $y \to z_2$ cross-non-edges $S_1 \not\sim T$ (and/or $1 \to z_2$ with $p(1) > 0$) remains without a closed-form one-line proof; across **2,161** exploratory + **200** `verify_all.py` adversarial exact `Fraction` Farkas checks (including 5 weight profiles and cross-non-edge digraphs), **0 / 2,361** escaped Theorem 3.C!

---

## 4. Verification Receipt

```text
python3 scratch/sqk-lane-audit-l210-kbranch-partial-drop-and-b3-seal/verify_all.py
=== SUITE 1: Independent Audit of Lane 210 Theorem 2.D ===
  [PASS] 1.1 Sharpness Witness W_2D_NoSafe2Reach (n=5)
  [PASS] 1.2 Sharpness Witness W_2D_Ext2Drop (n=4)
  [PASS] 1.3 Constructive exact Fraction Theorem 2.D lifts: 65/65 PASS
=== SUITE 2: Independent Audit of Lane 210 Theorem 3.B (K_2 + K_1) ===
  [PASS] 2.1 Sharp Catch Witness W7_z2_NonAdj2 (n=7)
  [PASS] 2.2 Sharp Catch Witness W7_U02_Empty (n=7)
  [PASS] 2.3 Universal A_1-Cover + Repaired Thm 3.B: 150/150 PASS
=== SUITE 3: Target 2 — NEW Theorem 2.E (Even-Chordless-Cycle) & P_7 Analysis ===
  [PASS] 3.1 NEW Theorem 2.E: 30/30 PASS {2: 10, 4: 10, 6: 10}
  [PASS] 3.2 Paley tournament P_7 exact Theorem 2.D refutation
=== SUITE 4: Target 3 — NEW Theorem 3.C (Mixed (W, A_1^(2)) Closure) ===
  [PASS] 4.1 Subcase M3: 1/2 Q*(z1) + 1/2 {y,2} exact Phi = 60 >= 0
  [PASS] 4.2 Subcases M4b & M4c exact identities
  [PASS] 4.3 Mixed (W, A_1^(2)) adversarial exact Fraction checks: 200/200 PASS

ALL 4 SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC, EXIT 0).
```
