# SQK Lane 204: Independent Audit of Lane 202, $|K|=4$ $\mathrm{JointStrongSim}$ Closure, and Generalized Triangle-Lift Theorems

**Workspace directory:** `scratch/sqk-lane-audit-l202-k4-jss-and-triangle-lift/`  
**Verifier:** `verify_all.py` (exact integer / `fractions.Fraction`, 4/4 suites PASS, exit 0)  
**Tracked repo files modified:** None.

---

## Executive Summary

| Target | Result | Status / Evidence |
|---|---|---|
| **Target 1.1** — Audit of Lane 202 Repaired Digon-Kernel & Digon+1-Triangle JSS Lifts | **100% AIRTIGHT.** Exact 4-event partition $(p_k, \beta_k, r_k, q_k)$ proves $r_k \le 1/2$, $\beta_k \le 1/2$, $p_k + r_k + q_k = 1 - \beta_k \ge 1/2$, and $\theta_k \in [0, 1]$ in all edge cases ($p_k > 1/2$, $q_k = 0$, sinks, non-SC $D-K$, digon $b_k \leftrightarrow a_k$, shared $b_k/a_k$). | Suite 1: 160/160 exact `Fraction` lifts (80 purely oriented $d^+=1$ triangle, 80 mixed). |
| **Target 1.2** — Audit of Overlap Graph Star Dichotomy, $|K|=4$ Strong $P$ Refutations, & Subcase B2 | **100% AIRTIGHT.** Proved from first principles via two new universal 1-cover lemmas (2-Vertex & Out-Claw $\{w \to x, y\}$). Independently reconstructed and verified `D14` (56 QKs, 0 SP), `D18_ori_SC` (79 QKs, 0 SP), `D10_disj_ori` (11 QKs, 0 KS), `D17_disj_ori` (79 QKs, 0 SP), and Subcase B2 ($S_4^*$). | Suite 2: 1000/1000 per lemma, all 4 witnesses + JSS certificates, 300/300 Subcase B2. |
| **Target 2** — $|K|=4$ $\mathrm{JointStrongSim}(D)$ via Quarter-Kernel + 3-Leaf Coupling | **PROVED Lemma 2.0** (Universal Source-Peeling Relaxed-JSS for arbitrary digraphs with sources/sinks/digons) and **Theorem 2.1** (Quarter-Kernel + 3-Leaf $\mathrm{JSS}$ Closure $\mu = \frac{1}{4}\delta_K + \frac{1}{4}\sum_{j=2}^4 \mu_j$). Uniformly seals `D14`, `D18_ori_SC`, `D17_disj_ori`, AND adversarial `D14_adv` (SC, 0 SP, killing every 2-base $\times P_7$ product). Remaining gap to unconditional universal $|K|=4$ $\mathrm{JSS}$ explicitly identified. | Suite 3: `D14`, `D18_ori_SC`, `D17_disj_ori`, `D14_adv`, + 120/120 adversarial $|K|=4$ lifts (92 non-SF $P_1$). |
| **Target 3** — Pushing the Digon + 1-Triangle JSS Lift Further | **PROVED Theorem 3.1** (Generalized Triangle + Half-Blocker Independent-Set JSS Lift for **arbitrary** $|B_k| \ge 1$) and **Theorem 3.2** (Source-Absorbed Serial-Star JSS Lift when **$D - k$ is NOT source-free**). On oriented SC $\Delta^+ \le 3$ ($n=11$), elimination hit rate jumps from 0% (digon) $\to$ 47.2% (1-triangle) $\to$ **67.0%** (half-blocker). | Suite 4: 150/150 Theorem 3.1 ($|B_k| \ge 2$, 75 ori $d^+ \ge 2$), 100/100 Theorem 3.2, 3000-graph benchmark. |

---

## Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless digraph. For $v \in V$, $N^+_D(v) = \{u : v \to u\}$, $N^-_D(v) = \{u : u \to v\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, and $N^-_D[v] = \{v\} \cup N^-_D(v)$.
- $D$ is **source-free** if $d^-_D(v) = |N^-_D(v)| \ge 1$ for all $v \in V$.
- A **quasi-kernel (QK)** of $D$ is an independent set $Q \subseteq V$ such that $N^+_D[Q] \cup N^+_D(N^+_D(Q)) = V$.
- An **out-kernel** of $D$ is an independent set $K \subseteq V$ with $N^+_D[K] = V$; it is **irredundant** if no proper subset $K' \subsetneq K$ is an out-kernel.
- **Strong $P(D)$:** there exist disjoint QKs $Q_1, Q_2$ of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V$.
- **$\mathrm{JointStrongSim}(D)$ ($\mathrm{JSS}(D)$):** there exists a probability distribution $\mu$ over QKs of $D$ such that for every $v \in V$,
  $$\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge \frac{1}{2}.$$

---

## Target 1: Independent Audit of Lane 202 (`sc_8f980b9fd6062374b730af07d606e29b0712b9b6cbb38598e0227dff62991d66`)

### 1.1 Repaired Generalized Digon-Kernel & Digon + 1-Triangle Independent-Set JSS Lifts

**Verdict: 100% AIRTIGHT.**

**Theorem 1.1 (Generalized Digon + 1-Triangle Independent-Set JSS Lift).**
Let $D = (V, A)$ be a finite loopless source-free digraph and $K \subseteq V$ an independent set such that $D' := D - K$ is source-free. For each $k \in K$, set $A_k := N^-_D(k) \subseteq V(D')$ (nonempty since $D$ is source-free and $K$ is independent) and $B_k := N^+_D(k) \setminus N^-_D(k) \subseteq V(D')$. If for every $k \in K$,
$$|B_k| \le 1 \qquad \text{and} \qquad B_k \subseteq N^-_{D'}(A_k),$$
then $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$.

**Proof & Edge-Case Audit.**
Let $\mu'$ be a $\mathrm{JSS}$ distribution on $D'$. For each $k \in K$, partition the sample space of $Q' \sim \mu'$ into four disjoint events:
1. $E_1(k) := \{A_k \cap Q' \ne \emptyset\}$ (1-covered by $Q'$), probability $p_k$.
2. $E_{\mathrm{blk}}(k) := \{A_k \cap Q' = \emptyset \land B_k \cap Q' \ne \emptyset\}$ (blocked by $b_k \in Q'$), probability $\beta_k$.
3. $E_3(k) := \{A_k \cap N^+_{D'}[Q'] = \emptyset \land B_k \cap Q' = \emptyset\}$ (distance $\ge 3$ and non-adjacent to $Q'$; forced into $Q$), probability $r_k$.
4. $E_2^{\mathrm{free}}(k) := \{A_k \cap Q' = \emptyset \land A_k \cap N^+_{D'}(Q') \ne \emptyset \land B_k \cap Q' = \emptyset\}$ (distance $2$ and non-adjacent to $Q'$; optional), probability $q_k$.

Then $p_k + \beta_k + r_k + q_k = 1$.
- **Upper bound on $r_k$:** Pick any $a \in A_k \ne \emptyset$. Since $E_3(k) \subseteq \{a \notin N^+_{D'}[Q']\}$, we have $r_k \le 1 - \Pr_{\mu'}[a \in N^+_{D'}[Q']] \le \frac{1}{2}$. Hence $\frac{1}{2} - r_k \ge 0$ always.
- **Upper bound on $\beta_k$:** If $B_k = \emptyset$, $\beta_k = 0 \le \frac{1}{2}$; if $B_k = \{b_k\}$, $E_{\mathrm{blk}}(k) \subseteq \{b_k \in Q'\}$ gives $\beta_k \le \Pr_{\mu'}[b_k \in Q'] \le \frac{1}{2}$. Therefore
  $$p_k + r_k + q_k = 1 - \beta_k \ge \frac{1}{2}.$$
- **Repaired coin:** Define
  $$\theta_k := \begin{cases} 0 & \text{if } q_k = 0, \\ \min\!\left(1,\, \dfrac{1/2 - r_k}{q_k}\right) & \text{if } q_k > 0. \end{cases}$$
  Since $\frac{1}{2} - r_k \ge 0$, $\theta_k \in [0, 1]$ always (never negative, never $> 1$, never divides by $0$).
- **Lift construction:** Sample $Q' \sim \mu'$ and $U \sim \mathrm{Unif}[0, 1)$, and set $Q := Q' \cup K'$ where $k \in K'$ iff $E_3(k)$ holds, or $E_2^{\mathrm{free}}(k)$ holds and $U < \theta_k$. (Using a single coupled threshold $U$ keeps the support size $\le |\operatorname{supp}(\mu')|(|K|+1)$.)
- **Validity of $Q$:**
  - *Independence:* $Q'$ is independent, $K$ is independent, and $k \in K'$ only on $E_3(k) \cup E_2^{\mathrm{free}}(k)$, where $(A_k \cup B_k) \cap Q' = (N^-_D(k) \cup N^+_D(k)) \cap Q' = \emptyset$.
  - *2-coverage:* $Q'$ already 2-covers $V(D')$. For $k \in K$: on $E_1(k)$, $Q'$ 1-covers $k$; on $E_{\mathrm{blk}}(k)$, $b_k \in Q'$ has $a_k \in A_k$ with $b_k \to a_k \to k$, so $Q'$ 2-covers $k$; on $E_3(k)$, $k \in Q$; on $E_2^{\mathrm{free}}(k)$, $Q' \to a \to k$ already 2-covers $k$.
- **JSS marginals:**
  - For $v \in V(D')$: $\Pr[v \in Q] = \Pr[v \in Q'] \le \frac{1}{2}$ and $\Pr[v \in N^+_D[Q]] \ge \Pr[v \in N^+_{D'}[Q']] \ge \frac{1}{2}$.
  - For $k \in K$:
    - $\Pr[k \in Q] = r_k + \theta_k q_k \le r_k + (\frac{1}{2} - r_k) = \frac{1}{2}$ (and $= r_k \le \frac{1}{2}$ when $q_k = 0$).
    - $\Pr[k \in N^+_D[Q]] = p_k + r_k + \theta_k q_k$. If $q_k = 0$ or $\theta_k = 1$, this equals $p_k + r_k + q_k = 1 - \beta_k \ge \frac{1}{2}$; if $q_k > 0$ and $\theta_k = \frac{1/2 - r_k}{q_k} < 1$, this equals $p_k + \frac{1}{2} \ge \frac{1}{2}$. $\square$

**Edge cases checked (all pass in Suite 1):** $p_k > 1/2$ (e.g. $C_3 + k$ with $|A_k|=2 \implies p_k = 2/3, q_k = 1/3, \theta_k = 1$), $q_k = 0$ (e.g. $C_3 + k$ sink with $|A_k|=3 \implies p_k = 1, \theta_k = 0$), sinks in $K$ ($B_k = \emptyset$), non-SC / disconnected $D'$, digons $b_k \leftrightarrow a_k$, and multiple $k \in K$ sharing $b_k$ or $a_k$.

---

### 1.2 Overlap Graph Star Dichotomy, $|K|=4$ Strong $P$ Refutations, & Subcase B2

**Verdict: 100% AIRTIGHT.**

To prove the Overlap Graph Star Dichotomy cleanly without any casework gaps, we establish two unconditional 1-cover QK lemmas (valid for *every* finite loopless digraph $H$, even with sources, digons, and sinks).

**Lemma 1.2 (Universal 2-Vertex 1-Cover QK Lemma).**
For every finite loopless digraph $H$ and any $a, b \in V(H)$ (possibly $a = b$), there exists a QK $Q$ of $H$ with $\{a, b\} \subseteq N^+_H[Q]$.

*Proof.*
- If $a = b$: take a QK $Q'$ of $H - N^+_H[a]$ and set $Q := Q'$ if $a \in N^+_H(Q')$, else $Q' \cup \{a\}$.
- If $a, b$ are distinct and non-adjacent: take a QK $Q'$ of $H - N^+_H[\{a, b\}]$ and set $Q := Q' \cup (\{a, b\} \setminus N^+_H(Q'))$.
- If $a \leftrightarrow b$ (digon): take a QK $Q'$ of $H - N^+_H[\{a, b\}]$. If $a \notin N^+_H(Q')$, set $Q := Q' \cup \{a\}$; else if $b \notin N^+_H(Q')$, set $Q := Q' \cup \{b\}$; else set $Q := Q'$.
- If $a \to b$ and $b \not\to a$: let $H_1 := H - N^+_H[b]$ (note $a \in V(H_1)$). By the $a=b$ case on $(H_1, a)$, pick a QK $Q_1$ of $H_1$ with $a \in N^+_{H_1}[Q_1]$. If $b \in N^+_H(Q_1)$, set $Q := Q_1$; otherwise $a \notin Q_1$ (since $a \to b$), so $Q := Q_1 \cup \{b\}$ is independent and 2-covers $H$ with $\{a, b\} \subseteq N^+_H[Q]$. $\square$

**Lemma 1.3 (Universal Out-Claw $\{w \to x, y\}$ 1-Cover QK Lemma).**
For every finite loopless digraph $H$ and any $w, x, y \in V(H)$ with $w \to x$ and $w \to y$, there exists a QK $Q$ of $H$ with $\{w, x, y\} \subseteq N^+_H[Q]$.

*Proof.*
- *Case 1 ($x \not\to w$ and $y \not\to w$):* Let $H' := H - N^+_H[\{x, y\}]$, so $w \in V(H')$. By Lemma 1.2 ($a=b$), pick a QK $Q'$ of $H'$ with $w \in N^+_{H'}[Q']$.
  - If $w \in Q'$, then $\{w, x, y\} \subseteq N^+_H[w] \subseteq N^+_H[Q']$, and $Q'$ 2-covers $N^+_H[\{x, y\}]$ via $w \to x, y$; set $Q := Q'$.
  - If $w \notin Q'$, let $S := \{x, y\} \setminus N^+_H(Q')$ and let $Q_S$ be an out-kernel of $H[S]$ (exists since $|S| \le 2$). Set $Q := Q' \cup Q_S$: independent (since $Q' \subseteq H - N^+_H[\{x, y\}]$ and $Q_S \cap N^+_H(Q') = \emptyset$), 1-covers $\{w, x, y\}$, and 2-covers $H$.
- *Case 2 ($x \to w$ or $y \to w$):* Let $H' := H - N^+_H[\{w, x, y\}]$ and pick any QK $Q'$ of $H'$. If $w \notin N^+_H(Q')$, set $Q := Q' \cup \{w\}$. If $w \in N^+_H(Q')$, set $Q := Q' \cup Q_S$ where $Q_S$ is an out-kernel of $H[\{x, y\} \setminus N^+_H(Q')]$. In both cases $Q$ is a QK of $H$ with $\{w, x, y\} \subseteq N^+_H[Q]$. $\square$

**Theorem 1.4 (Overlap Graph Star Dichotomy under ($\star$)).**
Let $D$ be a finite loopless source-free digraph with out-kernel $K = \{k_1, k_2, k_3, k_4\}$, $A_i = N^-_D(k_i)$, and assume ($\star$): $D$ has no QK disjoint from $K$. Define $G_{\mathrm{ov}}$ on $\{1,2,3,4\}$ by $ij \in E(G_{\mathrm{ov}}) \iff A_i \cap A_j \ne \emptyset$. Then:
1. $G_{\mathrm{ov}}$ has no 4-way overlap, no triple overlap, no matching of size $2$, and no triangle $K_3 + K_1$. Hence $G_{\mathrm{ov}}$ is either empty (Case B: pairwise-disjoint $A_i$) or a star $K_{1,r}$ ($r \in \{1,2,3\}$) with a unique hub $k_1$ (Case A).
2. In Case A (WLOG $A_1 \cap A_2 \ne \emptyset$), every triple in $(A_1 \cap A_2) \times A_3 \times A_4$ induces a pure directed 3-cycle with a global orientation, WLOG $(A_1 \cap A_2) \Rightarrow A_3 \Rightarrow A_4 \Rightarrow (A_1 \cap A_2)$.

*Proof.*
Let $H := D - K$. Any QK $Q$ of $H$ whose closed out-neighborhood $N^+_H[Q]$ hits all four $A_i$ 2-covers $K$, hence is a QK of $D$ disjoint from $K$, contradicting ($\star$).
- If there is a 4-way overlap, triple overlap, or matching of size $2$, there exist $a, b \in V(H)$ hitting all four $A_i$; Lemma 1.2 gives a QK $Q$ of $H$ with $\{a, b\} \subseteq N^+_H[Q]$, contradiction.
- If $G_{\mathrm{ov}}$ has a triangle $x \in A_1 \cap A_2$, $y \in A_2 \cap A_3$, $z \in A_1 \cap A_3$ and $w \in A_4$:
  - If at least two of $\{x, y, z\}$ (say $x, y$) are not in $N^+_H[w]$, apply Lemma 1.2 to $(H - N^+_H[w], x, y)$ to obtain $Q_1$ with $\{x, y\} \subseteq N^+_{H - N^+_H[w]}[Q_1]$, then lift $w$ ($Q = Q_1$ if $w \in N^+_H(Q_1)$, else $Q_1 \cup \{w\}$), giving $\{x, y, w\} \subseteq N^+_H[Q]$, contradiction.
  - Otherwise at least two of $\{x, y, z\}$ (say $x, y$) lie in $N^+_H(w)$, and Lemma 1.3 gives a QK $Q$ of $H$ with $\{w, x, y\} \subseteq N^+_H[Q]$, contradiction.
- For (2), if $(b_2, b_3, b_4) \in (A_1 \cap A_2) \times A_3 \times A_4$ does not induce a pure $C_3$, then $H[\{b_2, b_3, b_4\}]$ has an out-kernel $S$: $|S|=3$ gives an IS hitting all four $A_i$; $|S|=1$ gives an out-claw (Lemma 1.3); $|S|=2$ (WLOG $b_2, b_3$ non-adj, $b_2 \to b_4$) lifts via Lemma 1.2 on $H - N^+_H[b_4]$ (or $H - N^+_H[b_3]$ / $H - N^+_H[b_2, b_4]$ if $b_4 \to b_3$ or $b_4 \to b_2$), all contradicting ($\star$). $\square$

**Independently Reconstructed & Verified $|K| = 4$ Witnesses (Suite 2):**

| Witness | $n$ | Class | $A_i$ | $\lvert\text{QKs}\rvert$ | KS pairs | SP pairs | Exact `Fraction` JSS |
|---|---:|---|---|---:|---:|---:|---|
| `D14` | 14 | General, irred $|K|=4$ | Star $K_{1,3}$ (hub 3) | 56 | 0 | **0** | `(1/3, 4/7)` (21 QKs) |
| `D18_ori_SC` | 18 | **Oriented, SC**, irred $|K|=4$ | Star $K_{1,1}$ (hub 0) | 79 | 0 | **0** | `(1/2, 1/2)` (14 QKs) |
| `D10_disj_ori` | 10 | **Oriented, SC**, pairwise-disjoint $A_i$ | `[[4,8,9],[5],[6],[7]]` | 11 | **0** | 9 | Strong $P$ |
| `D17_disj_ori` | 17 | **Oriented**, pairwise-disjoint $A_i$ | `[[4,8,9],[5],[6],[7]]` | 79 | 0 | **0** | `(1/2, 1/2)` (14 QKs) |

Exact out-neighbor bitmasks for `D10_disj_ori`: `[160, 704, 384, 16, 1, 130, 36, 72, 1, 1]` (and `D17_disj_ori` attaches $P_7$ on vertices $10..16$ as private out-neighbors of hub `0`). Subcase B2 ($S_4^*$ pairwise-disjoint) 3+1 Pure Kernel-Splitting was independently verified on **300/300** no-disjoint-QK digraphs.

---

## Target 2: $|K| = 4$ $\mathrm{JointStrongSim}(D)$ via Quarter-Kernel + 3-Leaf Coupling

Although Strong $P$ fails at $|K|=4$ (even for oriented SC digraphs and pairwise-disjoint $A_i$), every counterexample satisfies $\mathrm{JSS}(D)$ — including adversarial variants where $P_1$ has sources, sinks, digons, or adversarial arcs to/from the 3-cycle that destroy every 2-base $\times P_1$ product distribution.

**Lemma 2.0 (Universal Source-Peeling Relaxed-JSS / Independent-Set Half-Cover Lemma).**
Assume $\mathrm{JSS}(H)$ holds for all source-free digraphs of order $\le m$. Then **every** finite loopless digraph $F$ of order $\le m$ (possibly with sources, sinks, digons, disconnected, or empty) admits a probability distribution $\nu$ over **independent sets** $I$ of $F$ such that for every $v \in V(F)$,
$$\Pr_{I \sim \nu}[v \in I] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{I \sim \nu}[v \in N^+_F[I]] \ge \frac{1}{2}.$$

*Proof.*
Iteratively peel sources: set $F_0 := F$; while $F_t$ has a nonempty set $S_t$ of sources, set $F_{t+1} := F_t - N^+_{F_t}[S_t]$. Let $S := \bigcup_{t=0}^{r-1} S_t$ and $F_{\mathrm{sf}} := F_r$ (source-free, possibly empty). Then $S$ is an independent set with no arcs in either direction between $S$ and $F_{\mathrm{sf}}$. Let $\mu_{\mathrm{sf}}$ be a $\mathrm{JSS}$ distribution on $F_{\mathrm{sf}}$ (or $\delta_\emptyset$ if $F_{\mathrm{sf}} = \emptyset$). Sample $Q_{\mathrm{sf}} \sim \mu_{\mathrm{sf}}$ and an independent fair coin $C \in \{0, 1\}$, and output $I := S \cup Q_{\mathrm{sf}}$ if $C = 1$, else $I := Q_{\mathrm{sf}}$.
- For $v \in S$: $\Pr[v \in I] = \frac{1}{2}$, $\Pr[v \in N^+_F[I]] \ge \Pr[C = 1] = \frac{1}{2}$.
- For $v \in N^+_F(S)$: $\Pr[v \in I] = 0$, $\Pr[v \in N^+_F[I]] \ge \Pr[C = 1] = \frac{1}{2}$.
- For $v \in V(F_{\mathrm{sf}})$: $\Pr[v \in I] = \Pr[v \in Q_{\mathrm{sf}}] \le \frac{1}{2}$, $\Pr[v \in N^+_F[I]] \ge \Pr[v \in N^+_{F_{\mathrm{sf}}}[Q_{\mathrm{sf}}]] \ge \frac{1}{2}$. $\square$

**Theorem 2.1 (Quarter-Kernel + 3-Leaf $\mathrm{JSS}$ Closure for $|K| = 4$).**
Let $D = (V, A)$ be a finite loopless source-free digraph with an irredundant out-kernel $K = \{k_1, k_2, k_3, k_4\}$, and assume inductively that $\mathrm{JSS}$ holds for all source-free digraphs of order $< |V(D)|$. Let $P_1 := N^+_D(k_1) \setminus N^+_D(\{k_2, k_3, k_4\})$. Suppose there exist three independent sets $B_2, B_3, B_4 \subseteq V \setminus P_1$ such that:
1. $B_j \cap K = \{k_j\}$ for each $j \in \{2, 3, 4\}$;
2. Each $B_j$ is a QK of $D$ (automatically satisfied whenever $B_j$ 2-covers $V \setminus P_1$ and $B_j \cap A_1 \ne \emptyset$, since $B_j \to k_1 \to P_1$ 2-covers $P_1$);
3. At least one $B_j$ intersects $A_1 = N^-_D(k_1)$;
4. Every $v \in P_1$ is either 1-covered by at least one $B_j$ ($v \in \bigcup_{j=2}^4 N^+_D(B_j)$) or non-adjacent to at least two of $B_2, B_3, B_4$ ($|\{j \in \{2,3,4\} : v \in F_j\}| \ge 2$, where $F_j := P_1 \setminus (N^+_D(B_j) \cup N^-_D(B_j))$).

Then $\mathrm{JSS}(D)$ holds via
$$\mu := \frac{1}{4}\delta_K + \frac{1}{4}\mu_2 + \frac{1}{4}\mu_3 + \frac{1}{4}\mu_4,$$
where $\mu_j$ outputs $B_j \cup I_j$ with $I_j \sim \nu_j$ from Lemma 2.0 on $D[F_j]$.

*Proof.*
Since $|F_j| \le |P_1| \le |V(D)| - 4 < |V(D)|$, Lemma 2.0 applies to each $D[F_j]$. Every $B_j \cup I_j$ is independent (by definition of $F_j$) and 2-covers $V$ (since $B_j$ already does). Now verify both JSS inequalities:
- **$k_1$:** $\Pr[k_1 \in Q] = \frac{1}{4} \le \frac{1}{2}$; by (3), at least one $B_j$ 1-covers $k_1$, so $\Pr[k_1 \in N^+_D[Q]] \ge \frac{1}{4} + \frac{1}{4} = \frac{1}{2}$.
- **$k_j$ ($j \in \{2,3,4\}$):** $k_j \in K$ and $k_j \in B_j \setminus (B_{j'} \cup B_{j''})$, so $\Pr[k_j \in Q] = \frac{1}{2}$ and $\Pr[k_j \in N^+_D[Q]] \ge \frac{1}{2}$.
- **$v \in V \setminus (K \cup P_1)$:** Since $N^+_D[K] = V$ and $v \notin P_1$, some $k_j$ ($j \in \{2,3,4\}$) has $k_j \to v$. In $\mu_j$, $k_j \in B_j$ both 1-covers $v$ and forbids $v \in Q$; $v \notin K$ and $K$ 1-covers $v$. Hence $\Pr[v \in Q] \le \frac{1}{4} + \frac{1}{4} = \frac{1}{2}$ and $\Pr[v \in N^+_D[Q]] \ge \frac{1}{4} + \frac{1}{4} = \frac{1}{2}$.
- **$v \in P_1$:** $v \notin K \cup B_j$, so $\Pr[v \in Q] \le 3 \cdot \frac{1}{4} \cdot \frac{1}{2} = \frac{3}{8} \le \frac{1}{2}$. For 1-coverage, $K$ contributes $\frac{1}{4}$ via $k_1 \to v$; by (4), either some $B_j$ 1-covers $v$ ($+\frac{1}{4}$, total $\ge \frac{1}{2}$) or $v$ is in at least two $F_j$'s ($+2 \cdot \frac{1}{4} \cdot \frac{1}{2} = +\frac{1}{4}$, total $\ge \frac{1}{2}$). $\square$

**Constructive Verification (Suite 3):**
- Directly certifies `D14` (`1/2, 19/28`), `D18_ori_SC` (`1/2, 1/2`), `D17_disj_ori` (`1/2, 1/2`), and **`D14_adv`** (a strongly connected 14-vertex Strong $P$ counterexample with adversarial $P_7 \leftrightarrow C_3$ arcs that breaks every 2-base $\times P_7$ product, yet Theorem 2.1 closes with `1/2, 1/2`).
- Verified constructively on **120/120** adversarial $|K|=4$ digraphs (60 Case A, 60 Case B; 92 with non-source-free $P_1$).
- **Honest Scope Note:** Across 589 random `KS=0` $|K|=4$ digraphs, 589/589 had 3 leaf 1-kernel QKs, and on `D14` adding a 2-blocked-0-covered vertex (`7 -> 5, 6`) immediately created a disjoint QK `{7, 4}`. Proving unconditionally that *every* $|K|=4$ Strong $P$ counterexample admits such a 3-leaf base family satisfying (1)–(4) (or handling a hypothetical 2-blocked-0-covered vertex in $P_1$ via non-uniform weights) remains the exact final step for unconditional universal $|K|=4$ $\mathrm{JSS}$.

---

## Target 3: Pushing the Digon + 1-Triangle JSS Lift Further

### 3.1 Generalized Triangle + Half-Blocker Independent-Set JSS Lift (Arbitrary $|B_k|$)

In Theorem 1.1, the only role of $|B_k| \le 1$ was to ensure $\beta_k = \Pr_{\mu'}[A_k \cap Q' = \emptyset \land B_k \cap Q' \ne \emptyset] \le \frac{1}{2}$. We can guarantee $\beta_k \le \frac{1}{2}$ for **arbitrary $|B_k| \ge 1$** whenever a single blocker vertex $c_k \in V(D')$ certifies $E_{\mathrm{blk}}(k) \implies c_k \notin N^+_{D'}[Q']$.

**Theorem 3.1 (Generalized Digon + Triangle + Half-Blocker Independent-Set JSS Lift).**
Let $D = (V, A)$ be a finite loopless source-free digraph and $K \subseteq V$ an independent set with $D' := D - K$ source-free. For each $k \in K$, set $A_k := N^-_D(k)$ and $B_k := N^+_D(k) \setminus N^-_D(k)$. Suppose that for every $k \in K$:
1. $B_k \subseteq N^-_{D'}(A_k)$ (every one-way out-neighbor of $k$ closes a 3-cycle $k \to b \to a \to k$); and
2. Either **(a)** $|B_k| \le 1$, **or (b)** there exists $c_k \in V(D')$ such that $U_k := N^-_{D'}[c_k] \setminus A_k$ is disjoint from $B_k$ and every $u \in U_k$ is adjacent (in either direction) to every $b \in B_k$. *(Note: $N^-_{D'}[c_k] \subseteq A_k$ is the special case $U_k = \emptyset$.)*

Then $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$ via the exact same repaired coin $\theta_k$ as Theorem 1.1.

*Proof.*
In case (b), suppose $E_{\mathrm{blk}}(k)$ holds for $Q' \in \operatorname{supp}(\mu')$: $A_k \cap Q' = \emptyset$ and there exists $b \in B_k \cap Q'$. If $c_k \in N^+_{D'}[Q']$, pick $u \in N^-_{D'}[c_k] \cap Q'$. Since $A_k \cap Q' = \emptyset$, $u \in U_k$. By hypothesis, $u \notin B_k$ (so $u \ne b$) and $u$ is adjacent to $b$, contradicting the independence of $Q'$. Hence $E_{\mathrm{blk}}(k) \subseteq \{c_k \notin N^+_{D'}[Q']\}$, so
$$\beta_k \le 1 - \Pr_{\mu'}[c_k \in N^+_{D'}[Q']] \le 1 - \frac{1}{2} = \frac{1}{2}.$$
The remainder of the proof is identical to Theorem 1.1. $\square$

### 3.2 Source-Absorbed Serial-Star JSS Lift (Non-Source-Free $D - k$)

When $D - k$ is **not** source-free, $k$ has sole-predecessor out-neighbors $S_k = \{s : N^-_D(s) = \{k\}\}$.

**Theorem 3.2 (Source-Absorbed Serial-Star JSS Lift).**
Let $D = (V, A)$ be a finite loopless source-free digraph containing pairwise-disjoint vertex sets $T_i = \{k_i\} \cup S_{k_i}$ ($i = 1, \dots, t$) with no arcs between $T_i$ and $T_j$ ($i \ne j$) such that $D' := D - \bigcup_i T_i$ is source-free, and for each $i$:
- $A_{k_i} := N^-_D(k_i) = \{a_i\} \subseteq V(D')$ has size $1$;
- $S_{k_i}$ is a nonempty independent set with $N^-_D(s) = \{k_i\}$ and $N^+_D(s) \subseteq \{a_i\}$ for every $s \in S_{k_i}$ (each $s$ is either a sink or closes a 3-cycle ear $a_i \to k_i \to s \to a_i$);
- $N^+_D(k_i) \subseteq S_{k_i} \cup \{a_i\}$ (an optional digon $k_i \leftrightarrow a_i$ is allowed).

Then $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$.

*Proof.*
Let $\mu'$ be a $\mathrm{JSS}$ distribution on $D'$. For each $i$, let $p_i := \Pr_{\mu'}[a_i \in Q'] \le \frac{1}{2}$, $r_i := \Pr_{\mu'}[a_i \notin N^+_{D'}[Q']] \le \frac{1}{2}$, and $q_i := \Pr_{\mu'}[a_i \in N^+_{D'}(Q')] = 1 - p_i - r_i$. Then $r_i + q_i = 1 - p_i \ge \frac{1}{2}$, so $\theta_i := 0$ if $q_i = 0$ else $\frac{1/2 - r_i}{q_i} \in [0, 1]$. Lift $Q' \sim \mu'$ by adding, for each $i$ (coupled via $U \sim \mathrm{Unif}[0,1)$):
- nothing if $a_i \in Q'$ ($a_i \to k_i \to S_{k_i}$ 1-covers $k_i$ and 2-covers $S_{k_i}$);
- $\{k_i\}$ if $a_i \notin N^+_{D'}[Q']$ ($k_i$ 1-covers $\{k_i\} \cup S_{k_i}$);
- $\{k_i\}$ if $a_i \in N^+_{D'}(Q')$ and $U < \theta_i$, else $S_{k_i}$ (independent since $a_i \notin Q'$ and $N^+_D(S_{k_i}) \subseteq \{a_i\}$; $Q' \to a_i \to k_i$ already 2-covers $k_i$, and $S_{k_i} \subseteq Q$ 1-covers $S_{k_i}$).

Then $\Pr[k_i \in Q] = \frac{1}{2}$, $\Pr[k_i \in N^+_D[Q]] = p_i + \frac{1}{2} \ge \frac{1}{2}$, and for every $s \in S_{k_i}$, $\Pr[s \in Q] = (1 - \theta_i) q_i = \frac{1}{2} - p_i \le \frac{1}{2}$ and $\Pr[s \in N^+_D[Q]] = \frac{1}{2} + (\frac{1}{2} - p_i) = 1 - p_i \ge \frac{1}{2}$. $\square$

### 3.3 Exact Verification & Hit-Rate Benchmark (Suite 4)

- **Theorem 3.1 ($|B_k| \ge 2$):** 150/150 exact `Fraction` lifts verified (including 75 purely oriented $d^+(k) \ge 2$ instances).
- **Theorem 3.2 (non-SF $D - k$):** 100/100 exact `Fraction` lifts verified (3-cycle ears, sinks, multi-leaf stars, optional digons).
- **Hit-Rate Benchmark** (500 random oriented SC digraphs per row):

| Family | $n$ | Digon-Kernel (L200) | Digon + 1-Triangle (L202) | **Triangle + Half-Blocker (Thm 3.1)** | Gain over L202 |
|---|---:|---:|---:|---:|---:|
| Oriented SC $\Delta^- \le 3$ | 7 | 0.0% | 67.2% | **71.4%** | +4.2 pp |
| Oriented SC $\Delta^- \le 3$ | 9 | 0.0% | 69.8% | **77.6%** | +7.8 pp |
| Oriented SC $\Delta^- \le 3$ | 11 | 0.0% | 65.4% | **70.6%** | +5.2 pp |
| Oriented SC $\Delta^+ \le 3$ | 7 | 0.0% | 61.4% | **67.2%** | +5.8 pp |
| Oriented SC $\Delta^+ \le 3$ | 9 | 0.0% | 56.8% | **70.0%** | +13.2 pp |
| Oriented SC $\Delta^+ \le 3$ | 11 | 0.0% | 47.2% | **67.0%** | **+19.8 pp** |
