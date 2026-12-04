# SQK Lane 128: Minimum-Counterexample Reductions for Universal `StrongSim(D)`, Digon-Bearing $\Delta^-(D) \le 5$ Theorem U+, & Sink-Free $\Delta^+(D) \le 6$ Airtight U++

All artifacts live under `scratch/sqk-lane-strongsim-mince-and-d6/` with zero tracked repository file modifications.

---

## Executive Summary

### Target 1 — Universal `StrongSim(D)` Minimum-Counterexample Reductions & RO-CL Refutations
Recall that a finite loopless source-free digraph $D = (V, A)$ satisfies `StrongSim(D)` iff there exists a probability distribution $\lambda \in \Delta(\mathcal{Q}(D))$ over quasi-kernels of $D$ such that $\Pr_\lambda[v \in Q] \le 1/2$ and $\Pr_\lambda[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V(D)$. Combining Lane 122 Theorem A (Universal Hereditary SCC Reduction) with three new elementary lifting theorems gives:

1. **Theorem 1.1 (Zero Digons / Complete Reduction of Universal `StrongSim` to Oriented Strongly Connected Digraphs — PROVED):**
   If $u \leftrightarrow v$ is a digon in $D$ with $d^-_D(v) \ge 2$, then $D' := D - (u \to v)$ is source-free and `StrongSim(D')` $\implies$ `StrongSim(D)`. Consequently, **every minimum-$(|V(D)|, |A(D)|)$ counterexample to Universal `StrongSim(D)` is strongly connected of order $n \ge 5$ and ORIENTED (zero digons)**. More generally, `StrongSim` on any class closed under induced subdigraphs and digon-arc deletion (e.g., all digraphs, $\alpha \le k$, $\chi \le k$, $\vec{\chi} \le k$, $\Delta^\pm \le d$) reduces completely to oriented strongly connected digraphs in that class (plus $K_2^\leftrightarrow$).
2. **Theorem 1.2 (No Dominated Vertices / Generalized Twins — PROVED):**
   If $D$ contains distinct vertices $u, v$ with $N^-_D(u) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_D(u)$ (allowing either $u \to v$ or non-adjacency; $v \to u$ is excluded by looplessness), then $H := D - \{v\}$ is source-free and `StrongSim(H)` $\implies$ `StrongSim(D)`. Hence no minimum-order counterexample contains false twins or transitive-clone out-neighbors.
3. **Theorem 1.3 (No 3-Vertex Degree-(1,1) Subdivision — PROVED):**
   If $D$ contains a directed path $u \to b_1 \to b_2 \to b_3 \to w$ where $b_1, b_2, b_3$ are distinct vertices of in-degree $1$ and out-degree $1$ (both $u \neq w$ and $u = w$ allowed, with $D'$ source-free), then $D' := (D - \{b_1, b_2, b_3\}) + (u \to w)$ (omitting the loop when $u = w$) satisfies `StrongSim(D')` $\implies$ `StrongSim(D)`. Hence no minimum-order counterexample contains 3 consecutive degree-(1,1) vertices.
4. **Exact Uniform Random-Order Chvátal–Lovász (`RO-CL`) Refutations on Oriented SC Digraphs (PROVED):**
   Uniform `RO-CL` fails **every** fractional SQK / WLQK target on tiny oriented strongly connected digraphs:
   - Refutes `StrongSim(D)` ($\Pr[v \in Q] \le 1/2$) at **$n = 4$**: $C_4 + (1 \to 3)$, exact $\Pr[2 \in Q] = 3/4 > 1/2$;
   - Refutes `Plain WLQK >= 1/2` and `Sim(D)` ($\Pr[v \in N^+[Q]] \ge 1/2$) at **$n = 5$**: exact $\min_v \Pr[v \in N^+[Q]] = 2/5 < 1/2$;
   - Refutes `FSQK <= 1/2` ($\mathbb{E}[|Q|] \le n/2$) at **$n = 9$**: $C_3 + 6p$ (oriented SC), exact $\mathbb{E}[|Q|]/n = 41/81 = 0.506173 > 1/2$ (sharp: $C_3 + 5p$ at $n = 8$ has $47/96 < 1/2$).

### Target 2 — Audit of Lane 126 Theorems A & B, Complete Digon $\Delta^-(D) \le 5$ Theorem U+, & Sink-Free $\Delta^+(D) \le 6$ Airtight U++
1. **Independent Audit of Lane 126 Lemma 1, Theorem A, and Theorem B — 100% AIRTIGHT.**
2. **Theorem 2.1 (ALL Sink-Free $\Delta^-(D) \le 5$ Digraphs with Arbitrary Digons Satisfy Theorem U+ — PROVED):**
   Every finite loopless source-free **sink-free** digraph $D$ with $\Delta^-(D) \le 5$ (**arbitrary digons allowed**) has a vertex $v \in V(D)$ with $\Delta(v) - |T(v)| \le +1$ (satisfying Theorem U+). This strictly generalizes both Lane 126 Theorem A ($\Delta^- \le 4$ with digons) and Lane 126 Theorem B (oriented $\Delta^- \le 5$) via a 20-line 1-hop discharging proof using two exact digon-leaf observations ($|A(w)| \le d^-(x) - 1 \le 4$ for a digon-leaf $w \leftrightarrow x$, and $A(x) = \emptyset$ whenever $x$ has a pure digon-leaf). **Exact and sharp** at $\Delta^-(D) = 6$ via `SL-C_3[I_2]+4p` ($n = 30$, oriented SC sink-free, `max_U+ = -1`).
3. **Sink-Free $\Delta^+(D) \le 6$ under Airtight Theorem U++ (Structural Diagnosis + Finite Evidence — OPEN):**
   Zero failures across **229,359+ new targeted evaluations** (29,359 mixed-profile layered digraphs + 200,000 SA steps seeded from tight `parity-1` and `parity-2` witnesses; **1.43M+ combined with Lane 126**). New tight witnesses `Cay(Z_12, {1, 3, 7}) + 3p(parity-1)` (`hub_max = -1`, `part_max = 0`, 36/48 nonneg) and `Cay(Z_12, {1, 3, 7}) + 3p(parity-2)` (`part_max = -1`, 4 target hubs `-1`, only **8/48** hubs at `0`) expose the exact global counting obstruction pinning `max_U++ = 0`, while `C_3[I_3]+4p(prev-all)` ($n = 45$) sharply refutes Airtight U++ at $\Delta^+(D) = 7$ (`max_U++ = -2`).

---

## Part 1 — Target 1: Proofs of Theorems 1.1, 1.2, 1.3 & RO-CL Refutations

### Proof of Theorem 1.1 (Zero Digons / Oriented Strongly Connected Reduction)
**Lemma 1.1 (Digon Arc Deletion):** Let $D = (V, A)$ be a finite loopless source-free digraph containing a digon $u \leftrightarrow v$ (both $u \to v$ and $v \to u$ in $A$) with $d^-_D(v) \ge 2$. Let $D' := D - (u \to v)$. Then $D'$ is loopless and source-free, and `StrongSim(D')` $\implies$ `StrongSim(D)`.

*Proof.*
1. $D'$ is loopless, and $d^-_{D'}(v) = d^-_D(v) - 1 \ge 1$ while $d^-_{D'}(w) = d^-_D(w) \ge 1$ for all $w \neq v$, so $D'$ is source-free.
2. Let $Q \in \mathcal{Q}(D')$. Since $v \to u$ remains in $A(D')$, no independent set of $D'$ contains both $u$ and $v$; hence adding $u \to v$ back preserves independence of $Q$ in $D$. Moreover $N^+_{D'}[Q] \subseteq N^+_D[Q]$ and $N^+_{D'}[N^+_{D'}[Q]] \subseteq N^+_D[N^+_D[Q]] = V(D)$, so $Q \in \mathcal{Q}(D)$.
3. Thus any $\lambda \in \Delta(\mathcal{Q}(D'))$ satisfying `StrongSim(D')` is also a distribution on $\mathcal{Q}(D)$ with $\Pr_\lambda[w \in Q] \le 1/2$ and $\Pr_\lambda[w \in N^+_D[Q]] \ge \Pr_\lambda[w \in N^+_{D'}[Q]] \ge 1/2$ for all $w \in V(D)$. $\blacksquare$

**Theorem 1.1:** Suppose Universal `StrongSim` fails, and let $D$ be a counterexample minimizing first $|V(D)|$ and second $|A(D)|$. Then $D$ is strongly connected, $|V(D)| \ge 5$, and $D$ is **oriented** (has no digons).

*Proof.*
- By Lane 122 Theorem A (Universal Hereditary SCC Reduction applied to $\mathcal{F}_{<|V(D)|}$), $D$ must be strongly connected. Every source-free digraph of order $n \le 4$ is 4-colorable hence 2-OKP hence satisfies `StrongSim` (Lane 122 Cor. C1; for $n = 2$, $K_2^\leftrightarrow$ uses $\frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{1\}}$), so $|V(D)| \ge 5$ (and $|V(D)| \ge 3$ already suffices below).
- Suppose $D$ has a digon $u \leftrightarrow v$. If $d^-_D(u) = d^-_D(v) = 1$, then $N^-_D(\{u, v\}) = \emptyset$, contradicting strong connectivity since $V(D) \setminus \{u, v\} \neq \emptyset$. Thus without loss of generality $d^-_D(v) \ge 2$. Then $D' := D - (u \to v)$ is source-free with $|V(D')| = |V(D)|$ and $|A(D')| = |A(D)| - 1$, so `StrongSim(D')` holds by minimality of $D$, and Lemma 1.1 yields `StrongSim(D)`, a contradiction. $\blacksquare$

*Remark:* Lemma 1.1 preserves the underlying undirected graph ($\alpha$, $\chi$, planarity, cograph-ness) and is monotone under arc deletion ($\Delta^\pm$, $\vec{\chi}$), so the exact same reduction holds for every hereditary class closed under digon-arc deletion.

---

### Proof of Theorem 1.2 (No Dominated Vertices / Generalized Twins)
**Theorem 1.2:** Let $D = (V, A)$ be a finite loopless source-free digraph containing distinct vertices $u, v \in V$ such that $N^-_D(u) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_D(u)$ (note: looplessness forbids $v \to u$, while $u \to v$ and non-adjacency are both allowed). Then $H := D - \{v\}$ is loopless and source-free, and `StrongSim(H)` $\implies$ `StrongSim(D)`.

*Proof.*
1. For any $x \in V(H)$, if $v \in N^-_D(x)$ then $x \in N^+_D(v) \subseteq N^+_D(u)$, so $u \in N^-_H(x)$. Hence $H$ is source-free.
2. Let $\lambda_H \in \Delta(\mathcal{Q}(H))$ satisfy `StrongSim(H)`. For each $Q \in \mathcal{Q}(H)$, define:
   ```math
   \tilde{Q} := \begin{cases} Q \cup \{v\} & \text{if } u \in Q \text{ and } v \notin N^+_D(Q), \\ Q & \text{otherwise.} \end{cases}
   ```
   (When $u \to v$, $u \in Q \implies v \in N^+_D(Q)$, so $\tilde{Q} = Q$ identically.)
3. **$\tilde{Q} \in \mathcal{Q}(D)$:**
   - *Independence:* Only nontrivial when $\tilde{Q} = Q \cup \{v\}$. There is no arc $Q \to v$ since $v \notin N^+_D(Q)$, and no arc $v \to Q$ since $N^+_D(v) \cap Q \subseteq N^+_D(u) \cap Q = \emptyset$ (as $u \in Q$ and $Q$ is independent).
   - *2-Domination:* $Q \subseteq \tilde{Q}$ already 2-dominates $V(H)$. For $v$: if $v \in \tilde{Q}$ or $v \in N^+_D(Q)$ we are done; otherwise $u \notin Q$, so since $Q \in \mathcal{Q}(H)$ there exists $x \in N^+_H[Q]$ with $x \to u$, hence $x \to v$ (by $N^-_D(u) \subseteq N^-_D(v)$), so $v \in N^+_D(N^+_D[\tilde{Q}])$.
4. **Marginals:**
   - For every $x \in V(H)$: $x \in \tilde{Q} \iff x \in Q$ and $N^+_H[Q] \subseteq N^+_D[\tilde{Q}]$, so $\Pr[x \in \tilde{Q}] \le 1/2$ and $\Pr[x \in N^+_D[\tilde{Q}]] \ge 1/2$.
   - For $v$: $v \in \tilde{Q} \implies u \in Q$, so $\Pr[v \in \tilde{Q}] \le \Pr[u \in Q] \le 1/2$. Moreover, $u \in N^+_H[Q] \implies v \in N^+_D[\tilde{Q}]$ (if $u \in Q$, either $v \in N^+_D(Q)$ or $v \in \tilde{Q}$; if $u \in N^+_H(Q)$, some $x \in Q$ has $x \to u$ hence $x \to v$). Therefore $\Pr[v \in N^+_D[\tilde{Q}]] \ge \Pr[u \in N^+_H[Q]] \ge 1/2$. $\blacksquare$

---

### Proof of Theorem 1.3 (No 3-Vertex Degree-(1,1) Subdivision)
**Theorem 1.3:** Let $D$ be a finite loopless source-free digraph containing a directed path $u \to b_1 \to b_2 \to b_3 \to w$ where $b_1, b_2, b_3$ are distinct vertices with $N^-_D(b_1) = \{u\}$, $N^+_D(b_1) = \{b_2\}$, $N^-_D(b_2) = \{b_1\}$, $N^+_D(b_2) = \{b_3\}$, $N^-_D(b_3) = \{b_2\}$, $N^+_D(b_3) = \{w\}$, and $u, w \notin \{b_1, b_2, b_3\}$.
- If $u \neq w$, let $D' := (D - \{b_1, b_2, b_3\}) + (u \to w)$ (always loopless and source-free).
- If $u = w$ and $d^-_D(u) \ge 2$, let $D' := D - \{b_1, b_2, b_3\}$ (loopless and source-free; note if $u = w$ and $d^-_D(u) = 1$ in a strongly connected $D$, then $D = C_4$, which trivially satisfies `StrongSim`).

In both cases, `StrongSim(D')` $\implies$ `StrongSim(D)`.

*Proof.* Let $\lambda_{D'} \in \Delta(\mathcal{Q}(D'))$ satisfy `StrongSim(D')`. Partition $\mathcal{Q}(D')$ into four disjoint events:
- **Event A:** $u \in Q'$ (probability $p_A \le 1/2$; when $u \neq w$, $u \to w \in A(D') \implies w \notin Q'$);
- **Event B:** $u \in N^+_{D'}(Q')$ and $w \in Q'$ (probability $p_B$; empty if $u = w$);
- **Event D:** $u \in N^+_{D'}(Q')$ and $w \notin Q'$ (probability $p_D$);
- **Event CE:** $u \notin N^+_{D'}[Q']$ (probability $q_1 = 1 - \Pr[u \in N^+_{D'}[Q']] \le 1/2$).

Note $p_A + p_B + p_D + q_1 = 1$.

**Case 1 ($u \neq w$):** Define
```math
\beta_B := \min\!\left(p_B,\; \frac{1}{2} - q_1\right), \qquad \beta_D := \max\!\left(0,\; \frac{1}{2} - p_A - q_1 - \beta_B\right).
```
Since $q_1 \le 1/2$, $0 \le \beta_B \le p_B$. If $\beta_D > 0$, then $\beta_B = p_B$ (since $1/2 - p_A - q_1 \le 1/2 - q_1$), so $0 \le \beta_D = 1/2 - p_A - q_1 - p_B \le 1 - p_A - q_1 - p_B = p_D$, and also $\beta_D \le 1/2 - p_A$. Set $\alpha_B := \beta_B / p_B$ (if $p_B > 0$) and $\alpha_D := \beta_D / p_D$ (if $p_D > 0$). Lift each $Q' \in \mathcal{Q}(D')$ as follows:
- Event A: $\tilde{Q} := Q' \cup \{b_3\}$ (weight $1$). Independent since $w \notin Q'$; $u \to b_1 \to b_2$ and $b_3 \to w \to N^+(w)$, preserving $N^+_{D'}[Q'] \subseteq N^+_D[\tilde{Q}]$.
- Event CE: $\tilde{Q} := Q' \cup \{b_1\}$ (weight $1$). Independent since $u \notin Q'$; $b_1 \to b_2 \to b_3$; since $u \notin N^+_{D'}[Q']$, the arc $u \to w$ in $D'$ was unused for 1- or 2-domination of $w$, so $Q'$ already 2-dominates $V(D')$ in $D$.
- Event B: $Q' \cup \{b_1\}$ with weight $\alpha_B$, and $Q' \cup \{b_2\}$ with weight $1 - \alpha_B$. Both independent ($u \notin Q'$); $w \in Q'$ already 1-dominates $w$; $b_1 \to b_2 \to b_3$ (for $\{b_1\}$) and $N^-(u) \to u \to b_1$, $b_2 \to b_3$ (for $\{b_2\}$).
- Event D: $Q' \cup \{b_1, b_3\}$ with weight $\alpha_D$, and $Q' \cup \{b_2\}$ with weight $1 - \alpha_D$. Both independent ($u, w \notin Q'$); $b_3 \to w$ (for $\{b_1, b_3\}$) and $b_2 \to b_3 \to w$, $N^-(u) \to u \to b_1$ (for $\{b_2\}$), preserving 2-domination of $w$ and $N^+_{D'}[Q'] \subseteq N^+_D[\tilde{Q}]$.

Every vertex $x \in V(D')$ retains $\Pr[x \in \tilde{Q}] = \Pr[x \in Q'] \le 1/2$ and $\Pr[x \in N^+_D[\tilde{Q}]] \ge \Pr[x \in N^+_{D'}[Q']] \ge 1/2$. For $b_1, b_2, b_3$, writing $\beta_1 := \beta_B + \beta_D \in [\frac{1}{2} - p_A - q_1,\; \frac{1}{2} - q_1]$:
- $\Pr[b_1 \in \tilde{Q}] = q_1 + \beta_1 \le 1/2$ and $\Pr[b_1 \in N^+_D[\tilde{Q}]] = p_A + q_1 + \beta_1 \ge 1/2$;
- $\Pr[b_2 \in \tilde{Q}] = (p_B + p_D) - \beta_1 = 1 - p_A - q_1 - \beta_1 \le 1/2$ and $\Pr[b_2 \in N^+_D[\tilde{Q}]] = 1 - p_A \ge 1/2$;
- $\Pr[b_3 \in \tilde{Q}] = p_A + \beta_D \le 1/2$ and $\Pr[b_3 \in N^+_D[\tilde{Q}]] = p_A + \beta_D + (p_B - \beta_B) + (p_D - \beta_D) = 1 - q_1 - \beta_B \ge 1/2$.

**Case 2 ($u = w$):** Here $p_B = 0$ and $p_D = 1 - p_A - q_1 \ge 1/2 - q_1 \ge 0$. Set $\beta_1 := 1/2 - q_1 \in [0, p_D]$ and $\alpha := \beta_1 / p_D$ (if $p_D > 0$). Lift Event A to $Q' \cup \{b_2\}$, Event CE to $Q' \cup \{b_1, b_3\}$ (independent since $u \notin Q'$), and Event D to $Q' \cup \{b_1\}$ (weight $\alpha$) and $Q' \cup \{b_2\}$ (weight $1 - \alpha$). Then $\Pr[b_1 \in \tilde{Q}] = q_1 + \beta_1 = 1/2$, $\Pr[b_1 \in N^+[\tilde{Q}]] = p_A + 1/2 \ge 1/2$, $\Pr[b_2 \in \tilde{Q}] = p_A + (p_D - \beta_1) = 1/2$, $\Pr[b_2 \in N^+[\tilde{Q}]] = 1$, $\Pr[b_3 \in \tilde{Q}] = q_1 \le 1/2$, and $\Pr[b_3 \in N^+[\tilde{Q}]] = 1 - \beta_1 = 1/2 + q_1 \ge 1/2$. $\blacksquare$

*Note on $d^-(v) = 1$ / shorter subdivisions:* Deleting a single $d^-(v) = 1$ vertex $v$ ($N^-(v) = \{u\}$) encounters the exact lifting obstruction $u \notin N^+_H[Q]$ with $N^+(v) \cap Q \neq \emptyset$ (neither $Q$ nor $Q \cup \{v\}$ is a QK of $D$), and deleting $N^+[v]$ encounters $u \in Q_1$ (leaving $N^{++}(v) \cap V(H_1)$ at distance 3 from $u$). Reducing $d^-(v) = 1$ or length-1,2 subdivisions requires a non-local or $(w, c)$-dual argument.

---

### Exact Uniform RO-CL Refutations on Oriented SC Digraphs
Exact enumeration over all $n!$ permutations (and symmetry-reduced exact enumeration for $C_3 + 6p$) in `verify_all.py` proves:
1. **`StrongSim(D)` refuted at $n = 4$:** $V = \{0,1,2,3\}$, $A = \{(0,3),(1,0),(1,3),(2,1),(3,2)\}$ (oriented SC). Exact inclusion probabilities are $[1/2, 1/4, \mathbf{3/4}, 0]$, so $\Pr[2 \in Q] = 3/4 > 1/2$.
2. **`Plain WLQK >= 1/2` and `Sim(D)` refuted at $n = 5$:** $V = \{0,1,2,3,4\}$, $A = \{(0,4),(1,0),(1,3),(2,0),(2,1),(3,0),(4,1),(4,2),(4,3)\}$ (oriented SC). Exact $\min_v \Pr[v \in N^+[Q]] = \mathbf{2/5} < 1/2$.
3. **`FSQK <= 1/2` refuted at $n = 9$:** $C_3 + 6p$ ($0 \to 1 \to 2 \to 0$ plus $0 \to p_j \to 1$ for $j = 1, \dots, 6$, oriented SC). Exact $\mathbb{E}[|Q|]/n = \mathbf{41/81} \approx 0.506173 > 1/2$ (threshold is sharp: $C_3 + 5p$ at $n = 8$ gives $47/96 < 1/2$).

---

## Part 2 — Target 2: Lane 126 Audit, Complete Digon $\Delta^-(D) \le 5$ Theorem U+, & Sink-Free $\Delta^+(D) \le 6$ Airtight U++

### 2.1 Independent Audit of Lane 126 Lemma 1, Theorem A, and Theorem B
All three results from Lane 126 are **100% airtight**:
- **Lemma 1:** For any finite loopless source-free digraph $D$ (arbitrary digons), every $x \in V$ and $u \in N^-(x)$ satisfy $A(x) := \{w : x \in S(w)\} \subseteq N^-(u)$ (since $x \in S(w) \implies x \notin N^+[w]$ and $N^-(x) \subseteq N^+(w)$, so $u \in N^+(w)$), hence $|A(x)| \le \min_{u \in N^-(x)} d^-(u) \le \Delta^-(D)$.
- **Theorem A (All sink-free $\Delta^-(D) \le 4$, arbitrary digons)** and **Theorem B (All oriented sink-free $\Delta^-(D) \le 5$):** Both discharging proofs are completely valid and are strictly subsumed by Theorem 2.1 below.

---

### 2.2 Proof of Theorem 2.1 (ALL Sink-Free $\Delta^-(D) \le 5$ Digraphs with Arbitrary Digons Satisfy Theorem U+)
**Theorem 2.1:** Every finite loopless source-free **sink-free** digraph $D = (V, A)$ with $\Delta^-(D) \le 5$ (**arbitrary digons allowed**) has a vertex $v \in V$ satisfying $\Delta(v) - |T(v)| := |S(v)| - d^+(v) - |T(v)| \le +1$ (i.e., Theorem U+ holds). This bound is **exact and sharp** at $\Delta^-(D) = 6$.

*Proof.* Suppose for contradiction that $|S(v)| - d^+(v) - |T(v)| \ge 2$ for every $v \in V$. Set $V_k := \{w \in V : d^-(w) = k\}$ ($k \in \{1, \dots, 5\}$), $r_{12}(w) := |N^-(w) \cap (V_1 \cup V_2)|$, and assign initial charge:
```math
\Phi_0(w) := |A(w)| - d^-(w) - 2 - |T(w)|.
```
By double counting $\sum_{w} |A(w)| = \sum_v |S(v)|$ and $\sum_w d^-(w) = \sum_v d^+(v)$, we have
```math
\sum_{w \in V} \Phi_0(w) = \sum_{v \in V} \bigl(|S(v)| - d^+(v) - 2 - |T(v)|\bigr) \ge 0.
```
Define the set of *extra-senders*
```math
E := \{v \in V_1 : d^+(v) = 1,\; |T(v)| = 0,\; r_{12}(v) = 0,\; \text{and } v \text{ is not in a digon with its unique out-neighbor}\}.
```
Apply two 1-hop discharging rules:
- **Rule 1:** Every $v \in V_1 \cup V_2$ sends $+1$ along every outgoing arc $v \to y$.
- **Rule 2:** Every $v \in E$ sends an additional $+1$ along its unique outgoing arc $v \to x$.

**Claim (Pure Digon-Leaf Forcing):** For every $v \in E$ with $N^+(v) = \{x\}$, $x$ has at least $3$ *pure digon-leaves* $s \in S(v)$ satisfying $N^-(s) = N^+(s) = \{x\}$ (in particular $s \notin E$).

*Proof of Claim.* Let $N^-(v) = \{u\}$. Since $v \in E$, $u \neq x$ and $r_{12}(v) = 0$, so $d^-(u) \ge 3$. From $|S(v)| \ge d^+(v) + |T(v)| + 2 = 3$, every $s \in S(v)$ has $\emptyset \neq N^-(s) \subseteq N^+(v) = \{x\}$, so $N^-(s) = \{x\}$ and $d^-(s) = 1$ (hence $s \neq u$). Since $|T(v)| = 0$ and $S(v)$ is independent, every $s \in S(v)$ has $\emptyset \neq N^+(s) \subseteq \{v, x\}$; since $N^-(v) = \{u\}$ and $s \neq u$, we cannot have $s \to v$, so $N^+(s) = \{x\}$ for all $s \in S(v)$. $\square$

Now bound $\Phi_{\mathrm{final}}(w)$ for every $w \in V$, setting $b(w) := |N^-(w) \cap E|$:
1. **$b(w) \ge 1$:** By the Claim, $w$ has at least $3$ pure digon-leaves $s_1, s_2, s_3 \in N^-(w) \setminus E$. Applying Lemma 1 to $w$ and $s_1 \in N^-(w)$ gives $A(w) \subseteq N^-(s_1) = \{w\}$; since $w \notin A(w)$, we get **$A(w) = \emptyset$**. Also $b(w) \le d^-(w) - 3 \le 2$ (and $d^-(w) \ge 4$, so $w \notin V_1 \cup V_2$). Hence
   ```math
   \Phi_{\mathrm{final}}(w) = (0 - d^-(w) - 2 - |T(w)|) + r_{12}(w) + b(w) \le (r_{12}(w) - d^-(w)) - |T(w)| \le 0.
   ```
2. **$b(w) = 0$ and $r_{12}(w) \ge 1$:** Lemma 1 gives $|A(w)| \le 2$, so
   ```math
   \Phi_{\mathrm{final}}(w) \le (2 - d^-(w) - 2 - |T(w)|) + r_{12}(w) - \mathbf{1}_{w \in V_1 \cup V_2}\, d^+(w) \le 0.
   ```
3. **$b(w) = 0$ and $r_{12}(w) = 0$:** $w$ receives $0$, and Lemma 1 gives $|A(w)| \le 5$.
   - $w \in V_3 \cup V_4 \cup V_5$: $\Phi_{\mathrm{final}}(w) \le 5 - d^-(w) - 2 \le 0$ (and $\le -1$ for $w \in V_4 \cup V_5$).
   - $w \in V_2$: $w$ sends $d^+(w) \ge 1$, so $\Phi_{\mathrm{final}}(w) \le (5 - 2 - 2) - 1 = 0$.
   - $w \in E$: $w$ sends $2$, so $\Phi_{\mathrm{final}}(w) \le (5 - 1 - 2) - 2 = 0$.
   - $w \in V_1 \setminus E$: if $d^+(w) \ge 2$ or $|T(w)| \ge 1$, then $\Phi_{\mathrm{final}}(w) \le 0$. Otherwise $d^+(w) = 1$, $|T(w)| = 0$, and $w$ is in a digon with its unique out-neighbor $x$, so $N^-(w) = N^+(w) = \{x\}$. By Lemma 1, $A(w) \subseteq N^-(x)$, and since $w \in N^-(x) \setminus A(w)$, we get $|A(w)| \le d^-(x) - 1 \le 4$, giving $\Phi_{\mathrm{final}}(w) \le (4 - 1 - 2) - 1 = 0$.

Thus $\Phi_{\mathrm{final}}(w) \le 0$ for all $w \in V$. Since $\sum_w \Phi_{\mathrm{final}}(w) = \sum_w \Phi_0(w) \ge 0$, we must have $\Phi_{\mathrm{final}}(w) = 0$ for **every** $w \in V$. We derive a contradiction in four short steps:
- **$E = \emptyset$:** If $v_1 \in E$ with $N^+(v_1) = \{x\}$, equality in Case 1 forces $b(x) = 2$ and $d^-(x) = 5$, so $x$ has exactly $3$ pure digon-leaves $s_1, s_2, s_3$. Every $y$ with $N^-(y) = \{x\}$ lies in $S(v_1)$, hence by the Claim is a pure digon-leaf on $x$, so $S(s_1) = \{s_2, s_3\}$. Then $|S(s_1)| - d^+(s_1) - |T(s_1)| = 2 - 1 - 0 = 1 < 2$, contradiction.
- **$V_1 = \emptyset$:** If $v \in V_1$, pick $y \in N^+(v)$ (sink-free). Since $b(y) = 0$ and $v \in N^-(y) \cap V_1$, Lemma 1 gives $|A(y)| \le 1$, so Case 2 gives $\Phi_{\mathrm{final}}(y) \le (1 - d^-(y) - 2) + r_{12}(y) \le -1 < 0$, contradiction.
- **$V_2 = \emptyset$:** Since $V_1 = \emptyset$, no vertex has $d^-(y) = 1$, so any $v$ with $d^+(v) = 1$ has $S(v) = \emptyset$ and $\Delta(v) = -1 < 2$. Hence every $v \in V_2$ has $d^+(v) \ge 2$. If $v \in V_2$, then in Case 2 $\Phi_{\mathrm{final}}(v) \le -d^+(v) \le -2$, and in Case 3 $\Phi_{\mathrm{final}}(v) \le (5 - 2 - 2) - 2 = -1 < 0$, contradiction.
- **Final contradiction:** Now $V = V_3 \cup V_4 \cup V_5$ with $r_{12} = b = 0$ everywhere. Equality in Case 3 forces $V_4 = V_5 = \emptyset$, so $V = V_3$. Then Lemma 1 gives $|A(w)| \le 3$ for all $w$, so $\Phi_0(w) \le 3 - 3 - 2 = -2 < 0$, contradiction. $\blacksquare$

**Exact Sharpness at $\Delta^-(D) = 6$:** `SL-C_3[I_2]+4p` ($n = 30$, oriented SC sink-free, $\Delta^-(D) = \Delta^+(D) = 6$) has $\min_v(\Delta(v) - |T(v)|) = +2$ (`max_U+ = -1`), verified in `verify_all.py`.

---

### 2.3 Sink-Free $\Delta^+(D) \le 6$ under Airtight Theorem U++
Across **229,359+ new targeted evaluations** (29,359 mixed-profile layered digraphs + 200,000 SA steps seeded from `parity-1` and `parity-2`, allowing arbitrary digons) — **1.43M+ combined with Lane 126** — Airtight Theorem U++ had **0 failures** (`min max_U++ = 0`).

Two new tight $\Delta^+(D) = 6$ witnesses on `Cay(Z_12, {1, 3, 7}) + 3p` ($n = 48$, oriented SC sink-free) isolate the exact global obstruction:
- **`Cay(Z_12, {1, 3, 7}) + 3p(parity-1)`** (odd-hub partners $\to 0$, even-hub partners $\to 1$): **all 12 hubs fail** (`hub_max = -1`, with hubs `0, 1` at `-2`), while all 36 partners barely survive at `0` ($d^+(p) = 1$, $|S(p)| = 3$, $|T(p)| = 1$). Pushing partners to fail requires target hubs with $q \ge 4$ partners, which leaves only $\le 2$ hub out-arcs and forces $|T| = 0$ on every 4-partner hub — impossible in a finite graph since each 4-partner hub would consume 2 disjoint 4-partner hubs ($2|V_4| > |V_4|$).
- **`Cay(Z_12, {1, 3, 7}) + 3p(parity-2)`** (odd-hub partners $\to \{0, 2\}$, even-hub partners $\to \{1, 3\}$): **all 36 partners and 4 target hubs fail (`<= -1`)**, leaving only **8/48** non-target hubs at `0` ($d^+(h) = 6$, $|S_{\mathrm{rep}}(h)| = 9$, $|T(h)| = 2$). Pushing those 8 hubs to fail requires $|S_{\mathrm{rep}}(h)| \ge 10$, unattainable when every hub has $q \le 3$ ($\max 3 \times 3 = 9$).
- **Exact sharpness at $\Delta^+(D) = 7$:** `C_3[I_3]+4p(prev-all)` ($n = 45$, oriented SC sink-free, $\Delta^+(D) = 7$) has `max_U++ = -2` (0/45 vertices survive).

---

## Verification Receipts

- `scratch/sqk-lane-strongsim-mince-and-d6/verify_all.py`: **EXIT CODE 0** (all 3 exact integer/`Fraction` suites pass):
  - Suite 1: 50/50 exact `Fraction` lifts for Thm 1.1, 50/50 for Thm 1.2, 25 ($u \neq w$) + 25 ($u = w$) for Thm 1.3; exact RO-CL refutations at $n = 4$ ($3/4 > 1/2$), $n = 5$ ($2/5 < 1/2$), and $n = 9$ ($41/81 > 1/2$).
  - Suite 2: 2,000/2,000 digon-bearing sink-free $\Delta^-(D) \le 5$ digraphs verified against Lemma 1, digon-leaf bounds, and Theorem 2.1 (0 fails); `SL-C_3[I_2]+4p` ($n = 30$, $\Delta^- = 6$, `max_U+ = -1`).
  - Suite 3: Exact Airtight U++ checks on `C_3[I_2]+4p(prev-all)` (`0`), `C_3[I_3]+3p(prev-all)` (`0`), `Cay(Z_12,{1,3,7})+3p(parity-1)` (`0`, 36/48 nonneg), `parity-2` (`0`, 8/48 nonneg), and `C_3[I_3]+4p(prev-all)` ($\Delta^+ = 7$, `-2`).
- C++17 probes (`probe_target1_strongsim.cpp`, `probe_target2_uplusplus_d6.cpp`, `search_d6_upp_mixed.cpp`, `attack_d6_and_rocl.cpp`): 17,436 digon-bearing $\Delta^- \le 5$ tests (0 fails), 29,359 mixed-profile layered $\Delta^+ \le 6$ tests (0 fails), 200,000 seeded `parity-1`/`parity-2` SA steps (0 fails).
