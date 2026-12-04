# SQK Lane 156 Report: Independent Audit of Lane 154, Universal $\alpha(D) \le 2$ Reductions, and `NormGreedy` + QK-Repair Analysis

**Workspace:** `scratch/sqk-lane-normgreedy-repair-and-alpha2/` (zero tracked repository or Lean files modified).
**Exact Verifier:** `verify_all.py` (3 exact integer / `fractions.Fraction` suites, exits `0`).
**Search Scripts:** `probe_normgreedy_repair.cpp`, `probe_a2_deep_and_min_witness.cpp`, `probe_mis_normgreedy_and_a2.cpp`, `sa_mis_repair_and_a2.cpp`, `probe_a2_mis_push.cpp`, `probe_a2_structure.cpp`, `probe_a2_algs.py`, `probe_randcl.cpp`, `sa_randcl.cpp`, `probe_randcl_a2_gadget.cpp`, `sa_randcl_a2.cpp`, `probe_a2_min_and_n6.cpp`.

---

## 1. Independent Audit of Lane 154 (`sc_d7cea1c6cf3137ebf1c18352dca2000eae5b235fa8aea9957e99045ccc5e8f80`)

We independently audited every theorem, edge case, and exact witness reported by Lane 154 (`scratch/sqk-lane-alpha2-universal-and-norm-sampling/`):

| Lane 154 Result | Audit Verdict | Exact Verification & Edge-Case Notes |
|---|---|---|
| **Thm 2.1** (Source-SCC Reduction for $\alpha \le 2$) | **Airtight (with minor tie-breaking note)** | Verified on `60` $r=2$ and `680` $r=1$ exact `Fraction` instances with digons, sinks, and zero weights. **Minor audit catch:** when selecting a weighted king of a semicomplete subdigraph ($D[C_i]$ or $D[R_0]$) in the presence of zero weights, maximizing $w(N^+[v])$ alone does *not* guarantee $v$ is a king (e.g., transitive $T_3$: $0 \to 1 \to 2, 0 \to 2$ with $w=(0,1,0)$ has $w(N^+[1]) = w(N^+[0]) = 1$, yet $1$ is not a king). Lexicographic maximization of $(w(N^+[v]), \lvert N^+[v] \rvert)$ fixes this unconditionally. |
| **Thm 2.2** (Universal Sink / Zero-Out-Weight Deletion via Chvátal–Lovász, all $\alpha$) | **100% Airtight** | Deleting $N^+[z]$ (not merely $z$) when $w(N^+(z)) = 0$ lifts any QK $Q'$ of $D - N^+[z]$ achieving $F_{D'}(w')$ to $Q = Q'$ (if $Q' \cap N^-(z) \neq \emptyset$) or $Q = Q' \cup \{z\}$ (otherwise), preserving $\ge F_D(w)$ including when $W' = 0$. Verified on `400/400` exact `Fraction` instances across arbitrary $\alpha$, digons, and sinks. |
| **Lemma 2.3 & Obs 2.4** (2-QK $B(I)$-Domination & Zero-Loss 1-QK Closure) | **100% Airtight** | Confirmed structurally and via exact checks. |
| **Thm 3.1** (Universal `NormGreedy` Independent Set $\ge F_D(w)$, all $\alpha$) | **100% Airtight** | 10-line induction holds for every finite loopless digraph (arbitrary $\alpha$, digons, sinks, zero weights); digons add strictly nonnegative excess $\frac{1}{W}\sum_{\text{digons}} w(u)w(v)$. Verified on `150/150` exact `Fraction` instances. |
| **Cor 3.2** (All-MIS-QK Closure) | **100% Airtight** | Extending `NormGreedy`'s output to a MIS yields a valid QK of size $\le \alpha(D)$ with $\mathbb{E}[w(N^+[Q])] \ge F_D(w) \ge (\frac{1}{2}+\frac{1}{2n})W$, giving `Sim(D)` for $n \ge 2\alpha(D)$. |
| **Thm 3.3** (QK-Restricted Sampling Breaks on $T_4$) | **100% Airtight** | Independently reconstructed $T_4$ ($0 \to 1 \to 2 \to 3 \to 0, 0 \to 2, 3 \to 1$, kings $\{0, 2, 3\}$, non-king $1$): exact `Fraction` coverage is $\frac{1}{4}$ at $w=(0,3,1,0)$ and $\frac{12203}{112404}$ at $w=(1,1000,100,1)$. |

---

## 2. Target 2 — Universal $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ & `Sim(D)` (Strongly Connected, No H1/H2)

### 2.1 New Proved Theorems

**Theorem 2.1 (Universal Heavy-Vertex / Small-Out-Weight Reduction, ALL digraphs, ANY $\alpha$).**
*Let $D=(V,A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons and sinks) and $w: V \to \mathbb{R}_{\ge 0}$ with $W = \sum_{v \in V} w(v) > 0$. Suppose there exists $z \in V$ with $w(N^+(z)) \le w(z)$ (strictly generalizing Lane 154 Thm 2.2's $w(N^+(z)) = 0$). Let $D' = D - N^+[z]$ and $W' = w(V \setminus N^+[z])$. If $D'$ has a QK $Q'$ with $w(N^+_{D'}[Q']) \ge W'/2$ (or any QK $Q'$ when $W' = 0$), then the Chvátal–Lovász lift*
```math
Q := \begin{cases} Q' & \text{if } Q' \cap N^-(z) \neq \emptyset, \\ Q' \cup \{z\} & \text{if } Q' \cap N^-(z) = \emptyset \end{cases}
```
*is a valid QK of $D$ satisfying $w(N^+_D[Q]) \ge W/2$.*

*Proof.* Validity of $Q$ as a QK of $D$ is standard Chvátal–Lovász: every vertex in $N^+(z)$ is at distance $1$ from $z$ (hence $\le 2$ from $Q'$ if $Q' \cap N^-(z) \neq \emptyset$, and $\le 1$ from $Q' \cup \{z\}$ otherwise). Since $W' = W - w(z) - w(N^+(z))$:
- If $Q' \cap N^-(z) = \emptyset$, $N^+_D[Q]$ is the disjoint union $N^+_{D'}[Q'] \cup N^+[z]$, so
  $$w(N^+_D[Q]) \ge \frac{W'}{2} + w(z) + w(N^+(z)) = \frac{W + w(z) + w(N^+(z))}{2} \ge \frac{W}{2}.$$
- If $Q' \cap N^-(z) \neq \emptyset$, then $z \in N^+_D(Q') \setminus V(D')$, so
  $$w(N^+_D[Q]) \ge w(N^+_{D'}[Q']) + w(z) \ge \frac{W'}{2} + w(z) = \frac{W + w(z) - w(N^+(z))}{2} \ge \frac{W}{2}. \qquad \square$$

*Sharpness for $F_D(w)$:* On $C_3$ ($0 \to 1 \to 2 \to 0$) with $w = (1, 1, 0)$ and $z = 0$, we have $w(N^+(0)) = 1 = w(0)$, $D' = \{2\}$, $Q' = \{2\}$, and the lift $Q = \{2\}$ gives $w(N^+_D[Q]) = 1 = W/2 < \frac{3}{2} = F_{C_3}(w)$. Thus $w(N^+(z)) \le w(z)$ preserves $W/2$ unconditionally, whereas preserving $F_D(w)$ in the lift requires $w(N^+(z)) = 0$.

**Theorem 2.2 (King-Partner Closure for $\alpha(D) \le 2$, NO H1/H2).**
*Let $D=(V,A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (zero degree bound, arbitrary digons and sinks) and $w: V \to \mathbb{R}_{\ge 0}$ with $W > 0$. Define $\Phi(v) := w(N^+[v]) + \frac{1}{2}w(M(v))$.*
1. *If there exists ANY 1-QK $v \in S_{\mathrm{ok}}$ with $\Phi(v) \ge F_D(w)$ (resp. $\Phi(v) \ge W/2$), then letting $k(v)$ be a lexicographic weighted king of the semicomplete subdigraph $D[M(v)]$ (or $Q = \{v\}$ if $M(v) = \emptyset$), $Q = \{v, k(v)\}$ is a valid QK of $D$ with $w(N^+[Q]) \ge F_D(w)$ (resp. $\ge W/2$).*
2. *More generally, if for every $v \in \mathrm{supp}(w)$ either (a) $v \in S_{\mathrm{ok}}$, or (b) $D[M(v)]$ has a weighted king $k(v)$ with $B(v) \cap B(k(v)) = \emptyset$, or (c) some QK $Q_v \in \mathcal{Q}(D)$ satisfies $w(N^+[Q_v]) \ge \Phi(v)$, then $\max_{Q \in \mathcal{Q}(D)} w(N^+[Q]) \ge F_D(w)$.*

*Proof.* Since $\alpha(D) \le 2$, $D[M(v)]$ is semicomplete for every $v$, so its lexicographic maximizer $k(v)$ of $(w(N^+_{M(v)}[u]), \lvert N^+_{M(v)}[u] \rvert)$ is a king of $D[M(v)]$ with $w(N^+_{M(v)}[k(v)]) \ge \frac{1}{2}w(M(v))$. Whenever $v \in S_{\mathrm{ok}}$ (i.e. $B(v) = \emptyset$), $B(v) \cap B(k(v)) = \emptyset$ holds automatically without (H1) or (H2), so $Q = \{v, k(v)\}$ is a valid 2-QK with $w(N^+[Q]) \ge \Phi(v)$. Part (2) follows immediately from $\sum_{v \in V} \frac{w(v)}{W}\Phi(v) \ge F_D(w)$ (Theorem 3.1). $\square$

### 2.2 Combined Structural Frontier for Universal $\alpha(D) \le 2$ (Open Problem Status)

Combining Lane 145/147 (Universal $n \le 8$ `StrongSim` closure), Lane 150 Thm 2.1, Lane 154 Thm 2.1, and our Theorems 2.1–2.2, any vertex-minimal source-free counterexample $(D, w)$ to Plain WLQK $\ge 1/2$ (and hence `Sim(D)`) with $\alpha(D) \le 2$ must satisfy **all six** conditions simultaneously:
1. $\lvert V(D) \rvert \ge 9$ (all source-free $n \le 8$ already satisfy `StrongSim`);
2. $D$ is **strongly connected** (Lane 154 Thm 2.1);
3. $D$ **violates (H1) or (H2)** (Lane 150 Thm 2.1);
4. $w(N^+(z)) > w(z)$ for every $z \in V$ (Theorem 2.1; hence zero sinks and $\max_z w(z) < W/2$);
5. $\Phi(v) < W/2$ for every 1-QK $v \in S_{\mathrm{ok}}$ (Theorem 2.2);
6. Every vertex $v$ with $\Phi(v) \ge F_D(w)$ satisfies $B(v) \cap B(k(v)) \neq \emptyset$ for every weighted king $k(v)$ of $D[M(v)]$.

**Open / Empirical Status (NOT a proof):** Unconditional closure of strongly connected $\alpha(D) \le 2$ digraphs satisfying (1)–(6) remains **open**. Empirically, adversarial SA found `0` failures of $\max_Q w(N^+[Q]) \ge F_D(w)$ across `400,000` steps ($n = 7, 8, 9, 10, 12$, `min(maxq-F)/W = 0.000000`) and `0` failures across `362,837` H1-failing SC hits optimizing $\max_Q w(N^+[Q])/W$ directly ($n = 8, 10, 12, 16$, `min(maxq/W) = 0.585507`).

---

## 3. Target 3 — `NormGreedy` + QK-Repair & `RandCL` on General Digraphs

We completely characterized `NormGreedy` + Chvátal–Lovász repair (both non-maximal and maximal-independent-set variants) and Randomized Chvátal–Lovász (`RandCL`), proving where they hold and exhibiting minimal exact break witnesses where they fail.

### 3.1 Proved Positive Theorem

**Theorem 3.1 (Semicomplete Zero-Loss CL-Repair, $\alpha(D) = 1$).**
*For every finite loopless semicomplete digraph $D=(V,A)$ ($\alpha(D) = 1$, arbitrary digons and sinks) and every $w: V \to \mathbb{R}_{\ge 0}$ with $W > 0$, iterated CL-repair of `NormGreedy`'s output $I = \{v\}$ terminates at a 1-QK $Q(I) = \{k\}$ satisfying pointwise $N^+[I] \subseteq N^+[Q(I)]$, and hence $\mathbb{E}[w(N^+[Q(I)])] \ge F_D(w) \ge (\frac{1}{2}+\frac{1}{2n})W$.*

*Proof.* If $I = \{v\}$ is not a 1-QK, any $u \in B(v)$ satisfies $v \not\to u$ and $N^+(v) \not\to u$. Since $D$ is semicomplete, $u \to v$ and $u \to z$ for all $z \in N^+(v)$, so $N^+[u] \supseteq \{u\} \cup N^+[v] \supsetneq N^+[v]$. Thus $\lvert N^+[Q] \rvert$ strictly increases at every repair step, forcing termination at a 1-QK $k$ with $N^+[v] \subseteq N^+[k]$. $\square$

### 3.2 Proved Exact Break Witnesses (Negative Theorems)

**Theorem 3.2 (Non-Maximal `NormGreedy` + CL-Repair Breaks Immediately at $n = 4, 5$).**
When `NormGreedy` stops once $w(M(I)) = 0$ without extending $I$ to a maximal independent set:
1. **Cycling at $n = 4$:** On $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$, SC, oriented, $\alpha = 2$) with $w=(1,0,0,0)$, $I = \{0\}$ enters the infinite repair cycle $\{0\} \to \{3\} \to \{2\} \to \{1\} \to \{0\}$.
2. **Coverage $< 1/2$ at $n = 4$ ($W_4^{\mathrm{CL}}$):** On $n=4$ SC $\alpha=2$ with arcs `0->3, 1->2, 2->0, 2->1, 3->1` and $w=(4,0,0,16)$, exact expected coverage is $\frac{1}{5}W < \frac{1}{2}W$.
3. **Zero coverage at $n = 5$ ($W_5^{\mathrm{CL},\alpha 2}$):** On $n=5$ strictly oriented SC $\alpha=2$ with arcs `0->1, 1->2, 1->3, 2->0, 3->4, 4->0, 4->2` and $w=(2,0,0,0,16)$, exact expected coverage is $0$.

**Theorem 3.3 (Maximal `MIS-NormGreedy` + CL-Repair with Strictly Positive $w > 0$ Breaks $\to 0$ at $n = 6, \alpha = 2$ and $n = 7, \alpha = 3$).**
Even when $w > 0$ strictly (so `NormGreedy` always outputs a maximal independent set) AND every CL-repair step picks the best QK of $D[B(Q)]$ and extends $Q_B \cup (Q \setminus N^+(Q_B))$ greedily to a maximal independent set:
1. **$W_6^{\mathrm{NGR}}$ ($n = 6$, 10 arcs, strictly oriented, strongly connected, $\alpha = 2$):**
   Arcs: `0->1, 1->4, 1->5, 2->0, 2->3, 3->1, 3->5, 4->0, 4->2, 5->0`.
   - At $w = (285, 1, 1, 100000, 1, 6)$, exact `Fraction` expected coverage is $\approx 0.006419\,W < 0.007\,W$.
   - Along the 1-parameter strictly positive family $w(M) = (M, 1, 1, M^2, 1, 2)$, `MIS-NormGreedy` outputs $I = \{3, 0\}$ with probability $1 - O(1/M)$, which repairs via $B(\{3,0\}) = \{2\} \to \{2, 5\}$ (killing both $3$ and $0$) and $B(\{2,5\}) = \{4\} \to \{4, 5\}$ (a valid 2-QK with $N^+[\{4,5\}] = \{4,5,0,2\}$, missing vertex $3$ of weight $M^2$). Exact `Fraction` ratios: `0.20884` ($M=10$), `0.02022` ($M=100$), `0.00200` ($M=1000$), decaying as $O(1/M) \to 0$.
2. **$W_7^{\mathrm{NGR},\alpha 3}$ ($n = 7$, 12 arcs, strictly oriented, strongly connected, $\alpha = 3$):**
   Arcs: `0->1, 1->3, 2->0, 2->1, 2->6, 3->2, 4->0, 4->3, 4->5, 5->1, 6->3, 6->4`.
   At $w = (7496, 1, 1, 99, 1, 10000, 1)$, exact `Fraction` expected coverage is $\approx 0.015893\,W < 0.016\,W$.

**Theorem 3.4 (Randomized Chvátal–Lovász `RandCL(D, w)` Behavior & Exact Break Witnesses).**
Define `RandCL(D, w)` by sampling $v \sim w/W$, recursing on $D - N^+[v]$ to obtain $Q'$, and returning $Q'$ if $Q' \cap N^-(v) \neq \emptyset$ else $Q' \cup \{v\}$. Every output is a valid QK covering $v \in N^+[Q]$.
- On $T_4$ at $w=(0,3,1,0)$, `RandCL` achieves exact $\frac{13}{16} = 0.8125$ (beating QK-restricted $\frac{1}{4}$), and had `0/5,780` random + `0/40,000` SA failures on tournaments ($\alpha = 1$).
- However, `RandCL` **breaks $< 1/2$** on $\alpha = 2$ at $n = 6$ ($W_6^{\mathrm{RCL},\alpha 2}$: arcs `0->3, 0->4, 1->2, 3->1, 3->2, 3->5, 4->5, 5->0, 5->1, 5->2, 5->3`, $w=(0,1775,2501,5000,0,5001)$, exact ratio $\approx 0.421454 < 1/2$) and on strictly oriented source-free digraphs at $n = 7$ ($W_7^{\mathrm{RCL},\mathrm{ori}}$: arcs `1->0, 1->3, 1->4, 1->5, 2->0, 2->1, 2->3, 2->5, 4->2, 4->6, 6->1, 6->2`, $w=(149,197,194,167,0,171,0)$, exact ratio $\approx 0.497015 < 1/2$).

### 3.3 Summary Table of Sampling & Repair Schemes

| Scheme | $\alpha = 1$ (Semicomplete) | $\alpha = 2$ (General / SC) | $\alpha \ge 3$ (General) |
|---|---|---|---|
| `NormGreedy` (raw IS, Lane 154 Thm 3.1) | $\ge F(w)$ (not always QK) | $\ge F(w)$ (not always QK) | $\ge F(w)$ (not always QK) |
| QK-Restricted `NormGreedy` (Lane 154 Thm 3.3) | Breaks $\to 0$ ($T_4$, $n=4$) | Breaks $1/7$ ($W_6^{\mathrm{QKN}}$) | Breaks $\to 0$ |
| Non-MIS `NormGreedy` + CL-Repair (Thm 3.2) | **$\ge F(w)$ (Thm 3.1)** | Cycles ($C_4$); $1/5$ ($n=4$); $0$ ($n=5$) | Breaks $0$ ($n=5$) |
| `MIS-NormGreedy` + CL-Repair, $w>0$ (Thm 3.3) | **$\ge F(w)$ (Thm 3.1)** | **Breaks $\to 0$ ($W_6^{\mathrm{NGR}}$, $n=6$ SC ori)** | **Breaks $\to 0$ ($W_7^{\mathrm{NGR},\alpha 3}$, $n=7$ SC ori)** |
| `RandCL(D, w)` (Thm 3.4) | $0/45.7\text{k}$ fails (open) | **Breaks $0.4215$ ($n=6$, $\alpha=2$)** | **Breaks $0.4970$ ($n=7$, ori SF)** |

**Structural Diagnosis:** Local CL-repair fails because a low-weight vertex $u \in B(I)$ can kill high-weight vertices of $I$, and in a 2-step chain reaction $u$ is itself killed by $u' \in B(u)$ whose out-neighborhood misses $N^+[I]$ entirely (as in $W_6^{\mathrm{NGR}}$: $\{3, 0\} \to \{2, 5\} \to \{4, 5\}$). Any proof of Plain WLQK $\ge 1/2$ for $\alpha \le 2$ (and general digraphs) must therefore avoid local greedy-then-CL-repair and instead use global QK selection or primal-dual LP arguments.
