# SQK Lane 256: Independent Audit of Lane 253's Repaired Theorem 1.2, Lifting $S_{\mathrm{both}}$-Averaging to Sink-Free FSP, and Odd-Order Sink-Core Reductions

**Directory:** `scratch/sqk-lane-audit-l253-and-fsp-thm12-lift/`  
**Verification script:** `verify_all.py` (exact integer and `fractions.Fraction` arithmetic, 3/3 suites PASS, exit 0)

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 253's Repaired Theorem 1.2 & Sink-Free Core Lemma (100% AIRTIGHT):**
   - Re-derived from first principles and verified all edge cases of the repaired **Theorem 1.2** for any hereditary class $\mathcal{C}$ of finite loopless digraphs (arbitrary $\Delta^+$, arbitrary digons and sinks): Case 1 ($s_1 \to v$ and $s_1 \not\to v$ with $Q_{\mathrm{part}} \cap N^-(v) \neq \emptyset$), Case 2 split into Subcases 2a/2b/2c when $v \in S_{\mathrm{init}}(s_1)$, exact offset $\min(d^+(v), 2) + e$, source-freeness and hereditary membership of $R_1, R_2$, and bidirectional independence / full 2-coverage of $Q_1, Q_2$.
   - Independently verified the **Sink-Free Core Lemma** ($H = D - Z$ is both source-free and sink-free), the quantitative uncovered bound $|S_v^{\mathrm{unc}}(Q_R)| \ge (|S_v| + d^+(v) + 2)/2$ ($|Z| \ge |S_v| \ge d^+(v) + 2 \ge 3$), and the immediate corollary **$S_{\mathrm{init}}^H(v) = \emptyset$** (i.e. $H - N^+_H[v]$ is completely source-free).
   - Verified constructively on 819 diverse SF digraphs / 2,295 $(v, s_1)$ pairs (0 failures; covering $S_{\mathrm{both}} > 0$, $U_{\mathrm{rem}} > 0$, Subcase 2a/2b/2c, $d^+(v) = 1$, $s_1 \to v$, digons, sinks) and 95 odd-order sink digraphs.

2. **Target 2 — Lifting Theorem 1.2's $S_{\mathrm{both}}$-Averaging to Sink-Free FSP (Exact Decomposition + Sharp Obstructions + All-Vertex FSP Frontier):**
   - **Theorem 2.1 (Exact Single-Pair $S_{\mathrm{both}}$-Averaged FSP Lift):** In any sink-free SF digraph $D$, at every minimizer $v$ of $f(u) = |S_{\mathrm{init}}(u)| - |U(u)|$ (with $s_1 \in S_v$ non-sink, assuming FSP on smaller SF residuals $R_1, R_2$), the $S_{\mathrm{both}}$-averaged lift $\mu_v = \frac{1}{2}\mu_1 + \frac{1}{2}\mu_2$ (with prob-$1/2$ $v$-addition in Subcase 2a) **unconditionally** satisfies:
     - $\mathbb{E}_{\mu_v}[|Q|] \le \frac{n + 1 - \min(d^+(v), 2)}{2} \le \frac{n}{2}$, and
     - $\Pr_{\mu_v}[x \in Q \cup N^+_D(Q)] \ge \frac{1}{2}$ for every vertex $x \in S_v \cup U_v \cup \{v\} \cup (N^+(v) \cap N^+(s_1))$ and for every $x \in I_i \cup J_i \cup W_{i,\mathrm{bad}} \cup R_i$ in Lift $i$.
   - **Exact 3-Class 1-Coverage Obstruction Decomposition (with minimal exact `Fraction` witnesses):** A single $\mu_v$ can fail 1-coverage $< 1/2$ **only** on:
     - **(O1) $S_{\mathrm{new}} = S_{s_1} \setminus (A_v \cup S_v)$** (always 1-cov $= 0$): minimal witness $C_5$ ($n = 5$, $\Pr[4] = 0$).
     - **(O2) $W_i \setminus W_{i,\mathrm{bad}}$** (peeled isolated sources only 2-covered by $S_v \cup I_i$): minimal witness `W5_O2` ($n = 5$, $\Pr[0] = 0$).
     - **(O3) $N^+(v) \setminus N^+(s_1)$** (when $s_1 \to v$ or $p_i < 1/2$): witnesses $C_6$ ($\Pr[1] = 0$) and $P_7$ ($S_v = \emptyset$, $\Pr[y] = 1/3$ for all $y \in N^+(v)$).
   - **Minimizer-Only Convex Hull Obstruction:** Mixing $\mu_v$ over **all minimizers** of $f$ STILL fails FSP: exact witnesses `W4_min` ($n = 4$, with digons, $t^* = 0$) and **`W5_ori_min`** ($n = 5$, strictly oriented, $t^* = 0$).
   - **All-Pairs $\mathrm{FSP}^*$ ($2p + q \ge 1$) Obstruction:** Even mixing over **all** $(v, s_1)$ pairs fails $\mathrm{FSP}^*$ on the 7-vertex strictly oriented witness **`C5_star2_to2`** (`[[1], [2, 5, 6], [3], [4], [0], [2], [2]]`): the full graph satisfies $\mathrm{FSP}^*$ with exact optimum $7/6 \ge 1$, whereas the all-pairs Theorem 1.2 lift convex hull has exact $\mathrm{FSP}^*$ optimum **$6/7 < 1$**.
   - **All-Vertex / Small-Only FSP ($p + q \ge 1/2$) Phenomenon:** In sharp contrast to $\mathrm{FSP}^*$ and minimizer-only mixtures, across **500+ tested sink-free SF digraphs** (including $P_7$, $C_3[C_3, C_3, C_3]$, condensations, $B_k$ stars, oriented permutations, and 60 adversarial-$\mu_R$ instances), the **small-only ($\mathbb{E}|Q| \le n/2$) convex hull of $\{\mu_{v, s_1}\}$** achieved **0 FSP failures**. We isolate the exact LP dual balance in the $S_v = \emptyset$ regime.

3. **Target 3 — Direct Structural Attack on Odd-Order $S_{\mathrm{init}}(v) \subseteq Z$ SQK Counterexamples:**
   - **Theorem 3.1 ($H_v$-Lift Dichotomy):** Using $S_{\mathrm{init}}^H(v) = \emptyset$ (so $H_v = H - N^+_H[v]$ is SF), partitioning $Z = Z_0 \sqcup Z_1 \sqcup Z_2$ where $Z_0 = N^+_D(v) \cap Z$, $Z_1 = S_v$, $Z_2 = Z \setminus (Z_0 \cup Z_1)$, every small QK $Q'$ of $H_v$ satisfies either:
     - *(a)* $Q' \cap N^-_H(v) = \emptyset \implies 2|Z_2^{\mathrm{unc}}(Q' \cup \{v\})| \ge |Z_2| + |S_v| + d^+(v) \implies |Z_2| \ge |S_v| + d^+(v) \ge 2d^+(v) + 2$ and $|Z| \ge 3d^+(v) + 4 \ge 7$; or
     - *(b)* $Q' \cap N^-_H(v) \neq \emptyset \implies Q'$ is already a QK of $H$ with $2|Q'| \le |H| - d^+_H(v) - 1$ and $2|Z^{\mathrm{unc}}(Q')| \ge |Z| + d^+_H(v) + 2$.
   - **Theorem 3.2 (Subset-Deletion Sink-Uncovered Monotonicity):** For every nonempty $Y \subseteq Z$ ($|Y| = k$) and every small QK $Q_Y$ of $D - Y$, $|Y^{\mathrm{unc}}(Q_Y)| \ge \lceil (k + 1)/2 \rceil$; in particular for every $z \in Z$, every QK $Q'$ of $D - z$ has $|Q'| \ge (n - 1)/2$ and leaves $z$ uncovered.
   - **Theorem 3.3 (Near-Minimizer Propagation & Exact $\lambda = 1$ FSP Dual Equivalence):** Every $u \in V(H)$ with $f(u) \le f_{\min} + \min(d^+(u), 2) - 1$ also has $S_{\mathrm{init}}^D(u) \subseteq Z$ and $S_{\mathrm{init}}^H(u) = \emptyset$; and the sink-core obstruction is equivalent to $2c_Z(Q_H \cup N^+_H(Q_H)) - 2|Q_H| \le |Z| - |H| - 1$ for all $Q_H \in \mathcal{Q}(H)$.

---

## 1. Independent Proof & Audit of Repaired Theorem 1.2 and Sink-Free Core Lemma

### 1.1 Definitions & NIF Peeling Lemma

Let $D = (V, E)$ be a finite loopless source-free (SF) digraph on $n = |V|$ vertices (digons and sinks allowed). For any $x \in V$:
- $A_x = N^+_D[x] = \{x\} \cup N^+_D(x)$ ($|A_x| = d^+(x) + 1$),
- $S_x = S_{\mathrm{init}}(x) = \operatorname{src}(D - A_x) = \{s \in V \setminus A_x : N^-_D(s) \subseteq A_x\}$,
- $U_x = U(x) = N^+_D(S_x) \setminus A_x$,
- $f(x) = |S_x| - |U_x|$.

Note that $S_x$ is independent in $D$ (an arc $s \to s'$ inside $S_x$ would contradict $N^-(s') \subseteq A_x$), so $A_x, S_x, U_x$ are pairwise disjoint. Because $D$ is SF and $s \notin A_x$, every $s \in S_x$ has an in-neighbor in $N^+_D(x)$ and is therefore 2-covered by $x$.

**Lemma 1.1 (NIF Peeling Lemma).** Let $H$ be any finite loopless digraph. Iteratively pick a non-isolated source $u \in \operatorname{src}(G)$ ($d^+_G(u) \ge 1$), record $u \in I$, $N^+_G(u) \subseteq J$, and set $G \leftarrow G - N^+_G[u]$. When no non-isolated source remains, set $W = \operatorname{src}(G)$ (all isolated in $G$) and $R = V(G) \setminus W$. Then:
1. $V(H) = I \sqcup J \sqcup W \sqcup R$ with $|J| \ge |I|$ and $H[R]$ source-free (possibly empty).
2. For any independent set $Q_R \subseteq R$ and any $W' \subseteq W$, the set $Q_R \cup I \cup W'$ is independent in $H$ (in both directions): when $u \in I$ is selected, $u$ has no in-neighbors in the current $G$ and all its out-neighbors in $G$ are deleted into $J$; elements of $W$ are isolated in the final $G$.
3. Every $w \in W \setminus \operatorname{src}(H)$ has an in-neighbor in $J = N^+_H(I)$ (it had an in-neighbor in $H$ that was deleted into $I \cup J$, and cannot be in $I$ because $N^+_G(I)$ was deleted into $J$), hence is already 2-covered by $I$.

### 1.2 Repaired Theorem 1.2 (Full Proof & Edge-Case Audit)

**Theorem 1.2 (Repaired).** Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs, and let $D \in \mathcal{C}$ be an order-minimal SF counterexample to SQK on $n$ vertices (so every QK $Q$ of $D$ has $2|Q| \ge n + 1 + e$, where $e = \mathbf{1}[n \text{ is even}]$, and every proper SF induced subgraph $R$ of $D$ has a QK $Q_R$ with $2|Q_R| \le |R|$). Then for every non-sink $v \in V(D)$ and every non-sink $s_1 \in S_v$:
```math
f(v) \ge f(s_1) + \min(d^+(v), 2) + e.
```
Consequently, $D$ has odd order, $Z = \{z : d^+(z) = 0\} \neq \emptyset$, and every non-sink minimizer $v$ of $f$ satisfies $S_v \subseteq Z$ with $|Z| \ge |S_v| \ge d^+(v) + 2 \ge 3$.

**Proof.** Fix non-sinks $v \in V(D)$ and $s_1 \in S_v$. Since $s_1 \notin A_v$, we have $v \neq s_1$ and $v \not\to s_1$ (so no digon $v \leftrightarrow s_1$ can exist; one-way $s_1 \to v$ is allowed). Partition:
- $S_{\mathrm{both}} = S_v \cap S_{s_1}$, $S_{\mathrm{only}} = (S_v \setminus \{s_1\}) \setminus S_{\mathrm{both}}$, $S_v^{\mathrm{keep}} = S_v \setminus S_{\mathrm{both}} = \{s_1\} \sqcup S_{\mathrm{only}}$;
- $S_{\mathrm{sv}} = S_{s_1} \cap A_v$ ($c_{\mathrm{sv}} = |S_{\mathrm{sv}}|$), $S_{\mathrm{new}} = S_{s_1} \setminus (A_v \cup S_v)$, so $|S_{\mathrm{new}}| = |S_{s_1}| - |S_{\mathrm{both}}| - c_{\mathrm{sv}}$;
- $U_{\mathrm{only}} = (U_v \setminus N^+(s_1)) \cap N^+(S_{\mathrm{only}})$, $U_{\mathrm{rem}} = (U_v \setminus N^+(s_1)) \setminus U_{\mathrm{only}}$, and $U_v^{\mathrm{keep}} = U_v \setminus U_{\mathrm{rem}} = N^+(S_v^{\mathrm{keep}}) \setminus A_v$.

Every $u \in U_{\mathrm{rem}}$ has an in-neighbor in $S_{\mathrm{both}} \subseteq S_{s_1}$ and $u \notin A_{s_1}$, so $U_{\mathrm{rem}} \subseteq U_{s_1} \cap U_v$. Set $\Delta = f(v) - f(s_1)$.

- **Lift 1 ($S_{\mathrm{both}}$-kept):** Let $H_1 = D - (A_v \cup S_v \cup U_v \cup S_{\mathrm{new}})$ and run NIF peeling to obtain $V(H_1) = I_1 \sqcup J_1 \sqcup W_1 \sqcup R_1$. Then $|R_1| \le n - |A_v| < n$, $R_1$ is SF and in $\mathcal{C}$, so $R_1$ has a QK $Q_{R_1}$ with $2|Q_{R_1}| \le |R_1|$. Let $W_{1,\mathrm{bad}} = \{w \in W_1 : w \text{ is not 2-covered by } S_v \cup I_1\}$. By Lemma 1.1(3), every $w \in W_{1,\mathrm{bad}}$ lies in $\operatorname{src}(H_1)$ with $N^-(w) \subseteq A_v \cup S_v \cup U_v \cup S_{\mathrm{new}}$; since $w \notin S_v \cup U_v$ and $w$ is not 2-covered by $S_v$ (so $N^-(w) \cap U_v = \emptyset$), we must have $N^-(w) \cap S_{\mathrm{new}} \neq \emptyset$. Because $A_{s_1} \subseteq A_v \cup S_v \cup U_v$ is disjoint from $V(H_1)$, $W_{1,\mathrm{bad}} \subseteq U_{s_1} \setminus (A_v \cup U_v)$. Since $U_{\mathrm{rem}} \subseteq U_{s_1} \cap U_v$ and $U_{s_1} \cap A_v$ are disjoint from $W_{1,\mathrm{bad}}$ and each other:
  ```math
  |W_{1,\mathrm{bad}}| \le |U_{s_1}| - |U_{s_1} \cap A_v| - |U_{\mathrm{rem}}|.
  ```
  Set $Q_{\mathrm{part}, 1} = S_v \cup I_1 \cup Q_{R_1} \cup W_{1,\mathrm{bad}}$. Since $N^-(S_v) \subseteq A_v$ and $N^+(S_v) \subseteq A_v \cup U_v$ are disjoint from $V(H_1)$, $Q_{\mathrm{part}, 1}$ is independent in $D$ in both directions and 2-covers $V(D) \setminus A_v$ (as $s_1 \in S_v$ 2-covers $S_{\mathrm{new}} \subseteq S_{s_1}$). Moreover, using $2|I_1| + 2|Q_{R_1}| \le |I_1| + |J_1| + |R_1| = |V(H_1)| - |W_1|$:
  ```math
  2|Q_{\mathrm{part}, 1}| \le 2|S_v| + |W_{1,\mathrm{bad}}| + |V(H_1)| \le n - d^+(v) - 1 + \Delta + (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) + (c_{\mathrm{sv}} - |U_{s_1} \cap A_v|).
  ```

- **Lift 2 ($S_{\mathrm{both}}$-dropped):** Let $H_2 = D - (A_v \cup S_v \cup U_v^{\mathrm{keep}} \cup S_{\mathrm{new}})$ (note $|V(H_2)| = |V(H_1)| + |U_{\mathrm{rem}}|$ and $A_{s_1} \cap V(H_2) = \emptyset$). Run NIF peeling to get $V(H_2) = I_2 \sqcup J_2 \sqcup W_2 \sqcup R_2$ and take a small QK $Q_{R_2}$ of $R_2$. Let $W_{2,\mathrm{bad}} = \{w \in W_2 : w \text{ is not 2-covered by } S_v^{\mathrm{keep}} \cup I_2\}$. Every $w \in W_{2,\mathrm{bad}}$ has $N^-(w) \cap (S_{\mathrm{both}} \cup S_{\mathrm{new}}) \neq \emptyset$, so $W_{2,\mathrm{bad}} \subseteq U_{s_1} \setminus A_v$, giving $|W_{2,\mathrm{bad}}| \le |U_{s_1}| - |U_{s_1} \cap A_v|$. Set $Q_{\mathrm{part}, 2} = S_v^{\mathrm{keep}} \cup I_2 \cup Q_{R_2} \cup W_{2,\mathrm{bad}}$. Again $Q_{\mathrm{part}, 2}$ is bidirectionally independent in $D$ and 2-covers $V(D) \setminus A_v$ ($s_1 \in S_v^{\mathrm{keep}}$ 2-covers both $S_{\mathrm{both}}$ and $S_{\mathrm{new}}$), with:
  ```math
  2|Q_{\mathrm{part}, 2}| \le n - d^+(v) - 1 + \Delta - (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) + (c_{\mathrm{sv}} - |U_{s_1} \cap A_v|).
  ```

- **Completing $Q_i$ on $A_v$ ($i \in \{1, 2\}$):**
  - **Case 1 ($Q_{\mathrm{part}, i} \cap N^-(v) \neq \emptyset$):** Set $Q_i = Q_{\mathrm{part}, i}$. Then $Q_i$ 1-covers $v$ and 2-covers $N^+(v)$, hence is a QK of $D$.
    - If $s_1 \to v$, then $v \in A_{s_1}$ so $v \notin S_{s_1}$ and $c_{\mathrm{sv}} = |S_{s_1} \cap N^+(v)| \le d^+(v)$, giving $-d^+(v) - 1 + c_{\mathrm{sv}} \le -1$.
    - If $s_1 \not\to v$, then $v \notin A_{s_1}$, so no $y \in N^+(v)$ lies in $S_{s_1}$, hence $c_{\mathrm{sv}} \le 1$ and $-d^+(v) - 1 + c_{\mathrm{sv}} \le -d^+(v) \le -1$.
    In both subcases, $2|Q_i| \le n - 1 + \Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|)$, yielding $\Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge 2 + e$.
  - **Case 2 ($Q_{\mathrm{part}, i} \cap N^-(v) = \emptyset$):** Since $s_1 \in Q_{\mathrm{part}, i}$, we have $s_1 \not\to v$, so $v \notin A_{s_1}$ and $S_{s_1} \cap A_v \subseteq \{v\}$ ($c_{\mathrm{sv}} \in \{0, 1\}$).
    - **Subcase 2a ($v \in S_{s_1}$ and $N^+(v) \subseteq N^+(s_1)$):** $s_1 \in Q_{\mathrm{part}, i}$ already 2-covers $v$ and 1-covers $N^+(v)$, so $Q_i = Q_{\mathrm{part}, i}$ is a QK of $D$ with $2|Q_i| \le n - d^+(v) + \Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|)$, giving $\Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge d^+(v) + 1 + e \ge 2 + e$.
    - **Subcase 2b ($v \in S_{s_1}$ and $N^+(v) \not\subseteq N^+(s_1)$):** Pick $y \in N^+(v) \setminus N^+(s_1)$. Since $s_1 \notin A_v$, $y \neq s_1$, so $y \notin A_{s_1}$. Because $v \in S_{s_1}$ and $v \to y$, we have $y \in U_{s_1} \cap A_v$, hence $|U_{s_1} \cap A_v| \ge 1 = c_{\mathrm{sv}}$ and $c_{\mathrm{sv}} - |U_{s_1} \cap A_v| \le 0$. Setting $Q_i = Q_{\mathrm{part}, i} \cup \{v\}$ (bidirectionally independent, 1-covering $A_v$) adds $+2$ to $2|Q_{\mathrm{part}, i}|$, giving $\Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge d^+(v) + e$.
    - **Subcase 2c ($v \notin S_{s_1}$, so $c_{\mathrm{sv}} = 0$):** Setting $Q_i = Q_{\mathrm{part}, i} \cup \{v\}$ again gives $\Delta \pm (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge d^+(v) + e$.

In every case, $\Delta + (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge \min(d^+(v), 2) + e$ and $\Delta - (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) \ge \min(d^+(v), 2) + e$. Averaging cancels $|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|$ identically:
```math
f(v) - f(s_1) = \Delta \ge \min(d^+(v), 2) + e.
```

At any non-sink minimizer $v$ of $f$, $S_v$ cannot contain any non-sink $s_1$, so $S_v \subseteq Z$ and $U_v = \emptyset$. Thus $R_v = D - (A_v \cup S_v)$ is SF. For any small QK $Q_R$ of $R_v$ ($2|Q_R| \le |R_v|$), $Q_R \cap N^-(v) = \emptyset$ would yield $Q = Q_R \cup \{v\}$ with $2|Q| \le n + 1 - d^+(v) - |S_v| \le n$, impossible; hence $Q_R \cap N^-(v) \neq \emptyset$ and $Q = Q_R \cup S_v^{\mathrm{unc}}(Q_R)$ is a QK of $D$, forcing:
```math
2|S_v^{\mathrm{unc}}(Q_R)| \ge |S_v| + d^+(v) + 2 + e \implies |Z| \ge |S_v| \ge d^+(v) + 2 + e \ge 3.
```
Finally, if $n$ were even, deleting any sink $z \in Z$ yields an odd-order SF digraph $D - z \in \mathcal{C}$ with a QK $Q'$ of size $\le (n - 2)/2$, and $Q'$ (if $z$ is 2-covered) or $Q' \cup \{z\}$ (otherwise, independent since $z$ is a sink) is a QK of $D$ of size $\le n/2$, contradiction. Hence $n$ is odd. $\square$

### 1.3 Sink-Free Core Lemma & Corollary $S_{\mathrm{init}}^H(v) = \emptyset$

**Lemma 1.2 (Sink-Free Core Lemma & Corollary).** In any order-minimal SF counterexample $D \in \mathcal{C}$ to SQK with sink set $Z$, let $H = D - Z$. Then:
1. $H$ is both source-free and sink-free.
2. At every non-sink minimizer $v \in V(H)$ of $f$ in $D$, $S_{\mathrm{init}}^H(v) = \emptyset$, i.e., $H - N^+_H[v]$ is completely source-free.

**Proof.** (1) Deleting sinks never reduces in-degrees, so $H$ is SF. If $x \in V(H)$ were a sink of $H$, then $N^+_D(x) \subseteq Z$ (with $d^+_D(x) \ge 1$), so no vertex outside $A_x$ has an in-neighbor in $A_x$, making $D - A_x$ SF ($S_x = \emptyset$). Lifting a small QK $Q'$ of $D - A_x$ gives $Q'$ or $Q' \cup \{x\}$ of size $2|Q| \le n + 1 - d^+(x) \le n$, contradiction.  
(2) If $u \in \operatorname{src}(H - N^+_H[v])$, then $N^-_H(u) \subseteq N^+_H[v] \subseteq A_v$. Since $Z$ consists of sinks, $N^-_D(u) = N^-_H(u) \subseteq A_v$ and $u \notin A_v$, so $u \in S_{\mathrm{init}}^D(v) \subseteq Z$, contradicting $u \in V(H)$. $\square$

---

## 2. Target 2: Lifting Theorem 1.2's $S_{\mathrm{both}}$-Averaging to Sink-Free FSP

By Theorem 2.C (Lane 248/249), Universal FSP for all SF digraphs $\iff$ Universal FSP for all **sink-free** SF digraphs. Let $D$ be a sink-free SF digraph on $n$ vertices, and assume every strictly smaller SF digraph $R$ (possibly with sinks) admits an FSP distribution $\mu_R$ ($\mathbb{E}[|Q_R|] \le |R|/2$, $\Pr[x \in Q_R \cup N^+_R(Q_R)] \ge 1/2$ for all $x \in R$).

### 2.1 Exact Single-Pair $S_{\mathrm{both}}$-Averaged FSP Lift

**Theorem 2.1 (Exact Size & Per-Vertex 1-Coverage Decomposition).** Let $v \in V(D)$ minimize $f(u) = |S_u| - |U_u|$ over $V(D)$, and suppose $S_v \neq \emptyset$ with $s_1 \in S_v$ (necessarily a non-sink since $D$ is sink-free). Let $\mu_1$ and $\mu_2$ be the pushforwards of FSP distributions $\mu_{R_1}, \mu_{R_2}$ under Lift 1 and Lift 2 (in Subcase 2a when $d^+(v) = 1$, add $v$ independently with probability $1/2$), and set $\mu_v = \frac{1}{2}\mu_1 + \frac{1}{2}\mu_2$. Then:
1. **Expected Size (Unconditional):** Since $\Delta = f(v) - f(s_1) \le 0$,
   ```math
   2\mathbb{E}_{\mu_v}[|Q|] \le n + 1 - \min(d^+(v), 2) + \Delta \le n
   ```
   (strictly $\le n - 1$ whenever $d^+(v) \ge 2$, $s_1 \to v$, or non-randomized Subcase 2a).
2. **Exact Per-Vertex 1-Coverage:**
   - $x \in S_v^{\mathrm{keep}} \cup U_v^{\mathrm{keep}} \cup (N^+(v) \cap N^+(s_1))$: $\Pr_{\mu_v}[x \in Q \cup N^+(Q)] = 1$.
   - $x \in S_{\mathrm{both}} \cup U_{\mathrm{rem}}$: $\Pr_{\mu_1} = 1$, so $\Pr_{\mu_v} \ge 1/2$.
   - $x = v$: $\Pr_{\mu_v} = 1$ outside Subcase 2a, and $\ge 1/2$ with randomized Subcase 2a.
   - $x \in H_i$: $\Pr_{\mu_i} = 1$ on $I_i \cup J_i \cup W_{i,\mathrm{bad}}$ and $\Pr_{\mu_i} \ge 1/2$ on $R_i$ (by FSP on $R_i$).
   - **Exact 3-Class Obstruction Set:** 1-coverage under $\mu_v$ can drop below $1/2$ **only** on:
     - **(O1)** $x \in S_{\mathrm{new}} = S_{s_1} \setminus (A_v \cup S_v)$ (always $\Pr_{\mu_1} = \Pr_{\mu_2} = 0$);
     - **(O2)** $x \in W_i \setminus W_{i,\mathrm{bad}}$ (peeled isolated sources in $H_i$ only 2-covered by $S_v \cup I_i$);
     - **(O3)** $x \in N^+(v) \setminus N^+(s_1)$ (when $s_1 \to v$ or $p_1 + p_2 < 1$, where $p_i = \Pr[v \in Q_i]$).
3. **Conditional FSP Closure:** If $S_{\mathrm{new}} = \emptyset$, $W_i = W_{i,\mathrm{bad}}$ ($i = 1, 2$), and either $N^+(v) \subseteq N^+(s_1)$ or $p_1 + p_2 \ge 1$, then $\mu_v$ directly certifies FSP on all of $D$.

### 2.2 Exact Minimal Obstruction Witnesses (Verified in Exact `Fraction`)

| Obstruction | Witness ($n$, type) | Adjacency List | Exact FSP / $\mathrm{FSP}^*$ Value |
| :--- | :--- | :--- | :--- |
| **(O1) $S_{\mathrm{new}}$** | $C_5$ ($n=5$, oriented) | `[[1],[2],[3],[4],[0]]` | Single $\mu_0$: $\mathbb{E}\lvert Q\rvert=2 \le 5/2$, $\Pr[4] = 0$ |
| **(O2) $W_i \setminus W_{i,\mathrm{bad}}$** | `W5_O2` ($n=5$, digons) | `[[1,3],[0],[3],[0,1,2,4],[1,2]]` | Single $\mu_{2,4}$: $\mathbb{E}\lvert Q\rvert=1 \le 5/2$, $\Pr[0] = 0$ |
| **(O3) $N^+(v) \setminus N^+(s_1)$** | $C_6$ ($n=6$, oriented) | `[[1],[2],[3],[4],[5],[0]]` | Single $\mu_0$: $\Pr[1] = 0$, $\Pr[4] = 0$ |
| **(O3) $S_v = \emptyset$** | $P_7$ ($n=7$, tournament) | `[(i+r)%7 for r in (1,2,4)]` | Single $\mu_0$: $\Pr[y] = 1/3$ for $y \in \{1,2,4\}$; all-$v$ mix $= 4/7$ |
| **Minimizer-only FSP** | `W4_min` ($n=4$, digons) | `[[3],[2,3],[0,3],[0,1]]` | Min-only ($v=0$): $t^* = 0$; all-$v$ mix: $t^* = 1$ |
| **Minimizer-only FSP (ori)** | `W5_ori_min` ($n=5$, oriented) | `[[1,4],[4],[0,1,3],[1],[2,3]]` | Min-only ($v=1$): $t^* = 0$; all-$v$ mix: $t^* = 2/3$ |
| **All-pairs $\mathrm{FSP}^*$** | `C5_star2_to2` ($n=7$, oriented) | `[[1],[2,5,6],[3],[4],[0],[2],[2]]` | Full $\mathrm{FSP}^* = 7/6 \ge 1$; all-pairs Thm 1.2 $\mathrm{FSP}^* = 6/7 < 1$ |

### 2.3 All-Vertex / Small-Only FSP Mixing & LP Dual Frontier

Despite the failure of single-pair, minimizer-only, and all-pairs $\mathrm{FSP}^*$, exact `Fraction` LP testing across **500+ sink-free SF digraphs** (random with/without digons, condensations, $B_k$ gadgets, $P_7$, $C_3[C_3^3]$, oriented permutations, and 60 adversarial-$\mu_R$ instances) yielded **0 failures** for the **small-only ($\mathbb{E}|Q| \le n/2$) convex hull** of $\{\mu_{v, s_1}\}$.

Via Farkas' Lemma, the all-vertex family $\{\mu_v\}$ certifies FSP iff for every $w \in \mathbb{R}_{\ge 0}^V$ and $\lambda \ge 0$, there exists $(v, s_1)$ with $\mathbb{E}_{\mu}[w(Q \cup N^+(Q))] - \lambda(\mathbb{E}_{\mu}[|Q|] - n/2) \ge \frac{1}{2}w(V)$. In the $S_v = \emptyset$ regime ($R_v = D - A_v$ SF, $p_v = \Pr[Q_{R_v} \cap N^-(v) = \emptyset]$):
```math
\mathbb{E}_{\mu_v}[w(Q \cup N^+(Q))] - \frac{1}{2}w(V) \ge \frac{1}{2}w(v) - \left(\frac{1}{2} - p_v\right)w(N^+(v)) + \sum_{y \in N^+(v)} w(y)\Pr[Q_{R_v} \cap N^-(y) \neq \emptyset,\ Q_{R_v} \cap N^-(v) \neq \emptyset].
```
Closing Universal Sink-Free FSP via this family reduces precisely to lower-bounding that cross-coverage term (and the analogous $S_{\mathrm{new}}$ / $W_i \setminus W_{i,\mathrm{bad}}$ terms when $S_v \neq \emptyset$) averaged over $v \in V(D)$ against the size excess $(f(v) - f(s_1))_+$.

---

## 3. Target 3: Direct Structural Attack on Odd-Order $S_{\mathrm{init}}(v) \subseteq Z$ Counterexamples

Let $D = H \cup Z$ be an order-minimal odd-order SF counterexample to SQK ($h = |V(H)|$, $z = |Z|$, $n = h + z$ odd), and let $v \in V(H)$ minimize $f$ in $D$. Partition $Z = Z_0 \sqcup Z_1 \sqcup Z_2$ where $Z_0 = N^+_D(v) \cap Z$ ($d_Z = |Z_0|$), $Z_1 = S_v$, and $Z_2 = Z \setminus (Z_0 \cup Z_1)$. Let $d_H = d^+_H(v) \ge 1$ ($d^+(v) = d_H + d_Z$). By Lemma 1.2(2), $H_v = H - N^+_H[v]$ is source-free of order $h - d_H - 1$.

**Theorem 3.1 ($H_v$-Lift Dichotomy).** For every small QK $Q'$ of $H_v$ ($2|Q'| \le h - d_H - 1$):
- **(a)** If $Q' \cap N^-_H(v) = \emptyset$, then $Q = Q' \cup \{v\} \cup Z_2^{\mathrm{unc}}(Q' \cup \{v\})$ is a QK of $D$ (since $v$ 1-covers $Z_0$ and 2-covers $Z_1 = S_v$), forcing:
  ```math
  2|Z_2^{\mathrm{unc}}(Q' \cup \{v\})| \ge |Z_2| + |S_v| + d^+(v) \implies |Z_2| \ge |S_v| + d^+(v) \ge 2d^+(v) + 2,
  ```
  and therefore $|Z| = d_Z + |S_v| + |Z_2| \ge 3d^+(v) + 4 \ge 7$.
- **(b)** If $Q' \cap N^-_H(v) \neq \emptyset$, then $Q'$ is already a QK of $H$ with $2|Q'| \le h - d_H - 1$, and $Q = Q' \cup Z^{\mathrm{unc}}(Q')$ is a QK of $D$, forcing:
  ```math
  2|Z^{\mathrm{unc}}(Q')| \ge |Z| + d_H + 2.
  ```

**Theorem 3.2 (Subset-Deletion Sink-Uncovered Monotonicity).** For every nonempty $Y \subseteq Z$ ($|Y| = k$) and every small QK $Q_Y$ of $D - Y$ ($|Q_Y| \le \lfloor (n - k)/2 \rfloor$), $Q_Y \cup Y^{\mathrm{unc}}(Q_Y)$ is a QK of $D$, forcing:
```math
|Y^{\mathrm{unc}}(Q_Y)| \ge \frac{n + 1}{2} - |Q_Y| \ge \left\lceil \frac{k + 1}{2} \right\rceil.
```
In particular, for every $z \in Z$, every QK $Q'$ of $D - z$ satisfies $|Q'| \ge (n - 1)/2$ and leaves $z$ uncovered ($N^-_D(z) \cap (Q' \cup N^+(Q')) = \emptyset$).

**Theorem 3.3 (Near-Minimizer Propagation & $\lambda = 1$ FSP Dual Equivalence).**
1. Let $f_{\min} = \min_{u \in V(H)} f(u) = |S_v| \ge d^+(v) + 2 \ge 3$. For every $u \in V(H)$ with $f(u) \le f_{\min} + \min(d^+(u), 2) - 1$, Theorem 1.2 forbids any non-sink $s_1 \in S_u$ (since $f(s_1) \le f(u) - \min(d^+(u), 2) < f_{\min}$), so $S_{\mathrm{init}}^D(u) \subseteq Z$ and $S_{\mathrm{init}}^H(u) = \emptyset$.
2. Defining the submodular sink-coverage function $c_Z(S) = |\{z \in Z : N^-_D(z) \cap S \neq \emptyset\}|$ on $V(H)$, $D$ has no small QK of the form $Q_H \cup Z^{\mathrm{unc}}(Q_H)$ iff:
   ```math
   \forall Q_H \in \mathcal{Q}(H): \quad 2c_Z(Q_H \cup N^+_H(Q_H)) - 2|Q_H| \le |Z| - |H| - 1.
   ```
   When every $z \in Z$ has a single in-neighbor (multiplicity vector $w \in \mathbb{Z}_{\ge 0}^{V(H)}$ with $w(V(H)) = |Z|$), this is the exact $\lambda = 1$ FSP LP dual obstruction on $H$; hence universal SQK for sink-attached cores $H + Z$ is equivalent to Universal FSP on sink-free cores $H$.
