# Lane 141 Report: Independent Audit of Lane 139 Theorem 2.1, Strengthened Source-Repair, 8-Line Sink-Free $\Delta^- \le 4$ Discharging, and $k$-Seed CL Source-Repair

All artifacts live strictly under `scratch/sqk-lane-cl-repair-audit-and-d6/` with zero modifications to tracked repository files. Every mathematical audit, theorem verification, and finite certificate is cross-checked with exact integer arithmetic in `verify_all.py` (all 5 suites exit 0).

---

## 1. Target 1 — Independent Line-by-Line Audit of Lane 139 Theorem 2.1 & Corollaries 2.2–2.4

### 1.1 Audit Verdict Summary
| Claim (Lane 139) | Verdict | Key Audit Notes |
|---|---|---|
| **Theorem 2.1** (Universal CL Source-Repair) | **100% AIRTIGHT** (and strictly strengthened below) | Verified for arbitrary hereditary $\mathcal{F}$, arbitrary digons & sinks, even & odd $n$, and all edge cases ($J = \emptyset, S_v = \emptyset, R_0 = \emptyset, H' = \emptyset$). Peeling all non-isolated sources of $J_{\mathrm{rem}}$ yields an extra $+|I_{\mathrm{cov}}(v)|$ term (Theorem 2.1+). |
| **Corollary 2.2** ($\alpha(D) \ge \Delta^+(D) + 2 + \mathbf{1}[n \text{ even}]$) | **100% AIRTIGHT** | Immediate from $S_{\mathrm{iso}}(v)$ independence at $d^+(v) = \Delta^+(D)$ (in fact $\alpha(D) \ge |Q_0| + |S_{\mathrm{iso}}(v)|$). |
| **Corollary 2.3** ($(\Delta^- - \delta^-)|A| \ge 2\delta^-|V_{\mathrm{ns}}|$) | **Main inequality & in-regular/$\delta^- \ge \Delta^+$ rules 100% AIRTIGHT; heredity scope catch on standalone sink-free $\Delta^- \le 2$** | The inequality holds with arbitrary digons & sinks (and strengthens to $(2 + \mathbf{1}[n \text{ even}])\delta^-|V_{\mathrm{ns}}|$). However, the class of *sink-free* $\Delta^- \le 2$ digraphs is **not hereditary** under Theorem 2.1's $H'$-reduction (`SF_Dmin2_SinkHprime_6`, $n=6$, creates sink vertex $5$ in $H'$). Thus Corollary 2.3 rules out *sink-free min-CEs inside a hereditary class $\mathcal{F}$*, rather than giving a standalone induction inside the non-hereditary sink-free class. |
| **Corollary 2.4** ($d^+(v)=1 \implies \ge 3 + \mathbf{1}[n \text{ even}]$ isolated $d^-=1$ out-neighbors of $w$) | **100% AIRTIGHT** | Immediate from $\emptyset \neq N^-_D(s) \subseteq N^+_D(v) = \{w\}$ for all $s \in S_{\mathrm{iso}}(v)$. |

### 1.2 Complete Self-Contained Proof of Strengthened Theorem 2.1+ (Arbitrary Hereditary Class, Digons & Sinks)

**Theorem 2.1+ (Strengthened Universal Chvátal–Lovász Source-Repair).**
*Let $\mathcal{F}$ be any hereditary class of finite loopless digraphs (arbitrary digons and arbitrary sinks allowed), and let $D \in \mathcal{F}$ be a minimum-order source-free counterexample of order $n$ to Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$). Fix any non-sink $v \in V(D)$ and set $J := D - N^+_D[v]$ and $S_v := \mathrm{Src}(J)$. Run any greedy source-peeling inside $J$: starting from $Q_0 = R_0 = \emptyset$ and $J_{\mathrm{rem}} = J$, repeatedly pick any $s \in \mathrm{Src}(J_{\mathrm{rem}})$ with $d^+_{J_{\mathrm{rem}}}(s) \ge 1$, add $s$ to $Q_0$, add $N^+_{J_{\mathrm{rem}}}[s]$ to $R_0$, and delete $N^+_{J_{\mathrm{rem}}}[s]$ from $J_{\mathrm{rem}}$ until every vertex of $I_{\mathrm{rem}} := \mathrm{Src}(J_{\mathrm{rem}})$ has $d^+_{J_{\mathrm{rem}}}(x) = 0$. Partition $I_{\mathrm{rem}} = S_{\mathrm{iso}}(v) \sqcup I_{\mathrm{cov}}(v)$ where $S_{\mathrm{iso}}(v) := I_{\mathrm{rem}} \cap S_v$ and $I_{\mathrm{cov}}(v) := I_{\mathrm{rem}} \setminus S_v$. Then:*
$$|S_{\mathrm{iso}}(v)| \;\ge\; d^+(v) + 2 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(v)| + \mathbf{1}[n \text{ is even}].$$

*Proof.* Since $D$ is source-free and $d^+(v) \ge 1$, we have $n \ge 2$ and $\lfloor n/2 \rfloor \ge 1$. If $J = \emptyset$, then $\{v\}$ is a QK of $D$ of size $1 \le \lfloor n/2 \rfloor$, contradiction. Thus $J \neq \emptyset$.

At termination of the greedy loop, set $H' := J_{\mathrm{rem}} - I_{\mathrm{rem}}$, giving the vertex partition
$$V(D) = \{v\} \;\sqcup\; N^+_D(v) \;\sqcup\; R_0 \;\sqcup\; S_{\mathrm{iso}}(v) \;\sqcup\; I_{\mathrm{cov}}(v) \;\sqcup\; V(H'),$$
so $|V(H')| = n - 1 - d^+(v) - |R_0| - |S_{\mathrm{iso}}(v)| - |I_{\mathrm{cov}}(v)| < n$.
1. **$H'$ is source-free:** Every $x \in I_{\mathrm{rem}}$ has $d^+_{J_{\mathrm{rem}}}(x) = 0$, so deleting $I_{\mathrm{rem}}$ removes no in-arcs of vertices in $H'$. Since no vertex of $H'$ lies in $\mathrm{Src}(J_{\mathrm{rem}})$, every vertex of $H'$ retains an in-neighbor in $H'$.
2. **Inductive QK on $H'$:** Since $\mathcal{F}$ is hereditary and $|V(H')| < n$, $H'$ admits a QK $Q_{\mathrm{res}}$ with $|Q_{\mathrm{res}}| \le \lfloor |V(H')|/2 \rfloor$ (taking $Q_{\mathrm{res}} = \emptyset$ if $H' = \emptyset$). Set $Q' := Q_0 \cup Q_{\mathrm{res}}$.
3. **Independence and coverage of $Q'$:** If $q_1$ enters $Q_0$ before $q_2$, then $q_2 \notin N^+_{J_{\mathrm{rem}}}[q_1]$ (so $q_1 \not\to q_2$) and $q_1 \in \mathrm{Src}(J_{\mathrm{rem}})$ while $q_2 \in J_{\mathrm{rem}}$ (so $q_2 \not\to q_1$); hence $Q_0$ is independent. Similarly, $V(H') \subseteq J \setminus R_0 = J \setminus N^+_J[Q_0]$ gives no $Q_0 \to Q_{\mathrm{res}}$ arcs, and each $q \in Q_0$ was a source while $V(H') \subseteq J_{\mathrm{rem}}$, giving no $Q_{\mathrm{res}} \to Q_0$ arcs. Thus $Q'$ is independent. Every vertex of $R_0$ is 1-reached from $Q_0$; every $x \in I_{\mathrm{cov}}(v) = I_{\mathrm{rem}} \setminus \mathrm{Src}(J)$ had an in-neighbor in $V(J) \setminus V(J_{\mathrm{rem}}) = R_0$ which cannot lie in $Q_0$ (else $x \in R_0$), so $x$ is 2-reached from $Q_0$; and $V(H')$ is 2-reached from $Q_{\mathrm{res}}$.
4. **Case 1 ($Q' \cap N^-_D(v) = \emptyset$):** Since $Q' \subseteq V(J) = V(D) \setminus N^+_D[v]$, there are no arcs between $v$ and $Q'$ in either direction, so $Q := \{v\} \cup Q'$ is independent. Every $s \in S_{\mathrm{iso}}(v) \subseteq S_v$ satisfies $\emptyset \neq N^-_D(s) \subseteq N^+_D(v)$, so $v$ 2-reaches $S_{\mathrm{iso}}(v)$ and 1-reaches $N^+_D(v)$; thus $Q$ is a QK of $D$. Since $|R_0| \ge 2|Q_0|$ and $d^+(v) \ge 1$,
$$|Q| = 1 + |Q_0| + |Q_{\mathrm{res}}| \le \left\lfloor \frac{n + 1 - d^+(v) - (|R_0| - 2|Q_0|) - |S_{\mathrm{iso}}(v)| - |I_{\mathrm{cov}}(v)|}{2} \right\rfloor \le \lfloor n/2 \rfloor,$$
contradicting that $D$ is a counterexample.
5. **Case 2 ($Q' \cap N^-_D(v) \neq \emptyset$):** Then $Q'$ 1-reaches $v$ and 2-reaches $N^+_D(v)$. Form $Q := Q' \cup S_{\mathrm{iso}}(v)$. Since $S_{\mathrm{iso}}(v) \subseteq I_{\mathrm{rem}}$ has $d^+_{J_{\mathrm{rem}}} = 0$, $S_{\mathrm{iso}}(v)$ is independent and has no arcs to $Q_{\mathrm{res}}$; since $S_{\mathrm{iso}}(v) \subseteq \mathrm{Src}(J)$ and $Q' \subseteq V(J)$, there are no arcs from $Q'$ to $S_{\mathrm{iso}}(v)$; and since each $q \in Q_0$ was a source while $S_{\mathrm{iso}}(v) \subseteq J_{\mathrm{rem}}$, there are no arcs from $S_{\mathrm{iso}}(v)$ to $Q_0$. Thus $Q$ is a valid QK of $D$ with
$$|Q| = |Q_0| + |Q_{\mathrm{res}}| + |S_{\mathrm{iso}}(v)| \le \left\lfloor \frac{n + |S_{\mathrm{iso}}(v)| - d^+(v) - 1 - (|R_0| - 2|Q_0|) - |I_{\mathrm{cov}}(v)|}{2} \right\rfloor.$$
Because $D$ is a counterexample, $|Q| \ge \lfloor n/2 \rfloor + 1$, which holds iff $|S_{\mathrm{iso}}(v)| - d^+(v) - 1 - (|R_0| - 2|Q_0|) - |I_{\mathrm{cov}}(v)| \ge 1 + \mathbf{1}[n \text{ is even}]$, yielding the claimed inequality. $\square$

### 1.3 Exact Finite Certificate for Corollary 2.3 Heredity Scope (`SF_Dmin2_SinkHprime_6`)
On $V = \{0,1,2,3,4,5\}$ with arcs $0 \to 1 \to 2 \to 3 \to 4 \to 2$, $4 \to 0$, $3 \to 5 \to 0$: $D$ is source-free, sink-free, and has $\Delta^-(D) = 2$. At $v = 0$, $N^+[0] = \{0,1\}$, $J = \{2,3,4,5\}$, $S_0 = \emptyset$, $Q_0 = \emptyset$, and $H' = D[\{2,3,4,5\}]$ contains the **sink** $5$ ($d^+_{H'}(5) = 0$). Verified in `verify_all.py` Suite 2.

---

## 2. Target 2 — New Proved Unconditional Theorems & Sharp Obstructions

### 2.1 Theorem 2.2 — Refined Pair-Counting & 8-Line Sink-Free $\Delta^-(D) \le 4$ / Even $\Delta^-(D) \le 5$ Weak-2.1 Impossibility (Arbitrary Digons)

**Theorem 2.2 (PROVED, arbitrary digons).** *Let $D$ be a finite loopless source-free digraph of order $n$ satisfying the Weak Theorem 2.1 inequality $|S_v| \ge d^+(v) + 2 + \mathbf{1}[n \text{ even}]$ at every non-sink $v \in V_{\mathrm{ns}}$ (in particular, any minimum-order counterexample in any hereditary class $\mathcal{F}$). Then:*
1. *(Universal Min-In-Neighbor & Quadratic Degree Bounds, arbitrary sinks):*
$$|A(D)| + (2 + \mathbf{1}[n \text{ even}]) |V_{\mathrm{ns}}| \;\le\; \sum_{s \in V(D)} \min_{w \in N^-_D(s)} d^-(w) \;\le\; n \cdot \Delta^-(D),$$
$$\delta^-(D)\bigl(|A(D)| + (2 + \mathbf{1}[n \text{ even}])|V_{\mathrm{ns}}|\bigr) \;\le\; \sum_{w \in V(D)} d^-(w) d^+(w).$$
2. *(1-Hop $B_1$-Discharging on Sink-Free Digraphs):* If $D$ is sink-free ($|V_{\mathrm{ns}}| = n$), let $W_1 := \{w \in V(D) : d^-(w) = 1\}$ and $B_1 := N^+_D(W_1)$. Then
$$|A(D)| + (\Delta^-(D) - 1) |B_1| \;\le\; (\Delta^-(D) - 2 - \mathbf{1}[n \text{ even}]) n.$$
3. *(Complete Impossibility for Sink-Free $\Delta^-(D) \le 4$ and Even Sink-Free $\Delta^-(D) \le 5$):* **NO** finite loopless source-free sink-free digraph $D$ (arbitrary digons) with $\Delta^-(D) \le 4$ (odd or even $n$), and **NO** even-order sink-free digraph with $\Delta^-(D) \le 5$, can satisfy $|S_v| \ge d^+(v) + 2 + \mathbf{1}[n \text{ even}]$ at every vertex. Consequently, no sink-free minimum-order counterexample in any hereditary class can have $\Delta^-(D) \le 4$ (or even-order $\Delta^-(D) = 5$).

*Proof.* Let $c(s) := |\{v \in V_{\mathrm{ns}} : s \in S_v\}|$. For every $s \in V(D)$ and every $w \in N^-_D(s)$, any $v \in V_{\mathrm{ns}}$ with $s \in S_v$ satisfies $w \in N^-_D(s) \subseteq N^+_D(v)$, so $v \in N^-_D(w)$, giving $c(s) \le \min_{w \in N^-_D(s)} d^-(w) \le \Delta^-(D)$.

For (1), summing $|S_v| \ge d^+(v) + 2 + \mathbf{1}[n \text{ even}]$ over $v \in V_{\mathrm{ns}}$ gives $|A(D)| + (2 + \mathbf{1}[n \text{ even}])|V_{\mathrm{ns}}| \le \sum_{v \in V_{\mathrm{ns}}} |S_v| = \sum_{s \in V(D)} c(s) \le \sum_{s} \min_{w \in N^-(s)} d^-(w) \le n \Delta^-(D)$. Triple-counting $(v, w, s)$ with $s \in S_v$ and $w \in N^-(s)$ gives $\delta^-(D) \sum_{v \in V_{\mathrm{ns}}} |S_v| \le \sum_{v \in V_{\mathrm{ns}}} \sum_{s \in S_v} d^-(s) \le \sum_{(w \to s) \in A(D)} d^-(w) = \sum_w d^-(w) d^+(w)$.

For (2), let $D$ be sink-free and $e := \mathbf{1}[n \text{ even}]$. Then
$$(2 + e) n \le \sum_{v \in V(D)} (|S_v| - d^+(v)) = \sum_{s \in V(D)} (c(s) - d^-(s)).$$
Every $x \in B_1$ has an in-neighbor $w \in W_1$ with $d^-(w) = 1$, so $c(x) \le 1$ and $c(x) - d^-(x) \le 1 - d^-(x)$, while every $x \notin B_1$ has $c(x) - d^-(x) \le \Delta^-(D) - d^-(x)$. Summing yields
$$(2 + e) n \le \Delta^-(D) n - (\Delta^-(D) - 1)|B_1| - |A(D)|,$$
proving (2).

For (3), suppose $\Delta^-(D) - e \le 4$ (which covers all $\Delta^-(D) \le 4$ for odd/even $n$, and $\Delta^-(D) = 5$ for even $n$). Rearranging (2) with $\Delta^-(D) - 2 - e \le 2$ and $\Delta^-(D) - 1 \ge 3$ (note $\Delta^- \le 3$ already gives $|A(D)| \le n \implies d^- \equiv 1 \implies \Delta^- = 1$, contradicting $|A(D)| \le -n$):
$$\sum_{x \in B_1} (d^-(x) + 1) + \sum_{x \notin B_1} (d^-(x) - 2) \;\le\; |A(D)| - 2n + 3|B_1| \;\le\; 0.$$
Since $D$ is source-free, $d^-(x) - 2 \ge 0$ for all $x \notin W_1$, and $d^-(x) - 2 = -1$ for $x \in W_1 \setminus B_1$. Thus
$$\sum_{x \in B_1} (d^-(x) + 1) \;\le\; |W_1 \setminus B_1| \;\le\; |W_1|.$$
On the other hand, since $D$ is sink-free, every $w \in W_1$ sends at least $1$ arc into $B_1$, so counting arcs from $W_1$ to $B_1$ gives $|W_1| \le \sum_{w \in W_1} d^+(w) \le \sum_{x \in B_1} d^-(x)$. Combining the two inequalities yields $\sum_{x \in B_1} (d^-(x) + 1) \le \sum_{x \in B_1} d^-(x)$, forcing $B_1 = \emptyset$ and hence $W_1 = \emptyset$. Then $d^-(x) \ge 2$ for every $x$, so $\sum_{x} (d^-(x) - 2) \le 0$ forces $d^-(x) = 2$ everywhere (in-regular, $\Delta^- = 2$), giving $\sum_s (c(s) - d^-(s)) \le 0 < (2 + e)n$, contradiction. $\square$

**Sharpness Certificate at $\Delta^- = 6$ (`C5_2_hub_4leaves_prev`, $n = 25$, odd, oriented, sink-free, $\Delta^+ = \Delta^- = 6$):**
5 hubs $h_0, \dots, h_4$ forming $C_5^{(2)}$ ($h_i \to h_{i+1}, h_{i+2}$) plus 4 leaves $l_{i,0..3}$ per hub with $h_i \to l_{i,k} \to h_{i-1}$. Verified in `verify_all.py` Suite 3: zero digons, zero transitive-out arcs, exact `0` deficit on Weak and Lane-139 Theorem 2.1, `min_U+ = +2` (fails Theorem U+ everywhere), valid QK of size $9 \le 12$ — yet **killed by $+|I_{\mathrm{cov}}|$ in Theorem 2.1+ with margin `-12`** (and has 20 3-cycle fans).

---

### 2.2 Theorem 2.3 — Exact $k$-Seed Chvátal–Lovász Source-Repair Theorem (Arbitrary Digons & Sinks)

**Theorem 2.3 (PROVED, arbitrary hereditary $\mathcal{F}$, digons & sinks).**
*Let $D \in \mathcal{F}$ be a minimum-order source-free counterexample of order $n$ to Full Integral SQK. Let $A \subseteq V(D)$ be any non-empty independent set of size $k = |A|$, and let $(Q_0, R_0, S_{\mathrm{iso}}(A), I_{\mathrm{cov}}(A), H')$ be any greedy source-peeling of $J := D - N^+_D[A]$. Suppose $|N^+_D(A)| + |S_{\mathrm{iso}}(A)| + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(A)| \ge k - \mathbf{1}[n \text{ odd}]$. Then there exists a non-empty subset $B' \subseteq A$ such that*
$$|S_{\mathrm{iso}}(A; B')| - |S_{\mathrm{iso}}(A) \setminus S_{\mathrm{iso}}(A; B')| \;\ge\; |N^+_D(A)| + 2|B'| - k + 1 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(A)| + \mathbf{1}[n \text{ is even}],$$
*where $S_{\mathrm{iso}}(A; B') := \{s \in S_{\mathrm{iso}}(A) : N^-_D(s) \subseteq N^+_D(A) \setminus N^+_D(A \setminus B')\}$.*

*Proof.* By the exact same argument as Theorem 2.1+, $H'$ is source-free of order $n - k - |N^+_D(A)| - |R_0| - |S_{\mathrm{iso}}(A)| - |I_{\mathrm{cov}}(A)| < n$ and admits a QK $Q_{\mathrm{res}}$ of size $\le \lfloor |V(H')|/2 \rfloor$. Set $Q' := Q_0 \cup Q_{\mathrm{res}}$ (independent, 2-reaching $R_0 \cup I_{\mathrm{cov}}(A) \cup V(H')$, with $Q' \cup S_{\mathrm{iso}}(A)$ independent). Partition $A = A_{\mathrm{hit}} \sqcup A_{\mathrm{free}}$ where $A_{\mathrm{hit}} := A \cap N^+_D(Q')$.

If $A_{\mathrm{hit}} = \emptyset$, then $Q := Q' \cup A$ is independent and 2-reaches all of $D$ (including $S_{\mathrm{iso}}(A)$ via $A$), with
$$|Q| = |Q'| + k \le \left\lfloor \frac{n + k - |N^+_D(A)| - |S_{\mathrm{iso}}(A)| - (|R_0| - 2|Q_0|) - |I_{\mathrm{cov}}(A)|}{2} \right\rfloor \le \lfloor n/2 \rfloor$$
by hypothesis, contradiction. Hence $A_{\mathrm{hit}} \neq \emptyset$.

Run the greedy repair loop starting from $X := A_{\mathrm{free}}$ and $Y := \emptyset$: while there exists $s \in (S_{\mathrm{iso}}(A) \setminus Y) \setminus N^{+,2}_D[Q' \cup X]$, add $s$ to $Y$ and delete $N^+_D(s) \cap X$ from $X$. The loop terminates since $Y$ strictly grows inside $S_{\mathrm{iso}}(A)$. At termination, $Q := Q' \cup X \cup Y$ is independent (no $Y \to X$ arcs by deletion; no $X \to Y$ arcs since $Y \subseteq V(J)$; no arcs between $Q'$ and $X \cup Y$ since $X \subseteq A_{\mathrm{free}}$ and $Y \subseteq S_{\mathrm{iso}}(A)$) and 2-reaches all of $D$ (each $a \in A_{\mathrm{free}} \setminus X$ is 1-reached from $Y$, so $N^+_D(a)$ is 2-reached from $Y$; $A_{\mathrm{hit}}$ is 1-reached from $Q'$; every $s \in S_{\mathrm{iso}}(A)$ is in $Y$ or $N^{+,2}_D[Q' \cup X]$).

Set $B' := A \setminus X$. Since $X \subseteq A_{\mathrm{free}} = A \setminus A_{\mathrm{hit}}$ and $A_{\mathrm{hit}} \neq \emptyset$, we have $\emptyset \neq A_{\mathrm{hit}} \subseteq B' \subseteq A$. Every $y \in Y$ was outside $N^{+,2}_D[Q' \cup X_{\mathrm{cur}}]$ when added; since $X$ only shrinks, $y \notin N^{+,2}_D[X]$, i.e., $N^-_D(y) \cap N^+_D(A \setminus B') = \emptyset$, so $Y \subseteq S_{\mathrm{iso}}(A; B')$. Thus $|X| + |Y| \le |A \setminus B'| + |S_{\mathrm{iso}}(A; B')|$, giving
$$|Q| \le \left\lfloor \frac{n + 2(|A \setminus B'| + |S_{\mathrm{iso}}(A; B')|) - k - |N^+_D(A)| - |S_{\mathrm{iso}}(A)| - (|R_0| - 2|Q_0|) - |I_{\mathrm{cov}}(A)|}{2} \right\rfloor.$$
Since $|Q| \ge \lfloor n/2 \rfloor + 1$, simplifying $2|A \setminus B'| - k = k - 2|B'|$ and $2|S_{\mathrm{iso}}(A; B')| - |S_{\mathrm{iso}}(A)| = |S_{\mathrm{iso}}(A; B')| - |S_{\mathrm{iso}}(A) \setminus S_{\mathrm{iso}}(A; B')|$ yields the exact inequality. $\square$

**Corollary 2.3a (Out-Twin Specialization).** If $A = \{v_1, \dots, v_k\}$ is an independent set of $k$ out-twins sharing $N^+_D(v_i) = W \neq \emptyset$ with $|W| \ge k - 1$, then $S_{\mathrm{iso}}(A; B') = \emptyset$ for every proper $\emptyset \neq B' \subsetneq A$, forcing $B' = A$ and $|S_{\mathrm{iso}}(A)| \ge |W| + k + 1 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}(A)| + \mathbf{1}[n \text{ even}]$.

---

### 2.3 Theorem 2.4 — Exact Sharp Obstruction for Arbitrary-Sink $\Delta^+(D) \le 6$ & $\Delta^-(D) \le 3$ (`P7_3sinks`)

**Theorem 2.4 (PROVED, exact finite certificate).** The 28-vertex oriented digraph `P7_3sinks` (Paley tournament $P_7$ on $\{0,\dots,6\}$ with 3 $d^-=1$ sinks attached to each hub; $\Delta^+(D) = 6$, $\Delta^-(D) = 3$) satisfies:
- Zero digons, zero transitive-out arcs, zero 3-cycle fans;
- Exact `0` deficit on Strengthened Theorem 2.1+ (with $+|I_{\mathrm{cov}}|$) at all 7 non-sinks;
- Exact `0` minimum margin on 2-Seed CL Source-Repair (Theorem 2.3) across all 336 independent pairs;
- Fails Theorem U+ everywhere (`min_U+ = +3`, 0 hits);
- Admits an explicit valid QK of size $10 \le 14$ ($\{0\}$ plus the 9 sinks of $N^-_{P_7}(0) = \{3,5,6\}$).

Consequently, local single-seed / 2-seed CL Source-Repair combined with Theorem U+ and Lane 138's zero-digon / no-transitive-out / no-3-cycle-fan reductions cannot by itself eliminate arbitrary-sink $\Delta^+(D) \le 6$ (or arbitrary-sink $\Delta^-(D) \le 3$) without a separate sink-handling or global argument.

---

## 3. Witness Comparison Table & Empirical Frontier (Strictly Distinguished from Proof)

### 3.1 Exact Finite Certificates (Verified in `verify_all.py` Suite 5)
| Witness | $n$ | $\Delta^+$ | $\Delta^-$ | Digons | Sink-Free | Weak 2.1 | Lane 139 2.1 | **Thm 2.1+ (`+|I_cov|`)** | 2-Seed Min | `min_U+` |
|---|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|
| `K3_hub_4leaves` | 15 | 6 | 10 | 3 | Yes | `0` | `0` | **`0`** | `0` | `+2` |
| `P7_3sinks` | 28 | 6 | 3 | 0 | **No** | `0` | `0` | **`0`** | `0` | `+3` |
| `C5_2_hub_4leaves_prev` | 25 | 6 | 6 | 0 | Yes | `0` | `0` | **`-12`** | `-12` | `+2` |
| `SL-C3[I2]+4p` | 30 | 6 | 10 | 0 | Yes | `-1` | `-3` | **`-14`** | `-14` | `+2` |
| `SL-C3[I3]+3p` | 36 | 6 | 12 | 0 | Yes | `0` | `-4` | **`-18`** | `-18` | `+3` |
| `Bip3reg(4)+3p` | 32 | 6 | 12 | 12 | Yes | `0` | `-1` | **`-4`** | `-4` | `+3` |
| `Cay(Z12,{1,3,7})+3p` | 48 | 6 | 12 | 0 | Yes | `0` | `-5` | **`-26`** | `-26` | `+3` |

### 3.2 Empirical Search Evidence (NOT Proof)
Across C++17 simulated annealing probes (`probe_thm21_and_uplus.cpp`, `probe_strong_thm21.cpp`, `probe_strong_thm21_limits.cpp`, `probe_din45_and_strong21.cpp`):
- **Oriented sink-free $\Delta^+ \le 6$ (and even unbounded $\Delta^+$) vs Theorem 2.1+ (`+|I_cov|`):** 0/all SA runs ($n \in \{11, 13, 15, 17, 18, 19, 21, 24, 25, 27, 29, 30, 35\}$) found an oriented sink-free digraph satisfying Theorem 2.1+ at all vertices (minimum energy $\ge 200$ across all runs, whereas with digons SA immediately found energy `0` at $n = 15$). All 72 regular-tournament-hub + leaf constructions ($T_{2r+1} + L$ leaves, $r \in \{1..4\}, L \in \{3,4,5,6,8,10\}$, 3 leaf-pointer modes) also failed Theorem 2.1+ by margin $\le -3$.
- **Odd-order sink-free $\Delta^-(D) = 5$ (digons allowed) vs Weak Theorem 2.1:** 0/all SA runs ($n \in \{11,13,15,17,19,21,25\}$, minimum energy $\ge 50$) found a witness; closing the odd-order $\Delta^- = 5$ gap (and determining whether *any* oriented sink-free digraph can satisfy Theorem 2.1+) remain open research fronts.
