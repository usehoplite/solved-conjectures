# SQK Lane 154: Independent Audit of Lane 150, Universal $\alpha(D^*) \le 2$ Reductions & `StrongSim`, and Universal Normalized Greedy Sampling ($\alpha(D^*) \le 3$ & General Digraphs)

All artifacts live exclusively under `scratch/sqk-lane-alpha2-universal-and-norm-sampling/` (zero tracked repository or Lean file modifications). Every proved claim, audit certificate, and break witness is independently verified in exact integer and `fractions.Fraction` arithmetic by `verify_all.py` (6/6 suites PASS, exit 0).

---

## Summary of Results (Proved vs. Finite Certificates vs. Empirical)

| Category | Result | Scope / Hypotheses | Status |
| :--- | :--- | :--- | :--- |
| **Target 1 (Audit of Lane 150)** | Target 1: Lemma 1.1 ($S_{\mathrm{clean}}=S_{\mathrm{iso}}$), Prop 1.2 (Sibling-Leaf), `C5_2_hub_4leaves_prev` ($n=25$), `G_guard_allH(3,3,4)` ($n=81$) | Arbitrary digons & sinks (Prop 1.2(b) requires $h \neq w$, automatic when oriented) | **Audited 100% Airtight** (Suite 1) |
| **Target 1 (Audit of Lane 150)** | Target 2: Thm 2.1 (Normalized $\lambda^*(w)$), Cor 2.2 (`Sim` for $n \ge 4$, sharp via $D_3$), Thm 2.3 (`D12` $4/9$ vs $16/27$) | $\alpha(D^*) \le 2$, (H1)+(H2), arbitrary digons/sinks/zero weights | **Audited 100% Airtight** (Suite 2) |
| **Target 2 (Universal $\alpha \le 2$)** | **Theorem 2.1 (Source-SCC Reduction)**: reduces strict bound $w(N^+[Q]) \ge F(w) := \frac{W}{2}+\frac{\sum w_v^2}{2W}$ unconditionally for ALL non-SC $\alpha \le 2$ digraphs ($r=2$ sealed directly; $r=1$ reduces to source SCC $C$) | ALL finite loopless $\alpha \le 2$, NO H1, NO H2, arbitrary digons & sinks | **PROVED** (Suite 3) |
| **Target 2 (Universal $\alpha \le 2$)** | **Theorem 2.2 (Sink / Zero-Out-Weight Deletion)**, **Lemma 2.3 (2-QK $B(I)$-Domination)**, **Observation 2.4 (Zero-Loss 1-QK Closure)** | Thm 2.2: ALL digraphs (any $\alpha$); Lem 2.3 & Obs 2.4: ALL $\alpha \le 2$ | **PROVED** (Suite 3) |
| **Target 2 (Universal $\alpha \le 2$)** | Exhaustive $n=4$ `StrongSim` ($\Pr[v \in Q] \le 1/2$ & $\Pr[v \in N^+[Q]] \ge 1/2$) | All $2{,}373$ source-free $\alpha \le 2$ digraphs among $4{,}096$ labeled $n=4$ | **FINITE EXACT CERT** (Suite 4) |
| **Target 2 (Universal $\alpha \le 2$)** | Strongly connected $\alpha \le 2$ violating (H1)/(H2) for Plain WLQK $\ge 1/2$ / $F(w)$ & general `StrongSim` ($n \ge 9$) | $0$ fails across $1.2\text{M}$ joint $(D,w)$ SA + $200\text{k}$ 0-1 weights + $120\text{k}$ StrongSim SA ($n \le 8$) | **EMPIRICAL ONLY (OPEN)** |
| **Target 3 ($\alpha \le 3$ & General)** | **Theorem 3.1 (Universal `NormGreedy` Independent Set)**: 10-line induction proving $\mathbb{E}[w(N^+[I])] \ge \frac{W}{2} + \frac{\sum w_v^2}{2W}$ | **ALL** finite loopless digraphs, **ANY** $\alpha(D)$, zero degree bound, arbitrary digons/sinks | **PROVED** (Suite 5) |
| **Target 3 ($\alpha \le 3$ & General)** | **Corollary 3.2 (All-MIS-QK Closure)**: Plain WLQK $\ge \frac{1}{2}+\frac{1}{2n}$ for all digraphs where every MIS is a QK, plus `Sim(D)` for $n \ge 2\alpha(D)$ ($n \ge 6$ for $\alpha \le 3$) | Any $\alpha(D)$ where every maximal independent set is a QK | **PROVED** (Suite 5) |
| **Target 3 ($\alpha \le 3$ & General)** | **Theorem 3.3 (Exact Break Witnesses for QK-Restricted Normalized Sampling)**: $T_4$ ($n=4$, $\alpha=1$: $1/4 < 1/2$, positive $w \to 0$) and $W_6^{\mathrm{QKN}}$ ($n=6$, $\alpha=2$: $1/7 < 1/2$) | Refutes naive QK-restricted sampling ($v_1 \sim w/w(S_1)$) when All-MIS-QK fails | **PROVED** (Suite 6) |

---

## 1. Target 1 — Independent Audit of Lane 150 (`sc_77bfec180639c3604fa933e27ed0a45e593a5ebfa66027c4f6cb224bc46da1bc`)

### 1.1 Audit of Lane 150 Target 1 (Clean-Source Domination & Oriented SF Frontier)
- **Lemma 1.1 ($S_{\mathrm{clean}}(v) = S_{\mathrm{iso}}(v)$ identically):**
  *Proof check.* In any greedy $S_v$-peeling of $H_0(v) = D - N^+[v]$, at step $t = 1, \dots, r$, $q_t \in Q_0$ is chosen as a non-isolated source of $H^{(t-1)}$. Every $s \in S_{\mathrm{iso}}$ survives to $H^{(r)} \subseteq H^{(t-1)}$, so $(s, q_t) \notin A(D)$ (else $q_t$ would not be a source of $H^{(t-1)}$). This holds with arbitrary digons (a digon $s \leftrightarrow q_t$ still puts $s \in N^-(q_t)$), arbitrary sinks, and both parities of $n$. **100% airtight.** Verified on `2,913/2,913` greedy peelings across random digraphs with digons and sinks (`verify_all.py` Suite 1).
- **Proposition 1.2 (Private-Leaf & Clean-Source Sibling-Leaf Lemma):**
  *Proof check.*
  - Part (a): If $\ell(v) \ge 1$ ($w \in N^+(v)$ has $N^-_D(w) = \{v\}$), no $s \in S_{\mathrm{iso}}(v) \subseteq V \setminus N^+[v]$ can have $(s, w) \in A(D)$, so $N^+(v) \not\subseteq N^+(S_{\mathrm{iso}}(v))$. Holds with arbitrary digons and sinks.
  - Part (b): Let $v \in W_1$ have unique parent $h$, $d^+(v)=1$, $N^+(v)=\{w\}$, and sibling $v' \in (N^+(h) \cap W_1) \setminus \{v\}$ with $N^+(v')=\{w\}$. Assuming $h \neq w$ (automatic in oriented digraphs since $h \to v \to w$; minor audit note: must be stated explicitly if digons are permitted), $v'$ has $d^+_{H_0(v)}(v') = 0$ and unique in-neighbor $h \in V(H_0(v))$. If $h \in R_0(v)$ (deleted as an out-neighbor of some $q_t \in Q_0$, $q_t \neq h$), then $v' \notin N^+(q_t)$ survives and becomes isolated in $H^{(t)}$, forcing $v' \in S_{\mathrm{iso}}(v)$ and $N^+(v) = \{w\} = N^+(v') \subseteq N^+(S_{\mathrm{iso}}(v))$, violating Clean-Source Domination Exclusion. **100% airtight.** Verified on `C5_2_hub_4leaves_prev` ($n = 25$, $\Delta^+ = \Delta^- = 6$, 0 digons): killed at all `20/20` leaves (`verify_all.py` Suite 1).
- **`G_guard_allH(3, 3, 4)` Separation Certificate:**
  Reconstructed explicitly ($k=3, m=3, L=4$: 9 hubs $h_{c,j}$, 36 leaves $l_{c,j,r}$, 36 private guards $g_{c,j,r}$ with $g_{c,j,r} \to H_{c+2}$; $n = 81$). Verified in exact integer arithmetic: `0` digons, `0` transitive-out arcs, $\Delta^+ = 7$, $\Delta^- = 23$, `0/81` Clean-Dom failures, $\min(|S_v| - d^+(v)) = +5$, and negative Theorem 2.1+ margin at hubs (`-8` for $g \to H_{c+2}$, `-6` for $g \to H_{c+1}$). Cleanly confirms the separation between Weak-2.1 + Clean-Dom and full Theorem 2.1+.

### 1.2 Audit of Lane 150 Target 2 (Normalized $\lambda^*(w)$ Theorem, Corollary 2.2, `D12`)
- **Theorem 2.1 (10-line Universal Normalized $\lambda^*(w)$ Theorem under (H1)+(H2)):**
  *Edge-case audit:*
  1. **Zero weights ($w_v = 0$ or $M_v = 0$):** Vertices with $w_v = 0$ have sampling probability $0$. When $w_v > 0$ and $M_v = w(M(v)) = 0$, outputting $\{v\}$ (if $v \in S_{\mathrm{ok}}$) or $\{v, m(v)\}$ (if $v \in T$, valid by (H2)) gives $w(N^+[Q_v]) \ge w(N^+[v]) = w(N^+[v]) + \frac{1}{2}w(M(v))$.
  2. **Triangle-freeness of $\overline{D^*}$ ($\alpha(D^*) \le 2$):** Forces $D^*[M(v)]$ to be semicomplete, so every unordered pair $\{u, y\} \subseteq M(v)$ contributes $\mathbf{1}[u \to y] + \mathbf{1}[y \to u] \ge 1$ (and $2$ for a digon). Since $N^+[v] \cap M(v) = \emptyset$,
     $$\mathbb{E}[w(N^+[Q_v]) \mid v] \ge w(N^+[v]) + \frac{M_v}{2} + \frac{\sum_{u \in M(v)} w_u^2}{2 M_v} \ge w(N^+[v]) + \frac{1}{2} w(M(v)).$$
  3. **Digons, sinks, and sources:** Digons contribute $2 w_x w_y \ge w_x w_y$ (strictly tightening the bound). Sinks and even sources are permitted without restriction.
  4. **Strict margin:** By Cauchy–Schwarz, $\sum_v w_v^2 \ge W^2 / n$, giving $\mathbb{E}[w(N^+[Q])] \ge \frac{W}{2} + \frac{\sum w_v^2}{2W} \ge (\frac{1}{2} + \frac{1}{2n})W$.
  **100% airtight.** Independently verified on `100/100` exact `Fraction` instances with digons, sinks, and zero weights (`verify_all.py` Suite 2).
- **Corollary 2.2 (`Sim(D^*)` for $n \ge 4$ via $\mathcal{Q}_{\mathrm{aug}}$):**
  Every $Q \in \mathcal{Q}_{\mathrm{aug}}$ has $|Q| \le 2 \le n/2$ for $n \ge 4$, so $\mathbb{E}[|Q|] \le n/2$ is automatic. **Sharpness of $n \ge 4$:** At $n = 3$, the source-free sink-containing digraph $D_3$ ($0 \leftrightarrow 1 \to 2$) has $\alpha = 2$ and satisfies both (H1) and (H2), yet $\mathcal{Q}_{\mathrm{aug}}$ includes the 2-QK $\{0, 2\}$ of size $2 > 3/2$ (while `Sim(D_3)` still holds using 1-QKs alone). **100% airtight.**
- **Theorem 2.3 (Exact Sharpness Certificate `D12`):**
  Reconstructed `D12` ($n = 12$, strictly oriented, $\Delta(\overline{D_{12}}) = 3$, $\alpha = 2$, $S_{\mathrm{ok}} = V$: three $C_3$ blocks $X, Y, Z$ with $X \times Y = K_{3,3}$ non-edges and $Z \to X \cup Y$, plus 3 zero-weight vertices $b_1, b_2, b_3$ ensuring $S_{\mathrm{ok}} = V$). At $w = (1^9, 0^3)$, exact `Fraction` evaluation confirms $\lambda_1 = \frac{4}{9} < \frac{1}{2}$, $\lambda_2 = \frac{4}{9} < \frac{1}{2}$, and $\lambda^* = \frac{16}{27} > \frac{5}{9} > \frac{1}{2}$ (`verify_all.py` Suite 2).

---

## 2. Target 2 — Universal $\alpha(D^*) \le 2$ Reductions (Removing H1 & H2) and `StrongSim`

Throughout this section, $D = (V, A)$ is an arbitrary finite loopless digraph with $\alpha(D) \le 2$ (zero degree bound on $\overline{D}$, arbitrary digons and sinks, **no (H1) and no (H2)**), $w : V \to \mathbb{R}_{\ge 0}$ has $W = \sum_{v \in V} w_v > 0$, and
$$F(w) := \frac{W}{2} + \frac{\sum_{v \in V} w_v^2}{2W}.$$
For any $z \in V$, partition $V = N^+[z] \sqcup M(z) \sqcup L(z)$ where $L(z) := N^-(z) \setminus N^+(z)$.

### Theorem 2.1 (Unconditional Source-SCC Reduction for $\alpha(D) \le 2$)
*Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ that is **not strongly connected**, and let $C_1, \dots, C_r$ be its source strong components (no incoming arcs from outside).*
1. *Necessarily $r \in \{1, 2\}$.*
2. *If $r = 2$, then **unconditionally** (without induction) there exists a valid 2-QK $Q = \{x^*, y^*\} \in C_1 \times C_2$ of $D$ with $w(N^+[Q]) \ge F(w)$.*
3. *If $r = 1$ (so $C = C_1 \subsetneq V$), then whenever $D[C]$ satisfies $\max_{Q_C \in \mathcal{Q}(D[C])} w(N^+_C[Q_C]) \ge F(w|_C)$ (or trivially when $w(C) = 0$), there exists a valid QK $Q \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge F(w)$.*

**Proof.**
1. Distinct source SCCs have no arcs between them; choosing one vertex per source SCC gives an independent set of size $r$, so $r \le \alpha(D) \le 2$.
2. **Case $r = 2$:** Since there are no arcs between $C_1$ and $C_2$ and $\alpha(D) \le 2$, both $D[C_1]$ and $D[C_2]$ are semicomplete. Moreover, for every $u \in R := V \setminus (C_1 \cup C_2)$ and every $(x, y) \in C_1 \times C_2$, neither $(u, x)$ nor $(u, y)$ is in $A$ (as $C_1, C_2$ are source SCCs) and $x \not\sim y$, so $\alpha(D) \le 2$ forces $(x, u) \in A$ or $(y, u) \in A$. Hence $R \subseteq N^+(x) \cup N^+(y)$.
   In any semicomplete digraph $H$, maximizing $(w(N^+_H[v]), |N^+_H[v]|)$ lexicographically yields a king $v^*$ of $H$ with $w(N^+_H[v^*]) \ge F(w|_{V(H)})$ (if $w(V(H)) > 0$; else any king). Choosing such kings $x^* \in C_1$ and $y^* \in C_2$, $Q = \{x^*, y^*\}$ is independent, 2-reaches $C_1$ via $x^*$ and $C_2$ via $y^*$, and 1-reaches all of $R$, so $Q \in \mathcal{Q}(D)$. Writing $W_1 = w(C_1), W_2 = w(C_2), W_3 = w(R)$ and $S_i = \sum_{v \in \text{block } i} w_v^2 \le W_i^2$ (with $S_i/(2W_i) := 0$ if $W_i = 0$):
   $$w(N^+_D[Q]) = w(N^+_{C_1}[x^*]) + w(N^+_{C_2}[y^*]) + W_3 \ge \left(\frac{W_1}{2} + \frac{S_1}{2W_1}\right) + \left(\frac{W_2}{2} + \frac{S_2}{2W_2}\right) + W_3 \ge \frac{W}{2} + \frac{S_1 + S_2 + S_3}{2W} = F(w),$$
   since $S_1/(2W_1) \ge S_1/(2W)$, $S_2/(2W_2) \ge S_2/(2W)$, and $W_3/2 \ge W_3^2/(2W) \ge S_3/(2W)$.
3. **Case $r = 1$ ($C \subsetneq V$, $R := V \setminus C$):** Choose $Q_C \in \mathcal{Q}(D[C])$ with $w(N^+_C[Q_C]) \ge F(w|_C)$ if $w(C) > 0$, or any $Q_C \in \mathcal{Q}(D[C])$ if $w(C) = 0$.
   - If $|Q_C| = 2$ ($Q_C = \{x_1, x_2\}$, $x_1 \not\sim x_2$), then since no $u \in R$ has an arc to $x_1$ or $x_2$, $\alpha(D) \le 2$ forces $R \subseteq N^+(Q_C)$. Thus $Q_C \in \mathcal{Q}(D)$ and $w(N^+_D[Q_C]) = w(N^+_C[Q_C]) + w(R) \ge F(w)$ by the same three-block inequality.
   - If $|Q_C| = 1$ ($Q_C = \{x\}$), then $R = (R \cap N^+(x)) \sqcup (R \cap M(x))$. Since $\alpha(D) \le 2$, $D[R \cap M(x)]$ is semicomplete. If $R \cap M(x) = \emptyset$, set $Q = \{x\}$; otherwise let $y^*$ be a king of $D[R \cap M(x)]$ achieving $w(N^+_{R \cap M(x)}[y^*]) \ge F(w|_{R \cap M(x)})$ (when $w(R \cap M(x)) > 0$) and set $Q = \{x, y^*\}$. Then $Q \in \mathcal{Q}(D)$ (as $x$ 2-reaches $C$, 1-reaches $R \cap N^+(x)$, and $y^*$ 2-reaches $R \cap M(x)$), and setting $W_1 = w(C), W_2 = w(R \cap N^+(x)), W_3 = w(R \cap M(x))$ yields $w(N^+_D[Q]) \ge F(w)$ by the same inequality. $\blacksquare$

### Theorem 2.2 (Universal Sink / Zero-Out-Weight Deletion — All Digraphs, Any $\alpha(D)$)
*Let $D = (V, A)$ be any finite loopless digraph and $w : V \to \mathbb{R}_{\ge 0}$ ($W > 0$). If some vertex $z \in V$ satisfies $w(N^+_D(z)) = 0$ (in particular, if $z$ is a sink, or if $w(N^+_D[z]) = 0$), and $D_z := D - N^+_D[z]$ has a valid QK $Q'$ with $w(N^+_{D_z}[Q']) \ge F(w|_{V(D_z)})$ (or $w(V(D_z)) = 0$), then lifting $Q'$ via Chvátal–Lovász produces a valid QK $Q \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge F(w)$.*

**Proof.** If $w(V(D_z)) = 0$, then $w_z = W$ (since $w(N^+_D(z)) = 0$); for any QK $Q'$ of $D_z$, both lifts $Q = Q' \cup \{z\}$ (if $Q' \cap L(z) = \emptyset$) and $Q = Q'$ (if $Q' \cap L(z) \neq \emptyset$, so $Q'$ beats $z$) cover $z$, giving $w(N^+_D[Q]) = W = F(w)$. If $W' := w(V(D_z)) = W - w_z > 0$, then in **both** lift cases $Q$ covers $z$ and $N^+_{D_z}[Q']$, so
$$w(N^+_D[Q]) \ge w_z + \frac{W - w_z}{2} + \frac{S - w_z^2}{2(W - w_z)} = \frac{W}{2} + \frac{S}{2W} + \frac{w_z\big((W - w_z)^2 + (S - w_z^2)\big)}{2W(W - w_z)} \ge F(w),$$
where $S = \sum_{v \in V} w_v^2 \ge w_z^2$. $\blacksquare$

### Lemma 2.3 (2-QK $B(I)$-Domination) & Observation 2.4 (Zero-Loss 1-QK Closure)
- **Lemma 2.3:** Let $\alpha(D) \le 2$ and let $I$ be any independent set with $K := B(I) \neq \emptyset$. If $D[K]$ has a 2-vertex QK $Q_K = \{z_1, z_2\}$, then $N^+[I] \subseteq N^+(Q_K) \subsetneq N^+[Q_K]$ and $Q_K$ is a **valid 2-QK of all of $D$**.
  *Proof:* For any $x \in N^+[I]$, neither $(x, z_1)$ nor $(x, z_2)$ can be in $A$ (else $I$ 2-reaches $z_1$ or $z_2$). Since $z_1 \not\sim z_2$ and $\alpha(D) \le 2$, $(z_1, x) \in A$ or $(z_2, x) \in A$. Hence $Q_K$ 1-reaches $N^+[I]$ (so 2-reaches $N^{++}[I] = V \setminus K$) and 2-reaches $K$. $\blacksquare$
- **Observation 2.4:** If $\alpha(D) \le 2$ and some $z \in S_{\mathrm{ok}}$ satisfies $w(L(z)) = 0$, then $V \setminus L(z) = N^+[z] \sqcup M(z)$ supports all of $w$. Sampling $y \sim w_y / w(M(z))$ on $M(z)$ (or taking $\{z\}$ if $w(M(z)) = 0$) gives valid QKs $\{z, y\}$ (since $B(z) = \emptyset$) with $\mathbb{E}[w(N^+[\{z, y\}])] \ge F(w)$. $\blacksquare$

### Exact Remaining Obstruction, Exhaustive `StrongSim` ($n=4$), and Empirical Frontier
- **Remaining Open Subcase for Universal $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$:** By Theorems 2.1–2.2 and Observation 2.4, any minimal counterexample $(D, w)$ to $\max_{Q \in \mathcal{Q}(D)} w(N^+[Q]) \ge F(w)$ must be **strongly connected**, violate (H1) or (H2), have $w(N^+(z)) > 0$ for all $z \in V$, and have $w(L(z)) > 0$ for all $z \in S_{\mathrm{ok}}$. Naive cyclic $B(I)$-repair can cycle on strongly connected $n=5$ digraphs (e.g., $I=(1,3) \to z=4 \to (4,2) \to z'=1$).
- **Empirical Evidence (NOT proof):**
  - `0` failures of the strict bound $\max_{Q \in \mathcal{Q}(D)} w(N^+[Q]) \ge F(w)$ across 2,400 random + 6,000 SA MWU digraphs ($n = 4 \dots 16$), 200,000+ exact 0-1 weight vectors (3,000 graphs), and 1,200,000 joint $(D, w)$ SA steps (`sa_joint_a2.cpp`, $n = 7, 9, 12, 16$, `best_gap = 0.000000`).
  - **`StrongSim(D)` ($n \ge 4$):** **Exhaustively verified in exact rational arithmetic** for all $2{,}373$ source-free $\alpha(D) \le 2$ digraphs at $n = 4$ (all $4{,}096$ labeled digraphs, `verify_all.py` Suite 4), plus `0` failures across $120{,}000$ SA steps at $n = 5, 6, 7, 8$ (`probe_strongsim_exact.cpp`, `best_strongsim_dual = 0.500000`). General `StrongSim(D)` for $\alpha(D) \le 2$ ($n \ge 9$) remains open.

---

## 3. Target 3 — Generalizing Normalized Sampling to $\alpha(D) \le 3$ and General Digraphs

### Theorem 3.1 (Universal Normalized Random Greedy Independent Set Theorem — All Digraphs, Any $\alpha(D)$)
*Let $D = (V, A)$ be **any** finite loopless digraph (arbitrary $\alpha(D)$, zero degree bound, arbitrary digons, sinks, and sources) and let $w : V \to \mathbb{R}_{\ge 0}$ with $W = \sum_{v \in V} w_v > 0$. Define the recursive randomized independent set `NormGreedy(D, w)` by:*
1. *If $W = 0$, return $I = \emptyset$.*
2. *Otherwise, sample $v_1 \in V$ with probability $w_{v_1} / W$, recursively sample $I' = \text{NormGreedy}(D[M(v_1)], w|_{M(v_1)})$, and return $I = \{v_1\} \cup I'$.*

*Then $I$ is an independent set of $D$ satisfying:*
$$\mathbb{E}_{I \sim \text{NormGreedy}(D, w)}\big[w(N^+[I])\big] \ge \frac{W}{2} + \frac{\sum_{v \in V} w_v^2}{2W} \ge \left(\frac{1}{2} + \frac{1}{2n}\right) W > \frac{W}{2}.$$

**Proof (10-line induction on $|V|$).**
If $|\text{supp}(w)| = 1$, say $w_v = W$, then $I = \{v\}$ and $w(N^+[I]) = W = \frac{W}{2} + \frac{W^2}{2W}$. For the inductive step, condition on $v_1 = v$ ($w_v > 0$). Since $I' \subseteq M(v)$ and $N^+[v] \cap M(v) = \emptyset$,
$$w(N^+[\{v\} \cup I']) \ge w(N^+[v]) + w\big(N^+_{D[M(v)]}[I']\big).$$
Let $M_v := w(M(v))$. If $M_v = 0$, the second term is $0 = \frac{1}{2} M_v$; if $M_v > 0$, the induction hypothesis on $D[M(v)]$ ($|M(v)| < |V|$) gives
$$\mathbb{E}\Big[w\big(N^+_{D[M(v)]}[I']\big) \;\Big|\; v_1 = v\Big] \ge \frac{M_v}{2} + \frac{\sum_{u \in M(v)} w_u^2}{2 M_v} \ge \frac{M_v}{2}.$$
Hence $\mathbb{E}[w(N^+[I]) \mid v_1 = v] \ge w(N^+[v]) + \frac{1}{2} w(M(v))$ for every $v \in V$. Taking expectation over $v_1 \sim w_v / W$:
$$\mathbb{E}[w(N^+[I])] \ge \frac{1}{W} \left(\sum_{v \in V} w_v^2 + \sum_{\{x, y\} \in \binom{V}{2}} w_x w_y \big(\mathbf{1}[x \to y] + \mathbf{1}[y \to x] + \mathbf{1}[xy \in E(\overline{D})]\big)\right) \ge \frac{W^2 + \sum_{v \in V} w_v^2}{2W} = \frac{W}{2} + \frac{\sum_{v \in V} w_v^2}{2W}. \quad \blacksquare$$

### Corollary 3.2 (Universal All-MIS-QK Closure for $\alpha(D) \le 3$ and General $\alpha(D)$)
*For any finite loopless digraph $D$ in which **every maximal independent set is a quasi-kernel** (which for $\alpha(D) \le 2$ is precisely Lane 150's (H1)+(H2)), extending the output of `NormGreedy(D, w)` arbitrarily to a maximal independent set of $D$ produces a valid QK distribution satisfying **Plain WLQK $\ge \frac{1}{2} + \frac{1}{2n}$**. Moreover, whenever $n \ge 2\alpha(D)$ (in particular, **$n \ge 6$ for $\alpha(D) \le 3$**), every QK has $|Q| \le \alpha(D) \le n/2$, so **`Sim(D)` holds unconditionally**.*

### Theorem 3.3 (Exact Break Witnesses for QK-Restricted Normalized Sampling)
When the All-MIS-QK property fails, restricting normalized conditional sampling to vertices $S_1$ that belong to at least one QK ($v_1 \sim w / w(S_1)$) breaks below $1/2$ immediately — even at $n = 4$ and $\alpha = 1$:
1. **$T_4$ ($n = 4$ strongly connected tournament, $\alpha = 1 \le 3$):** `adj = [0b1000, 0b1001, 0b0011, 0b0100]` ($0 \to 3$, $1 \to 0, 3$, $2 \to 0, 1$, $3 \to 2$). Vertex $0$ is a non-king ($B(0) = \{1\}, M(0) = \emptyset$, so $S_1 = \{1, 2, 3\}$). At $w = (3, 0, 0, 1)$, QK-restricted sampling picks $v_1 = 3$ with probability $1$, achieving exact coverage **$\frac{1}{4} < \frac{1}{2}$**. For strictly positive weights $w = (1000, 1, 1, 100)$, it achieves exact coverage $\frac{12203}{112404} \approx 0.1086 < \frac{1}{2}$ (and $\to 0$ as $w_0 \to \infty$).
2. **$W_6^{\mathrm{QKN}}$ ($n = 6$ strictly oriented source-free $\alpha = 2$ digraph):** `adj = [0b111010, 0b101000, 0b011011, 0b110000, 0b100000, 0b000100]` at $w = (0, 1, 0, 2, 3, 1)$ gives exact coverage **$\frac{1}{7} < \frac{1}{2}$**.

Verified in exact `Fraction` arithmetic in `verify_all.py` Suites 5–6.

---

## 4. Artifacts in `scratch/sqk-lane-alpha2-universal-and-norm-sampling/`
- `REPORT.md`: This report.
- `verify_all.py`: 6-suite exact integer / `fractions.Fraction` verifier (exits 0).
- `probe_a2_universal.cpp`, `sa_joint_a2.cpp`, `probe_strongsim_a2_and_a3.cpp`, `probe_strongsim_exact.cpp`: C++17 search/SA probes for universal $\alpha \le 2$ Plain WLQK, `StrongSim`, and $\alpha \le 3$ normalized sampling.
- `explore_alpha2_and_alpha3.py`, `probe_universal_a2_and_a3.py`, `probe_per_v_and_repair.py`, `probe_zero_weights_a2.py`, `probe_tight_h1h2_fail.py`, `probe_repair_rule.py`, `probe_repair_acyclic.py`, `probe_loops_and_a3_break.py`: Python diagnostic scripts.
