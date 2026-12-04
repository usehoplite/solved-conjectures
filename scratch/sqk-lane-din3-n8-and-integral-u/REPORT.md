# Audit of Lane 133 Theorems 1–2, Complete $n = 8$ Oriented SC $\Delta^-(C) \le 3$ Closure, All-$d$ Regular $n = 2d+2$ `StrongSim`, & Target 2 Clean $k$-Seed Reduction

All artifacts live strictly under `scratch/sqk-lane-din3-n8-and-integral-u/` with zero tracked repository file modifications.

---

## Executive Summary

1. **PROVED / AUDITED 100% AIRTIGHT (Target 1.1):** Independent line-by-line audit of **Lane 133 Theorem 1** (Out-Kernel Absorption Upgrade to 2-Disjoint-QK $N^+$-Cover & `StrongSim(D)`, arbitrary digons & sinks) and **Lane 133 Theorem 2** (Triangle-Out-Degree-1 Universal `StrongSim(D)` Minimum-Counterexample Reduction, arbitrary digons & sinks). Both theorems are completely airtight across all edge cases ($U_3 = \emptyset$, sinks, digons, $d^-(x) \ge 2$, strict $p_{\mathrm{free}, 2} > 0$, exact rational $\alpha^* \in [0, 1)$, and hereditary induction), verified with exact `fractions.Fraction` arithmetic in `verify_all.py` Suites 1–2.
2. **PROVED NEW UNCONDITIONAL THEOREM A (Target 1.2, All $d \ge 1$, 5-line pure proof):** Every **$d$-regular oriented digraph $C$ on $n = 2d + 2$ vertices** ($d \ge 1$) satisfies `StrongSim(C)` via uniform mixing over its $d + 1$ matched non-adjacent pairs $P_1, \dots, P_{d+1}$ ($\Pr[v \in Q] = \frac{1}{d+1} \le \frac{1}{2}$, $\Pr[v \in N^+_C[Q]] \ge \frac{1 + \lceil d/2 \rceil}{d+1} \ge \frac{1}{2}$). For $d \le 3$ ($n = 8$ at $d = 3$), **every pair $(P_i, P_j)$ ($i \neq j$)** is a **2-Disjoint-QK $N^+$-Cover** of $C$.
3. **PROVED NEW UNCONDITIONAL THEOREM B (Target 1.2, Complete $n = 8$ Oriented SC $\Delta^-(C) \le 3$ Classification & Closure):** Every non-2-acyclic oriented strongly connected $\Delta^-(C) \le 3$ digraph on $n = 8$ vertices is **either** (Type I) one of the **41** labelled extensions `Core_C7_20arcs + 1v` ($N^+(v) = \{0\}$, $1 \le d^-(v) \le 3$), **or** (Type II) **3-regular** on $n = 8$. There exist **zero** non-3-regular non-2-acyclic oriented SC $\Delta^-(C) \le 3$ digraphs on $n = 8$ with $\delta^-, \delta^+ \ge 2$ (proved via exact reduction to 7-vertex forced-distinct-color pairs $H_7$, exhaustively checked across all 269 non-isomorphic non-acyclic 5-vertex $G_5$ / 1,453,081 unpruned leaves / 506 forced-01 $H_7$ $\to$ 0 non-2-acyclic $C_8$). Consequently, **every oriented SC $\Delta^-(C) \le 3$ digraph on $n \le 8$ satisfies `StrongSim(C)` and admits a 2-Disjoint-QK $N^+$-Cover (for $C \not\cong P_7$)**, pushing the global minimum counterexample for all finite loopless source-free $\Delta^-(D) \le 3$ digraphs (arbitrary digons & sinks) to **$n \ge 9$**.
4. **PROVED NEW UNCONDITIONAL THEOREM D (Target 2, Arbitrary Digons & Sinks):** Clean $k$-Seed Source-Free Reduction Lemma for Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$), closing tight $\Delta^+ \le 6$ hub-partner witnesses `Bip3reg(side=4, digons)+3p(matched)` ($n = 32$, 40 clean 2-seeds; $\{0, 4\}$ is a QK of size $2 \le 16$) and `Cay(Z_12, {1,3,7})+3p` ($n = 48$, 6 clean 2-seeds), while documenting honestly why Clean 2-Seed alone does not close all sink-free $\Delta^+ \le 6$.

---

## Part 1: Independent Line-by-Line Audits (PROVED AIRTIGHT)

### 1.1 Audit of Lane 133 Theorem 1 (Out-Kernel Absorption Upgrade to 2-Disjoint-QK $N^+$-Cover & `StrongSim(D)`)

**Statement (arbitrary digons & sinks):** Let $D = (V, A)$ be a finite loopless source-free digraph partitioned as $V = A_1 \sqcup A_2 \sqcup A_3$ with $D[A_1], D[A_2], D[A_3]$ OKP, $H := D[A_1 \sqcup A_2]$ source-free, and $A_3 \subseteq N^+_D(H)$. Let $(Q_1^*, Q_2^{**})$ be the disjoint quasi-kernels of $D$ constructed by Lane 129 Theorem 2 (via the Shift $\tilde{A}_1 = A_1 \cup X$, $\tilde{A}_2 = A_2 \setminus X$ where $X = A_2 \setminus N^+_H(A_1)$, $U = \tilde{A}_1 \setminus N^+_H(\tilde{A}_2)$, $B_1 = \tilde{A}_1 \setminus K_U^*$, $Y_0^{**} = \tilde{A}_2 \setminus N^+_H(B_1)$). Let $U_3 := A_3 \setminus (N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}])$ and $K_3 := \mathrm{OK}(D[U_3])$. If every $r \in K_3$ satisfies $N^+_D(r) \cap Q_1^* = \emptyset$ or $N^+_D(r) \cap Q_2^{**} = \emptyset$ (in particular, if $d^+_D(r) \le 1$ for all $r \in A_3$), then $D$ admits an explicit 2-Disjoint-QK $N^+$-Cover $(\widehat{Q}_1, \widehat{Q}_2)$ and satisfies `StrongSim(D)`.

**Independent Verification of Every Step & Edge Case:**
1. **Shift & digons:** Since $X = A_2 \setminus N^+_H(A_1)$, there are no arcs from $A_1$ to $X$ (hence no digons between $A_1$ and $X$). For any $S \subseteq \tilde{A}_1$, taking $K_X = \mathrm{OK}(D[S \cap X])$ and $K_1 = \mathrm{OK}(D[(S \cap A_1) \setminus N^+_D(K_X)])$ yields an out-kernel $K_X \cup K_1$ of $D[S]$; thus $D[\tilde{A}_1]$ and $D[\tilde{A}_2]$ remain OKP with $\tilde{A}_2 \subseteq N^+_H(\tilde{A}_1)$.
2. **Half-Cover Corollary:** By construction, $U \cup \tilde{A}_2 \cup R_1 \subseteq N^+_D[Q_1^*]$ and $Y_0^{**} \cup B_1 \cup R_2^{**} \subseteq N^+_D[Q_2^{**}]$. Since $K_U^* \subseteq U$, we have $U \cup B_1 = U \cup (\tilde{A}_1 \setminus K_U^*) = \tilde{A}_1$, so $H \cup R_1 \cup R_2^{**} \subseteq N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}]$.
3. **Edge case $U_3 = \emptyset$:** Then $K_3 = S_1 = S_2 = \emptyset$ and $N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}] \supseteq H \cup A_3 = V(D)$ immediately.
4. **General case $U_3 \neq \emptyset$ (digons & sinks):** Partition $K_3 = S_1 \sqcup S_2$ via $S_1 := \{r \in K_3 : N^+_D(r) \cap Q_1^* = \emptyset\}$ and $S_2 := K_3 \setminus S_1$ (by hypothesis, $N^+_D(r) \cap Q_2^{**} = \emptyset$ for all $r \in S_2$; sinks satisfy both). Set $\widehat{Q}_1 := Q_1^* \cup S_1$, $\widehat{Q}_2 := Q_2^{**} \cup S_2$.
   - *Disjointness:* $Q_1^* \cap Q_2^{**} = \emptyset$, $K_3 \subseteq U_3$ is disjoint from $Q_1^* \cup Q_2^{**}$, and $S_1 \cap S_2 = \emptyset$.
   - *Independence (digons safe):* $S_1 \subseteq K_3$ is independent; $S_1 \subseteq U_3 \implies$ no arcs $Q_1^* \to S_1$ (hence no digons between $Q_1^*$ and $S_1$); definition of $S_1 \implies$ no arcs $S_1 \to Q_1^*$. Symmetrically for $\widehat{Q}_2$.
   - *2-domination & $N^+$-Cover:* $Q_1^* \subseteq \widehat{Q}_1$ and $Q_2^{**} \subseteq \widehat{Q}_2$ preserve 2-domination, and $N^+_D[\widehat{Q}_1] \cup N^+_D[\widehat{Q}_2] = N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}] \cup N^+_D[K_3] \supseteq H \cup (A_3 \setminus U_3) \cup U_3 = V(D)$.
   - *`StrongSim(D)`:* $\lambda = \frac{1}{2}\delta_{\widehat{Q}_1} + \frac{1}{2}\delta_{\widehat{Q}_2}$ gives $\Pr[v \in Q] \le \frac{1}{2}$ and $\Pr[v \in N^+_D[Q]] \ge \frac{1}{2}$ for all $v \in V(D)$.
5. **Exact Verification (`verify_all.py` Suite 1):** 250/250 exact `Fraction` passes covering $U_3 = \emptyset$, $U_3 \neq \emptyset$, both $S_1, S_2 \neq \emptyset$, digons, and sinks. **Verdict: 100% AIRTIGHT.**

---

### 1.2 Audit of Lane 133 Theorem 2 (Triangle-Out-Degree-1 Universal `StrongSim(D)` Min-CE Reduction)

**Statement (arbitrary digons & sinks):** Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs, and let $C \in \mathcal{C}$ be a minimum-order source-free counterexample to `StrongSim` in $\mathcal{C}$. Then $C$ contains no vertex $v \in V(C)$ satisfying: (1) $N^+_C(v) = \{x\}$, (2) $d^-_C(x) \ge 2$, and (3) $N^+_C[x] \cap N^-_C(v) \neq \emptyset$ (digon $v \leftrightarrow x$ or directed triangle $v \to x \to u \to v$).

**Independent Verification of Every Step & Edge Case:**
1. **Strict-smaller-order source-free induction:** $C' := C - v \in \mathcal{C}$ (hereditary) has order $|V(C)| - 1$. Since $N^+_C(v) = \{x\}$ and $d^-_C(x) \ge 2$, we have $d^-_{C'}(x) \ge 1$ and $d^-_{C'}(w) = d^-_C(w) \ge 1$ for all $w \in V(C') \setminus \{x\}$ (and looplessness + $d^-_C(x) \ge 2 \implies |V(C)| \ge 3$). Thus $C'$ is source-free and admits a `StrongSim(C')` distribution $\lambda'$ on $\mathcal{Q}(C')$.
2. **Event partition & QK validity:** Fix $w_0 \in N^+_C[x] \cap N^-_C(v) \subseteq V(C')$ (either $w_0 = x$ or $x \to w_0 \to v$). Partition $\mathcal{Q}(C')$ into:
   - $E_{\mathrm{in}} := \{Q' : Q' \cap N^-_C(v) \neq \emptyset\}$: $v \in N^+_C(Q')$, so $Q' \in \mathcal{Q}(C)$.
   - $E_{\mathrm{out}} := \{Q' : Q' \cap N^-_C(v) = \emptyset \text{ and } x \in Q'\}$: if $w_0 = x$ then $E_{\mathrm{out}} = \emptyset$; if $w_0 \neq x$ then $x \to w_0 \to v$ gives $v \in N^{+,2}_C[Q']$, so $Q' \in \mathcal{Q}(C)$. Moreover $p_{\mathrm{out}} := \Pr_{\lambda'}[E_{\mathrm{out}}] \le \Pr_{\lambda'}[x \in Q'] \le \frac{1}{2}$.
   - $E_{\mathrm{free}} := \{Q' : Q' \cap N^-_C(v) = \emptyset \text{ and } x \notin Q'\}$: since $N^+_C(v) = \{x\}$, $Q' \cup \{v\}$ is independent in $C$ (even with digons elsewhere) and $Q' \cup \{v\} \in \mathcal{Q}(C)$. Split $E_{\mathrm{free}} = E_{\mathrm{free}, 2} \sqcup E_{\mathrm{free}, 3}$ where $E_{\mathrm{free}, 2} := \{Q' \in E_{\mathrm{free}} : w_0 \in N^+_{C'}(Q')\}$ (on $E_{\mathrm{free}, 2}$, $w_0 \to v \implies v \in N^{+,2}_C[Q']$, so $Q'$ itself is also in $\mathcal{Q}(C)$).
3. **Exact $\alpha$-mixing & non-zero denominator:** Since $\{w_0 \in N^+_{C'}[Q']\} \subseteq E_{\mathrm{in}} \cup E_{\mathrm{out}} \cup E_{\mathrm{free}, 2}$, we have $p_{\mathrm{free}, 3} \le 1 - \Pr_{\lambda'}[w_0 \in N^+_{C'}[Q']] \le \frac{1}{2}$. For $\alpha \in [0, 1]$, define $\lambda_\alpha$ by outputting $Q'$ on $E_{\mathrm{in}} \cup E_{\mathrm{out}}$, $Q' \cup \{v\}$ on $E_{\mathrm{free}, 3}$, and $\alpha \delta_{Q' \cup \{v\}} + (1-\alpha)\delta_{Q'}$ on $E_{\mathrm{free}, 2}$.
   - Every $w \in V(C')$ has $\Pr_{\lambda_\alpha}[w \in Q] = \Pr_{\lambda'}[w \in Q'] \le \frac{1}{2}$ and $\Pr_{\lambda_\alpha}[w \in N^+_C[Q]] \ge \Pr_{\lambda'}[w \in N^+_{C'}[Q']] \ge \frac{1}{2}$ (as $Q' \subseteq \tilde{Q}$ always).
   - At $v$: $\Pr_{\lambda_\alpha}[v \in Q] = p_{\mathrm{free}, 3} + \alpha p_{\mathrm{free}, 2}$ and $\Pr_{\lambda_\alpha}[v \in N^+_C[Q]] = p_{\mathrm{in}} + p_{\mathrm{free}, 3} + \alpha p_{\mathrm{free}, 2}$.
   - If $p_{\mathrm{free}} \le \frac{1}{2}$, set $\alpha = 1$: $\Pr[v \in Q] = p_{\mathrm{free}} \le \frac{1}{2}$ and $\Pr[v \in N^+_C[Q]] = 1 - p_{\mathrm{out}} \ge \frac{1}{2}$.
   - If $p_{\mathrm{free}} > \frac{1}{2}$, then $p_{\mathrm{free}, 2} = p_{\mathrm{free}} - p_{\mathrm{free}, 3} > 0$ strictly, so $\alpha^* := (\frac{1}{2} - p_{\mathrm{free}, 3}) / p_{\mathrm{free}, 2} \in [0, 1)$ is well-defined and exact rational, giving $\Pr[v \in Q] = \frac{1}{2}$ and $\Pr[v \in N^+_C[Q]] = p_{\mathrm{in}} + \frac{1}{2} \ge \frac{1}{2}$.
4. **Exact Verification (`verify_all.py` Suite 2):** 200/200 random digon/triangle/sink instances + explicit adversarial $P_7 + v$ ($N^+(7)=\{0\}, N^-(7)=\{1\}$) forcing exact $\alpha^* = \frac{1}{4}$. **Verdict: 100% AIRTIGHT.**

---

## Part 2: New Unconditional Theorems for Target 1 (Oriented SC $\Delta^-(C) \le 3$)

### Theorem A (All-$d$ Regular Oriented Digraphs on $n = 2d+2$ Vertices — Pure 5-Line Proof)

**Statement:** Let $d \ge 1$ and let $C$ be any $d$-regular oriented digraph on $n = 2d + 2$ vertices ($d^-_C(v) = d^+_C(v) = d$ for all $v \in V(C)$). Then:
1. $V(C)$ partitions uniquely into $d + 1$ disjoint non-adjacent pairs $P_1, \dots, P_{d+1}$, and **every $P_i$ is a quasi-kernel of $C$**.
2. The uniform distribution $\lambda := \frac{1}{d+1} \sum_{i=1}^{d+1} \delta_{P_i}$ satisfies **`StrongSim(C)`** with $\Pr_\lambda[v \in Q] = \frac{1}{d+1} \le \frac{1}{2}$ and $\Pr_\lambda[v \in N^+_C[Q]] \ge \frac{1 + \lceil d/2 \rceil}{d+1} \ge \frac{1}{2}$ for all $v \in V(C)$.
3. For **$d \le 3$** (in particular, **all 3-regular oriented digraphs on $n = 8$**), **every pair $(P_i, P_j)$ ($i \neq j$)** is a **2-Disjoint-QK $N^+$-Cover** of $C$.

**Proof:**
1. Since $C$ is oriented and $d$-regular on $n = 2d + 2$, every vertex $v$ has total degree $2d = (n - 1) - 1$, hence a unique non-neighbor $\bar{v}$. Thus $V(C) = P_1 \sqcup \dots \sqcup P_{d+1}$ into $d+1$ disjoint non-adjacent pairs.
2. Fix $P_i = \{u, \bar{u}\}$. Clearly $P_i$ is independent. Since $d^+_C(u) = d$ and $u, \bar{u}$ are non-adjacent, $|N^+_C[P_i]| \ge 2 + d$, so $|L_2| := |V(C) \setminus N^+_C[P_i]| \le (2d + 2) - (2 + d) = d$. Every $w \in L_2$ is adjacent to both $u$ and $\bar{u}$ yet not in $N^+_C(P_i)$, so $w \to u$ and $w \to \bar{u}$; hence all $d$ in-neighbors of $w$ lie in $V(C) \setminus P_i$. Since $|L_2 \setminus \{w\}| \le d - 1 < d$, $w$ must have at least one in-neighbor in $N^+_C(P_i)$. Thus $V(C) = N^{+,2}_C[P_i]$, so $P_i \in \mathcal{Q}(C)$.
3. Under $\lambda = \frac{1}{d+1}\sum_{i=1}^{d+1} \delta_{P_i}$, every $v \in V(C)$ lies in exactly one $P_i$, so $\Pr_\lambda[v \in Q] = \frac{1}{d+1} \le \frac{1}{2}$. Its $d$ in-neighbors are disjoint from $P_i$ and lie in at least $\lceil d/2 \rceil$ distinct pairs $P_j \neq P_i$, so $\Pr_\lambda[v \in N^+_C[Q]] \ge \frac{1 + \lceil d/2 \rceil}{d+1} \ge \frac{1}{2}$.
4. For $d \le 3$ and any $i \neq j$, every $v \notin P_i \cup P_j$ has its unique non-neighbor $\bar{v} \notin P_i \cup P_j$, so $v$ is adjacent to all $4$ vertices of $P_i \cup P_j$. Since $d^+_C(v) = d \le 3 < 4$, $v$ must have at least one in-neighbor in $P_i \cup P_j$, so $V(C) = N^+_C[P_i] \cup N^+_C[P_j]$. $\blacksquare$

---

### Theorem B (Complete $n = 8$ Oriented SC $\Delta^-(C) \le 3$ Classification & 2-Disjoint-QK $N^+$-Cover / `StrongSim(C)` Closure)

**Statement:** Let $C$ be any oriented strongly connected $\Delta^-(C) \le 3$ digraph on $n = 8$ vertices. Then:
1. $C$ is **2-acyclic** UNLESS $C$ is either:
   - **(Type I — `Core_C7_20arcs + 1v`):** $C$ has a vertex $v$ with $N^+_C(v) = \{x_0\}$ (the unique $d^- = 2$ vertex of `Core_C7_20arcs`), $C - v \cong \text{Core\_C7\_20arcs}$, and $1 \le d^-_C(v) \le 3$ with $x_0 \notin N^-_C(v)$ (**41** labelled extensions), OR
   - **(Type II — 3-Regular):** $d^-_C(v) = d^+_C(v) = 3$ for all $v \in V(C)$.
2. In **every** case, $C$ admits a **2-Disjoint-QK $N^+$-Cover** and satisfies **`StrongSim(C)`**.

**Proof:**
- **If $C$ is 2-acyclic:** Lane 104 Theorem 2 gives a 2-Disjoint-QK $N^+$-Cover and `StrongSim(C)`.
- **Case 1 ($\min(\delta^-(C), \delta^+(C)) = 1$):** Pick $v \in V(C)$ with $d^-_C(v) = 1$ or $d^+_C(v) = 1$. If $C - v$ were 2-acyclic, coloring $v$ opposite its unique in- or out-neighbor would 2-acyclic-color $C$, contradiction. By Lane 133 Theorem 3 (exhaustive $n = 7$ classification), $C - v \in \{\text{Core\_C7\_20arcs}, T_7^{(2)}, P_7\}$. Since $T_7^{(2)}$ and $P_7$ are 3-in-regular, $v$ could have no out-neighbor in $C - v$ (else $\Delta^-(C) \ge 4$), contradicting strong connectivity. Hence $C - v \cong \text{Core\_C7\_20arcs}$, forcing $N^+_C(v) = \{x_0\}$ (unique $d^- = 2$ vertex) and $N^-_C(v) \subseteq V(C - v) \setminus \{x_0\}$ of size $1, 2,$ or $3$. All **41** such extensions admit explicit 2-Disjoint-QK $N^+$-Covers (`verify_all.py` Suite 3).
- **Case 2 ($C$ is 3-regular):** Closed unconditionally by **Theorem A** ($d = 3$, all 6 pairs of matched pairs are 2-Disjoint-QK $N^+$-Covers).
- **Case 3 ($\delta^-(C) \ge 2$, $\delta^+(C) \ge 2$, and $C$ is not 3-regular):** Since $\sum_v d^+_C(v) = \sum_v d^-_C(v) \le 24$, we cannot have $\delta^+(C) \ge 3$ (which would force 3-regularity). Hence there exists $v \in V(C)$ with $d^+_C(v) = 2$, say $N^+_C(v) = \{0, 1\}$. Let $H := C - v$ on $\{0, 1, 2, 3, 4, 5, 6\}$:
  - $H$ is oriented with $\Delta^-(H) \le 3$, $d^-_H(0) \le 2$, $d^-_H(1) \le 2$, and $d^-_H(w) = d^-_C(w) \in \{2, 3\}$ for all $w \in \{2, 3, 4, 5, 6\}$.
  - Because $C$ is non-2-acyclic, **$H$ has no 2-acyclic partition $A_1 \sqcup A_2$ with $\{0, 1\} \subseteq A_1$** (otherwise coloring $v$ in $A_2$ gives a 2-acyclic coloring of $C$ since $N^+_C(v) = \{0, 1\} \subseteq A_1$). In particular, $G_5 := H[\{2, 3, 4, 5, 6\}]$ cannot be acyclic.
  - **Exact Finite Certificate (`exhaustive_n8_dplus2_reduction.cpp` & unpruned `verify_n8_unpruned_and_t2.cpp`):** Up to $S_5$-isomorphism, there are exactly **269** non-acyclic 5-vertex oriented digraphs $G_5$ with $\Delta^-(G_5) \le 3$. Up to $0 \leftrightarrow 1$ symmetry, enumerating all **1,453,081** unpruned valid extensions $H$ (with $d^-_H(0), d^-_H(1) \le 2$ and $d^-_H(2..6) \in \{2, 3\}$) yields exactly **506** forced-distinct-color pairs $(H, \{0, 1\})$. Checking all $\binom{5}{2} + \binom{5}{3} = 20$ valid in-neighborhoods $N^-_C(v) \subseteq \{2..6\}$ for each of the 506 pairs yields **0** non-2-acyclic $n = 8$ digraphs with $\delta^-, \delta^+ \ge 2$. Thus Case 3 is **empty**. $\blacksquare$

### Corollary C (Global $\Delta^-(D) \le 3$ Minimum-Counterexample Boundary)
Combined with Lane 122 Thm A, Lane 128 Thms 1.1–1.3, Lane 131 Thms 1.1–1.2, and Lane 133 Thms 2–3, every oriented SC $\Delta^-(C) \le 3$ digraph on **$n \le 8$** satisfies `StrongSim(C)` (and admits a 2-Disjoint-QK $N^+$-Cover for $C \not\cong P_7$). Any minimum-order counterexample to `StrongSim` in the class of all finite loopless source-free $\Delta^-(D) \le 3$ digraphs (arbitrary digons & sinks) must be oriented, 2-vertex-connected, non-2-OKP ($\vec{\chi} = 3$), of order **$n \ge 9$**, with no dominated vertices, no transitive-out arcs, no 3-vertex deg-(1,1) subdivision, and no triangle-out-degree-1 vertex.

---

## Part 3: Target 2 — Clean $k$-Seed Reduction Lemma & $\Delta^+(D) \le 6$ Analysis

### Theorem D (Clean $k$-Seed Source-Free Reduction for Full Integral SQK — Arbitrary Digons & Sinks)
**Statement:** Let $D$ be a finite loopless source-free digraph (digons & sinks allowed) and $A \subseteq V(D)$ a nonempty independent set of size $k$ with $W := A \cup N^+_D(A)$, $S := \mathrm{Src}(D - W)$, and $H_1 := D - (W \cup S)$. If:
1. $H_1$ is source-free (or empty),
2. $N^-_D(A) \cap V(H_1) = \emptyset$ (every in-neighbor of $A$ lies in $W \cup S$), and
3. $|W| + |S| \ge 2k$,

then any quasi-kernel $Q'$ of $H_1$ of size $|Q'| \le \lfloor |V(H_1)|/2 \rfloor$ lifts to a quasi-kernel $Q := A \cup Q'$ of $D$ of size $|Q| \le \lfloor |V(D)|/2 \rfloor$.

**Proof:** Since $Q' \subseteq V(H_1) = V(D) \setminus (A \cup N^+_D(A) \cup S)$, there are no arcs $A \to Q'$, and condition (2) gives no arcs $Q' \to A$; thus $Q = A \cup Q'$ is independent. Every vertex of $W$ is 1-dominated by $A$, every vertex of $S$ has an in-neighbor in $W$ hence is 2-dominated by $A$, and every vertex of $H_1$ is 2-dominated by $Q'$. Finally, $|Q| = k + |Q'| \le k + \lfloor (|V(D)| - |W| - |S|)/2 \rfloor \le \lfloor |V(D)|/2 \rfloor$ by condition (3). $\blacksquare$

**Exact Certificates on Tight Sink-Free $\Delta^+(D) \le 6$ Witnesses (`verify_all.py` Suite 4):**
- `Bip3reg(side=4, digons) + 3p(matched-hub)` ($n = 32$, SC sink-free $\Delta^+ = 6$, $\min_v \Delta_1(v) = 2$): admits **40** clean 2-seeds; in particular $A = \{0, 4\}$ has $H_1 = \emptyset$ and is itself a QK of size $2 \le 16$.
- `Cay(Z_12, {1, 3, 7}) + 3p` ($n = 48$, SC sink-free $\Delta^+ = 6$, $\min_v \Delta_1(v) = 2$): admits **6** clean 2-seeds.
- **Honest Boundary:** Clean 2-Seed requires $N^-_D(A) \cap V(H_1) = \emptyset$, which fails on larger sparse hub-partner graphs (e.g., `Bip3reg(side=6, digons) + 3p`) where hubs in $H_1$ still have partners pointing into $A$. Full sink-free $\Delta^+(D) \le 6$ Integral SQK remains open.

---

## Part 4: Empirical Search & Diagnostic Findings (Not Claimed as Proof)

- **QK-Layer $K_2$-Extension ($n \ge 8$):** Across `Circ(9,{1,4,6})`, `Circ(10,{1,2,4})`, `Circ(11,{1,2,4})`, `Two_P7_1switch` ($n=14$), `Three_P7_cycle` ($n=21$), `Two_Core_C7_linked_n14` ($n=14$, non-2-acyclic+1v), 352 random non-2-acyclic 3-in-regular $n=8$ digraphs, and 8 random non-2-acyclic $n=9$ digraphs, **100%** admitted a QK $Q_1$ whose $C[L_2]$ has an out-kernel $K_2$ extending inside $F_1 = L_1 \setminus N^\pm(K_2)$ to a 2-Disjoint-QK $N^+$-Cover. Note that for a fixed `max-|N^+[Q_1]|` QK at $n=8$, `K2_ext` failed 9/352 times even though `L2_OK` succeeded 352/352 times.
- **Refutation of Naive Uniform $\bar{\mu}$ on Vertex-Critical 2-Acyclic Digraphs:** Averaging $\mu_r = \frac{1}{2}\delta_{Q_1^{(r)}} + \frac{1}{2}\delta_{Q_2^{(r)}}$ from an arbitrary 2-acyclic partition of $C - r$ over $r \in V(C)$ fails `StrongSim` on $P_7$ ($6/14 < 1/2$) and on 25/66 random vertex-critical 2-acyclic digraphs ($n = 7, 8$, with digons), though it passes on `Circ(9,{1,4,6})` ($12/18$).
- **Open Frontier:** Full unconditional `StrongSim(C)` / 2-Disjoint-QK $N^+$-Cover for non-2-OKP oriented 2-vertex-connected $\Delta^-(C) \le 3$ digraphs of order $n \ge 9$, and full sink-free $\Delta^+(D) \le 6$ Integral SQK.
