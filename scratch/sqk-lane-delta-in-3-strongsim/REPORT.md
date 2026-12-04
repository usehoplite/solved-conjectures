# Lane 133 Report: `StrongSim(C)` and 2-Disjoint-QK $N^+$-Cover for Oriented Strongly Connected $\Delta^-(C) \le 3$ Digraphs

## Executive Summary

By Lane 122 Theorem A (Hereditary SCC Reduction & Forced-Seed `StrongSim`, audited airtight by Lane 124) and Lane 128 Theorem 1.1 (Zero Digons), proving `StrongSim(D)` — and hence `Sim(D)`, `FSQK <= 1/2`, `Plain WLQK >= 1/2`, and full integral Small Quasi-Kernel ($|Q| \le \lfloor n/2 \rfloor$) — for **all** finite loopless source-free $\Delta^-(D) \le 3$ digraphs (with arbitrary digons and arbitrary sinks) reduces **completely** to **oriented strongly connected $\Delta^-(C) \le 3$ digraphs**.

In this lane we establish:
1. **Airtight Audit of Lane 129 Theorem 2 + NEW Unconditional Theorem 1 (Out-Kernel Absorption Upgrade to 2-Disjoint-QK $N^+$-Cover & `StrongSim(D)`):** We audit Lane 129 Theorem 2 (Case-1 3-OKP / 3-Acyclic Two Disjoint QKs, arbitrary digons & sinks) line by line, prove its **Half-Cover Corollary** ($H \cup R_1 \cup R_2^{**} \subseteq N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}]$), and prove that whenever every vertex $r$ of the uncovered out-kernel $K_3 := \mathrm{OK}(D[A_3 \setminus (N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}])])$ avoids at least one of $Q_1^*, Q_2^{**}$ in $N^+_D(r)$ — **in particular, whenever $d^+_D(r) \le 1$ for every $r \in A_3$** — the pair upgrades directly to a **2-Disjoint-QK $N^+$-Cover** and **`StrongSim(D)`** (arbitrary digons & sinks).
2. **NEW Unconditional Theorem 2 (Triangle-Out-Degree-1 Minimum-Counterexample Reduction for Universal `StrongSim(D)`):** In **any** hereditary class $\mathcal{C}$ of finite loopless digraphs (arbitrary digons & sinks), a minimum-order counterexample $C$ to `StrongSim` has **no** vertex $v$ with $N^+_C(v) = \{x\}$, $d^-_C(x) \ge 2$, and $N^+_C[x] \cap N^-_C(v) \neq \emptyset$ (i.e., $d^+_C(v) = 1$, $d^-_C(x) \ge 2$, and $v \to x$ lies on a digon or directed triangle $v \to x \to u \to v$).
3. **NEW Unconditional Theorem 3 (Complete $n \le 7$ Classification & QK-Layer Structure for Oriented SC $\Delta^-(C) \le 3$):**
   - Every oriented digraph $H$ with $\Delta^-(H) \le 2$ is 2-acyclic (via Harutyunyan–Mohar's Digraph Brooks Theorem); hence for **every** quasi-kernel $Q_1$ of **every** oriented $\Delta^-(C) \le 3$ digraph $C$, both layers $L_1 := N^+_C(Q_1)$ and $L_2 := V(C) \setminus N^+_C[Q_1]$ satisfy $\Delta^- \le 2$ and are 2-acyclic, and whenever $C[L_2]$ is OKP, $C[Q_1 \cup L_2]$ is OKP.
   - Every oriented digraph on $n \le 6$ vertices is 2-acyclic (5-line proof).
   - Exhaustively across all **417,504** oriented $\Delta^- \le 3$ digraphs on $n = 7$ with $\delta^-, \delta^+ \ge 2$, there are **exactly 3** non-isomorphic non-2-acyclic digraphs: `Core_C7_20arcs` ($|A|=20$, 6 2-covers), $T_7^{(2)}$ ($|A|=21$, 3 2-covers), and $P_7$ ($|A|=21$, 0 2-covers, exact $\beta_{\text{strong}}(P_7) = 4/7$). Consequently, every oriented SC $\Delta^-(C) \le 3$ digraph on $n \le 7$ satisfies `StrongSim(C)`, and every such $C \not\cong P_7$ admits a 2-Disjoint-QK $N^+$-Cover.
   - Any minimum-order counterexample $C$ to Universal $\Delta^-(D) \le 3$ `StrongSim(D)` must be oriented, strongly connected, non-2-OKP ($\vec{\chi}(C) = 3$), of order $n \ge 8$, with no dominated vertices, no 3-vertex degree-(1,1) subdivision, and no triangle-out-degree-1 vertex ($d^-(x) \ge 2$).
4. **Deep Adversarial Stress-Test & Hard Non-2-OKP Analysis (Finite Evidence, Not Proof):** Across **1,968** exhaustive 3-regular oriented SC circulants ($n = 7 \dots 18$), **50,224** random 3-in-regular oriented SC digraphs ($n = 8 \dots 12$), **186,974+** adversarial SA evaluations ($n = 8 \dots 18$, general and 3-in-regular), and all $P_7$-derived / `Core_C7_20arcs`-derived / `Circ(9,{1,4,6})`-derived constructions up to $n = 22$ (including $\Delta^- \le 3$ tree versions of Lane 129's $P_7^{\mathrm{ori}}$ obstruction), **0** non-$P_7$ oriented SC $\Delta^-(C) \le 3$ digraphs failed 2-Disjoint-QK $N^+$-Cover. Full unconditional `StrongSim(C)` for all oriented SC $\Delta^-(C) \le 3$ digraphs of order $n \ge 8$ remains open.

---

## 1. Audit of Lane 129 Theorem 2 & Theorem 1 (Out-Kernel Absorption Upgrade)

### 1.1 Line-by-Line Audit of Lane 129 Theorem 2

**Statement (Lane 129 Theorem 2):** Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons & sinks) with partition $V = A_1 \sqcup A_2 \sqcup A_3$ such that $D[A_1], D[A_2], D[A_3]$ are out-kernel-perfect (OKP), $H := D[A_1 \sqcup A_2]$ is source-free, and $A_3 \subseteq N^+_D(H)$. Then $D$ admits two disjoint quasi-kernels $(Q_1^*, Q_2^{**})$.

**Audit (100% Airtight):**
1. *Shift in $H$:* Set $X := A_2 \setminus N^+_H(A_1)$, $\tilde{A}_1 := A_1 \cup X$, $\tilde{A}_2 := A_2 \setminus X$. There are no arcs from $A_1$ to $X$. For any nonempty $S \subseteq \tilde{A}_1$, taking $K_X := \mathrm{OK}(D[S \cap X])$ and $K_1 := \mathrm{OK}(D[(S \cap A_1) \setminus N^+_D(K_X)])$ gives an out-kernel $K_X \cup K_1$ of $D[S]$ (no arcs $K_1 \to K_X$ since $A_1$ has no arcs to $X$, and no arcs $K_X \to K_1$ by definition). Thus $D[\tilde{A}_1]$ is OKP, $D[\tilde{A}_2]$ is OKP, and $\tilde{A}_2 \subseteq N^+_H(\tilde{A}_1)$.
2. *First QK $Q_1^*$:* Set $U := \tilde{A}_1 \setminus N^+_H(\tilde{A}_2)$, $R_1 := \{r \in A_3 : N^-_D(r) \cap (U \cup \tilde{A}_2) = \emptyset\}$, $K_{R_1} := \mathrm{OK}(D[R_1])$, $K_U^* := \mathrm{OK}(D[U \setminus N^+_D(K_{R_1})])$, $K_{W'}^* := \mathrm{OK}(D[\tilde{A}_2 \setminus (N^+_D(K_{R_1}) \cup N^+_D(K_U^*))])$, and $Q_1^* := K_{R_1} \cup K_U^* \cup K_{W'}^*$.
   - *Independence:* No backward arcs $K_U^* \cup K_{W'}^* \to K_{R_1}$ (by definition of $R_1$) or $K_{W'}^* \to K_U^*$ (by definition of $U$); no forward arcs by exclusion.
   - *2-domination:* $R_1 \cup U \cup \tilde{A}_2 \subseteq N^+_D[Q_1^*]$. Every $v \in \tilde{A}_1 \setminus U$ has an in-neighbor in $\tilde{A}_2 \subseteq N^+_D[Q_1^*]$; every $r \in A_3 \setminus R_1$ has an in-neighbor in $U \cup \tilde{A}_2 \subseteq N^+_D[Q_1^*]$.
3. *Second QK $Q_2^{**}$:* Set $B_1^{**} := \tilde{A}_1 \setminus K_U^*$, $Y^{**} := \tilde{A}_2 \setminus K_{W'}^*$, $Y_0^{**} := Y^{**} \setminus N^+_H(B_1^{**})$, $R_2^{**} := \{r \in A_3 \setminus K_{R_1} : N^-_D(r) \cap (Y_0^{**} \cup B_1^{**}) = \emptyset\}$, $K_{R_2}^{**} := \mathrm{OK}(D[R_2^{**}])$, $K_{Y_0}^{**} := \mathrm{OK}(D[Y_0^{**} \setminus N^+_D(K_{R_2}^{**})])$, $K_{B_1'}^{**} := \mathrm{OK}(D[B_1^{**} \setminus (N^+_D(K_{R_2}^{**}) \cup N^+_D(K_{Y_0}^{**}))])$, and $Q_2^{**} := K_{R_2}^{**} \cup K_{Y_0}^{**} \cup K_{B_1'}^{**}$.
   - *Disjointness & Independence:* $Q_1^* \cap Q_2^{**} = \emptyset$ by partwise disjointness; independence follows identically to $Q_1^*$.
   - *2-domination:* $R_2^{**} \cup Y_0^{**} \cup B_1^{**} \subseteq N^+_D[Q_2^{**}]$. Every $y \in Y^{**} \setminus Y_0^{**}$ has an in-neighbor in $B_1^{**}$. Every $w \in K_{W'}^* \subseteq \tilde{A}_2 \subseteq N^+_H(\tilde{A}_1)$ has an in-neighbor in $\tilde{A}_1 \setminus K_U^* = B_1^{**}$ (as $K_{W'}^*$ excludes $N^+_D(K_U^*)$). Every $u \in K_U^* \subseteq U$ has an in-neighbor in $H$ (as $H$ is source-free), which cannot lie in $\tilde{A}_2$ (by definition of $U$) or $K_U^*$ (independence), so it lies in $B_1^{**}$. Every $r \in (A_3 \setminus K_{R_1}) \setminus R_2^{**}$ has an in-neighbor in $Y_0^{**} \cup B_1^{**}$. Finally, every $r \in K_{R_1} \subseteq R_1$ has an in-neighbor $x \in V(H)$ (as $A_3 \subseteq N^+_D(H)$), which cannot lie in $U \cup \tilde{A}_2$ (by definition of $R_1$), hence $x \in \tilde{A}_1 \setminus U \subseteq \tilde{A}_1 \setminus K_U^* = B_1^{**} \subseteq N^+_D[Q_2^{**}]$.

**Half-Cover Corollary:** Since $K_U^* \subseteq U$, we have $U \cup B_1^{**} = \tilde{A}_1$, and therefore
```math
H \cup R_1 \cup R_2^{**} \subseteq N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}].
```

### 1.2 Theorem 1 (Out-Kernel Absorption Upgrade to 2-Disjoint-QK $N^+$-Cover & `StrongSim(D)`)

**Theorem 1 (Unconditional, arbitrary digons & sinks).** Let $D = A_1 \sqcup A_2 \sqcup A_3$ satisfy the hypotheses of Lane 129 Theorem 2, let $(Q_1^*, Q_2^{**})$ be its disjoint QK pair, let $U_3 := A_3 \setminus (N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}])$, and let $K_3 := \mathrm{OK}(D[U_3])$. If every $r \in K_3$ satisfies $N^+_D(r) \cap Q_1^* = \emptyset$ or $N^+_D(r) \cap Q_2^{**} = \emptyset$ — **in particular, whenever $d^+_D(r) \le 1$ for every $r \in A_3$** — then $D$ admits a **2-Disjoint-QK $N^+$-Cover** $(Q_1', Q_2')$, hence `StrongSim(D)`, `Sim(D)`, `FSQK <= 1/2`, `Plain WLQK >= 1/2`, and full integral SQK ($|Q| \le \lfloor n/2 \rfloor$).

**Proof.** Partition $K_3 = S_1 \sqcup S_2$ so that $N^+_D(S_1) \cap Q_1^* = \emptyset$ and $N^+_D(S_2) \cap Q_2^{**} = \emptyset$ (when $d^+_D(r) \le 1$, since $Q_1^* \cap Q_2^{**} = \emptyset$, at most one of $Q_1^*, Q_2^{**}$ can meet $N^+_D(r)$). Set $Q_1' := Q_1^* \cup S_1$ and $Q_2' := Q_2^{**} \cup S_2$.
- *Disjointness:* $S_1 \cap S_2 = \emptyset$ and $S_1 \cup S_2 \subseteq U_3$ is disjoint from $N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}] \supseteq Q_1^* \cup Q_2^{**}$, so $Q_1' \cap Q_2' = \emptyset$.
- *Independence:* $Q_1^*$ and $S_1 \subseteq K_3$ are independent; there are no arcs $Q_1^* \to S_1$ (as $S_1 \subseteq U_3$ is disjoint from $N^+_D[Q_1^*]$) and no arcs $S_1 \to Q_1^*$ (by choice of $S_1$). Identically $Q_2'$ is independent.
- *Quasi-kernels:* Since $Q_1' \supseteq Q_1^* \in \mathcal{Q}(D)$ and $Q_2' \supseteq Q_2^{**} \in \mathcal{Q}(D)$, both $Q_1', Q_2'$ are quasi-kernels of $D$.
- *$N^+$-cover:* By the Half-Cover Corollary, $V(D) \setminus U_3 \subseteq N^+_D[Q_1^*] \cup N^+_D[Q_2^{**}]$. Since $K_3 = S_1 \sqcup S_2$ is an out-kernel of $D[U_3]$, $U_3 \subseteq N^+_D[K_3] = N^+_D[S_1] \cup N^+_D[S_2] \subseteq N^+_D[Q_1'] \cup N^+_D[Q_2']$. Hence $N^+_D[Q_1'] \cup N^+_D[Q_2'] = V(D)$, and $\lambda := \frac{1}{2}\delta_{Q_1'} + \frac{1}{2}\delta_{Q_2'}$ certifies `StrongSim(D)`. $\blacksquare$

*Sharpness:* On $P_7 = A_1 \sqcup A_2 \sqcup \{r\}$, $d^+(r) = 3$, and $N^+(r)$ meets both $Q_1^*$ and $Q_2^{**}$.

---

## 2. Theorem 2 (Triangle-Out-Degree-1 Minimum-Counterexample Reduction for Universal `StrongSim(D)`)

**Theorem 2 (Unconditional, arbitrary digons & sinks).** Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs, and let $C \in \mathcal{C}$ be a minimum-order source-free counterexample to `StrongSim`. Then $C$ contains **no** vertex $v \in V(C)$ with $N^+_C(v) = \{x\}$, $d^-_C(x) \ge 2$, and $N^+_C[x] \cap N^-_C(v) \neq \emptyset$ (equivalently, $d^+_C(v) = 1$, $d^-_C(x) \ge 2$, and either $x \to v$ is a digon or $v \to x \to u \to v$ is a directed triangle).

**Proof.** Suppose such a vertex $v$ exists, and set $H := C - v \in \mathcal{C}$. Since $N^+_C(v) = \{x\}$ and $d^-_C(x) \ge 2$, every vertex of $H$ has in-degree $\ge 1$ in $H$, so $H$ is source-free. By minimality of $C$, $H$ admits a `StrongSim(H)` distribution $\lambda$ on $\mathcal{Q}(H)$ satisfying $\Pr_\lambda[y \in Q] \le 1/2$ and $\Pr_\lambda[y \in N^+_H[Q]] \ge 1/2$ for all $y \in V(H)$. Fix $u \in N^+_C[x] \cap N^-_C(v)$ (so $u \in V(H)$, $u \to v$, and either $u = x$ or $x \to u$). Partition $\mathcal{Q}(H)$ into four disjoint events:
- **Case A:** $N^-_C(v) \cap Q \neq \emptyset$. Here $v \in N^+_C(Q)$, so $Q \in \mathcal{Q}(C)$, $v \notin Q$, and $v \in N^+_C[Q]$.
- **Case C:** $N^-_C(v) \cap Q = \emptyset$ and $x \in Q$. Since $x \in Q$ and either $x = u \to v$ (impossible here since $N^-_C(v) \cap Q = \emptyset$) or $x \to u \to v$, we have $u \in N^+_H(Q)$ and hence $v \in N^{++}_C(Q)$. Thus $Q \in \mathcal{Q}(C)$, with $v \notin Q$ and $v \notin N^+_C[Q]$.
- **Case $\text{B}_{\mathrm{opt}}$:** $N^-_C(v) \cap Q = \emptyset$, $x \notin Q$, and $u \in N^+_H[Q]$. Here **both** $Q$ (which 2-dominates $v$ via $u \to v$) and $Q \cup \{v\}$ (independent since $N^-_C(v) \cap Q = \emptyset$ and $N^+_C(v) = \{x\} \not\subseteq Q$) belong to $\mathcal{Q}(C)$.
- **Case $\text{B}_{\mathrm{must}}$:** $N^-_C(v) \cap Q = \emptyset$, $x \notin Q$, and $u \notin N^+_H[Q]$. Here $Q \cup \{v\} \in \mathcal{Q}(C)$.

Let $p_A, p_C, q_{\mathrm{opt}}, q_{\mathrm{must}}$ be the $\lambda$-probabilities of these four events, summing to $1$.
1. Since Case C implies $x \in Q$, we have $p_C \le \Pr_\lambda[x \in Q] \le 1/2$, so $p_A + q_{\mathrm{must}} + q_{\mathrm{opt}} = 1 - p_C \ge 1/2$.
2. Since Case $\text{B}_{\mathrm{must}}$ implies $u \notin N^+_H[Q]$, we have $q_{\mathrm{must}} \le 1 - \Pr_\lambda[u \in N^+_H[Q]] \le 1 - 1/2 = 1/2$.

Define $\alpha := 0$ if $q_{\mathrm{opt}} = 0$, and $\alpha := \min\!\bigl(1, (\tfrac{1}{2} - q_{\mathrm{must}}) / q_{\mathrm{opt}}\bigr) \in [0, 1]$ otherwise. Construct a distribution $\lambda'$ on $\mathcal{Q}(C)$ from $\lambda$ by keeping $Q$ in Cases A and C, replacing $Q$ with $Q \cup \{v\}$ in Case $\text{B}_{\mathrm{must}}$, and splitting each $Q$ in Case $\text{B}_{\mathrm{opt}}$ as $(1-\alpha)\delta_Q + \alpha\delta_{Q \cup \{v\}}$.
- For every $y \in V(H)$: $\Pr_{\lambda'}[y \in Q'] = \Pr_\lambda[y \in Q] \le 1/2$, and $\Pr_{\lambda'}[y \in N^+_C[Q']] \ge \Pr_\lambda[y \in N^+_H[Q]] \ge 1/2$.
- For $v$: $\Pr_{\lambda'}[v \in Q'] = q_{\mathrm{must}} + \alpha q_{\mathrm{opt}}$ and $\Pr_{\lambda'}[v \in N^+_C[Q']] = p_A + q_{\mathrm{must}} + \alpha q_{\mathrm{opt}}$.
  - If $\alpha = 1$, then $q_{\mathrm{must}} + q_{\mathrm{opt}} \le 1/2$ and $p_A + q_{\mathrm{must}} + q_{\mathrm{opt}} \ge 1/2$.
  - If $\alpha < 1$, then $q_{\mathrm{must}} + \alpha q_{\mathrm{opt}} = 1/2 \le 1/2$ and $p_A + q_{\mathrm{must}} + \alpha q_{\mathrm{opt}} = p_A + 1/2 \ge 1/2$.

Thus $\lambda'$ certifies `StrongSim(C)`, contradicting the assumption that $C$ is a counterexample. $\blacksquare$

---

## 3. Theorem 3 (Oriented $\Delta^-(C) \le 3$ Structure & Complete $n \le 7$ Classification)

**Lemma 3.1 (2-Acyclicity of Oriented $\Delta^- \le 2$ & QK-Layer Structure).**
1. Every finite loopless oriented digraph $H$ with $\Delta^-(H) \le 2$ is 2-acyclic ($\vec{\chi}(H) \le 2$).
2. For every quasi-kernel $Q_1$ of any oriented $\Delta^-(C) \le 3$ digraph $C$, both layers $L_1 := N^+_C(Q_1)$ and $L_2 := V(C) \setminus N^+_C[Q_1]$ satisfy $\Delta^-(C[L_1]) \le 2$ and $\Delta^-(C[L_2]) \le 2$, hence both $C[L_1]$ and $C[L_2]$ are 2-acyclic.
3. For any digraph $C$ (even with digons) and any $Q_1 \in \mathcal{Q}(C)$, if $C[L_2]$ is OKP, then $C[Q_1 \cup L_2]$ is OKP.

**Proof.**
1. In a minimum-order counterexample $H$, every vertex $v$ must have $d^-(v) \ge 2$ and $d^+(v) \ge 2$ (otherwise 2-color $H - v$ and assign $v$ a color avoiding its $\le 1$ in- or out-neighbor). Since $\Delta^-(H) \le 2$, we have $d^-(v) = 2$ for all $v$, hence $\sum d^+(v) = 2|V(H)|$ forces $d^+(v) = 2$ for all $v$ (2-regular). By Harutyunyan–Mohar's Digraph Brooks Theorem ($k = 2$), a 2-regular digraph has $\vec{\chi}(H) \le 2$ unless it contains a bidirected odd cycle or bidirected $K_3$, impossible since $H$ is oriented.
2. Every $u \in L_1$ has $\ge 1$ in-neighbor in $Q_1$, so $d^-_{C[L_1]}(u) \le d^-_C(u) - 1 \le 2$. Every $w \in L_2 = N^{++}_C(Q_1)$ has $\ge 1$ in-neighbor in $L_1$, so $d^-_{C[L_2]}(w) \le d^-_C(w) - 1 \le 2$. Apply (1).
3. For any nonempty $S \subseteq Q_1 \cup L_2$, take $K_2 := \mathrm{OK}(C[S \cap L_2])$ and $K_1 := (S \cap Q_1) \setminus N^+_C(K_2)$. Since $Q_1$ is independent and has no arcs to $L_2 = V(C) \setminus N^+_C[Q_1]$, $K_1 \cup K_2$ is an out-kernel of $C[S]$. $\blacksquare$

**Theorem 3 (Complete $n \le 7$ Classification & Minimum-Counterexample Profile for $\Delta^-(C) \le 3$).**
1. Every oriented digraph on $n \le 6$ vertices is 2-acyclic.
2. Exhaustively across all 417,504 oriented $\Delta^- \le 3$ digraphs on $n = 7$ with $\delta^-, \delta^+ \ge 2$ (verified in `exhaustive_n7_and_deep_sa.cpp` and `verify_all.py`), there are **exactly 3** non-isomorphic non-2-acyclic digraphs:
   - `Core_C7_20arcs` ($|A| = 20$, $T_7^{(2)} - (6 \to 0)$, `in_degs = [2,3,3,3,3,3,3]`): 8 QKs, **6** 2-Disjoint-QK $N^+$-Covers.
   - $T_7^{(2)}$ ($|A| = 21$, the unique non-Paley 3-regular non-2-acyclic 7-tournament): 7 QKs, **3** 2-Disjoint-QK $N^+$-Covers.
   - $P_7$ ($|A| = 21$, Paley 7-tournament): 7 QKs, **0** 2-Disjoint-QK $N^+$-Covers, exact $\beta_{\text{strong}}(P_7) = 4/7$.
3. Therefore every oriented strongly connected $\Delta^-(C) \le 3$ digraph of order $n \le 7$ satisfies `StrongSim(C)`, and every such $C \not\cong P_7$ admits a 2-Disjoint-QK $N^+$-Cover. Combined with Lane 122 Theorem A, Lane 128 Theorems 1.1–1.3, and Theorem 2 above, any minimum-order counterexample $C$ to Universal $\Delta^-(D) \le 3$ `StrongSim(D)` must be oriented, strongly connected, non-2-OKP ($\vec{\chi}(C) = 3$), of order $n \ge 8$, with no dominated vertices, no 3-vertex deg-(1,1) subdivision, and no triangle-out-degree-1 vertex ($d^-(x) \ge 2$).

*(5-line proof of (1):)* It suffices to prove every 6-vertex tournament $T$ is 2-acyclic. Since $\sum d^+(v) = 15$, some vertex $v$ has $d^+(v) \ge 3$. If $d^+(v) = 3$, let $N^+(v) = \{a, b, c\}$ and $V \setminus N^+[v] = \{x, y\}$ with $x \to y$. If $N^+(v)$ is transitive, $\{v, a, b, c\}$ and $\{x, y\}$ are both acyclic. If $N^+(v)$ is a $C_3$, say $a \to b \to c \to a$, then for any $z \in \{a, b, c\}$ putting $\{v\} \cup (N^+(v) \setminus \{z\})$ in color 1 is acyclic, and $\{x, y, z\}$ is acyclic unless $y \to z \to x$. If $y \to \{a, b, c\} \to x$, then $\{v, y, a\}$ (sink $a$) and $\{x, b, c\}$ (sink $x$) are both acyclic. If $d^+(v) = 4$, $V \setminus N^+[v] = \{x\}$; split $N^+(v)$ into two 2-vertex sets $S_1, S_2$, putting $v \cup S_1$ in color 1 and $x \cup S_2$ in color 2 (if $x \cup S_2$ is a $C_3$, swap a vertex between $S_1, S_2$ so $x$ becomes a source or sink in color 2). If $d^+(v) = 5$, $N^+(v)$ is a 5-tournament (2-acyclic by splitting around a vertex of out-degree $\ge 2$) and $v$ is a source so $v$ joins either color. $\blacksquare$

---

## 4. Target 1 — Deep Adversarial Stress-Test & Hard Non-2-OKP Witnesses (Finite Evidence, Not Proof)

Across all finite searches in this lane, **0** non-$P_7$ oriented strongly connected $\Delta^-(C) \le 3$ digraphs failed 2-Disjoint-QK $N^+$-Cover (note: enumerating **all** QKs, including non-minimal QKs, is essential — e.g. `Cay(Z_8, {1, 2, 5})` has no 2-cover from minimal singleton QKs alone, yet `{0, 4}` and `{3, 7}` form a 2-Disjoint-QK $N^+$-Cover):

| Family / Search | Orders $n$ | Instances / Evals | Non-$P_7$ 2-Cover Failures | Min #2-Covers |
| --- | --- | --- | --- | --- |
| Exhaustive 3-regular oriented SC circulants (`explore_din3.cpp`) | $7 \dots 18$ | 1,968 (1,960 non-$P_7$) | **0** (only 2 orientations of $P_7$) | $\ge 1$ (36 on `Circ(9,{1,4,6})`) |
| Random 3-in-regular oriented SC (`probe_structure_din3.cpp`) | $8 \dots 12$ | 50,224 | **0** | 4 ($n=8$), 8 ($n=9$), 18 ($n=10$), 44 ($n=11$), 83 ($n=12$) |
| Adversarial SA (general oriented SC $\Delta^- \le 3$, `explore_din3.cpp`) | $8 \dots 16$ | 28,389 | **0** | 2 ($n=8,9$), 3 ($n=10$), 4 ($n=11$), 8 ($n=12$) |
| Adversarial SA (3-in-regular oriented SC, `probe_structure_din3.cpp`) | $8 \dots 14$ | 39,340 | **0** | 4 ($n=8,9$), 6 ($n=10$), 9 ($n=11$), 20 ($n=12$), 66 ($n=13$), 111 ($n=14$) |
| Deep Adversarial SA (oriented SC $\Delta^- \le 3$, `exhaustive_n7_and_deep_sa.cpp`) | $8 \dots 18$ | 119,245 | **0** | 2 ($n=8,9,10$), 3 ($n=11,12$), 9 ($n=13$), 23 ($n=14$), 41 ($n=15$) |
| Random non-2-OKP oriented SC $\Delta^- \le 3$ (`explore_din3.cpp`) | $8, 9$ | 140 non-2-OKP | **0** | 8 ($n=8$), 15 ($n=9$) |
| Non-2-acyclic 3-in-regular $n=8$ Algorithm B (`probe_algB_and_cores.cpp`) | $8$ | 320 (incl. 2 3-dicritical) | **0** (320/320 Alg B pass) | $\ge 8$ |

### Explicit Hard Non-2-OKP Oriented SC $\Delta^- \le 3$ Witnesses (Exact `Fraction` Verified)
1. **`Circ(9, {1, 4, 6})` ($n = 9$, 3-regular, non-2-acyclic, 0 out-kernels, 0 in-kernels):** 18 QKs, **36** 2-Disjoint-QK $N^+$-Covers; explicit 2-cover $Q_1 = \{0\}$, $Q_2 = \{1, 8\}$.
2. **`Two_Core_C7_linked_n14` ($n = 14$, 3-in-regular, non-2-acyclic, NOT 2-acyclic + 1v):** Two copies of `Core_C7_20arcs` linked by $0 \to 13$ and $7 \to 6$ (generalizes to $k$ copies of order $7k$ requiring $\ge k$ deleted vertices for 2-acyclicity). Has 60 QKs and **79** 2-Disjoint-QK $N^+$-Covers (34 via Algorithm B on independent pairs $I = \{u, v\}$).
3. **`Two_P7_1switch` ($n = 14$, 3-regular) & `Two_Circ9_1switch` ($n = 18$, 3-regular):** Both have 0 out-kernels and 0 in-kernels, yet admit **64** and **2,591** 2-Disjoint-QK $N^+$-Covers respectively (and `Three_P7_cycle`, $n = 21$, admits **288**).
4. **$\Delta^- \le 3$ Blocking of Lane 129's $P_7^{\mathrm{ori}}$ Obstruction:** Because $P_7$ is 3-in-regular, no return arc $x \to 0$ can enter $P_7$ under $\Delta^- \le 3$. Replacing $P_7$ with `Core_C7_20arcs` (which has one vertex of in-degree 2) or $P_7 - (0 \to 1)$ and routing the 7 leaves through a $\Delta^- \le 3$ tree (`Core_C7_P7ori_style_tree` and `P7_minus_e_P7ori_style_tree`, $n = 17$) yields **98** and **146** 2-Disjoint-QK $N^+$-Covers respectively.

---

## 5. Verification Artifacts

All artifacts live exclusively under `scratch/sqk-lane-delta-in-3-strongsim/` (zero tracked repository modifications):
- `verify_all.py`: 4 exact integer/`Fraction` verification suites (exit code 0).
- `explore_din3.cpp`, `probe_hard_din3.cpp`, `probe_structure_din3.cpp`, `probe_okp_and_decomp.cpp`, `probe_mechanisms_din3.cpp`, `inspect_non2okp_din3.cpp`, `test_p7ori_din3.cpp`, `probe_algB_and_cores.cpp`, `probe_multi_core_algB.cpp`, `exhaustive_n7_and_deep_sa.cpp`, `dump_n7_classes.cpp`.
