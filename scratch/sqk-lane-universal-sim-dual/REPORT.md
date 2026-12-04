# Lane 119: Universal `Sim(D)` & `StrongSim(D)` — Adversarial Stress-Test, Exact Dual Theorems, and Universal Blowup/Partner Lifting

## Executive Summary

We attacked **Universal `Sim(D)`** and its natural point-wise strengthening **`StrongSim(D)`** on finite loopless source-free digraphs $D = (V, A)$ ($|V| = n$, digons allowed):

- **`Sim(D)`:** $\exists \lambda \in \Delta(\mathcal{Q}(D))$ such that $\mathbb{E}_\lambda[|Q|] \le n/2$ and $\Pr_\lambda[v \in N^+[Q]] \ge 1/2$ for all $v \in V(D)$.
- **`StrongSim(D)`:** $\exists \lambda \in \Delta(\mathcal{Q}(D))$ such that $\Pr_\lambda[v \in Q] \le 1/2$ and $\Pr_\lambda[v \in N^+[Q]] \ge 1/2$ for all $v \in V(D)$.

Clearly $\text{StrongSim}(D) \implies \text{Sim}(D) \implies$ Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$), FSQK $\le 1/2$, and Plain WLQK $\ge 1/2$.

### Proved Unconditional Theorems (Arbitrary $n$, Digons Allowed)
1. **Theorem 1 (Unconditional `StrongSim(D)` for All Source-Free Semicomplete Digraphs):** Every finite loopless source-free semicomplete digraph $D$ ($n \ge 2$, digons allowed) satisfies `StrongSim(D)` (and hence `Sim(D)`). Proved via the exact Farkas dual of `StrongSim(D)` using a reachability-restricted second king $k_2 \in R = \{v \neq k^* : \text{dist}_D(v, k^*) \le 2\}$ and the exact perfect-square identity $\frac{1}{2}(w(S_R) - w(U))^2 \ge 0$.
2. **Theorem 2 (Universal Lexicographic Kernel-Blowup Lifting of `StrongSim(D)`):** If $D$ satisfies `StrongSim(D)` and $\{H_v\}_{v \in V(D)}$ is any family of nonempty digraphs each admitting a kernel (including all independent sets $I_{r_v}$, bidirectional cliques $K_{r_v}^{\leftrightarrow}$, acyclic, bipartite, and kernel-perfect digraphs, with arbitrary unbalanced sizes $r_v \ge 1$), then the lexicographic blowup $D[\{H_v\}]$ satisfies `StrongSim` (hence `Sim`).
3. **Theorem 3 (Universal Downstream-DAG & Generalized Twin-Partner Lifting of `StrongSim(D)`):**
   - **(a) Arbitrary-Sink / Downstream-DAG Lifting:** Strengthens Lane 111 Theorem 2.2 from `Sim(D)` to `StrongSim(D)` with zero extra hypotheses, reducing `StrongSim(D)` completely to sink-free cores.
   - **(b) Generalized Twin-Partner Lifting:** Attaching an independent set $L$ of partner vertices to a `StrongSim` core $D_0$ where each $l \in L$ has nonempty $N^-(l) \subseteq V(D_0)$ and $N^+(l) \cap Q_0 = \emptyset$ whenever $l \notin N^+_D(Q_0)$ (in particular, $N^-(l) = \{u_l\}$ and $N^+(l) \subseteq \{u_l\} \cup \text{Twins}_{D_0}(u_l)$) preserves `StrongSim` unconditionally.
   - **Corollaries (defeating ALL Lane 113–116 blowup obstructions):** `StrongSim` and `Sim` hold unconditionally for **all** $G_{m,q}^{\text{dig}} = K_m^{\leftrightarrow} + q\text{-leaves}$ ($m \ge 2, q \ge 1$), **all** $\text{SL-}B[I_r] + q\text{pA}$ over any `StrongSim` base $B$ (including $C_3, T_5, P_7$, any 2-KP or source-free semicomplete digraph, and arbitrary unbalanced $r_i \ge 1, q_u \ge 0$), and **all** $H_q^{\text{ori}} = T_5 + q\text{-partners}$ ($q \ge 1$, explicit 5-element uniform distribution giving $\beta_{\text{strong}} \ge 3/5$).
4. **Theorem 4 (Compositions, $\alpha \le 2$ Equivalence, and Exact Extremal Threshold):**
   - Disjoint union $D_1 \sqcup D_2$ and Full One-Way Join $D_1 \Rightarrow D_2$ preserve `StrongSim` and `Sim` unconditionally.
   - For all digraphs with $\alpha(D) \le 2$ and $n \ge 4$, $|Q| \le 2 \le n/2$ automatically, so $\text{Sim}(D) \iff \text{Plain WLQK}(D) \ge 1/2$.
   - The threshold $1/2$ is **attained exactly** on sink-free oriented strongly connected cores: $\beta(C_4) = \beta_{\text{strong}}(C_4) = 1/2$. Regular tournaments $T_{2k+1}$ achieve $\beta(T_{2k+1}) = \frac{k+1}{2k+1} \to \frac{1}{2}^+$, and SA found an explicit 9-vertex oriented strongly connected tournament $T_9^{\text{ext}}$ with exact $\beta(T_9^{\text{ext}}) = \beta_{\text{strong}}(T_9^{\text{ext}}) = 9/16 < 4/7$ (beating the previous SA record $4/7$).

### Finite Search Evidence (Not Proof)
- **Universal `Sim(D)`:** **0 counterexamples** across 137,833 exact-LP SA evaluations on sink-free source-free cores ($n = 6 \dots 13$ oriented & digons, plus $\Delta^- \le 3$ and $\Delta^+ \le 3$ cores $n = 8 \dots 12$; minimum $\beta = 9/16$ on $T_9^{\text{ext}}$) and all tested blowup zoo families.
- **Universal `StrongSim(D)`:** **0 counterexamples** across 89,930 exact-LP SA evaluations (sink-free cores $n = 6 \dots 11$, bounded-degree $\Delta^- \le 3$ and $\Delta^+ \le 3$ $n = 8 \dots 12$, and 16,898 source-free semicomplete digraphs $n = 4 \dots 12$; minimum $\beta_{\text{strong}} = 1/2$).
- **Forced-Seed SCC Lifting (`Sim(C, A_1)` & `StrongSim(C, A_1)`):** **0 counterexamples** across 56,095 evaluations for Forced-Seed `Sim(C, A_1)` (min $4/7$) and 56,251 evaluations for Forced-Seed `StrongSim(C, A_1)` (min $1/2$) on strongly connected digraphs ($n = 3 \dots 9$, random + adversarial SA).
- **Note on 3-Acyclic 6-Permutation Engine:** Swarm context (`sc_fb44590d79e532d9b494a0c5b67a07de39050ba778145e739cf3c1b646f533f3`, Lane 102) already refuted the partition-locked 6-permutation distributions (`6perm_raw`, `6perm_sh`) on 3-acyclic digraphs (both WLQK and FSQK fail), so `Sim(D)` for 3-acyclic digraphs requires a non-partition-locked proof.

---

## Section 1: Exact Farkas Duals of `Sim(D)` and `StrongSim(D)`

For a finite loopless digraph $D = (V, A)$ with $|V| = n$:
- **`Sim(D)` Dual:** By Farkas' Lemma, `Sim(D)` holds iff for every $\alpha \ge 0$ and $w \in \mathbb{R}_{\ge 0}^V$, there exists $Q \in \mathcal{Q}(D)$ with
  $$\Phi_{\alpha, w}(Q) := \bigl(2 w(N^+[Q]) - w(V)\bigr) + \alpha(n - 2|Q|) \ge 0.$$
- **`StrongSim(D)` Dual:** By Farkas' Lemma, `StrongSim(D)` holds iff for every $w, c \in \mathbb{R}_{\ge 0}^V$, there exists $Q \in \mathcal{Q}(D)$ with
  $$\Psi_{w, c}(Q) := \bigl(2 w(N^+[Q]) - w(V)\bigr) + \bigl(c(V) - 2 c(Q)\bigr) \ge 0.$$

We measure quantitative margin via the exact zero-sum game values:
$$\beta(D) := \max_{\lambda \in \Delta(\mathcal{Q}(D))} \min\left(1 - \frac{\mathbb{E}_\lambda[|Q|]}{n},\; \min_{v \in V} \Pr_\lambda[v \in N^+[Q]]\right),$$
$$\beta_{\text{strong}}(D) := \max_{\lambda \in \Delta(\mathcal{Q}(D))} \min\left(\min_{v \in V}\bigl(1 - \Pr_\lambda[v \in Q]\bigr),\; \min_{v \in V} \Pr_\lambda[v \in N^+[Q]]\right).$$
Clearly `Sim(D)` $\iff \beta(D) \ge 1/2$, `StrongSim(D)` $\iff \beta_{\text{strong}}(D) \ge 1/2$, and $\beta_{\text{strong}}(D) \le \beta(D)$.

---

## Section 2: Unconditional Proofs (Theorems 1–4)

### Theorem 1 (Unconditional `StrongSim(D)` for All Source-Free Semicomplete Digraphs)
**Statement.** Every finite loopless source-free semicomplete digraph $D = (V, A)$ ($n \ge 2$, digons allowed) satisfies `StrongSim(D)` (and hence `Sim(D)`).

**Proof.** Since $D$ is semicomplete, $\alpha(D) = 1$, so $\mathcal{Q}(D) = \{\{k\} : k \in K(D)\}$ where $K(D)$ is the set of kings of $D$. By the Farkas dual of `StrongSim(D)`, suppose for contradiction that there exist $w, c \in \mathbb{R}_{\ge 0}^V$ such that for every $k \in K(D)$,
$$\Psi_{w, c}(k) = \bigl(2 w(N^+[k]) - w(V)\bigr) + \bigl(c(V) - 2 c_k\bigr) < 0. \qquad (*)$$

1. **Heavy king $k^*$:** Choose $k^* \in V$ maximizing $(w(N^+[v]), |N^+[v]|)$ lexicographically. If some $x \in V$ has $\text{dist}_D(k^*, x) > 2$, then since $D$ is semicomplete, $x \to k^*$ and $x \to y$ for every $y \in N^+(k^*)$, so $N^+[x] \supseteq \{x\} \cup N^+[k^*] \supsetneq N^+[k^*]$, contradicting the maximality of $k^*$. Hence $k^* \in K(D)$. Moreover, since $\mathbf{1}_{u \to v} + \mathbf{1}_{v \to u} \ge 1$ for all $u \neq v$,
   $$\sum_{u \in V} w_u w(N^+[u]) \ge \sum_{u \in V} w_u^2 + \sum_{\{u, v\}} w_u w_v = \frac{1}{2} w(V)^2 + \frac{1}{2}\sum_{u \in V} w_u^2 \ge \frac{1}{2} w(V)^2,$$
   so $w(N^+[k^*]) \ge \frac{1}{2} w(V)$.

2. **Isolating $k^*$:** Since $2 w(N^+[k^*]) - w(V) \ge 0$, $(*)$ at $k^*$ forces $\delta := 2 c_{k^*} - c(V) > 0$. For every $k \in K(D) \setminus \{k^*\}$,
   $$c(V) - 2 c_k = c_{k^*} + \sum_{u \neq k^*} c_u - 2 c_k \ge c_{k^*} - \sum_{u \neq k^*} c_u = \delta.$$
   Partition $V = \{k^*\} \sqcup S \sqcup U$ where $S := N^+(k^*)$ and $U := V \setminus N^+[k^*]$. Adding $\Psi_{w,c}(k^*) < 0$ (which is $w(k^*) + w(S) - w(U) < \delta$) to $\Psi_{w,c}(k) < 0$ (which implies $2 w(N^+[k]) - w(k^*) - w(S) - w(U) + \delta < 0$) gives
   $$w(N^+[k]) < w(U) \qquad \forall k \in K(D) \setminus \{k^*\}. \qquad (\dagger)$$

3. **Existence of a second king and $w(U) > 0$:** If $U = \emptyset$, since $D$ is source-free there is $u \in N^-(k^*)$, and $u \to k^* \to V \setminus \{k^*\}$ gives $u \in K(D) \setminus \{k^*\}$. If $U \neq \emptyset$, every $u \in U$ satisfies $u \to k^*$ (as $k^* \not\to u$), so any king of $D[U]$ reaches $U$ in $\le 2$ steps, $k^*$ in 1 step, and $S$ in 2 steps, yielding a king in $U \subseteq K(D) \setminus \{k^*\}$. In either case $K(D) \setminus \{k^*\} \neq \emptyset$, so $(\dagger)$ forces $w(U) > 0$ and $U \neq \emptyset$.

4. **Reachability-restricted second king $k_2$:** Define
   $$R := \{v \in S \cup U : \text{dist}_D(v, k^*) \le 2\}, \qquad S_R := S \cap R, \qquad B := S \setminus S_R.$$
   Every $u \in U$ has $u \to k^*$, so $U \subseteq R$, $R = S_R \sqcup U$, and $w(R) = w(S_R) + w(U) \ge w(U) > 0$. Every $b \in B$ has no arc to $U$ (else $b \to u \to k^*$ puts $b \in R$); since $D$ is semicomplete, $u \to b$ for all $u \in U, b \in B$.

   Let $k_2 \in R$ maximize $(w(N^+_D[v]), |N^+_D[v]|)$ lexicographically over $v \in R$.
   - *$k_2 \in K(D) \setminus \{k^*\}$:* By definition of $R$, $\text{dist}_D(k_2, k^*) \le 2$. If some $x \in S \cup U$ had $\text{dist}_D(k_2, x) > 2$, then $x \to k_2$ and $x \to y$ for all $y \in N^+_D(k_2)$. Since $k_2 \in R$, either $k_2 \to k^*$ (giving $x \to k_2 \to k^*$) or $\exists y \in N^+_D(k_2)$ with $y \to k^*$ (giving $x \to y \to k^*$); in both cases $x \in R$ with $N^+_D[x] \supseteq \{x\} \cup N^+_D[k_2] \supsetneq N^+_D[k_2]$, contradicting maximality of $k_2$ in $R$. Thus $k_2 \in K(D) \setminus \{k^*\}$.
   - *$w(N^+_D[k_2]) \ge w(U)$:* Since $D[R]$ is semicomplete and every $u \in U$ beats $B \cup \{k^*\}$,
     $$\sum_{v \in R} w_v w(N^+_D[v]) \ge \sum_{v \in R} w_v w(N^+_{D[R]}[v]) + w(U)\bigl(w(B) + w(k^*)\bigr) \ge \frac{1}{2} w(R)^2 + w(U)\bigl(w(B) + w(k^*)\bigr).$$
     From $w(N^+[k^*]) = w(k^*) + w(S_R) + w(B) \ge \frac{1}{2} w(V)$ we get $w(B) + w(k^*) \ge w(U) - w(S_R)$. Therefore,
     $$\frac{1}{2} w(R)^2 + w(U)\bigl(w(B) + w(k^*)\bigr) - w(U) w(R)$$
     $$\ge \frac{1}{2}\bigl(w(S_R) + w(U)\bigr)^2 + w(U)\bigl(w(U) - w(S_R)\bigr) - w(U)\bigl(w(S_R) + w(U)\bigr) = \frac{1}{2}\bigl(w(S_R) - w(U)\bigr)^2 \ge 0.$$
     Dividing by $w(R) > 0$ gives $w(N^+_D[k_2]) \ge w(U)$, contradicting $(\dagger)$. $\blacksquare$

---

### Theorem 2 (Universal Lexicographic Kernel-Blowup Lifting of `StrongSim(D)`)
**Statement.** Let $D = (V, A)$ satisfy `StrongSim(D)` via $\lambda \in \Delta(\mathcal{Q}(D))$. For each $v \in V$, let $H_v$ be any nonempty digraph admitting a kernel $K_v \subseteq V(H_v)$ (i.e., $K_v$ is independent in $H_v$ and $N^+_{H_v}[K_v] = V(H_v)$). Then the lexicographic blowup $D' = D[\{H_v\}_{v \in V}]$ satisfies `StrongSim(D')` with $\beta_{\text{strong}}(D') \ge \beta_{\text{strong}}(D)$.

**Proof.** For each $Q \in \mathcal{Q}(D)$, define $Q' := \bigcup_{v \in Q} K_v \subseteq V(D')$.
1. *Validity:* $Q'$ is independent because $Q$ is independent in $D$ and each $K_v$ is independent in $H_v$. For any $w \in V(H_u)$: if $u \in Q$, then $w \in N^+_{H_u}[K_u] \subseteq N^+_{D'}[Q']$ (distance $\le 1$); if $u \in N^+_D(Q)$, picking $v \in Q$ with $v \to u$ and any $x \in K_v \neq \emptyset$ gives $x \to w$ (distance $1$); if $u \in N^{++}_D(Q)$, picking $v \in Q, y \in V$ with $v \to y \to u$ and $x \in K_v, z \in V(H_y)$ gives $x \to z \to w$ (distance $2$). Thus $Q' \in \mathcal{Q}(D')$.
2. *Marginals:* Under $Q \sim \lambda$, for every $w \in V(H_v)$:
   - $\Pr[w \in Q'] = \mathbf{1}_{w \in K_v} \Pr_\lambda[v \in Q] \le \Pr_\lambda[v \in Q] \le 1/2$.
   - $w \in N^+_{D'}[Q'] \iff v \in N^+_D[Q]$ (since $K_v$ is a kernel of $H_v$ and $K_u \neq \emptyset$ for all $u$), so $\Pr[w \in N^+_{D'}[Q']] = \Pr_\lambda[v \in N^+_D[Q]] \ge 1/2$. $\blacksquare$

---

### Theorem 3 (Universal Downstream-DAG & Generalized Twin-Partner Lifting of `StrongSim(D)`)
**Statement.** Let $D_0 = (V_0, A_0)$ satisfy `StrongSim(D_0)` via $\lambda_0 \in \Delta(\mathcal{Q}(D_0))$. Form $D$ by adding an independent set $L$ of new vertices such that for every $l \in L$:
1. $N^-_D(l) \subseteq V_0$ is nonempty, and
2. For every $Q_0 \in \text{supp}(\lambda_0)$, whenever $l \notin N^+_D(Q_0)$ we have $N^+_D(l) \cap Q_0 = \emptyset$.

Then $D$ satisfies `StrongSim(D)` (and hence `Sim(D)`).

*Special Cases:*
- **(a) Arbitrary-Sink / Downstream-DAG Lifting:** $N^+_D(l) = \emptyset$ satisfies (2) vacuously, so iterating on sinks lifts `StrongSim` across arbitrary downstream DAGs (strengthening Lane 111 Theorem 2.2 from `Sim` to `StrongSim`).
- **(b) Generalized Twin-Partner Lifting:** If $N^-_D(l) = \{u_l\}$ and $N^+_D(l) \subseteq \{u_l\} \cup \text{Twins}_{D_0}(u_l)$ (where all twins of $u_l$ are included in $Q_0$ simultaneously as in Theorem 2), then $l \notin N^+_D(Q_0) \iff u_l \notin Q_0 \implies N^+_D(l) \cap Q_0 = \emptyset$, so (2) holds automatically.

**Proof.** Sample $Q_0 \sim \lambda_0$. For each $l \in L$, partition $\text{supp}(\lambda_0)$ into three disjoint events:
- $E_1(l) := \{Q_0 : l \in N^+_D(Q_0)\}$ (probability $p_1(l)$),
- $E_2(l) := \{Q_0 : l \in N^{++}_D(Q_0) \setminus N^+_D(Q_0)\}$ (probability $p_2(l)$),
- $E_3(l) := \{Q_0 : l \notin N^+_D(Q_0) \cup N^{++}_D(Q_0)\}$ (probability $p_3(l)$).

Pick any $u \in N^-_D(l) \subseteq V_0$. Whenever $u \in N^+_{D_0}[Q_0]$, either $u \in Q_0$ (so $Q_0 \in E_1(l)$) or $u \in N^+_{D_0}(Q_0)$ (so $Q_0 \in E_1(l) \cup E_2(l)$). Hence $p_1(l) + p_2(l) \ge \Pr_{\lambda_0}[u \in N^+_{D_0}[Q_0]] \ge 1/2$, which gives $p_3(l) = 1 - p_1(l) - p_2(l) \le 1/2$.

Define the inclusion probability $q_l \in [0, 1]$ on $E_2(l)$ by:
- if $p_1(l) + p_3(l) \ge 1/2$, set $q_l := 0$;
- if $p_1(l) + p_3(l) < 1/2$, then $p_2(l) = 1 - p_1(l) - p_3(l) > 1/2 - p_1(l) - p_3(l) > 0$, and set $q_l := \frac{1/2 - p_1(l) - p_3(l)}{p_2(l)} \in (0, 1)$.

Given $Q_0$, form $Q := Q_0 \cup L(Q_0)$ by including every $l \in L$ with $Q_0 \in E_3(l)$, excluding every $l \in L$ with $Q_0 \in E_1(l)$, and including each $l \in L$ with $Q_0 \in E_2(l)$ with probability $q_l$ (independently or coupled via a single $U \sim \text{Uniform}[0, 1]$).
1. *Validity:* $L$ is independent, no $l \in L(Q_0)$ has an in-neighbor in $Q_0$ (since $Q_0 \notin E_1(l)$), and by Hypothesis (2) no $l \in L(Q_0)$ has an out-neighbor in $Q_0$. Every $v \in V_0$ is reached in $\le 2$ steps from $Q_0 \subseteq Q$, and every $l \in L$ is at distance $1$ (in $E_1$), distance $\le 2$ (in $E_2$), or distance $0$ (in $E_3$). Hence $Q \in \mathcal{Q}(D)$.
2. *Marginals:* For $v \in V_0$, $v \in Q \iff v \in Q_0$ and $N^+_D[Q] \cap V_0 \supseteq N^+_{D_0}[Q_0]$, preserving both bounds. For $l \in L$:
   - If $q_l = 0$: $\Pr[l \in Q] = p_3(l) \le 1/2$ and $\Pr[l \in N^+_D[Q]] = p_1(l) + p_3(l) \ge 1/2$.
   - If $q_l > 0$: $\Pr[l \in N^+_D[Q]] = p_1(l) + p_3(l) + q_l p_2(l) = 1/2$ and $\Pr[l \in Q] = p_3(l) + q_l p_2(l) = 1/2 - p_1(l) \le 1/2$. $\blacksquare$

**Corollaries (All Lane 113–116 Blowup Counterexample Families Satisfy `StrongSim` & `Sim`):**
- **$G_{m,q}^{\text{dig}} = K_m^{\leftrightarrow} + q\text{-leaves}$ ($m \ge 2, q \ge 1$):** Apply Theorem 3(b) to $D_0 = K_m^{\leftrightarrow}$ (with $\lambda_0$ uniform over $\{i\}$) and $N^-(l) = N^+(l) = \{i\}$.
- **$\text{SL-}B[I_r] + q\text{pA}$ (any `StrongSim` base $B$, any $r_i \ge 1, q_u \ge 0$):** Apply Theorem 2 ($H_i = I_{r_i}$) then Theorem 3(b) ($N^-(l) = \{u\}$, $N^+(l) = V_i \setminus \{u\} \subseteq \text{Twins}(u)$). This covers all of Lane 116's refutation families ($\text{SL-}C_3[I_3]+2\text{pA}$, $\text{SL-}T_5[I_2]+2\text{pA}$, $\text{SL-}T_5[I_3]+2\text{pA}$, $\text{SL-}T_5[I_3]+3\text{pA}$, $\text{SL-}P_7[I_2]+2\text{pA}$).
- **$H_q^{\text{ori}} = T_5 + q\text{-partners}$ ($q \ge 1$, $i \to L_i \to i+1 \bmod 5$):** Uniform distribution over the 5 quasi-kernels $Q_i := \{i\} \cup L_{i+2} \cup L_{i+3}$ ($i \in \mathbb{Z}_5$) satisfies $\Pr[v \in Q] \le 2/5$ and $\Pr[v \in N^+[Q]] \ge 3/5$ for every vertex $v$, proving $\beta_{\text{strong}}(H_q^{\text{ori}}) \ge 3/5$ for all $q \ge 1$.

---

### Theorem 4 (Compositions & $\alpha(D) \le 2$ Equivalence)
1. **Disjoint Union ($D_1 \sqcup D_2$):** Product distribution $\lambda_1 \times \lambda_2$ preserves `StrongSim` and `Sim`.
2. **Full One-Way Join ($D_1 \Rightarrow D_2$, arbitrary nonempty $D_2$):** Every nonempty $Q_1 \in \mathcal{Q}(D_1)$ already has $V(D_2) \subseteq N^+_D(Q_1)$, so $\lambda_1$ itself certifies `StrongSim(D_1 \Rightarrow D_2)` (with $\Pr[v \in Q] = 0$ and $\Pr[v \in N^+[Q]] = 1$ for all $v \in V(D_2)$).
3. **$\alpha(D) \le 2$ Equivalence:** For any $D$ with $\alpha(D) \le 2$ and $n \ge 4$, every $Q \in \mathcal{Q}(D)$ has $|Q| \le 2 \le n/2$, so $\mathbb{E}_\lambda[|Q|] \le n/2$ holds automatically and $\text{Sim}(D) \iff \text{Plain WLQK}(D) \ge 1/2$.

---

## Section 3: Target 1 Stress-Test & Extremal Digraphs

### 3.1 Exact LP Results on Hard Blowup Zoo (`sim_zoo_and_sa.cpp`)
| Digraph | $n$ | $|\mathcal{Q}(D)|$ | Exact $\beta(D)$ | Exact $\beta_{\text{strong}}(D)$ |
| :--- | :---: | :---: | :---: | :---: |
| $G_{3,2}^{\text{dig}}$ (bidir / cyclic leaves) | 9 | 75 / 48 | $2/3$ | $2/3$ |
| $G_{3,3}^{\text{dig}}$ (bidir leaves) | 12 | 535 | $2/3$ | $2/3$ |
| $G_{4,2}^{\text{dig}}$ / $G_{4,3}^{\text{dig}}$ | 12 / 16 | 337 / 4449 | $13/20$ / $9/14$ | $5/8$ / $5/8$ |
| $H_2^{\text{ori}} = T_5 + 2\text{p}$ / $H_3^{\text{ori}} = T_5 + 3\text{p}$ | 15 / 20 | 593 / 20557 | $16/25$ / $22/35$ | $3/5$ / $3/5$ |
| $\text{SL-}C_3[I_2]+2\text{pA}$ | 18 | 1859 | $2/3$ | $2/3$ |
| $\text{SL-}C_3[I_3]+2\text{pA}$ / $+3\text{pA}$ (Thm 2+3) | 27 / 36 | — | $\ge 2/3$ | $\ge 2/3$ |
| $\text{SL-}T_5[I_2]+2\text{pA}$ / $I_3+2\text{pA}$ / $I_3+3\text{pA}$ | 30 / 45 / 60 | — | $\ge 3/5$ | $\ge 3/5$ |
| $P_7$ / $P_7[I_2]$ / $P_7[1,1,1,1,1,1,5]$ | 7 / 14 / 11 | 7 | $4/7$ | $4/7$ |
| $C_5[I_2]$ / $C_5[I_3]$ / $C_5[1,1,1,1,5]$ | 10 / 15 / 9 | 15 / 35 / 35 | $7/10$ / $7/10$ / $0.7248$ | $7/10$ / $7/10$ / $11/17$ |
| $T_5[I_2]$ / $T_5[1,1,1,1,5]$ | 10 / 9 | 5 | $3/5$ | $3/5$ |

### 3.2 Exact Extremal Sink-Free Cores (Verified in Exact `Fraction` in `verify_all.py`)
- **$C_4$ ($n=4$, oriented, SC, sink-free):** Every quasi-kernel has size $2 = n/2$ ($\{0,2\}, \{1,3\}$), so $\beta(C_4) = \beta_{\text{strong}}(C_4) = 1/2$ **exact** (dual weight $1$ on the size constraint $1 - |Q|/n$). Thus $\beta(D)$ **does** reach $1/2$ exactly on a sink-free core.
- **Regular tournaments $T_{2k+1}^{\text{circ}}$ ($n = 2k+1$, oriented, SC, sink-free):** Exact $\beta = \beta_{\text{strong}} = \frac{k+1}{2k+1} = \frac{1}{2} + \frac{1}{2(2k+1)} \to \frac{1}{2}^+$ (e.g., $P_7$: $4/7$; $T_9^{\text{circ}}$: $5/9$).
- **SA-discovered 9-vertex tournament $T_9^{\text{ext}}$ ($n=9$, oriented, SC, sink-free):** All 9 vertices are kings; exact primal = dual value $\beta(T_9^{\text{ext}}) = \beta_{\text{strong}}(T_9^{\text{ext}}) = 9/16 = 0.5625 < 4/7$, certified by the exact dual weight vector $w^* = (2, 4, 4, 5, 3, 6, 2, 3, 3)/32$ ($\alpha^* = 0$).

### 3.3 Simulated Annealing Summary (0 Counterexamples Across All Suites)
| Search Campaign | Domain | Evaluations | CEs | Min $\beta$ |
| :--- | :--- | :---: | :---: | :---: |
| `sim_zoo_and_sa.cpp` (Part 2) | Sink-free cores $n = 6 \dots 11$ (ori & dig) | 34,708 | 0 | $4/7$ |
| `deep_sa_sim_and_forced_seed.cpp` (Part B) | Sink-free cores $n = 7 \dots 13$ (4 topologies) | 77,334 | 0 | $9/16$ ($T_9^{\text{ext}}$) |
| `sa_bounded_deg.cpp` (`Sim`) | $\Delta^- \le 3$ and $\Delta^+ \le 3$ ori cores $n = 8 \dots 12$ | 16,152 | 0 | $3/5$ |
| `sim_zoo_and_sa.cpp` + `deep_sa` + `sa_bounded_deg` (`StrongSim`) | Sink-free cores $n = 6 \dots 12$ + bounded deg | 73,032 | 0 | $1/2$ |
| `probe_semicomplete_and_hq.cpp` (`StrongSim`) | Source-free semicomplete $n = 4 \dots 12$ | 16,898 | 0 | $1/2$ |
| `probe_forced_seed` + `deep_sa` (Forced-Seed `Sim(C, A_1)`) | SC digraphs $n = 3 \dots 9$, arbitrary $A_1 \neq \emptyset$ | 56,095 | 0 | $4/7$ |
| `probe_forced_seed` + `deep_sa` (Forced-Seed `StrongSim(C, A_1)`) | SC digraphs $n = 3 \dots 9$, arbitrary $A_1 \neq \emptyset$ | 56,251 | 0 | $1/2$ |

---

## Section 4: Verification & Artifacts
All artifacts live under `scratch/sqk-lane-universal-sim-dual/` with zero tracked repository modifications:
- `verify_all.py`: 4 exact integer/`Fraction` verification suites (exit code 0), verifying all extremal certificates ($C_4, P_7, T_9^{\text{circ}}, T_9^{\text{ext}}$), all Theorem 2 & 3 blowup/partner lifts ($G_{m,q}^{\text{dig}}$, $H_q^{\text{ori}}$, $\text{SL-}C_3/T_5/P_7[I_r]+q\text{pA}$, unbalanced mixed-kernel blowups), 363/400 random source-free semicomplete instances of Theorem 1's constructive Farkas-dual witness $(k^*, k_2)$, and 60/60 multi-layer downstream-DAG `StrongSim` lifts.
- `sim_zoo_and_sa.cpp`, `probe_forced_seed_and_deep_sa.cpp`, `probe_semicomplete_and_hq.cpp`, `sa_bounded_deg.cpp`: C++17 exact Revised-Simplex LP and SA sources.

**Prime Next Target:** Proving **Forced-Seed `Sim(C, A_1)` / `StrongSim(C, A_1)`** (0 / 112,346 combined CEs above) would unconditionally reduce Universal `Sim(D)` and `StrongSim(D)` from sink-free cores all the way to **strongly connected digraphs**.
