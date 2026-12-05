# SQK Lane 247: Independent Audit of Lane 245, Universal Two-KP Strong-$P$ / Fractional Strong-$P$ Lifts, and Blocked-Vertex $W$-Repair

**Scope & Isolation.** All work in this report is self-contained inside `scratch/sqk-lane-audit-l245-and-twokp-fracsp-lift/` (zero tracked repository or Lean files modified). Every theorem is proved from first principles with all edge cases (digons, sinks, disconnected/non-SC digraphs, empty cross-cuts) explicitly verified, and every constructive lift, exact probability bound, and witness is verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (6/6 gates passing, exit 0).

---

## 1. Executive Summary & Verdicts

| Target | Result / Claim | Verdict | Verification Gate |
|---|---|---|---|
| **T1.1** | Lane 245 **Theorem 5.1** (Acyclic+KP Sink-Part Strong-$P$ Lift via $G_6^*$ + Condensation Closure) | **AIRTIGHT (PASS)** | Gate 1: 120/120 adversarial multi-SCC digraphs |
| **T1.2** | Lane 245 **Theorem 5.2 & Cor 5.2.1** (Fractional Strong-$P$ Lift across Acyclic+KP Sink-Parts) | **AIRTIGHT (PASS)** | Gate 2: 100/100 exact `Fraction` lifts (max $\mathbb{E}[\lvert Q\rvert]/n = 1/2$, min cov $= 1/2$) |
| **T1.3** | Lane 245 **Theorem 6.1** (Universal Disjoint-$M$ $W$-Repair) | **AIRTIGHT (PASS)** | Gate 3: 9v, 27v, $P_7$, 39v ($\lvert Q_i\rvert+\lvert M_i\rvert = 7$), & 150/150 SF-$W$ $k=3$ |
| **T2.1** | **NEW Theorem 5.1+** (Two-KP Sink-Part Strong-$P$ Lift via $G_6^*$ + Two-KP Condensation Strong-$P$ Closure) | **PROVED (AIRTIGHT)** | Gate 4: 120/120 (odd-free+odd-free, sym+sym $\vec{\chi}\in\{3,4,5\}$, multi-SCC) |
| **T2.2** | **NEW Theorem 5.2+ & Cor 5.2.1+** (Universal Fractional Strong-$P$ Lift across Arbitrary Two-KP Sink-Parts + Condensation Closure; closes $D_{14}^{\text{sink}}$) | **PROVED (AIRTIGHT)** | Gate 5: $D_{14}^{\text{sink}}$ ($\mathbb{E}[\lvert Q\rvert]=4\le 7$, min cov $=4/7$) + 120/120 exact `Fraction` Two-KP lifts |
| **T3** | **NEW Theorem 6.2** (One-Shot Blocked-Vertex Deletion + Universal $Y_i$-Bridge Invariants & 1-Step $Y_i$-Bridge Repair) | **PROVED (AIRTIGHT)** | Gate 6: 6v min both-blocked escaper, 7v min drop-fail witness, & 200/200 stressed SF-$W$ $k=3$ |

**Key Structural Advances:**
1. **Self-Contained 8-Line No-$U\to T\to U$ Proof without Acyclicity (Theorem 2.1)** + **4-Line $G_6^*$ Freezing Lemma**: Upgrading $G_6^*$ lifting from Acyclic+KP to **arbitrary Two-Kernel-Perfect (Two-KP)** sink-parts requires zero acyclicity assumptions and holds for arbitrary digons, sinks, odd-cycle-free+odd-cycle-free parts, and symmetric+symmetric sink-parts of arbitrarily large dichromatic number $\vec{\chi}(S)$.
2. **Universal Fractional Strong-$P$ Condensation Closure (Theorem 5.2+ & Corollary 5.2.1+)**: If every source SCC of a finite loopless source-free digraph $D$ satisfies Fractional Strong-$P$ and every non-source SCC is Two-KP (including 2-dicolorable, $\Delta^+\le 2$, $\Delta^-\le 2$, directed-1-degenerate, odd-cycle-free+odd-cycle-free, symmetric+symmetric, and singleton sinks), then $D$ satisfies **Fractional Strong-$P$** (and hence **SQK**). In particular, Lane 246's $D_{14}^{\text{sink}}$ ($P_7$ plus 7 pendant sinks, which refutes $D_2$) satisfies Fractional Strong-$P$ directly with $\mathbb{E}[\lvert Q\rvert] = 4 \le 7$ and $\min_v \Pr[v \in N^+_D[Q]] = 4/7 \ge 1/2$.
3. **Exact Anatomy of $M_i \to Q_W^{(i)}$ Blocking in $W$-Repair (Theorem 6.2)**: Deleting the blocked vertices $B_i = Q_W^{(i)} \cap N^+_D(K_{M_i})$ always yields an independent set $\widehat{Q}_i = (Q_W^{(i)} \setminus B_i) \cup K_{M_i}$, and the residual uncovered set $R_i = V \setminus N^{+2}_D[\widehat{Q}_i]$ is universally 1-dominated by the bridge set $Y_i = \{y \in N^+_D(B_i) : N^+_D(y) \cap R_i \ne \emptyset\}$, which has **zero arcs to or from $K_{M_i}$** and **zero arcs from $Q_W^{(i)} \setminus B_i$**. We extract the minimal 6-vertex both-blocked escaper and the minimal 7-vertex deletion-failure witness (closed by 1-step $Y_i$-Bridge Repair).

---

## 2. Preliminaries & Definitions

All digraphs $D = (V, A)$ are finite and loopless; $D$ is **source-free (SF)** if $N^-_D(v) \ne \emptyset$ for every $v \in V$. For $S \subseteq V$, $N^+_D[S] = S \cup \bigcup_{u \in S} N^+_D(u)$ and $N^{+2}_D[S] = N^+_D[N^+_D[S]]$.

- An **out-kernel** of $D[W]$ is an independent set $K \subseteq W$ with $N^+_{D[W]}[K] = W$. A digraph $D[W]$ is **out-kernel-perfect (OKP)** if every induced subdigraph $D[W']$ ($W' \subseteq W$) has an out-kernel. A digraph $D$ is **Two-Kernel-Perfect (Two-KP)** if $V(D) = U \sqcup T$ with both $D[U]$ and $D[T]$ OKP.
- A **quasi-kernel (QK)** of $D$ is an independent set $Q \subseteq V$ with $N^{+2}_D[Q] = V$. The **Small Quasi-kernel Conjecture (SQK)** asserts that every finite loopless SF digraph has a QK $Q$ with $2\lvert Q\rvert \le \lvert V\rvert$.
- A **Strong-$P$ pair** of $D$ is a pair of disjoint QKs $(Q_1, Q_2)$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V$. Since $Q_1 \cap Q_2 = \emptyset$, $\min(\lvert Q_1\rvert, \lvert Q_2\rvert) \le \lfloor \lvert V\rvert/2\rfloor$, so Strong-$P \implies \text{SQK}$.
- A digraph $D$ satisfies **Fractional Strong-$P$** if there exists a probability distribution $\mu$ over QKs of $D$ such that $\mathbb{E}_{Q\sim\mu}[\lvert Q\rvert] \le \lvert V\rvert/2$ and $\Pr_{Q\sim\mu}[v \in N^+_D[Q]] \ge 1/2$ for every $v \in V$. (A Strong-$P$ pair gives Fractional Strong-$P$ via the uniform $(1/2, 1/2)$ distribution; Fractional Strong-$P \implies \text{SQK}$ by averaging.)
- A partition $V(D) = H \sqcup S$ has **sink-part $S$** (equivalently **source-part $H$**) if there are no arcs from $S$ to $H$.

### Lemma 2.0 (OKP Source-Attachment Closure)
Let $D[A]$ and $D[B]$ be OKP with $A \cap B = \emptyset$ and **no arcs from $A$ to $B$**. Then $D[A \cup B]$ is OKP.

*Proof.* Let $W \subseteq A \cup B$, $W_B = W \cap B$, $W_A = W \cap A$. Since $D[B]$ is OKP, $D[W_B]$ has an out-kernel $K_B$. Since $D[A]$ is OKP, $D[W_A \setminus N^+_D(K_B)]$ has an out-kernel $K_A$. Then $K = K_B \cup K_A$ is independent (no arcs $K_B \to K_A$ by construction; no arcs $K_A \to K_B$ because there are no arcs $A \to B$) and satisfies $N^+_{D[W]}[K] = W$. $\blacksquare$

---

## 3. Target 1: Independent Audit of Lane 245

### 3.1 Audit of Theorem 5.1 (Acyclic+KP Sink-Part Strong-$P$ Lift via $G_6^*$ + Condensation Closure)
**Verdict: AIRTIGHT (PASS).**

The frozen 6-vertex oriented 2-dicolorable gadget $G_6^*$ has vertex set $V(G_6^*) = U^* \sqcup T^*$ with $U^* = \{q_1, d_1, e_1\}$, $T^* = \{q_2, d_2, e_2\}$, internal arcs $\{q_1 \to d_1, q_1 \to e_1\}$ (acyclic, unique out-kernel $\{q_1\}$) and $\{q_2 \to d_2, q_2 \to e_2\}$ (acyclic, unique out-kernel $\{q_2\}$), and cross arcs
$$T^* \to U^*: \; \{d_2 \to q_1, \; e_2 \to d_1, \; d_2 \to e_1\}, \qquad U^* \to T^*: \; \{d_1 \to q_2, \; d_1 \to d_2, \; e_1 \to e_2\}.$$
Notice that $G_6^*$ is oriented (0 digons), every vertex of $U^*$ has an in-neighbor in $T^*$, and every vertex of $T^*$ has an in-neighbor in $U^*$.

Theorem 5.1 is the special case of our **Theorem 5.1+** (Section 4.2 below) where $T_S$ is acyclic and sequential single-vertex $S$-transfer preserves acyclicity of $T_t$. We explicitly audited every edge case:
- **Digons in $U_S$:** Permitted because $U_S$ only needs to be OKP. Note that when sequential single-vertex $S$-transfer is used (to preserve acyclicity of $T_t$ under Lane 241 Thm 4.1), moving a single vertex $u \in U$ with $N^-_D(u) \cap T = \emptyset$ to $T$ creates no directed cycles in $T$ because $u$ has no in-neighbors in $T$.
- **Sinks in $S$:** Permitted; a sink $s \in S$ has $N^+_D(s) = \emptyset$, which affects neither source-freeness of $\widetilde{D}$ nor out-kernel existence.
- **Empty $H \to S$ cross-cut:** Permitted; since $D$ is source-free and no arcs go $S \to H$, $D[S]$ itself must be source-free, so $\widetilde{D} = G_6^* \sqcup D[S]$ is source-free and lifts cleanly.
- **Disconnected / non-SC $H$ or $S$:** Neither connectivity nor strong connectivity is ever used; the Strong-$P$ pair on $H$ only needs to 1-cover every vertex of $H$ that has an out-neighbor in $S$.
- **Condensation Strong-$P$ Closure:** Peeling a topological order of the condensation DAG $C_1, \dots, C_m$ where every source SCC satisfies Strong-$P$ (taking their disjoint union as base $H$) and every non-source SCC $C_j$ is Acyclic+KP iteratively applies Theorem 5.1 to $H \leftarrow H \cup C_j$.

**Gate 1 receipt:** 120/120 PASS across 5 adversarial buckets (`digons_U`: 30, `sinks_S`: 30, `empty_cross`: 20, `non_sc`: 20, `condensation_chi345`: 20).

---

### 3.2 Audit of Theorem 5.2 & Corollary 5.2.1 (Fractional Strong-$P$ Lift Across Acyclic+KP Sink-Parts)
**Verdict: AIRTIGHT (PASS).**

Let $V(D) = H \sqcup S$ with sink-part $S = U_S \sqcup T_S$ ($U_S$ OKP, $T_S$ acyclic), and let $\mu_H$ be a Fractional Strong-$P$ distribution on $D[H]$.

#### Stage 1 (Iterative Source Peeling)
While $S_{\text{rem}}$ has a source $u \in \operatorname{src}(D[S_{\text{rem}}])$, peel $u$ (moving $u$ from $S_{\text{rem}}$ to $H_{\text{cur}}$; note $S_{\text{rem}} \setminus \{u\}$ remains a sink-part relative to $H_{\text{cur}} \cup \{u\}$ because $N^-_D(u) \cap S_{\text{rem}} = \emptyset$!). Partition the support of the current distribution $\mu$ on $H_{\text{cur}}$ into three disjoint events for $u$:
- $A$: $u \in N^+_D(Q)$ (1-covered by $Q$); probability $p_A(u)$.
- $B$: $u \in N^{+2}_D(Q) \setminus N^+_D(Q)$ (2-covered only); probability $p_B(u)$.
- $C$: $u \notin N^{+2}_D(Q)$ (uncovered by $Q$); probability $p_C(u)$.

Clearly $p_A(u) + p_B(u) + p_C(u) = 1$. Since $D$ is source-free and $u \in \operatorname{src}(D[S_{\text{rem}}])$, $u$ has an in-neighbor $h \in H_{\text{cur}}$. By the Fractional Strong-$P$ invariant on $H_{\text{cur}}$, $\Pr[h \in N^+_{D[H_{\text{cur}}]}[Q]] \ge 1/2$. Whenever $h \in N^+_{D[H_{\text{cur}}]}[Q]$, we have $u \in N^{+2}_D(Q)$ (event $A \cup B$), so
$$p_C(u) \le 1 - \Pr[h \in N^+_{D[H_{\text{cur}}]}[Q]] \le \frac{1}{2}.$$
Define the coin-flip probability on event $B$:
$$\alpha_u := \begin{cases} 0 & \text{if } p_A(u) + p_C(u) \ge 1/2, \\ \dfrac{1/2 - p_A(u) - p_C(u)}{p_B(u)} & \text{if } p_A(u) + p_C(u) < 1/2. \end{cases}$$
**Exact boundary verification:**
- If $p_B(u) = 0$, then $p_A(u) + p_C(u) = 1 \ge 1/2$, so the first branch triggers and $\alpha_u = 0$ (zero division is impossible!).
- If $x := p_A(u) + p_C(u) < 1/2$, then $p_B(u) = 1 - x > 1/2$, and
  $$\alpha_u = \frac{1/2 - x}{1 - x} = \frac{1}{2} - \frac{x}{2(1 - x)} \in \left(0, \frac{1}{2}\right] \subseteq [0, 1]!$$
  (In fact, $\alpha_u \in [0, 1/2]$ ALWAYS, strictly stronger than $[0, 1]$!)
- **Update rule:** Add $u$ to $Q$ with probability $0$ on $A$, $\alpha_u$ on $B$, and $1$ on $C$.
  - **Independence:** $u$ has no arcs to $H_{\text{cur}}$ (sink-part), and $u$ is only added on $B \cup C$ where $u \notin N^+_D(Q)$, so $Q \cup \{u\}$ is always independent.
  - **QK property:** Every vertex of $H_{\text{cur}}$ remains 2-covered; $u$ is 1-covered on $A$, 2-covered on $B$, and 0-covered ($u \in Q'$) on $C$.
  - **1-coverage of $u$:** $\Pr[u \in N^+_D[Q']] = p_A(u) + p_C(u) + \alpha_u p_B(u) = \max\left(\frac{1}{2}, p_A(u) + p_C(u)\right) \ge \frac{1}{2}$.
  - **Inclusion probability of $u$:** If $p_A(u) + p_C(u) \ge 1/2$, then $\alpha_u = 0$ and $\Pr[u \in Q'] = p_C(u) \le 1/2$. If $p_A(u) + p_C(u) < 1/2$, then
    $$\Pr[u \in Q'] = p_C(u) + \alpha_u p_B(u) = p_C(u) + \left(\frac{1}{2} - p_A(u) - p_C(u)\right) = \frac{1}{2} - p_A(u) \le \frac{1}{2}.$$

#### Stage 2 (Source-Free Residual $S_{\text{rem}}$ via $G_6^*$ 50/50 Split)
After Stage 1 finishes, $S_{\text{rem}}$ is source-free. Stage 2 is the Acyclic+KP specialization of our **Theorem 5.2+** (Section 4.3 below), giving $\Pr[w \in N^+_D[Q']] \ge 1/2$ and $\Pr[w \in Q'] \le 1/2$ for every $w \in S_{\text{rem}}$, and hence $\mathbb{E}[\lvert Q'\rvert] \le \lvert H\rvert/2 + \lvert S\rvert/2 = \lvert V\rvert/2$.

**Gate 2 receipt:** 100/100 PASS in exact `Fraction` arithmetic (Paley $P_7$ base + digons, sinks, multi-layer sources; max $\mathbb{E}[\lvert Q\rvert]/n = 1/2$, min coverage $= 1/2$).

---

### 3.3 Audit of Theorem 6.1 (Universal Disjoint-$M$ $W$-Repair)
**Verdict: AIRTIGHT (PASS).**

Let $D = (V, A)$ be a finite loopless SF digraph of order $n$, let $W \subseteq V$ be a subset such that every $u \in V \setminus W$ has an in-neighbor in $W$, and suppose $D[W]$ admits a Strong-$P$ pair $(Q_W^{(1)}, Q_W^{(2)})$. For $i \in \{1, 2\}$, define $M_i := V \setminus N^{+2}_D[Q_W^{(i)}]$.
1. $M_i \subseteq V \setminus W$ because $Q_W^{(i)}$ is a QK of $D[W]$.
2. $M_1 \cap M_2 = \emptyset$: every $u \in V \setminus W$ has an in-neighbor $w \in W$; since $N^+_{D[W]}[Q_W^{(1)}] \cup N^+_{D[W]}[Q_W^{(2)}] = W$, we have $w \in N^+_{D[W]}[Q_W^{(i)}]$ for some $i \in \{1, 2\}$, so $u \in N^{+2}_D[Q_W^{(i)}]$ and $u \notin M_i$.
3. Since $Q_W^{(1)}, Q_W^{(2)}, M_1, M_2$ are four pairwise disjoint subsets of $V$,
   $$(\lvert Q_W^{(1)}\rvert + \lvert M_1\rvert) + (\lvert Q_W^{(2)}\rvert + \lvert M_2\rvert) \le n \implies \min_{i \in \{1, 2\}} (\lvert Q_W^{(i)}\rvert + \lvert M_i\rvert) \le \lfloor n/2 \rfloor.$$
4. There are **no arcs $Q_W^{(i)} \to M_i$** by definition of $M_i = V \setminus N^{+2}_D[Q_W^{(i)}]$. Thus if $Q_{M_i}$ is any QK of $D[M_i]$ with no arcs $Q_{M_i} \to Q_W^{(i)}$, then $Q_W^{(i)} \cup Q_{M_i}$ is an independent QK of $D$ of size $\le \lvert Q_W^{(i)}\rvert + \lvert M_i\rvert$.

**Gate 3 receipt:** Verified on 9v, 27v ($C_3[C_3,C_3,C_3]$), $P_7$, 39v ($\lvert Q_1\rvert+\lvert M_1\rvert = 7$, $\lvert Q_2\rvert+\lvert M_2\rvert = 7$), and 150/150 random SF-$W$ $k=3$ instances (150/150 direct).

---

## 4. Target 2 (Major Generalization): Universal Two-KP Strong-$P$ and Fractional Strong-$P$ Lifts

### 4.1 Self-Contained Proof of Theorem 2.1 (No-$U\to T\to U$ & Termination of Two-KP Block-Swap without Acyclicity)

Let $D = (V, A)$ be a finite loopless SF digraph with Two-KP partition $V = U_0 \sqcup T_0$ ($D[U_0]$ and $D[T_0]$ both OKP).

**Initialization (one-shot):** Set $S_{\text{init}} = \{u \in U_0 : N^-_D(u) \cap T_0 = \emptyset\}$, $U_1 = U_0 \setminus S_{\text{init}}$, $T_1 = T_0 \cup S_{\text{init}}$. Since $N^-_D(S_{\text{init}}) \cap T_0 = \emptyset$ and OKP is hereditary, Lemma 2.0 implies $D[T_1]$ is OKP; $D[U_1]$ is OKP; and every $u \in U_1$ has an in-neighbor in $T_0 \subseteq T_1$.

**Iteration (step $t \ge 1$):** Given $V = U_t \sqcup T_t$ with $D[U_t], D[T_t]$ OKP and every $u \in U_t$ having an in-neighbor in $T_t$:
1. Let $X_t = T_t \setminus N^+_D(U_t)$, let $K_2^{(t)}$ be **any** out-kernel of $D[T_t]$, and let $P_t = K_2^{(t)} \cap \operatorname{src}(D[X_t])$.
2. If $P_t = \emptyset$: let $K_X$ be an out-kernel of $D[X_t \setminus K_2^{(t)}]$, let $K_Y$ be an out-kernel of $D[U_t \setminus N^+_D(K_X)]$, and return $(Q_1, Q_2) = (K_X \cup K_Y, K_2^{(t)})$.
   - *Correctness at termination:* $Q_1 \cap Q_2 = \emptyset$ ($K_X \subseteq X_t \setminus K_2^{(t)}$, $K_Y \subseteq U_t$). $Q_1$ is independent (no arcs $K_X \to K_Y$ by construction; no arcs $K_Y \to K_X$ since $K_X \subseteq T_t \setminus N^+_D(U_t)$). $N^+_D[Q_2] \supseteq T_t$ and every $u \in U_t$ has an in-neighbor in $T_t$, so $Q_2$ is a QK. $N^+_D[Q_1] \supseteq U_t$, so $N^+_D[Q_1] \cup N^+_D[Q_2] = V$ and $T_t \setminus X_t \subseteq N^{+2}_D[Q_1]$; $X_t \setminus K_2^{(t)} \subseteq N^+_D[K_X]$; finally, every $x \in X_t \cap K_2^{(t)}$ is not a source of $D[X_t]$ (since $P_t = \emptyset$), so $x$ has an in-neighbor $x' \in X_t \setminus K_2^{(t)} \subseteq N^+_D[Q_1]$, whence $x \in N^{+2}_D[Q_1]$. Thus $(Q_1, Q_2)$ is a Strong-$P$ pair.
3. If $P_t \ne \emptyset$: set $U_t' = U_t \cup P_t$, $T_t' = T_t \setminus P_t$, $S_t = \{u \in U_t' : N^-_D(u) \cap T_t' = \emptyset\}$, $U_{t+1} = U_t' \setminus S_t$, $T_{t+1} = T_t' \cup S_t$.
   - *OKP preservation:* $P_t \subseteq K_2^{(t)}$ is independent (hence OKP) with no arcs $U_t \to P_t$ (since $P_t \subseteq X_t$), so $D[U_t']$ is OKP by Lemma 2.0. $D[T_t']$ and $D[S_t]$ are OKP by heredity, and $N^-_D(S_t) \cap T_t' = \emptyset$, so $D[T_{t+1}]$ is OKP by Lemma 2.0.
   - *$S_t \cap P_t = \emptyset$:* Every $p \in P_t \subseteq X_t \cap \operatorname{src}(D[X_t])$ has no in-neighbor in $U_t \cup X_t$; since $D$ is SF, $p$ has an in-neighbor in $T_t \setminus X_t \subseteq T_t'$, so $p \notin S_t$. Thus $S_t \subseteq U_t$, and every $u \in U_{t+1}$ has an in-neighbor in $T_t' \subseteq T_{t+1}$.

**Theorem 2.1 (Universal No-$U\to T\to U$ without Acyclicity).** Let $L_t = \bigcup_{k=1}^{t-1} S_k$. Then $P_t \cap L_t = \emptyset$ for all $t \ge 1$. Consequently, every vertex enters $P_t$ at most once, and Two-KP Block-Swap terminates in at most $\lvert T_1\rvert \le n$ steps.

*Proof (8 lines).* Suppose for contradiction that $r \ge 2$ is the first step with $P_r \cap L_r \ne \emptyset$, and pick $s \in P_r \cap L_r$.
1. Let $k < r$ be the step with $s \in S_k \subseteq U_k$. Since $s$ had an in-neighbor in $T_k$ and none in $T_k \setminus P_k$, $s$ has an in-neighbor $p \in P_k \subseteq U_{k+1}$.
2. Since $s \in P_r \subseteq X_r = T_r \setminus N^+_D(U_r)$, we have $p \notin U_r$, so $p$ moved back to $T$ at some step $j$ with $k < j < r$; thus $p \in S_j \subseteq L_r \subseteq T_r$ (by minimality of $r$).
3. Since $p \to s$ with $p \in T_r$ and $s \in P_r = K_2^{(r)} \cap \operatorname{src}(D[X_r])$, we have $p \notin X_r$ and $p \notin K_2^{(r)}$.
4. Since $K_2^{(r)}$ is an out-kernel of $D[T_r]$, $p$ has an in-neighbor $z \in K_2^{(r)} \subseteq T_r$.
5. At step $k$, $p \in P_k \subseteq X_k \cap \operatorname{src}(D[X_k])$ had no in-neighbor in $U_k \cup X_k$, so $z \in T_k \setminus X_k$.
6. At step $j$, $p \in S_j$ had no in-neighbor in $T_j \setminus P_j$, so $z \notin T_j \setminus P_j$. Since $z \in T_k$ and $z \notin T_j \setminus P_j$, $z$ moved from $T$ to $U$ at some step $m$ with $k < m \le j$ ($z \in P_m$).
7. Since $z \in T_r$ ($r > m$), $z$ moved back to $T$ at some step $\ell$ with $m \le \ell < r$ ($z \in S_\ell$).
8. Yet $z \in T_k \setminus X_k$ had an in-neighbor $v \in U_k$. Since $z \in P_m \subseteq X_m$, $v \notin U_m$, so $v \in S_q \subseteq L_m$ for some $k \le q < m$. By minimality of $r$, $v$ never returns to $U$ before step $r$, so $v \in T_\ell \setminus P_\ell$ at step $\ell < r$, contradicting $z \in S_\ell$. $\blacksquare$

*(Note: The proof also applies verbatim to sequential $S$-transfer and to any nonempty $P_t \subseteq K_2^{(t)} \cap \operatorname{src}(D[X_t])$. Moreover, any vertex entering $P_t$ twice would have to move $U \to T$ into $L$ in between and then return via $P$, which is impossible; hence $\sum_t \lvert P_t\rvert \le \lvert T_1\rvert \le n$.)*

---

### 4.2 NEW Theorem 5.1+ (Two-KP Sink-Part Strong-$P$ Lift via $G_6^*$ + Two-KP Condensation Strong-$P$ Closure)

**Theorem 5.1+.** Let $D = (V, A)$ be a finite loopless SF digraph with $V = H \sqcup S$, no arcs $S \to H$, where $D[H]$ admits a Strong-$P$ pair $(Q_{H,1}, Q_{H,2})$ and $D[S]$ is **arbitrary Two-KP** ($S = U_S \sqcup T_S$ with $D[U_S], D[T_S]$ OKP). Then $D$ admits a Strong-$P$ pair $(Q_1, Q_2)$ extending $(Q_{H,1}, Q_{H,2})$ (i.e., $Q_i \cap H = Q_{H,i}$).

*Proof.* Form the auxiliary digraph $\widetilde{D}$ on $V(G_6^*) \sqcup S$ by keeping $G_6^*$ and $D[S]$ and adding for each $s \in S$:
- $q_i \to s$ iff $N^-_D(s) \cap Q_{H,i} \ne \emptyset$ ($i \in \{1, 2\}$);
- $d_i \to s$ iff $N^-_D(s) \cap (N^+_{D[H]}(Q_{H,i}) \setminus Q_{H,i}) \ne \emptyset$ ($i \in \{1, 2\}$).

1. **Source-freeness of $\widetilde{D}$:** $G_6^*$ is SF. Any $s \in S$ with no in-neighbor in $S$ has an in-neighbor $h \in H$ (since $D$ is SF); since $N^+_{D[H]}[Q_{H,1}] \cup N^+_{D[H]}[Q_{H,2}] = H$, $s$ receives an arc from at least one of $q_1, d_1, q_2, d_2$.
2. **Two-KP of $\widetilde{D}$:** Set $U_0 = U^* \sqcup U_S$, $T_0 = T^* \sqcup T_S$. Since $S$ is a sink-part of $\widetilde{D}$ (no arcs $S \to G_6^*$) and $U^*, T^*$ are acyclic (hence OKP), Lemma 2.0 implies $\widetilde{D}[U_0]$ and $\widetilde{D}[T_0]$ are both OKP!
3. **$G_6^*$ Freezing Invariant:** Every $u \in U^*$ has an in-neighbor in $T^*$ and every $t \in T^*$ has an in-neighbor in $U^*$. Therefore $U^* \cap S_{\text{init}} = \emptyset$; and inductively at every step $t \ge 1$ of Two-KP Block-Swap (Theorem 2.1), $U^* \subseteq U_t$ implies $T^* \subseteq N^+_{\widetilde{D}}(U_t)$, so $T^* \cap X_t = \emptyset$, hence $T^* \cap P_t = \emptyset$, hence $T^* \subseteq T_t'$, hence $U^* \cap S_t = \emptyset$. Thus $U^* \subseteq U_t$ and $T^* \subseteq T_t$ hold through termination!
4. **Exact Interface Recovery:** At termination, $X \subseteq T \setminus T^* \subseteq S$ has no arcs to $G_6^*$. Hence $T^*$ is a source-part of $\widetilde{D}[T]$ and $U^*$ is a source-part of $\widetilde{D}[U \setminus N^+_{\widetilde{D}}(K_X)]$. Because $D[U^*]$ and $D[T^*]$ have unique out-kernels $\{q_1\}$ and $\{q_2\}$, the resulting Strong-$P$ pair $(\widetilde{Q}_1, \widetilde{Q}_2)$ of $\widetilde{D}$ satisfies $\widetilde{Q}_1 \cap V(G_6^*) = \{q_1\}$ and $\widetilde{Q}_2 \cap V(G_6^*) = \{q_2\}$.
5. **Lift Verification:** Set $Q_i = Q_{H,i} \cup (\widetilde{Q}_i \cap S)$ ($i \in \{1, 2\}$). Disjointness is immediate. Independence of $Q_i$ holds because no arcs go $S \to H$, and any arc $Q_{H,i} \to (\widetilde{Q}_i \cap S)$ would yield $q_i \to s$ in $\widetilde{D}$, contradicting independence of $\widetilde{Q}_i$. Every $s \in S$ lies in $N^+_{\widetilde{D}}[\widetilde{Q}_1] \cup N^+_{\widetilde{D}}[\widetilde{Q}_2]$, and any arc $q_i \to s$ translates to an arc $Q_{H,i} \to s$, so $N^+_D[Q_1] \cup N^+_D[Q_2] = V$. Finally, any path of length $\le 2$ from $\widetilde{Q}_i$ to $s \in S$ in $\widetilde{D}$ either stays in $S$, uses $q_i \to s$ (so $s \in N^+_D(Q_{H,i})$), or uses $q_i \to d_i \to s$ (note $e_i$ has no arcs to $S$, so $s \in N^{+2}_D(Q_{H,i})$). Hence $(Q_1, Q_2)$ is a Strong-$P$ pair of $D$. $\blacksquare$

**Corollary 5.1.1+ (Two-KP Condensation Strong-$P$ Closure).** If every source SCC of a finite loopless SF digraph $D$ satisfies Strong-$P$ and every non-source SCC of $D$ is Two-KP, then $D$ satisfies Strong-$P$ (and hence SQK).

**Gate 4 receipt:** 120/120 PASS (`odd_free_plus_odd_free`: 40, `sym_plus_sym_chi345`: 40 with complete symmetric cliques $K_k^{\leftrightarrow}$ of $\vec{\chi} \in \{3,4,5\}$, `condensation_two_kp`: 40 multi-SCC lifts).

---

### 4.3 NEW Theorem 5.2+ & Corollary 5.2.1+ (Universal Fractional Strong-$P$ Lift Across Arbitrary Two-KP Sink-Parts)

**Theorem 5.2+.** Let $D = (V, A)$ be a finite loopless SF digraph with $V = H \sqcup S$, no arcs $S \to H$, where $D[H]$ satisfies Fractional Strong-$P$ and $D[S]$ is **arbitrary Two-KP** ($S = U_S \sqcup T_S$). Then $D$ satisfies Fractional Strong-$P$ (and hence SQK).

*Proof.*
- **Stage 1 (Source-Layer Peeling):** Identical to Section 3.2; peels all sources of $S$ one by one into $H_{\text{cur}}$ until the remaining sink-part $S_{\text{rem}}$ is source-free, preserving the Fractional Strong-$P$ distribution on $H_{\text{cur}}$ and yielding $\Pr[u \in N^+_D[Q]] \ge 1/2$, $\Pr[u \in Q] \le 1/2$ for every peeled vertex $u \in S \setminus S_{\text{rem}}$.
- **Stage 2 (Two-KP $G_6^*$ 50/50 Split on $R(Q) = S_{\text{rem}} \setminus N^+_D(Q)$):** For each realization $Q$ of the Stage-1 distribution on $H_{\text{cur}}$:
  - Let $R(Q) = S_{\text{rem}} \setminus N^+_D(Q)$. If $R(Q) = \emptyset$, keep $Q$ with conditional probability $1$.
  - Otherwise, build $\widetilde{D}(Q)$ on $V(G_6^*) \sqcup R(Q)$ with internal arcs of $G_6^*$ and $D[R(Q)]$, plus arcs $d_1 \to s$ and $d_2 \to s$ for every $s \in R(Q) \cap N^{+2}_D(Q)$.
  - *Source-freeness:* Every $s \in R(Q)$ has an in-neighbor $w \in S_{\text{rem}}$ (since $S_{\text{rem}}$ is SF); either $w \in R(Q)$ or $w \in S_{\text{rem}} \cap N^+_D(Q)$, in which case $s \in N^{+2}_D(Q)$ and $d_1 \to s, d_2 \to s$ exist.
  - *Two-KP & Freezing:* $R(Q) = (R(Q) \cap U_S) \sqcup (R(Q) \cap T_S)$ is Two-KP by heredity, so by Lemma 2.0 + Theorem 2.1 + the $G_6^*$ Freezing Invariant (Section 4.2), $\widetilde{D}(Q)$ has a Strong-$P$ pair $(\widetilde{Q}_1, \widetilde{Q}_2)$ with $\widetilde{Q}_1 \cap V(G_6^*) = \{q_1\}$ and $\widetilde{Q}_2 \cap V(G_6^*) = \{q_2\}$.
  - Set $Q^{(i)} = Q \cup (\widetilde{Q}_i \cap R(Q))$ ($i \in \{1, 2\}$), each sampled with conditional probability $1/2$ given $Q$.
  - *QK validity:* Independence holds because $R(Q) \cap N^+_D(Q) = \emptyset$ and no arcs go $S_{\text{rem}} \to H_{\text{cur}}$. Every $s \in R(Q)$ is 2-covered in $\widetilde{D}(Q)$ by $\widetilde{Q}_i$, and the only paths from $G_6^*$ to $R(Q)$ are $q_i \to d_i \to s$ (note $q_i$ has no arcs to $R(Q)$), which imply $s \in N^{+2}_D(Q)$.
  - *Marginals:* Conditioned on $Q$, every $w \in S_{\text{rem}} \cap N^+_D(Q)$ has $\Pr[w \in N^+_D[Q^{(i)}] \mid Q] = 1 \ge 1/2$ and $\Pr[w \in Q^{(i)} \mid Q] = 0 \le 1/2$; every $w \in R(Q)$ belongs to $N^+_{D[R(Q)]}[\widetilde{Q}_1 \cap R(Q)] \cup N^+_{D[R(Q)]}[\widetilde{Q}_2 \cap R(Q)]$ (since $q_1, q_2$ have no arcs to $R(Q)$) and to at most one of $\widetilde{Q}_1, \widetilde{Q}_2$, so $\Pr[w \in N^+_D[Q^{(i)}] \mid Q] \ge 1/2$ and $\Pr[w \in Q^{(i)} \mid Q] \le 1/2$.
- Taking expectation over $Q$ yields $\Pr[v \in N^+_D[Q']] \ge 1/2$ for all $v \in V(D)$ and $\mathbb{E}[\lvert Q'\rvert] = \mathbb{E}[\lvert Q \cap H\rvert] + \sum_{w \in S} \Pr[w \in Q'] \le \lvert H\rvert/2 + \lvert S\rvert/2 = \lvert V(D)\rvert/2$. $\blacksquare$

**Corollary 5.2.1+ (Two-KP Condensation Fractional Strong-$P$ Closure).** If every source SCC of a finite loopless SF digraph $D$ satisfies Fractional Strong-$P$ (e.g., Paley $P_7$, any Two-KP SCC, any regular/vertex-transitive tournament with Fractional Strong-$P$) and every non-source SCC of $D$ is Two-KP (including 2-dicolorable, $\Delta^+\le 2$, $\Delta^-\le 2$, directed-1-degenerate, odd-cycle-free+odd-cycle-free, symmetric+symmetric of arbitrary $\vec{\chi}$, and singleton sinks), then $D$ satisfies **Fractional Strong-$P$** (and hence **SQK**).

**Immediate Application to Lane 246's $D_{14}^{\text{sink}}$:** $D_{14}^{\text{sink}}$ consists of Paley $P_7$ (source SCC, uniform distribution over the 7 singletons $\{v\}$, $\mathbb{E}[\lvert Q\rvert] = 1 \le 7/2$, coverage $= 4/7 \ge 1/2$) plus 7 pendant sinks (each a singleton sink-part, trivially Two-KP). For each pendant sink $s_v$ attached to $v \in P_7$, Stage 1 has $p_A(s_v) = 1/7$, $p_B(s_v) = 3/7$, $p_C(s_v) = 3/7$, so $p_A + p_C = 4/7 \ge 1/2 \implies \alpha_{s_v} = 0$, adding $s_v$ precisely on event $C$ (probability $3/7$). Exact resulting Fractional Strong-$P$ distribution on $D_{14}^{\text{sink}}$:
$$\mathbb{E}[\lvert Q\rvert] = 1 + 7 \cdot \frac{3}{7} = 4 \le \frac{14}{2} = 7, \qquad \min_{v \in V(D_{14}^{\text{sink}})} \Pr[v \in N^+_D[Q]] = \frac{4}{7} \ge \frac{1}{2}.$$

**Gate 5 receipt:** $D_{14}^{\text{sink}}$ ($\mathbb{E}[\lvert Q\rvert] = 4 \le 7$, min cov $= 4/7$) + 120/120 exact `Fraction` Two-KP lifts PASS (including $P_7 \to \text{Two-KP}$ with $\vec{\chi}(S) \in \{3, 4, 5\}$ symmetric+symmetric sink-parts and multi-layer condensations; max $\mathbb{E}[\lvert Q\rvert]/n = 83/350$, min cov $= 1/2$).

---

## 5. Target 3: Closing $M_i \to Q_W^{(i)}$ Blocking in $W$-Repair (Theorem 6.2)

### 5.1 Theorem 6.2 (One-Shot Blocked-Vertex Deletion + Universal $Y_i$-Bridge Invariants)

Let $D = (V, A)$ be a finite loopless SF digraph of order $n$ satisfying the hypotheses of Theorem 6.1, with Strong-$P$ pair $(Q_W^{(1)}, Q_W^{(2)})$ on $D[W]$ and disjoint uncovered sets $M_i = V \setminus N^{+2}_D[Q_W^{(i)}] \subseteq V \setminus W$. Fix $i \in \{1, 2\}$ and suppose $D[M_i]$ has an out-kernel $K_{M_i}$ (automatic whenever $D[V \setminus W]$ is OKP, e.g., in any 3-KP Theorem 3.A terminal state). Define:
$$B_i := Q_W^{(i)} \cap N^+_D(K_{M_i}), \qquad \widehat{Q}_i := (Q_W^{(i)} \setminus B_i) \cup K_{M_i},$$
$$R_i := V \setminus N^{+2}_D[\widehat{Q}_i], \qquad Y_i := \{ y \in N^+_D(B_i) : N^+_D(y) \cap R_i \ne \emptyset \}.$$

**Theorem 6.2.**
1. **(Universal One-Shot Deletion & Bridge Invariants):**
   - $\widehat{Q}_i$ is **always independent**, with $\lvert \widehat{Q}_i\rvert = \lvert Q_W^{(i)}\rvert - \lvert B_i\rvert + \lvert K_{M_i}\rvert \le \lvert Q_W^{(i)}\rvert + \lvert M_i\rvert - \lvert B_i\rvert$.
   - If $R_i = \emptyset$ and $\lvert \widehat{Q}_i\rvert \le \lfloor n/2\rfloor$, then $\widehat{Q}_i$ is an independent QK of $D$ of size $\le \lfloor n/2\rfloor$ (**One-Shot Deletion Repair**).
   - Universally (even when $R_i \ne \emptyset$):
     - **(a1)** $R_i \subseteq N^+_D(Y_i)$ (every residual uncovered vertex is 1-dominated by $Y_i$);
     - **(a2)** zero arcs $K_{M_i} \to Y_i$;
     - **(a3)** zero arcs $(Q_W^{(i)} \setminus B_i) \to Y_i$;
     - **(a4)** zero arcs $Y_i \to K_{M_i}$.
2. **(1-Step $Y_i$-Bridge Repair):** If $D[Y_i]$ admits an out-kernel $K_{Y_i}$ having no arcs $K_{Y_i} \to (Q_W^{(i)} \setminus B_i)$ and satisfying $\lvert \widehat{Q}_i\rvert + \lvert K_{Y_i}\rvert \le \lfloor n/2\rfloor$ (in particular, whenever $\lvert K_{Y_i}\rvert \le \lvert B_i\rvert + (\lvert M_i\rvert - \lvert K_{M_i}\rvert)$ on the small side $\lvert Q_W^{(i)}\rvert + \lvert M_i\rvert \le \lfloor n/2\rfloor$), then $Q_{\text{bridge}} = \widehat{Q}_i \cup K_{Y_i}$ is an independent QK of $D$ of size $\le \lfloor n/2\rfloor$.

*Proof.*
- **Independence of $\widehat{Q}_i$:** $Q_W^{(i)} \setminus B_i$ and $K_{M_i}$ are each independent; no arcs $Q_W^{(i)} \to M_i$ (by definition of $M_i$); no arcs $K_{M_i} \to (Q_W^{(i)} \setminus B_i)$ (by definition of $B_i$).
- **(a1):** Since $M_i \subseteq N^+_D[K_{M_i}]$, $B_i \subseteq N^+_D(K_{M_i})$, and $N^+_D(B_i) \subseteq N^{+2}_D(K_{M_i})$, every vertex $z \in V \setminus N^{+2}_D[\widehat{Q}_i] = R_i$ was 2-covered by $Q_W^{(i)}$ solely via a length-2 path $b \to y \to z$ with $b \in B_i$ and $y \in N^+_D(b)$. Hence $y \in Y_i$ and $z \in N^+_D(y)$.
- **(a2) & (a3):** If any $q \in \widehat{Q}_i = (Q_W^{(i)} \setminus B_i) \cup K_{M_i}$ had an arc $q \to y$ with $y \in Y_i$, then picking $z \in R_i \cap N^+_D(y)$ gives $q \to y \to z$, contradicting $z \notin N^{+2}_D[\widehat{Q}_i]$.
- **(a4):** If $y \in Y_i$ had an arc $y \to u$ with $u \in K_{M_i}$, then picking $b \in B_i \subseteq Q_W^{(i)}$ with $b \to y$ gives $b \to y \to u$, so $u \in N^{+2}_D(Q_W^{(i)})$, contradicting $u \in M_i = V \setminus N^{+2}_D[Q_W^{(i)}]$.
- **(2):** Independence of $Q_{\text{bridge}} = \widehat{Q}_i \cup K_{Y_i}$ follows directly from (a2)–(a4) and the hypothesis of no arcs $K_{Y_i} \to (Q_W^{(i)} \setminus B_i)$. Every $z \in V \setminus R_i$ is already in $N^{+2}_D[\widehat{Q}_i]$, and every $z \in R_i$ has an in-neighbor $y \in Y_i \subseteq N^+_{D[Y_i]}[K_{Y_i}]$, so $z \in N^{+2}_D[K_{Y_i}]$. $\blacksquare$

### 5.2 Exact Minimal Witnesses (Verified in Gate 6)

1. **6-Vertex Minimal Both-Blocked Escaper** ($n = 6$, $\lvert A\rvert = 16$, SF):
   - Arcs: `(0,1),(0,3),(0,5),(1,2),(1,4),(1,5),(2,0),(3,0),(3,1),(3,4),(3,5),(4,1),(4,2),(4,5),(5,0),(5,2)`.
   - $W = \{0, 1, 2\}$ ($C_3$), $Q_W^{(1)} = \{2\}$, $Q_W^{(2)} = \{1\}$, $M_1 = \{4\}$, $M_2 = \{3\}$.
   - Both direct unions fail independence: $4 \to 2$ blocks $Q_W^{(1)} \cup M_1 = \{2, 4\}$ and $3 \to 1$ blocks $Q_W^{(2)} \cup M_2 = \{1, 3\}$.
   - **Side 2 (One-Shot Deletion Repair):** $B_2 = \{1\}$, $\widehat{Q}_2 = \{3\}$, $R_2 = \emptyset \implies Q = \{3\}$ ($\lvert Q\rvert = 1 \le 3$).
   - **Side 1 (1-Step $Y_1$-Bridge Repair):** $B_1 = \{2\}$, $\widehat{Q}_1 = \{4\}$, $R_1 = \{3\}$, $Y_1 = \{0\}$, $K_{Y_1} = \{0\} \implies Q = \{0, 4\}$ ($\lvert Q\rvert = 2 \le 3$).

2. **7-Vertex Minimal Deletion-Failure Witness** ($n = 7$, $\lvert A\rvert = 11$, SF):
   - Arcs: `(0,1),(0,5),(0,6),(1,4),(1,5),(3,6),(4,5),(5,0),(5,2),(5,3),(6,1)`.
   - $W = \{0, 1, 2, 3, 4, 5\}$, $Q_W^{(1)} = \{0, 2, 3, 4\}$, $Q_W^{(2)} = \{1\}$, $M_1 = \emptyset$, $M_2 = \{6\}$.
   - **Side 1:** $\lvert Q_W^{(1)}\rvert + \lvert M_1\rvert = 4 > \lfloor 7/2\rfloor = 3$ (fails SQK size).
   - **Side 2:** $\lvert Q_W^{(2)}\rvert + \lvert M_2\rvert = 2 \le 3$, blocked by $6 \to 1$ ($B_2 = \{1\}$). One-shot deletion yields $\widehat{Q}_2 = \{6\}$ with $R_2 = \{0, 2, 3\} \ne \emptyset$ (deletion alone fails!).
   - **1-Step $Y_2$-Bridge Repair:** $Y_2 = \{5\}$, $K_{Y_2} = \{5\} \implies Q_{\text{bridge}} = \{5, 6\}$ ($\lvert Q_{\text{bridge}}\rvert = 2 \le 3$, independent QK of $D$).

### 5.3 Exploratory C++17 Probe Evidence vs. Exact Verifier
- **Exact Python verifier (`verify_all.py`, Gate 6):** Verified both explicit minimal witnesses and 200/200 stressed SF-$W$ $k=3$ instances (with dense $V_3 \to W$ cross-arcs): 199 direct, 1 one-shot deletion, 0 failures; all Theorem 6.2(a) universal invariants passed on both sides of all 200 instances.
- **Exploratory C++17 probe (non-proof empirical screen, temporary binary cleaned):** Across 102,239 generated SF-$W$ $k=3$ instances, 102,158 repaired directly and 81 had both sides blocked; of those 81, one-shot deletion closed 60 and 1-step $Y_i$-Bridge Repair closed the remaining 21 (0 failures across 102,239 instances). Note that Theorem 6.2(b) remains a **conditional** repair theorem (requiring an out-kernel $K_{Y_i}$ of $D[Y_i]$ with no arcs to $Q_W^{(i)} \setminus B_i$ and $\lvert \widehat{Q}_i\rvert + \lvert K_{Y_i}\rvert \le \lfloor n/2\rfloor$); closing those two hypotheses unconditionally for arbitrary 3-KP terminal states is the exact remaining frontier for universal SF-$W$ $k=3$ repair.

---

## 6. Reproducible Verification Receipts

Command:
```bash
python3 scratch/sqk-lane-audit-l245-and-twokp-fracsp-lift/verify_all.py
```

Observed output (exit 0):
- `[Gate 1 PASS] Audited L245 Thm 5.1 & Condensation Strong-P Closure: 120/120 PASS ({'digons_U': 30, 'sinks_S': 30, 'empty_cross': 20, 'non_sc': 20, 'condensation_chi345': 20}).`
- `[Gate 2 PASS] Audited L245 Thm 5.2 & Cor 5.2.1 in exact Fraction: 100/100 PASS (max E[|Q|]/n = 1/2, min cov = 1/2).`
- `[Gate 3 PASS] Audited L245 Thm 6.1: 9v, 27v, P_7, 39v (|Q1|+|M1|=7, |Q2|+|M2|=7), & 150/150 SF-W k=3 (150/150 direct).`
- `[Gate 4 PASS] NEW Theorem 5.1+ & Two-KP Condensation Strong-P Closure: 120/120 PASS ({'odd_free_plus_odd_free': 40, 'sym_plus_sym_chi345': 40, 'condensation_two_kp': 40}).`
- `[Gate 5 PASS] NEW Theorem 5.2+ & Cor 5.2.1+ in exact Fraction: D_14^sink (E[|Q|]=4<=7, min_cov=4/7) + 120/120 Two-KP lifts PASS (max E[|Q|]/n = 83/350, min cov = 1/2).`
- `[Gate 6 PASS] NEW Theorem 6.2 (Deletion + Y_i-Bridge Repair): 6v min escaper (side2 drop -> {3}, side1 bridge -> {0,4}), 7v min drop-fail (bridge -> {5,6}), & 200/200 stressed SF-W k=3 ({'direct': 199, 'drop': 1, 'bridge': 0}).`
- `ALL 6 GATES PASSED!`
