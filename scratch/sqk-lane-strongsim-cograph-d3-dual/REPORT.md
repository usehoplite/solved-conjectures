# SQK Lane 124 — Independent Audit of Lane 122 Theorems A–B, Unconditional Complete-Multipartite & Independent-Out-Kernel Join `StrongSim(D)`, and Disjoint-Pair `(w, c)`-Dual Frontier

## 1. Executive Summary

1. **Independent Line-by-Line Audit of Lane 122 Theorems A & B — 100% Airtight:**
   We independently reconstructed and verified every case and edge case of **Theorem A** (Universal Hereditary SCC Reduction & Forced-Seed `StrongSim(H, S)` / `StrongSim(C, A_1)` + unconditional OKP/DAG 2-QK case), **Lemma B1** (Half-Self Semicomplete Theorem via the exact 3-case algebraic bound on $(k^*, k_2)$), **Lemma B2** (Source-Peeling Plain WLQK $\ge 1/2$), and **Theorem B** (all source-free quasi-transitive digraphs satisfy `StrongSim(D)`). No gaps or missing edge cases were found.

2. **New Proved Unconditional Theorems (Arbitrary $n$, Digons & Sinks Allowed):**
   - **Theorem D (Independent-Out-Kernel Join Lifting of `StrongSim`):** If $C = I \bowtie H$ is a source-free complete join of a nonempty independent set $I$ and a nonempty digraph $H$ (arbitrary orientations and digons) such that $N^+_C[I] = V(C)$ and $H$ satisfies Plain WLQK $\ge 1/2$, then $C$ unconditionally satisfies `StrongSim(C)` via exact $\gamma$-mixing and exact $\alpha_u$-inflation on $A(Q') \subseteq I$.
   - **Theorem C (All Source-Free Complete Multipartite Digraphs Satisfy `StrongSim(D)`):** Every finite loopless source-free complete multipartite digraph $C = I_1 \sqcup \dots \sqcup I_k$ ($k \ge 2$, arbitrary unbalanced part sizes, arbitrary orientations & digons) satisfies `StrongSim(C)` (and hence `Sim(C)`, `FSQK <= 1/2`, `Plain WLQK >= 1/2`, and Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$).
   - **Corollary E (Depth-2 Cograph & Hybrid SCC Closure):** By Theorem A, every source-free digraph whose non-trivial SCCs each belong to {complete multipartite (all depth-2 cographs), quasi-transitive, 2-OKP, directed cographs} satisfies `StrongSim(D)`, closing arbitrary-sink Full Integral SQK for this entire hereditary-SCC closure.

3. **Sharp Structural Obstructions (Proved with Exact `Fraction` Certificates):**
   - **$C_6^* = I_1 \bowtie T_3$ ($n = 6$, SC complete 4-partite):** The unique max-$w$-coverage QK for $w \equiv 1$ is $Q^* = I_1$, which has **zero** disjoint QKs in $\mathcal{Q}(C_6^*)$ (sharply refuting naive fixed-$Q^*$ disjoint-partner strategies), yet $C_6^*$ satisfies `StrongSim` (and 2-Disjoint-QK $N^+$-Cover) with exact $\beta_{\text{strong}}(C_6^*) = 1/2$ via $\frac{1}{2}\delta_{\{0\}} + \frac{1}{2}\delta_{\{1, 2\}}$ and dual $w = c = \frac{1}{2}e_0$.
   - **$C_4^{\text{rest}}$ ($n = 4$, SC cograph):** Restricting to $\mathcal{Q}(C) \cap (\mathcal{Q}(D_1) \cup \mathcal{Q}(D_2))$ leaves only a single QK $\{2\}$ and fails `StrongSim` ($\beta_{\text{rest}} = 0$), while full $\mathcal{Q}(C)$ achieves $\beta_{\text{strong}} = 2/3$.

4. **Disjoint-Pair `StrongSim` & Finite Search Evidence (Not Proof):**
   - **Disjoint-Pair `StrongSim(D)`** ($\forall w \ge 0,\; \exists Q_1, Q_2 \in \mathcal{Q}(D)$ with $Q_1 \cap Q_2 = \emptyset$ and $w(N^+[Q_1]) + w(N^+[Q_2]) \ge w(V)$) eliminates $c$ completely from the $(w, c)$-dual, implies `StrongSim(D)` in 2 lines, and unifies 2-OKP, semicomplete $(k^*, k_2)$, and Case 1 complete multipartite. Adversarial exact-LP SA found **0 / 6,432** failures on general SC cores ($n = 4 \dots 10$, min $\beta_{\text{dp}} = 1/2$).
   - Exact-LP search & SA across all open SC frontiers found **0 failures**: SC cographs ($n = 4 \dots 11$: 0 / 3,200; depth $\ge 3$ $n = 6 \dots 12$: 0 / 572), SC $\Delta^- \le 3$ ($n = 4 \dots 12$: 0 / 9,618 incl. SA), SC $\Delta^+ \le 3$ ($n = 4 \dots 12$: 0 / 3,200), SC 3-acyclic ($n = 5 \dots 11$: 0 / 2,300), and $(Q^*, Q_{2,\max w})$ whenever a disjoint $Q_2$ exists (0 / 212,988 pairs across general SC & cographs).

---

## 2. Independent Line-by-Line Audit of Lane 122 Theorems A & B

### Conventions
All digraphs $D = (V, A)$ are finite and loopless (digons allowed). We use out-neighborhoods $N^+_D(u) = \{v : u \to v\}$, $N^+_D[Q] = Q \cup \bigcup_{q \in Q} N^+_D(q)$. A quasi-kernel $Q \in \mathcal{Q}(D)$ is an independent set with $\operatorname{dist}_D(Q, v) \le 2$ for all $v \in V$. `StrongSim(D)` asserts $\exists \lambda \in \Delta(\mathcal{Q}(D))$ with $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$. Its exact Farkas dual is: $\forall w, c \in \mathbb{R}_{\ge 0}^V,\; \exists Q \in \mathcal{Q}(D)$ with $\Psi_{w,c}(Q) := (2w(N^+_D[Q]) - w(V)) + (c(V) - 2c(Q)) \ge 0$.

### 2.1 Audit of Theorem A (Universal Hereditary SCC Reduction & Forced-Seed `StrongSim(H, S)`)

**Statement:** Let $\mathcal{F}$ be a hereditary class of finite loopless digraphs such that every strongly connected $C \in \mathcal{F}$ with $|V(C)| \ge 2$ satisfies `StrongSim(C)`. Then for every $H \in \mathcal{F}$ and $S \subseteq V(H)$ with $\mathrm{Src}(H) \subseteq S$, there exists $\lambda \in \Delta(\mathcal{Q}(H, S))$ (independent sets 2-dominating $V(H) \setminus S$ in $H$) such that $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ for **every** $v \in V(H)$ (including $v \in S$).

**Line-by-Line Check (Strong Induction on $|V(H)|$):**
- **Base cases:** $|V(H)| = 0$ is vacuous; $|V(H)| = 1$ has $v \in \mathrm{Src}(H) \subseteq S$, solved by $\frac{1}{2}\delta_{\{v\}} + \frac{1}{2}\delta_\emptyset$.
- **Topological SCC pass:** Order SCCs $B_1, \dots, B_m$ so arcs between SCCs go strictly from $B_i$ to $B_j$ ($i < j$). After $B_1, \dots, B_{i-1}$, we have random independent $Q_{\text{prev}} \subseteq B_1 \cup \dots \cup B_{i-1}$ 2-dominating $(B_1 \cup \dots \cup B_{i-1}) \setminus S$ with $\Pr[u \in Q_{\text{prev}}] \le 1/2$ and $\Pr[u \in N^+_H[Q_{\text{prev}}]] \ge 1/2$ for all $u \in B_1 \cup \dots \cup B_{i-1}$.
- **Case 1 ($B_i = \{v\}$):** Partition realizations into Event 1 ($v \in N^+_H(Q_{\text{prev}})$, prob $p_1$), Event 2 ($v \notin N^+_H(Q_{\text{prev}})$ and ($v$ 2-dominated by $Q_{\text{prev}}$ or $v \in S$), prob $p_2$), and Event 3 ($v \notin S$ and $v$ not 2-dominated by $Q_{\text{prev}}$, prob $p_3$).
  - If $v \in S$, $p_3 = 0 \le 1/2$. If $v \notin S$, then $v \notin \mathrm{Src}(H)$, so $\exists u \in N^-_H(v) \subseteq B_1 \cup \dots \cup B_{i-1}$. Whenever $u \in N^+_H[Q_{\text{prev}}]$, $v$ is at least 2-dominated by $Q_{\text{prev}}$, so $p_1 + p_2 \ge \Pr[u \in N^+_H[Q_{\text{prev}}]] \ge 1/2$, hence $p_3 \le 1/2$.
  - Including $v$ with prob $1$ on Event 3 and prob $\alpha_v = \min(1, (1/2 - p_3)/p_2) \in [0, 1]$ on Event 2 (0 if $p_2 = 0$) preserves independence in both directions (never added on Event 1; no arcs from $v$ to $Q_{\text{prev}}$), ensures 2-domination of $v$ when $v \notin S$, and yields $\Pr[v \in Q] = \min(p_2 + p_3, 1/2) \le 1/2$ and $\Pr[v \in N^+_H[Q]] = \min(1, p_1 + 1/2) \ge 1/2$.
- **Case 2 ($|B_i| \ge 2$):** Condition on $Q_{\text{prev}}$ and set $A'_1 := N^+_H(Q_{\text{prev}}) \cap B_i$.
  - *Subcase 2a ($A'_1 = B_i$):* Set $Q_i = \emptyset$. All $v \in B_i$ have $\Pr[v \in Q \mid Q_{\text{prev}}] = 0 \le 1/2$ and $\Pr[v \in N^+_H[Q] \mid Q_{\text{prev}}] = 1 \ge 1/2$.
  - *Subcase 2b ($A'_1 = \emptyset$):* Since $B_i \in \mathcal{F}$ is strongly connected ($|B_i| \ge 2$), sample $Q_i \sim \lambda_{B_i}$ from `StrongSim(B_i)`. No arcs from $Q_{\text{prev}}$ to $B_i$ (as $A'_1 = \emptyset$) and none from $B_i$ to $Q_{\text{prev}}$ (topological order), so $Q_{\text{prev}} \cup Q_i$ is independent in both directions, 2-dominates all of $B_i$ (hence $B_i \setminus S$), and satisfies both marginals for every $v \in B_i$ (including $v \in S \cap B_i$).
  - *Subcase 2c ($\emptyset \neq A'_1 \subsetneq B_i$):* Set $H' := B_i - A'_1 \in \mathcal{F}$ ($|V(H')| < |V(H)|$) and $S' := N^+_{B_i}(A'_1) \cap V(H')$. Since $B_i$ is strongly connected with $|B_i| \ge 2$, every $u \in \mathrm{Src}(H')$ has an in-neighbor in $B_i \setminus V(H') = A'_1$, so $\mathrm{Src}(H') \subseteq S'$. By strong induction, sample $Q_i \sim \lambda'$ from Forced-Seed `StrongSim(H', S')`. Then $Q_{\text{prev}} \cup Q_i$ is independent in both directions; every $v \in A'_1$ is 1-dominated by $Q_{\text{prev}}$ (so $\Pr[v \in Q \mid Q_{\text{prev}}] = 0$, $\Pr[v \in N^+_H[Q] \mid Q_{\text{prev}}] = 1$); every $v \in S'$ is 2-dominated by $Q_{\text{prev}}$; every $v \in V(H') \setminus S'$ is 2-dominated by $Q_i$; and every $v \in V(H')$ (including $v \in S \cap V(H')$) satisfies $\Pr[v \in Q \mid Q_{\text{prev}}] \le 1/2$ and $\Pr[v \in N^+_H[Q] \mid Q_{\text{prev}}] \ge \Pr[v \in N^+_{H'}[Q_i] \mid Q_{\text{prev}}] \ge 1/2$.
- **OKP/DAG unconditional case:** If $H$ is OKP, $K_1 = \mathrm{OK}(H)$ and $K_2 = \mathrm{OK}(H - K_1)$ are disjoint, $N^+_H[K_1] = V(H)$, and every $v \in K_1 \setminus S$ has an in-neighbor in $V(H) \setminus K_1 \subseteq N^+_H[K_2]$, so $K_2$ 2-dominates $V(H) \setminus S$.
- **Verdict:** **100% Airtight.** Independently verified in `verify_all.py` Suite 1 (160 exact `Fraction` instances).

### 2.2 Audit of Lemma B1 (Half-Self Semicomplete Theorem), Lemma B2, & Theorem B

- **Lemma B1:** Let $S$ be a source-free semicomplete digraph ($n \ge 2$, digons allowed). The Farkas dual of $\lambda_S \in \Delta(\mathrm{Kings}(S))$ with $\lambda_S(u) \le 1/2$ and $\Pr[u \in N^+_S(k)] + \frac{1}{2}\lambda_S(u) \ge 1/2$ is $\exists k \in \mathrm{Kings}(S)$ with $\widetilde{\Psi}_{w,c}(k) = (2\phi(k) - W) + (c(V) - 2c(k)) \ge 0$, where $\phi(v) := w(N^+_S(v)) + \frac{1}{2}w(v)$ and $W = w(V)$.
  - Choose $k^*$ maximizing $(\phi(v), |N^+_S(v)|)$ over $V(S)$: any $x$ not 2-dominated by $k^*$ satisfies $N^+_S(x) \supseteq N^+_S[k^*]$, giving $\phi(x) \ge \phi(k^*)$ and $|N^+_S(x)| > |N^+_S(k^*)|$, contradiction. Thus $k^* \in \mathrm{Kings}(S)$. Also $\sum_v w(v)\phi(v) \ge \frac{1}{2}W^2$, so $2\phi(k^*) - W \ge 0$.
  - Since $S$ is source-free, $M := N^-_S(k^*) \neq \emptyset$, so $R := \{v \neq k^* : \operatorname{dist}_S(v, k^*) \le 2\} \neq \emptyset$. Every $v \in R$ 2-dominates $V \setminus R$ in $S$ (trivially $k^*$, and for $z \in U := V \setminus (R \cup \{k^*\})$, $z$ has no arc into $M$, so $M \to z$ completely, giving distance $\le 2$ from $R$ to $z$).
  - Choose $k_2 \in R$ maximizing $(\phi(v), |N^+_S(v) \cap R|)$ over $v \in R$: any $x \in R$ not 2-dominated by $k_2$ in $S$ satisfies $N^+_S(x) \supseteq N^+_S[k_2]$, so $\phi(x) \ge \phi(k_2)$ and $|N^+_S(x) \cap R| \ge |N^+_S(k_2) \cap R| + 1$, contradiction. Thus $k_2 \in \mathrm{Kings}(S)$ and $k_2 \neq k^*$.
  - Set $S_R = R \cap N^+_S(k^*)$, $T_R = R \setminus N^+_S(k^*) \subseteq M$, $a = w(S_R)$, $b = w(T_R)$, $u = w(U)$, $x = w(k^*)$. Then $(c(V) - 2c(k^*)) + (c(V) - 2c(k_2)) \ge 0$, and $(2\phi(k^*) - W) + (2\phi(k_2) - W) = 2\phi(k_2) - x - 2b$. We verify $\phi(k_2) \ge \frac{x}{2} + b$:
    - *Case 1 ($x \ge b$):* If $b = 0$, picking $v_0 \in M$ gives $\phi(k_2) \ge x + u \ge x/2$. If $b > 0$, averaging $\phi$ over $T_R$ gives $\phi(k_2) \ge x + u + \frac{1}{2}b \ge \frac{x}{2} + b$.
    - *Case 2 ($x < b$, $a \ge b$):* Averaging $\phi$ over $R = S_R \sqcup T_R$ gives $(a + b)\phi(k_2) \ge \frac{1}{2}(a + b)^2 + b(x + u)$, so $(a + b)(\phi(k_2) - \frac{x}{2} - b) \ge \frac{1}{2}(a - b)(a + b - x) + bu \ge 0$.
    - *Case 3 ($x < b$, $a < b$):* Since $2\phi(k^*) - W = u + a - b \ge 0$, we have $u \ge b - a$, hence $\frac{1}{2}(a - b)(a + b - x) + bu \ge \frac{1}{2}(b - a)(b - a + x) > 0$.
  - **Verdict on Lemma B1:** **100% Airtight.** Verified on 500 exact `Fraction` instances hitting all 3 cases.
- **Lemma B2 & Theorem B:** Source-peeling $H' = H - (S_0 \cup N^+_H(S_0))$ with $S' = N^+_H(N^+_H(S_0)) \cap V(H') \supseteq \mathrm{Src}(H')$ lifts Forced-Seed `StrongSim(H', S')` to Plain WLQK $\ge 1/2$ on $H$ (all $v \in S_0 \cup N^+_H(S_0)$ covered with prob $1$). Combining Theorem A, Bang-Jensen–Huang (1995) decomposition $C = S[H_1, \dots, H_k]$, Lemma B1 on $S$, and Lemma B2 on each $H_i$ yields $\Pr[v \in Q] \le \lambda_S(i) \le 1/2$ and $\Pr[v \in N^+_C[Q]] \ge \Pr[i \in N^+_S(k)] + \frac{1}{2}\lambda_S(i) \ge 1/2$.
  - **Verdict on Lemma B2 & Theorem B:** **100% Airtight.** Verified on 40 exact `Fraction` compositions in Suite 2.

---

## 3. New Proved Unconditional Theorems

### Theorem D (Independent-Out-Kernel Join Lifting of `StrongSim`)
**Statement:** Let $C = I \bowtie H$ be a finite loopless **source-free** digraph whose vertex set partitions into nonempty $I$ and $V(H)$ such that:
1. $I$ is an independent set in $C$,
2. every $u \in I$ is adjacent (in at least one direction; digons allowed) to every $v \in V(H)$,
3. $N^+_C[I] = V(C)$ (i.e., $I$ is an out-kernel of $C$), and
4. $H = C[V(H)]$ satisfies Plain WLQK $\ge 1/2$ via $\mu_H \in \Delta(\mathcal{Q}(H))$.

Then $C$ unconditionally satisfies `StrongSim(C)`.

**Proof:**
For each $Q' \in \mathrm{supp}(\mu_H)$, define the set of vertices of $I$ not 2-dominated by $Q'$ in $C$:
$$A(Q') := \{u \in I : u \notin N^+_C[Q'] \cup N^+_C(N^+_C(Q'))\}.$$
Let $q_0 := \Pr_{Q' \sim \mu_H}[A(Q') = \emptyset]$, $q_1 := 1 - q_0$, and for each $u \in I$ let $p_3(u) := \Pr_{Q' \sim \mu_H}[u \in A(Q')]$.

1. **Key structural claim (every superset $A(Q') \subseteq B \subseteq I$ is a QK of $C$ when $A(Q') \neq \emptyset$):**
   If $u \in A(Q')$, then $u$ has no in-neighbor in $N^+_H[Q']$. Since every vertex of $I$ is adjacent to every vertex of $V(H)$, $u \to v$ for **every** $v \in N^+_H[Q']$. Hence $A(Q')$ 1-dominates all of $N^+_H[Q']$. Since $Q' \in \mathcal{Q}(H)$, $N^+_H[Q']$ 1-dominates $V(H) \setminus N^+_H[Q']$, so $A(Q')$ 2-dominates all of $V(H)$. Moreover, every $u' \in I \setminus A(Q')$ is 2-dominated by $Q'$ in $C$; since $I$ is independent, $u'$ cannot have an in-neighbor in $I$, so $u'$ must have an in-neighbor in $N^+_H[Q'] \subseteq N^+_C(A(Q'))$, hence $A(Q')$ 2-dominates $I \setminus A(Q')$. Since $I$ is independent, every $B$ with $A(Q') \subseteq B \subseteq I$ is independent and 2-dominates all of $V(C)$, so $B \in \mathcal{Q}(C)$.

2. **Probability bounds:** Since $C$ is source-free and $I$ is independent, each $u \in I$ has an in-neighbor $v_u \in V(H)$. Whenever $v_u \in N^+_H[Q']$, $u$ is 2-dominated by $Q'$, so $u \notin A(Q')$. Thus $p_3(u) \le 1 - \Pr[v_u \in N^+_H[Q']] \le 1/2$. Also $\{A(Q') = \emptyset\}$ and $\{u \in A(Q')\}$ are disjoint, so $q_0 + p_3(u) \le 1$.

3. **Exact $\gamma$-mixing and $\alpha_u$-inflation:** Define $\gamma := 0$ if $q_0 \le 1/2$ and $\gamma := (q_0 - 1/2)/q_0 \in (0, 1/2]$ if $q_0 > 1/2$. Then:
   - $(1 - \gamma) q_0 = \min(q_0, 1/2) \le 1/2$,
   - $\gamma q_0 = \max(0, q_0 - 1/2)$, so $\gamma q_0 + p_3(u) \le 1/2$ for every $u \in I$ (using $p_3(u) \le 1/2$ when $q_0 \le 1/2$, and $q_0 + p_3(u) \le 1$ when $q_0 > 1/2$),
   - letting $p_2(u) := q_1 - p_3(u) = \Pr[A(Q') \neq \emptyset,\; u \notin A(Q')]$, we have $\gamma q_0 + p_3(u) + p_2(u) = \gamma q_0 + 1 - q_0 = 1 - \min(q_0, 1/2) \ge 1/2$.
   Hence $\alpha_u := (1/2 - \gamma q_0 - p_3(u)) / p_2(u) \in [0, 1]$ (or $0$ if $p_2(u) = 0$) is well-defined.

   Sample $Q' \sim \mu_H$:
   - If $A(Q') = \emptyset$: output $Q = I$ with probability $\gamma$, and $Q = Q'$ with probability $1 - \gamma$. (Both lie in $\mathcal{Q}(C)$.)
   - If $A(Q') \neq \emptyset$: sample $U \sim \mathrm{Unif}[0, 1]$ and output $Q = A(Q') \cup \{u \in I \setminus A(Q') : U < \alpha_u\} \in \mathcal{Q}(C)$.

4. **Marginal verification:**
   - For $u \in I$: $\Pr[u \in Q] = \gamma q_0 + p_3(u) + \alpha_u p_2(u) = 1/2 \le 1/2$, and $\Pr[u \in N^+_C[Q]] \ge \Pr[u \in Q] = 1/2$.
   - For $v \in V(H)$: $\Pr[v \in Q] = (1 - \gamma)\Pr[A(Q') = \emptyset,\; v \in Q'] \le (1 - \gamma) q_0 \le 1/2$. For coverage, $v \in N^+_C[I]$ always, $N^+_H[Q'] \subseteq N^+_C[Q']$, and when $A(Q') \neq \emptyset$, $N^+_H[Q'] \subseteq N^+_C(A(Q')) \subseteq N^+_C[Q]$. Hence:
     $$\Pr[v \in N^+_C[Q]] \ge \gamma q_0 + (1 - \gamma)\Pr[A(Q') = \emptyset,\; v \in N^+_H[Q']] + \Pr[A(Q') \neq \emptyset,\; v \in N^+_H[Q']] \ge \Pr_{Q' \sim \mu_H}[v \in N^+_H[Q']] \ge \frac{1}{2}. \qquad \square$$

---

### Theorem C (Unconditional `StrongSim(D)` for All Source-Free Complete Multipartite Digraphs)
**Statement:** Every finite loopless source-free complete multipartite digraph $C = I_1 \sqcup \dots \sqcup I_k$ ($k \ge 2$, arbitrary part sizes, orientations, and digons) satisfies `StrongSim(C)`.

**Proof (Strong Induction on $k \ge 2$):**
Define the quotient digraph $S$ on $\{1, \dots, k\}$ by $i \to_S j \iff I_j \subseteq N^+_C(I_i)$.
- **$S$ is semicomplete:** For $i \neq j$, if $I_j \not\subseteq N^+_C(I_i)$ and $I_i \not\subseteq N^+_C(I_j)$, then $\exists v \in I_j$ with no in-neighbor in $I_i$ and $\exists u \in I_i$ with no in-neighbor in $I_j$, contradicting that $u$ and $v$ are adjacent in $C$.
- **Case 1 ($S$ is source-free):** Apply Lane 119 Theorem 1 to $S$ to obtain $\lambda_S \in \Delta(\mathrm{Kings}(S))$ satisfying `StrongSim(S)`. Output $Q = I_j$ with probability $\lambda_S(j)$. Every king $j$ of $S$ gives $I_j \in \mathcal{Q}(C)$ (for $i \neq j$, either $j \to_S i$ so $I_i \subseteq N^+_C(I_j)$, or $j \to_S r \to_S i$ so $I_j$ 2-dominates $I_i$). For every $v \in I_i$, $\Pr[v \in Q] = \lambda_S(i) \le 1/2$ and $\Pr[v \in N^+_C[Q]] \ge \Pr_{j \sim \lambda_S}[i \in N^+_S[j]] \ge 1/2$.
- **Case 2 ($S$ has a source $s$):** Since $S$ is semicomplete, $s$ is the unique source of $S$, so $s \to_S j$ for all $j \neq s$, meaning $N^+_C[I_s] = V(C)$ ($I_s$ is an out-kernel of $C$). Let $H = C - I_s$, a complete $(k-1)$-partite digraph. If $k - 1 = 1$, $H$ is an independent set with Plain WLQK $= 1$ via $\delta_{V(H)}$; if $k - 1 \ge 2$, since complete multipartite digraphs are hereditary, the induction hypothesis + Theorem A + Lemma B2 yield Plain WLQK $\ge 1/2$ on $H$. Applying **Theorem D** to $C = I_s \bowtie H$ proves `StrongSim(C)`. $\square$

### Corollary E (Depth-2 Cographs & Hybrid SCC Closure)
By Theorem A, every source-free digraph whose non-trivial SCCs each belong to {complete multipartite (all depth-2 cographs), quasi-transitive, 2-OKP, directed cographs} satisfies `StrongSim(D)` (and hence arbitrary-sink Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$).

---

## 4. Remaining Open Frontiers & Exact Obstructions

1. **Depth $\ge 3$ Cographs ($C = H_1 \bowtie \dots \bowtie H_k$, non-uniform cross-arcs):**
   - Restricting to $\mathcal{Q}(C) \cap (\mathcal{Q}(D_1) \cup \mathcal{Q}(D_2))$ fails even at $n = 4$ ($C_4^{\text{rest}}$: 14 / 3,200 random SC cographs).
   - For arbitrary $H_i$ with out-kernels $K_i$, the quotient $i \to_S j \iff K_j \subseteq N^+_C(K_i)$ is still semicomplete, but distance-2 in $S$ ($K_j \to K_r \to K_i \to V(H_i)$) creates a distance-3 barrier to $V(H_i) \setminus K_i$.
   - Yet exact-LP testing found **0 / 3,200** general SC cograph failures and **0 / 572** explicit depth $\ge 3$ SC cograph failures (min $\beta_{\text{strong}} = 1/2$).

2. **$\Delta^-(D) \le 3$ & 3-Acyclic Cores:**
   - By Harutyunyan–Mohar's Digraph Brooks' Theorem (2011), every digraph with $\Delta^-(D) \le 3$ has $\vec{\chi}(D) \le 3$ unless it contains $K_4^{\leftrightarrow}$ (which is semicomplete and satisfies `StrongSim` with $\beta_{\text{strong}} = 3/4$). Thus proving `StrongSim(C)` for all strongly connected 3-acyclic digraphs immediately closes `StrongSim(D)` and arbitrary-sink Full Integral SQK for all $\Delta^-(D) \le 3$ digraphs.
   - Exact-LP search & SA found **0 / 9,618** failures for SC $\Delta^- \le 3$, **0 / 3,200** for SC $\Delta^+ \le 3$, and **0 / 2,300** for SC 3-acyclic ($P_7$ has exact $\beta_{\text{strong}} = 4/7$).

3. **Generalizing Lane 119's $(k^*, k_2)$ Dual Beyond Semicomplete — Disjoint-Pair `StrongSim`:**
   - **Sharp Obstruction ($C_6^* = I_1 \bowtie T_3$):** Fixing $Q_1 = Q^*$ (max-$w$-coverage QK) fails when $Q^*$ has no disjoint QK in $\mathcal{Q}(C)$ (12 / 150,000 general SC pairs, and explicitly $Q^* = I_1$ on $C_6^*$).
   - **Disjoint-Pair `StrongSim`:** Allowing $(Q_1, Q_2)$ to be *any* disjoint pair of QKs (depending only on $w$, independent of $c$) with $w(N^+[Q_1]) + w(N^+[Q_2]) \ge w(V)$ immediately implies `StrongSim(D)` and survived **6,432 / 6,432** adversarial exact-LP SA evaluations on general SC cores ($n = 4 \dots 10$, min $\beta_{\text{dp}} = 1/2$).

---

## 5. Verification & Artifacts

- `verify_all.py` (exact `Fraction` arithmetic, exit code 0):
  - Suite 1: 60 multi-SCC + 50 Forced-Seed $(C, A_1)$ + 50 DAG 2-QK instances (Lane 122 Thm A).
  - Suite 2: 500 Lemma B1 instances (Case 1: 360, Case 2: 137, Case 3: 3) + 40 Theorem B quasi-transitive compositions.
  - Suite 3: 144 complete $k$-partite digraphs (Case 1: 122, Case 2: 22) for Theorem C + 50 non-multipartite joins for Theorem D.
  - Suite 4: Exact certificates for $C_6^*$, $P_7$, and $C_4^{\text{rest}}$.
- C++17 search sources: `probe_cograph_d3_dual.cpp`, `diagnose_cograph_and_dual.cpp`, `probe_multipartite_and_cograph.cpp`, `sa_disjpair_and_classes.cpp`.
- Zero tracked repository files modified.
