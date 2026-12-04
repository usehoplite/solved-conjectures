# Lane Report: Audit of Lane 134, Complete-Join `StrongSim` & Integral SQK Lifting, and the $\Delta^-(D) \le 4$ Arbitrary-Sink Barrier

**Directory:** `scratch/sqk-lane-cograph-join-and-din4-integral/` (zero tracked repository file modifications)  
**Verifier:** `verify_all.py` (100% pure exact integer / `fractions.Fraction`, exit code `0`)

---

## Executive Summary

| Target | Status | Main Result |
|---|---|---|
| **Target 1.1:** Independent Audit of Lane 134 (`sc_6dffb4a3ccbe9f18849cd4e3a00823517bb574c427a844bcb9935890fdc76b16`) Thms 1.3, 2.1, 2.2 | **PROVED (100% Airtight)** | All three theorems verified line by line across all digon, sink, source, and mixed-arc edge cases; exact `Fraction` lifts confirmed in Suite 1 (80/80). |
| **Target 1.2:** Complete-Join / Arbitrary-Depth Cograph `StrongSim(D)` | **PROVED NEW Thm 2.3; general depth $\ge 3$ still open** | **Theorem 2.3 (Stochastic-Cover Complete-Join Lifting):** strictly generalizes Lane 134 Thms 2.1 & 2.2 to non-semicomplete (even empty!) $S_{\mathrm{QK}}$ via minimax equilibrium of $M_{ij} = \alpha_{i\to j} - 1/2$ whenever $v(M) \ge 0$ (in particular $\alpha_{i\to j} + \alpha_{j\to i} \ge 1$). |
| **Target 1.3:** Direct Integral SQK ($\lvert Q\rvert \le \lfloor n/2\rfloor$) for Complete Joins | **PROVED NEW Thm 3.1; Case 4 open** | **Theorem 3.1** proves Full Integral SQK lifting across arbitrary complete joins $C = H_1 \bowtie \dots \bowtie H_k$ (digons, sinks, mixed cross-arcs) in 6 regimes (balanced parts, source-free heavy part, independent heavy part, $\lvert S_1\rvert - \lvert N^+_{H_1}(S_1)\rvert \le m_2$, source-dominating $V(H_2') \subseteq N^+_C(S_1)$, and `Plain WLQK >= 1/2` light part with $\lvert B\rvert \le \lfloor n/2\rfloor$ or source-free $C[B]$). Closes all arbitrary-depth cographs with source-free heavy joins; isolates exact remaining Case 4 ($U_P \neq \emptyset$, $\lvert S_1\rvert > \lvert N^+_{H_1}(S_1)\rvert + m_2$, no QK in $H_2'$). |
| **Target 2:** Arbitrary-Sink $\Delta^-(D) \le 4$ Integral SQK | **PROVED Barrier Thm 4.1 + Sharp Refutations Thm 4.2 + $\Delta^- \le 1$ Closure** | **Theorem 4.1 (Exact Sink-Weight Barrier):** Full Integral SQK on arbitrary-sink $\Delta^-(D) \le d$ implies `Plain WLQK >= 1/2` on all sink-free $\Delta^-(D) \le d$ digraphs (which is currently open already at oriented SC $\Delta^- \le 3$, $n \ge 8$). **Theorem 4.2:** Theorem U+ fails with sinks at **every** $\Delta^-(D) \ge 2$ ($n = 15$ digon, $n = 40$ oriented at $\Delta^- = 2$; $n = 15$ digon and $n = 35$ with $d^-(z) = 2$ at $\Delta^- = 4$). At $\Delta^-(D) \le 1$, `StrongSim(D)` (and Full Integral SQK) holds unconditionally for arbitrary digons & sinks. |

---

## 1. Independent Line-by-Line Audit of Lane 134 Theorems 1.3, 2.1, and 2.2 (PROVED AIRTIGHT)

All definitions allow arbitrary finite loopless digraphs with digons and sinks. A distribution $\mu$ over $\mathcal{Q}(D)$ witnesses `StrongSim(D)` if $\Pr_{Q \sim \mu}[v \in Q] \le 1/2$ and $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$ for every $v \in V(D)$. For a digraph $H$ with source set $S = \mathrm{Src}(H)$, a distribution $\lambda$ over independent sets $Q \subseteq V(H)$ that 2-dominate $V(H) \setminus S$ inside $H$ witnesses Forced-Seed `StrongSim(H, S)` if $\Pr_{Q \sim \lambda}[v \in Q] \le 1/2$ and $\Pr_{Q \sim \lambda}[v \in N^+_H[Q]] \ge 1/2$ for every $v \in V(H)$ (which automatically forces $\Pr[s \in Q] = 1/2$ for all $s \in S$).

### 1.1 Audit of Theorem 1.3 (3-Cycle Fan / Out-Degree-1 $w$-Dominating Reduction)
**Statement.** Let $\mathcal{F}$ be any hereditary class of digraphs (arbitrary digons & sinks), $D \in \mathcal{F}$ source-free, and $v \in V(D)$ satisfy $N^+_D(v) = \{w\}$ and $N^-_D(v) \subseteq N^+_D(w)$. Then Forced-Seed `StrongSim(D - {v}, Src(D - {v}))` implies `StrongSim(D)`.

**Line-by-Line Audit (100% Airtight):**
1. *Automatic non-digon at $(v, w)$:* Since $D$ is loopless, $w \notin N^+_D(w) \supseteq N^-_D(v)$, so $w \not\to v$.
2. *Source set of $H := D - \{v\}$:* Since $N^+_D(v) = \{w\}$, every $x \in V(H) \setminus \{w\}$ has $N^-_H(x) = N^-_D(x) \neq \emptyset$. Thus $S := \mathrm{Src}(H) = \{w\}$ if $d^-_D(w) = 1$, and $S = \emptyset$ if $d^-_D(w) \ge 2$.
3. *Partition of $\mathrm{supp}(\lambda)$:* Partition $\mathrm{supp}(\lambda)$ into three disjoint events:
   - $E_1 = \{Q : Q \cap N^-_D(v) \neq \emptyset\}$ (mass $p_1$),
   - $E_2 = \{Q : w \in Q\}$ (mass $p_2 \le 1/2$; disjoint from $E_1$ because $N^-_D(v) \subseteq N^+_D(w)$ and $Q$ is independent!),
   - $E_3 = \{Q : w \notin Q \text{ and } Q \cap N^-_D(v) = \emptyset\}$ (mass $p_3 = 1 - p_1 - p_2$).
   Let $E_{\mathrm{bad}} = \{Q \in E_3 : v \notin N^+_D[Q] \cup N^{++}_D(Q)\}$ (mass $q_{\mathrm{bad}}$).
4. *Key bounds:* Fix any $u \in N^-_D(v) \neq \emptyset$ (exists since $D$ is source-free). For every $Q \in E_{\mathrm{bad}}$, $u \notin N^+_H[Q]$ (otherwise $v$ is 1- or 2-dominated via $u \to v$), so $q_{\mathrm{bad}} \le \Pr[u \notin N^+_H[Q]] \le 1/2$. Also $p_1 + p_3 = 1 - p_2 \ge 1/2$.
5. *Exact fractional lift (crucial when $d^-_D(w) \ge 2$ and $p_3 > 1/2$):*
   - On $E_1 \cup E_2$, keep $\tilde{Q} = Q$.
   - On $E_{\mathrm{bad}}$, set $\tilde{Q} = Q \cup \{v\}$ with probability $1$.
   - On $E_3 \setminus E_{\mathrm{bad}}$, set $\tilde{Q} = Q \cup \{v\}$ with probability $\theta = 1$ if $p_3 \le 1/2$, and $\theta = \frac{1/2 - q_{\mathrm{bad}}}{p_3 - q_{\mathrm{bad}}} \in [0, 1)$ if $p_3 > 1/2$ (keeping $\tilde{Q} = Q$ with probability $1 - \theta$).
   Note that if $S = \{w\}$ ($d^-_D(w) = 1$), then $p_2 = \Pr[w \in Q] = 1/2$, so $p_3 \le 1/2$ and $\theta = 1$ automatically — guaranteeing $v \in \tilde{Q}$ on all of $E_3$ so $w$ is 1-dominated via $v \to w$!
6. *Verification:* Every $\tilde{Q}$ is independent in $D$ and 2-dominates all of $V(D)$ (on $E_2$, $w \to u \to v$ 2-dominates $v$; on $E_1$, $u' \to v \to w$ 2-dominates $v$ and $w$; on $E_3 \setminus E_{\mathrm{bad}}$, $v$ is already 2-dominated by $Q$ and $S = \emptyset$). Probabilities: $\Pr[v \in \tilde{Q}] = \min(p_3, 1/2) \le 1/2$ and $\Pr[v \in N^+_D[\tilde{Q}]] = p_1 + \min(p_3, 1/2) = \min(p_1 + p_3, p_1 + 1/2) \ge 1/2$; for $x \in V(H)$, $\Pr[x \in \tilde{Q}] = \Pr[x \in Q] \le 1/2$ and $\Pr[x \in N^+_D[\tilde{Q}]] \ge \Pr[x \in N^+_H[Q]] \ge 1/2$. **100% Airtight.**

### 1.2 Audit of Theorem 2.1 (Dominating-Side Complete-Join Lifting)
**Statement.** Let $C = H_1 \bowtie H_2$ be source-free (arbitrary digons & sinks) with $H_1$ non-independent, $V(H_2) \subseteq N^+_C(u)$ for all $u \in V(H_1)$, and $H_1$ satisfying Forced-Seed `StrongSim(H_1, Src(H_1))` via $\mu_1$. Then $\mu_1$ itself witnesses `StrongSim(C)`.

**Line-by-Line Audit (100% Airtight):**
1. *Non-emptiness:* Because $H_1$ has at least one arc $a \to b$, $b \notin \mathrm{Src}(H_1)$, so every $Q \in \mathrm{supp}(\mu_1)$ must 2-dominate $b$ and hence $Q \neq \emptyset$. (Sharp: if $H_1 = I_m$ is independent, $\emptyset \in \mathrm{supp}(\mu_1)$ with weight $1/2$ fails to 2-dominate $H_2$.)
2. *2-domination of $\mathrm{Src}(H_1)$ and $V(H_2)$:* Pick $q \in Q \subseteq V(H_1)$. Since $V(H_2) \subseteq N^+_C(q)$, every $y \in V(H_2)$ is 1-dominated by $Q$. For any $s \in \mathrm{Src}(H_1)$, since $C$ is source-free and $N^-_{H_1}(s) = \emptyset$, there exists $y \in V(H_2)$ with $y \to s$, giving the 2-path $q \to y \to s$.
3. *Probabilities:* Every $u \in V(H_1)$ retains $\Pr[u \in Q] \le 1/2$ and $\Pr[u \in N^+_C[Q]] \ge \Pr[u \in N^+_{H_1}[Q]] \ge 1/2$; every $y \in V(H_2)$ has $\Pr[y \in Q] = 0 \le 1/2$ and $\Pr[y \in N^+_C[Q]] = 1 \ge 1/2$. **100% Airtight.**

### 1.3 Audit of Theorem 2.2 (QK-Quotient Semicomplete Lifting)
**Statement.** Let $C = H_1 \bowtie \dots \bowtie H_k$ ($k \ge 2$) have source-free `StrongSim` parts $H_i$ with distributions $\lambda_i$ over $\mathcal{Q}(H_i)$ such that the QK-quotient $S_{\mathrm{QK}}$ ($i \to j \iff \forall Q \in \mathrm{supp}(\lambda_i),\, V(H_j) \subseteq N^+_C(Q)$) is source-free and semicomplete. Then `StrongSim(C)` holds.

**Line-by-Line Audit (100% Airtight):**
1. *Critical dependency on Half-Self Semicomplete (Lane 122 Lemma B1):* Every source-free semicomplete digraph $S$ (including digons) has a distribution $p$ over its kings $\{i\}$ satisfying $p(j) \le 1/2$ and the **half-self** bound $\frac{1}{2}p(j) + \sum_{i \to j} p(i) \ge 1/2$ for all $j \in V(S)$ (obtained either from $p(a) = p(b) = 1/2$ if a digon $a \leftrightarrow b$ has $d^-_S(a) = d^-_S(b) = 1$, or from the bipartisan equilibrium of a source-free spanning tournament $T \subseteq S$).
2. *2-domination:* For $i \in \mathrm{supp}(p)$ (a king of $S_{\mathrm{QK}}$) and $Q \in \mathrm{supp}(\lambda_i)$, $Q$ 2-dominates $H_i$ internally, 1-dominates $H_j$ whenever $i \to j$, and if $i \not\to j$, there exists $r$ with $i \to r \to j$; picking any $Q_r \in \mathrm{supp}(\lambda_r)$, each $u \in V(H_j)$ has $x \in Q_r \subseteq V(H_r) \subseteq N^+_C(Q)$ with $x \to u$, giving a 2-path from $Q$ to $u$.
3. *Probabilities:* For $u \in V(H_j)$, $\Pr_\mu[u \in Q] = p(j)\Pr_{\lambda_j}[u \in Q] \le \frac{1}{4} \le \frac{1}{2}$, and $\Pr_\mu[u \in N^+_C[Q]] \ge \frac{1}{2}p(j) + \sum_{i \to j} p(i) \ge \frac{1}{2}$. **100% Airtight.**

---

## 2. Target 1.2 — NEW Theorem 2.3 (Stochastic-Cover Complete-Join Lifting for `StrongSim(C)`)

**Theorem 2.3 (PROVED — Arbitrary Depth, Digons & Sinks, Non-Semicomplete $S_{\mathrm{QK}}$).**  
Let $C = H_1 \bowtie \dots \bowtie H_k$ ($k \ge 2$) be any source-free complete join (arbitrary mixed cross-arcs, digons, and sinks). Suppose each part $H_i$ admits a probability distribution $\lambda_i$ supported on $\mathcal{Q}(C) \cap 2^{V(H_i)}$ (not requiring $H_i$ to be source-free) satisfying $\Pr_{Q \sim \lambda_i}[u \in Q] \le 1/2$ and $\Pr_{Q \sim \lambda_i}[u \in N^+_{H_i}[Q]] \ge 1/2$ for all $u \in V(H_i)$. For each $i \neq j$, define
$$\alpha_{i \to j} := \min_{y \in V(H_j)} \Pr_{Q \sim \lambda_i}[y \in N^+_C(Q)] \in [0, 1],$$
and form the $k \times k$ matrix $M$ with $M_{ii} = 0$ and $M_{ij} = \alpha_{i \to j} - \frac{1}{2}$ for $i \neq j$. If the zero-sum game value $v(M) = \max_{p \in \Delta_k} \min_{j} \sum_{i=1}^k p_i M_{ij} \ge 0$ — in particular, **whenever $\alpha_{i \to j} + \alpha_{j \to i} \ge 1$ for all $i \neq j$** — then $\mu := \sum_{i=1}^k p_i^* \lambda_i$ (for any maximin $p^* \in \Delta_k$) witnesses `StrongSim(C)`.

**Proof.**
1. If $\alpha_{i \to j} + \alpha_{j \to i} \ge 1$ for all $i \neq j$, then $M + M^T \ge 0$ entrywise, so for any $p \in \Delta_k$, $p^T M p = \frac{1}{2} p^T (M + M^T) p \ge 0$, whence by the Minimax Theorem $v(M) \ge 0$.
2. Since $\mathrm{supp}(\lambda_i) \subseteq \mathcal{Q}(C)$, $\mu = \sum_{i=1}^k p_i^* \lambda_i$ is supported on $\mathcal{Q}(C)$.
3. For every $u \in V(H_j)$, $\Pr_{Q \sim \mu}[u \in Q] = p_j^* \Pr_{Q \sim \lambda_j}[u \in Q] \le 1 \cdot \frac{1}{2} = \frac{1}{2}$.
4. For every $u \in V(H_j)$, using $\sum_{i \neq j} p_i^* (\alpha_{i \to j} - 1/2) = \sum_{i=1}^k p_i^* M_{ij} \ge v(M) \ge 0$,
   $$\Pr_{Q \sim \mu}[u \in N^+_C[Q]] \ge \frac{1}{2} p_j^* + \sum_{i \neq j} p_i^* \alpha_{i \to j} = \frac{1}{2} + \sum_{i \neq j} p_i^* \left(\alpha_{i \to j} - \frac{1}{2}\right) \ge \frac{1}{2}. \qquad \square$$

**Strict Generalization Witness (Verified in Suite 2):** The $n = 12$ complete join $C = C_4 \bowtie C_4 \bowtie C_4$ with cross-arcs $u \to v \iff (u \bmod 2) = (v \bmod 2)$ (between $H_i, H_j$, $i < j$) has **empty** $S_{\mathrm{QK}}$ (zero arcs, so Lane 134 Thms 2.1 and 2.2 both fail), yet $\alpha_{i \to j} = 1/2$ for all $i \neq j$ ($\alpha_{i \to j} + \alpha_{j \to i} = 1$), so Theorem 2.3 yields `StrongSim(C)` with $p^* = (1/3, 1/3, 1/3)$.

**Open Frontier for Target 1.2:** Full unconditional `StrongSim(D)` for arbitrary-depth directed cographs (when $H_i$ may have sources and $v(M) < 0$ or some $\lambda_i$ contains non-QKs of $C$) remains open. Empirical C++17 search (not proof): 0 / 6,075 random complete joins ($n = 5 \dots 11$) failed `StrongSim(C)`; 2,312 / 2,312 random out-kernel-free depth-3 SC cographs ($n = 6 \dots 10$) had 3 pairwise disjoint QKs.

---

## 3. Target 1.3 — NEW Theorem 3.1 (Direct Integral SQK Complete-Join Lifting)

We first establish two elementary, class-general lemmas.

**Lemma 3.A (2-Line Forced-Seed Integral SQK).** Let $\mathcal{F}$ be any hereditary class of digraphs in which every source-free $D' \in \mathcal{F}$ of order $< n$ has a QK of size $\le \lfloor \lvert V(D')\rvert / 2\rfloor$. Then every $H \in \mathcal{F}$ of order $m < n$ (with arbitrary source set $S = \mathrm{Src}(H)$) admits two independent sets $Q_A, Q_B \subseteq V(H)$ such that $Q_A \in \mathcal{Q}(H)$ (2-dominates all of $V(H)$), $Q_B$ 2-dominates $V(H) \setminus S$ inside $H$, and $\lvert Q_A\rvert + \lvert Q_B\rvert \le m$ (hence $\min(\lvert Q_A\rvert, \lvert Q_B\rvert) \le \lfloor m/2\rfloor$).

*Proof.* Induction on $m$. If $S = \emptyset$, take $Q_A = Q_B$ to be a QK of $H$ of size $\le \lfloor m/2\rfloor$. If $S \neq \emptyset$, let $H_1 = H - N^+_H[S]$ and take $Q'_A \subseteq V(H_1)$ 2-dominating $V(H_1) \setminus \mathrm{Src}(H_1)$ with $\lvert Q'_A\rvert \le \lfloor \lvert V(H_1)\rvert/2\rfloor$ (every $x \in \mathrm{Src}(H_1)$ has an in-neighbor in $N^+_H(S)$, so $Q_A := S \cup Q'_A \in \mathcal{Q}(H)$). Let $S_1 = \mathrm{Src}(H - S) \subseteq N^+_H(S)$, $H_2 = (H - S) - N^+_{H-S}[S_1]$, and take $Q'_B \subseteq V(H_2)$ 2-dominating $V(H_2) \setminus \mathrm{Src}(H_2)$ with $\lvert Q'_B\rvert \le \lfloor \lvert V(H_2)\rvert/2\rfloor$; then $Q_B := S_1 \cup Q'_B$ is independent and 2-dominates $V(H) \setminus S$. Finally,
$$\lvert Q_A\rvert + \lvert Q_B\rvert \le \frac{m + \lvert S\rvert - \lvert N^+_H(S)\rvert}{2} + \frac{m - \lvert S\rvert + \lvert S_1\rvert - \lvert N^+_{H-S}(S_1)\rvert}{2} \le m,$$
since $\lvert S_1\rvert \le \lvert N^+_H(S)\rvert$. $\square$

**Lemma 3.B (3-Line $X$-Coverage Lemma).** Let $C = H_1 \bowtie H_2'$ be a complete join and $X \subseteq V(H_1)$ be any 1-dominating set of $H_1$ (i.e., $V(H_1) \subseteq X \cup N^+_{H_1}(X)$). Set $U := V(H_2') \setminus N^+_C(X)$. If $U \neq \emptyset$, then **every** QK $Q_2$ of $C[U]$ (which exists by Chvátal–Lovász 1974) is a QK of $C$ with $\lvert Q_2\rvert \le \lvert U\rvert \le \lvert V(H_2')\rvert$.

*Proof.* Pick any $y \in Q_2 \subseteq U$. Since $y \notin N^+_C(X)$ and $C = H_1 \bowtie H_2'$ is a complete join, $y \to x$ for all $x \in X$. Thus $y$ 1-dominates $X$ and 2-dominates $V(H_1) \setminus X \subseteq N^+_{H_1}(X)$. For every $z \in V(H_2') \setminus U$, there exists $x \in X$ with $x \to z$, so $y \to x \to z$ 2-dominates $z$. Finally $Q_2$ 2-dominates $U$ internally and is independent in $C$. $\square$

**Theorem 3.1 (PROVED — Direct Integral SQK Complete-Join Lifting, Arbitrary Digons & Sinks).**  
Let $\mathcal{F}$ be any hereditary class in which every source-free $D' \in \mathcal{F}$ of order $< n$ has a QK of size $\le \lfloor \lvert V(D')\rvert/2\rfloor$, and let $C = H_1 \bowtie \dots \bowtie H_k \in \mathcal{F}$ ($k \ge 2$) be source-free of order $n$, with $\lvert V(H_1)\rvert = m_1 \ge \dots \ge \lvert V(H_k)\rvert$, $H_2' := C - V(H_1)$, $m_2 := \lvert V(H_2')\rvert = n - m_1$, and $S_1 := \mathrm{Src}(H_1)$. Then $C$ has a QK $Q$ of size $\lvert Q\rvert \le \lfloor n/2\rfloor$ in every one of the following six regimes:
1. **Balanced parts ($m_1 \le \lfloor n/2\rfloor$):** Every QK of $C$ lies inside a single $H_i$, hence has size $\le m_1 \le \lfloor n/2\rfloor$ (no induction needed).
2. **Source-free heavy part ($S_1 = \emptyset$):** Lemma 3.A gives $Q_1 \in \mathcal{Q}(H_1)$ with $\lvert Q_1\rvert \le \lfloor m_1/2\rfloor \le \lfloor n/2\rfloor$; apply Lemma 3.B to $X = N^+_{H_1}[Q_1]$.
3. **Small-source heavy part ($\lvert Q_A\rvert \le \lfloor n/2\rfloor$, in particular whenever $\lvert S_1\rvert - \lvert N^+_{H_1}(S_1)\rvert \le m_2$):** Apply Lemma 3.B to $X = N^+_{H_1}[Q_A]$.
4. **Independent heavy part ($H_1 = I_{m_1}$):** Pick minimal $P \subseteq I_{m_1}$ with $N^+_C(P) \cap V(H_2') = N^+_C(I_{m_1}) \cap V(H_2')$ ($\lvert P\rvert \le m_2 \le \lfloor n/2\rfloor$). If $U := V(H_2') \setminus N^+_C(P) \neq \emptyset$, any QK of $C[U]$ is a QK of $C$ of size $\le m_2$; if $U = \emptyset$, $P$ 1-dominates $V(H_2')$ and hence 2-dominates $I_{m_1}$ (as $C$ is source-free), so $P \in \mathcal{Q}(C)$.
5. **Source-dominating heavy part ($V(H_2') \subseteq N^+_C(S_1)$):** Pick minimal $P \subseteq S_1$ covering $V(H_2')$ ($\lvert P\rvert \le m_2$). Let $H_1' = H_1 - N^+_{H_1}[P]$ and let $Q'$ be the smaller of $(Q_A', Q_B')$ from Lemma 3.A on $H_1'$ ($\lvert Q'\rvert \le \lfloor (m_1 - \lvert P\rvert)/2\rfloor$). Then $Q := P \cup Q'$ is independent in $H_1$, has size $\lvert P\rvert + \lvert Q'\rvert \le \lfloor (m_1 + \lvert P\rvert)/2\rfloor \le \lfloor n/2\rfloor$, 1-dominates $V(H_2')$ (hence 2-dominates $S_1$), and 2-dominates $V(H_1) \setminus S_1$ (every $x \in \mathrm{Src}(H_1') \setminus S_1$ has an in-neighbor in $N^+_{H_1}(P)$).
6. **`Plain WLQK >= 1/2` light part $H_2'$ with $\lvert B\rvert \le \lfloor n/2\rfloor$ or $C[B]$ source-free** (where $B := \{u \in V(H_1) : N^-_C(u) \cap V(H_2') = \emptyset\}$): If $B \neq \emptyset$, every $b \in B$ 1-dominates $V(H_2')$ and hence 2-dominates $V(H_1) \setminus B$, so every QK of $C[B]$ is a QK of $C$ (closing $\lvert B\rvert \le \lfloor n/2\rfloor$ via Chvátal–Lovász and source-free $C[B]$ via induction). If $B = \emptyset$, sampling $Q_2 \sim \mu_2$ (`Plain WLQK >= 1/2` on $H_2'$) gives $\Pr[u \in W(Q_2)] \le 1/2$ for all $u \in V(H_1)$ where $W(Q_2) = V(H_1) \setminus N^+_C(N^+_{H_2'}[Q_2])$, so $\exists Q_2$ with $\lvert W(Q_2)\rvert \le \lfloor m_1/2\rfloor \le \lfloor n/2\rfloor$; if $W(Q_2) = \emptyset$ then $Q_2 \in \mathcal{Q}(C)$, else any QK of $C[W(Q_2)]$ is a QK of $C$ of size $\le \lvert W(Q_2)\rvert \le \lfloor n/2\rfloor$. $\square$

**Corollary 3.2 (Arbitrary-Depth Source-Free-Node Cographs).** Every arbitrary-depth directed cograph (arbitrary digons & sinks) whose heavy co-components are source-free satisfies Full Integral SQK ($\lvert Q\rvert \le \lfloor n/2\rfloor$).

**Exact Remaining Open Subcase (Case 4):** Complete joins with $m_1 > \lfloor n/2\rfloor \ge m_2$, zero QKs in $H_2'$, $\lvert S_1\rvert > \lvert N^+_{H_1}(S_1)\rvert + m_2$, and $U_P := V(H_2') \setminus N^+_C(S_1) \neq \emptyset$ (and $\lvert B\rvert > \lfloor n/2\rfloor$ with $C[B]$ having sources). Empirical C++17 search (not proof): 0 / 4,991 heavy-side source-bearing complete joins failed SQK; 0 / 30,697 failed when adding $C[U_0]$ check; 0 / 1,004 no-QK-in-$H_2$ joins failed $\min_{Q_2} \lvert W(Q_2)\rvert$.

---

## 4. Target 2 — Arbitrary-Sink $\Delta^-(D) \le 4$: Exact Barrier, Sharp Theorem U+ Refutations, & $\Delta^-(D) \le 1$ Closure

### 4.1 Exact Sink-Weight Barrier Theorem (PROVED)
**Theorem 4.1 (Exact Sink-Weight Barrier).** Let $\mathcal{F}$ be any hereditary class of digraphs closed under attaching private in-degree-1 sinks (including $\Delta^-(D) \le d$ for every $d \ge 1$, both oriented and with arbitrary digons).
1. If every arbitrary-sink source-free $D \in \mathcal{F}$ satisfies Full Integral SQK ($\lvert Q\rvert \le \lfloor \lvert V(D)\rvert/2\rfloor$), then every sink-free $D_0 \in \mathcal{F}$ satisfies **`Plain WLQK >= 1/2`** (for all $w \in \mathbb{R}_{\ge 0}^{V(D_0)}$, $\exists Q_0 \in \mathcal{Q}(D_0)$ with $w(N^+_{D_0}[Q_0]) \ge \frac{1}{2}w(V(D_0))$).
2. Conversely, if every sink-free $D_0 \in \mathcal{F}$ satisfies `StrongSim(D_0)`, then by Lane 122 Theorem A every arbitrary-sink source-free $D \in \mathcal{F}$ satisfies `StrongSim(D)` and hence Full Integral SQK.

*Proof of (1).* Let $D_0 \in \mathcal{F}$ be source-free of order $m$ and $w: V(D_0) \to \mathbb{Z}_{\ge 0}$ with $W = \sum_v w(v) > 0$. Fix an integer $M > m$ and form $D_M \in \mathcal{F}$ of order $n_M = m + M W$ by attaching $M w(v)$ new private sinks ($d^-(z) = 1, d^+(z) = 0$) to each $v \in V(D_0)$. Let $Q \in \mathcal{Q}(D_M)$ satisfy $\lvert Q\rvert \le \lfloor n_M/2\rfloor \le (m + MW)/2$. Since sinks have out-degree $0$, $Q_0 := Q \cap V(D_0) \in \mathcal{Q}(D_0)$. Every private sink of any $v \notin N^+_{D_0}[Q_0]$ is uncovered by $Q_0$ and must lie in $Q$, so
$$\frac{m + MW}{2} \ge \lvert Q\rvert \ge M\big(W - w(N^+_{D_0}[Q_0])\big) \implies 2\,w(N^+_{D_0}[Q_0]) \ge W - \frac{m}{M} > W - 1.$$
Since both sides are integers, $2\,w(N^+_{D_0}[Q_0]) \ge W$. Rational scaling and finiteness of $\mathcal{Q}(D_0)$ extend this to all $w \in \mathbb{R}_{\ge 0}^{V(D_0)}$. $\square$

**Consequence for Arbitrary-Sink $\Delta^-(D) \le 4$:** Proving Full Integral SQK for all arbitrary-sink $\Delta^-(D) \le 4$ digraphs is **strictly at least as strong as** proving `Plain WLQK >= 1/2` for all sink-free $\Delta^-(D) \le 4$ digraphs (which subsumes oriented SC $\Delta^-(D) \le 3$, currently open for $n \ge 8$). No pure unweighted local deletion rule (like Theorem U+) can bypass this barrier.

### 4.2 Sharp Refutations of Theorem U+ with Sinks at Every $\Delta^-(D) \ge 2$ (EXACT CERTIFICATES)
**Theorem 4.2 (PROVED — Verified in Suite 4).** Theorem U+ ($\exists v \in W$ with $\Delta(v) - \lvert T(v)\rvert \le +1$) fails on sink-bearing source-free digraphs at **every** $\Delta^-(D) \ge 2$:
1. **$\Delta^-(D) = 2$, digons, $n = 15$:** $K_3^{\leftrightarrow} + 4\text{sinks}$ (each vertex of $K_3^{\leftrightarrow}$ has 4 private sinks): every $v \in W$ has $d^+(v) = 6$, $\lvert S(v)\rvert = 8$, $T(v) = \emptyset$, `min_U+_gap = +2`.
2. **$\Delta^-(D) = 2$, oriented (zero digons), $n = 40$:** 8-vertex 2-regular oriented core ($C_4 \cup \overline{C_4}$ with twisted matching $i \to 4+i$ and $4+i \to (i+1)\bmod 4$, ensuring no core vertex enters $S(v)$) $+ 4$ private sinks per vertex: every $v \in W$ has $d^+(v) = 6$, $\lvert S(v)\rvert = 8$, $T(v) = \emptyset$, `min_U+_gap = +2`.
3. **$\Delta^-(D) = 4$, digons, $n = 15$:** $K_5^{\leftrightarrow} + 2\text{sinks}$ per vertex: every $v \in W$ has $d^+(v) = 6$, $\lvert S(v)\rvert = 8$, $T(v) = \emptyset$, `min_U+_gap = +2`.
4. **$\Delta^-(D) = 4$, digons, EVERY sink has $d^-(z) = 2$, $n = 35$:** $K_5^{\leftrightarrow} + 3\text{sinks}$ per unordered pair $\{i, j\} \subset V(K_5^{\leftrightarrow})$ (30 sinks total): every $v \in W$ has $d^+(v) = 4 + 12 = 16$, $\lvert S(v)\rvert = 18$, $T(v) = \emptyset$, `min_U+_gap = +2`.

### 4.3 Sharp Positive Boundary: $\Delta^-(D) \le 1$ (PROVED)
**Proposition 4.3.** Every finite loopless source-free digraph $D$ with $\Delta^-(D) \le 1$ (arbitrary digons & arbitrary multi-layer sink trees) satisfies `StrongSim(D)` and hence Full Integral SQK.
*Proof.* Every SCC of $D$ is either a single vertex (non-initial) or a directed cycle $C_k$ ($k \ge 2$, including $K_2^{\leftrightarrow}$). Every $C_k$ satisfies `StrongSim(C_k)` (even $k$: $\frac{1}{2}\delta_{\text{even}} + \frac{1}{2}\delta_{\text{odd}}$; odd $k = 2m+1$: uniform over all cyclic shifts of $\{0, 2, \dots, 2m-2\}$, giving $\Pr[v \in Q] = \frac{m}{2m+1} < \frac{1}{2}$ and $\Pr[v \in N^+[Q]] = \frac{2m}{2m+1} \ge \frac{2}{3}$). By Lane 122 Theorem A, `StrongSim(D)` holds for all source-free $\Delta^-(D) \le 1$. $\square$

---

## 5. Artifacts & Reproducibility
- `scratch/sqk-lane-cograph-join-and-din4-integral/verify_all.py`: 4 pure exact integer/`Fraction` verification suites (exit code `0`).
- `scratch/sqk-lane-cograph-join-and-din4-integral/probe_all.cpp`, `probe_t13_and_t2.cpp`, `probe_cj_integral.cpp`, `probe_cograph_strongsim_and_integral.cpp`, `probe_okfree_cograph.cpp`: C++17 exploration probes.
- `git status -s` confirms zero tracked repository file modifications (`?? scratch/` only).
