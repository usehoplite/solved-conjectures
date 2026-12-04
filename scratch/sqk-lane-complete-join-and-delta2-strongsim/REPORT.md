# Independent Audit of Lane 137 (Theorems 2.3 & 3.1), Case 4 Analysis, and Degree-1 `StrongSim(D)` Reductions

**Artifact directory:** `scratch/sqk-lane-complete-join-and-delta2-strongsim/`  
**Exact verifier:** `scratch/sqk-lane-complete-join-and-delta2-strongsim/verify_all.py` (pure `int` / `fractions.Fraction`, zero floating point, exit code `0`).  
**Repository cleanliness:** Zero tracked repository files modified (`git status -s` shows only `?? scratch/`).

> **Source-access note:** The local file `scratch/sqk-lane-cograph-join-and-din4-integral/REPORT.md` resides in Lane 137's separate thread workspace (`thr_6e236ab0cd5840d78d3d00b653dafeaa`) and is not present in this checkout. The independent audit below is therefore performed against the exact theorem statements, proof structures, and verification summaries published by Lane 137 in swarm context `sc_761215ebe3a3188b2290269ca9e66a125719bcbed3815d320e952ce89e01f313` and thread message `msg_run_f1e6c8c5494e443286f29467ad2b2b5e_final_s22`, with every proof reconstructed and verified from scratch.

---

## Part A — PROVED Audits & Theorems (Complete Self-Contained Proofs)

### 1. Independent Audit of Lane 137 Theorem 2.3 (Stochastic-Cover Complete-Join Lifting for `StrongSim`)

**Verdict:** **AIRTIGHT** (with two explicit hypothesis/edge-case clarifications recorded below).

**Statement (Theorem 2.3, arbitrary depth, arbitrary digons & sinks):**  
Let $C = H_1 \bowtie \dots \bowtie H_k$ ($k \ge 2$) be a complete join of nonempty digraphs (for every $i \neq j$, $x \in V(H_i)$, $y \in V(H_j)$, at least one arc $x \to y$ or $y \to x$ is present; digons and sinks allowed). Suppose that for each $i \in \{1, \dots, k\}$ there exists a probability distribution $\lambda_i$ supported on $\mathcal{Q}(C) \cap 2^{V(H_i)}$ satisfying the `StrongSim` marginals on $V(H_i)$:

```math
\Pr_{Q \sim \lambda_i}[x \in Q] \le \frac{1}{2} \quad\text{and}\quad \Pr_{Q \sim \lambda_i}[x \in N^+_{H_i}[Q]] \ge \frac{1}{2} \qquad (\forall x \in V(H_i)).
```

Define $\alpha_{i \to j} := \min_{y \in V(H_j)} \Pr_{Q \sim \lambda_i}[y \in N^+_C(Q)]$ for $i \neq j$, and the $k \times k$ payoff matrix $M$ with $M_{ii} = 0$ and $M_{ij} = \alpha_{i \to j} - \tfrac{1}{2}$ for $i \neq j$. If the zero-sum game value $v(M) = \max_{p \in \Delta_k} \min_{j} \sum_{i=1}^k p_i M_{ij} \ge 0$ (in particular, whenever $\alpha_{i \to j} + \alpha_{j \to i} \ge 1$ for all $i \neq j$), then for any optimal row strategy $p^* \in \Delta_k$, the mixture $\mu := \sum_{i=1}^k p_i^* \lambda_i$ satisfies `StrongSim(C)`.

**Proof:**
1. *Support:* Every $Q \in \mathrm{supp}(\mu)$ belongs to $\mathrm{supp}(\lambda_i) \subseteq \mathcal{Q}(C)$.
2. *Inclusion:* For any $y \in V(H_j)$, the parts are disjoint, so $\Pr_\mu[y \in Q] = p_j^* \Pr_{\lambda_j}[y \in Q] \le p_j^* \cdot \tfrac{1}{2} \le \tfrac{1}{2}$.
3. *1-Coverage:* For any $y \in V(H_j)$ and $Q \subseteq V(H_j)$, $y \in N^+_C[Q] \iff y \in N^+_{H_j}[Q]$. Thus
   ```math
   \Pr_\mu[y \in N^+_C[Q]] = p_j^* \Pr_{\lambda_j}[y \in N^+_{H_j}[Q]] + \sum_{i \neq j} p_i^* \Pr_{\lambda_i}[y \in N^+_C(Q)] \ge \frac{1}{2} \sum_{i=1}^k p_i^* + \sum_{i=1}^k p_i^* M_{ij} \ge \frac{1}{2} + v(M) \ge \frac{1}{2}.
   ```
4. *Sufficient pairwise condition:* If $\alpha_{i \to j} + \alpha_{j \to i} \ge 1$ for all $i \neq j$, then $M + M^T \ge 0$ entrywise. By von Neumann's minimax theorem, $v(M) = \min_{q \in \Delta_k} \max_{p \in \Delta_k} p^T M q \ge \min_{q \in \Delta_k} q^T M q = \min_{q \in \Delta_k} \tfrac{1}{2} q^T (M + M^T) q \ge 0$. $\square$

**Audit Clarifications:**
- *(i) Explicit marginal hypothesis:* The `StrongSim` marginals on $V(H_i)$ for $\lambda_i$ are essential and must be stated explicitly alongside $\mathrm{supp}(\lambda_i) \subseteq \mathcal{Q}(C) \cap 2^{V(H_i)}$.
- *(ii) Source-bearing $H_i$ subtlety:* Theorem 2.3 does not require $H_i$ to be source-free, because a source $s \in \mathrm{Src}(H_i)$ can be 2-reached via $C \setminus H_i$ ($Q \to y \to s$). However, for $Q \subseteq V(H_i)$, $s$ has no in-neighbors in $H_i$, so $s \in N^+_C[Q] \iff s \in Q$; hence the two `StrongSim` marginals force exact equality $\Pr_{\lambda_i}[s \in Q] = \tfrac{1}{2}$.

---

### 2. Independent Audit of Lane 137 Lemmas 3.A, 3.B & Theorem 3.1 (Direct Integral SQK Complete-Join Lifting)

**Verdict:**
- **Lemma 3.A (Forced-Seed Integral SQK):** **100% AIRTIGHT.**
- **Lemma 3.B ($X$-Coverage) & Corollary:** **100% AIRTIGHT.**
- **Theorem 3.1 (6 Regimes):** **AIRTIGHT AFTER REPAIRING A SUBTLETY IN REGIME 5** (documented and proved below).

#### Lemma 3.A (Forced-Seed Integral SQK — Complete Self-Contained Proof)
Let $\mathcal{F}$ be a hereditary class of digraphs (closed under induced subgraphs, arbitrary digons and sinks allowed) such that every source-free $D \in \mathcal{F}$ has a QK of size $\le \lfloor |V(D)|/2 \rfloor$. Then for every $H \in \mathcal{F}$ of order $m \ge 0$ with $S = \mathrm{Src}(H)$ and $T = N^+_H(S)$:
1. $H$ has a QK $Q_A$ of size $|Q_A| \le \lfloor (m + |S| - |T|)/2 \rfloor$; and
2. $H - S$ has a QK $Q_B$ with $|Q_A| + |Q_B| \le m$.

**Proof (Strong Induction on $m$):**  
Base $m = 0$ is trivial ($Q_A = \emptyset$). If $S = \emptyset$, $T = \emptyset$ and the hypothesis on source-free $H \in \mathcal{F}$ gives $|Q_A| \le \lfloor m/2 \rfloor$. If $S \neq \emptyset$, note $S \cap T = \emptyset$ (since $S$ has in-degree $0$ in $H$, so no digons touch $S$). Let $H' = H - (S \cup T) \in \mathcal{F}$ ($m' = m - |S| - |T| < m$), $S' = \mathrm{Src}(H')$, $T' = N^+_{H'}(S')$, and $H'' = H' - S' \in \mathcal{F}$ with $S'' = \mathrm{Src}(H'')$ and $T'' = N^+_{H''}(S'')$. Every $v \in S''$ has in-degree $\ge 1$ in $H'$ and $0$ in $H' - S'$, so $S'' \subseteq T'$, giving $|S''| \le |T'|$. By the induction hypothesis on $H'$ and $H''$, there exist a QK $Q'_A$ of $H'$ and a QK $Q'_B$ of $H''$ with

```math
|Q'_A| + |Q'_B| \le \frac{m' + |S'| - |T'|}{2} + \frac{(m' - |S'|) + |S''| - |T''|}{2} \le m'.
```

Hence $\min(|Q'_A|, |Q'_B|) \le \lfloor m'/2 \rfloor$. Both $S \cup Q'_A$ and $S \cup Q'_B$ are independent sets of $H$ (no arcs between $S$ and $H'$). Clearly $S \cup Q'_A$ is a QK of $H$. For $S \cup Q'_B$, every $x \in S' = \mathrm{Src}(H')$ is neither in $S = \mathrm{Src}(H)$ nor in $T = N^+_H(S)$, so $x$ must have an in-neighbor $t \in T$, giving a 2-path $s \to t \to x$ from $S$; thus $S \cup Q'_B$ is also a QK of $H$. Taking the smaller gives

```math
|Q_A| \le |S| + \left\lfloor \frac{m - |S| - |T|}{2} \right\rfloor = \left\lfloor \frac{m + |S| - |T|}{2} \right\rfloor.
```

Finally, applying (1) to $H - S$ (with $S_1 = \mathrm{Src}(H - S) \subseteq T$ and $T_1 = N^+_{H-S}(S_1)$) yields a QK $Q_B$ of $H - S$ with $|Q_A| + |Q_B| \le \tfrac{m + |S| - |T|}{2} + \tfrac{(m - |S|) + |S_1| - |T_1|}{2} \le m$. $\square$

#### Lemma 3.B ($X$-Coverage & Corollary — Complete Proof)
Let $C = H_1 \bowtie H_2'$ be a complete join and $Q_2 \subseteq V(H_2')$ be a QK of $H_2'$. Set $D_2 := N^+_{H_2'}[Q_2]$ and $B(Q_2) := V(H_1) \setminus N^+_C(D_2)$.
- If $B(Q_2) = \emptyset$, then $Q_2$ 2-reaches all of $H_1$ (via $Q_2$ or $Q_2 \to N^+_{H_2'}(Q_2)$) and all of $H_2'$, so $Q_2$ is a QK of $C$.
- If $B(Q_2) \neq \emptyset$, then by the complete-join property every $b \in B(Q_2)$ satisfies $b \to d$ for all $d \in D_2$. Hence any nonempty QK $Q_B$ of $C[B(Q_2)]$ 1-reaches $D_2$, 2-reaches $V(H_2') \setminus D_2$ (every such vertex has an in-neighbor in $N^+_{H_2'}(Q_2) \subseteq D_2$), 2-reaches $V(H_1) \setminus B(Q_2) = N^+_C(D_2) \cap V(H_1)$, and 2-reaches $B(Q_2)$ internally; therefore $Q_B$ is a QK of $C$.
- **Corollary:** If $H_2'$ contains no QK of $C$, then *every* QK $Q_1$ of $H_1$ is automatically a QK of $C$ (otherwise swapping $H_1, H_2'$ gives nonempty $B_2 \subseteq V(H_2')$ whose QKs are QKs of $C$ inside $H_2'$, contradiction). $\square$

#### Theorem 3.1 Audit & Repair of Regime 5
Let $C = H_1 \bowtie H_2'$ be a source-free complete join in hereditary $\mathcal{F}$ with $|V(H_1)| = m_1 > \lfloor n/2 \rfloor \ge m_2 = |V(H_2')|$ ($n = m_1 + m_2$), assuming every source-free $D \in \mathcal{F}$ of order $< n$ satisfies Integral SQK.
- **Regimes 1–3 & 6:** Airtight directly from Chvátal–Lovász, Lemma 3.A, and Lemma 3.B.
- **Regime 4 ($H_1 = I_{m_1}$):** Airtight: if some $y \in H_2'$ has $y \to H_1$, let $W = \{w \in H_2' : w \to H_1\} \neq \emptyset$; any QK of $C[W]$ is a QK of $C$ of size $\le |W| \le m_2 \le \lfloor n/2 \rfloor$. Otherwise every $y \in H_2'$ has an in-neighbor $x(y) \in H_1$; then $Q = \{x(y) : y \in H_2'\} \subseteq H_1$ is independent of size $\le m_2 \le \lfloor n/2 \rfloor$, 1-reaches all of $H_2'$, and 2-reaches all of $H_1$ (since $C$ is source-free and $H_1 = I_{m_1}$).
- **Regime 5 ($V(H_2') \subseteq N^+_C(S_1)$ with $|S_1| - |N^+_{H_1}(S_1)| > m_2$) — Audit Finding & Repair:**  
  Choose minimal $P \subseteq S_1$ with $V(H_2') \subseteq N^+_C(P)$ ($|P| \le m_2$), set $T_P := N^+_{H_1}(P)$ and $R := V(H_1) \setminus (S_1 \cup T_P)$.  
  *Audit finding:* A naive construction $P \cup Q'$ (where $Q'$ is a QK of $C[R]$) can exceed $\lfloor n/2 \rfloor$ because $R_A := \mathrm{Src}(C[R]) \cap N^+_{H_1}(T_P)$ is not bounded by $|N^+_{H_1}(S_1)|$ (Suite 2 gives an explicit $n = 13$ example where naive $|P \cup Q'| = 7 > 6 = \lfloor 13/2 \rfloor$).  
  *Repair (100% airtight):* Split $\mathrm{Src}(C[R]) = R_A \sqcup R_B$, where $R_B := \mathrm{Src}(C[R]) \setminus N^+_{H_1}(T_P) \subseteq N^+_{H_1}(S_1) \setminus T_P$ (so $|R_B| \le |N^+_{H_1}(S_1)| - |T_P|$). Set $R' := R \setminus (R_B \cup N^+_R(R_B))$ and $S' := \mathrm{Src}(C[R'])$. Every vertex of $S'$ lies in $R_A$ (2-reached by $P$ via $T_P$) or in $N^+_R(N^+_R(R_B))$ (2-reached by $R_B$), and $P$ 1-reaches $H_2'$ and 2-reaches $S_1$ via $H_2'$. By Lemma 3.A on $C[R']$, both $P \cup R_B \cup Q''_A$ and $P \cup R_B \cup Q''_B$ are QKs of $C$, and the smaller has size at most
  ```math
  |P| + |R_B| + \left\lfloor \frac{|R'|}{2} \right\rfloor \le |P| + \frac{|R| + |R_B|}{2} \le m_2 + \frac{(m_1 - |S_1| - |T_P|) + (|N^+_{H_1}(S_1)| - |T_P|)}{2} \le \frac{m_1 + 2m_2 - (|S_1| - |N^+_{H_1}(S_1)|)}{2} < \frac{n}{2}.
  ```
  Since the size is an integer, it is $\le \lfloor n/2 \rfloor$. $\square$

---

### 3. Case 4 of Theorem 3.1: Obstruction to 2-Candidate Lifting & New $Q_B$-Contact Reduction

#### Theorem 1.1 (Exact Obstruction to the 2-Candidate Strategy in Case 4)
1. *(Sharp refutation of arbitrary-$B$ Lemma 3.A):* For $H_r = C_3 \to (I_r, I_r, I_r)$ of order $m = 3 + 3r$ (source-free) and $B = V(H_r) \setminus V(C_3)$ ($|B| = 3r$), $\mathrm{qk}(H_r) = 1 + r$ and $\mathrm{qk}(H_r[B]) = 3r$, so $\mathrm{qk}(H_r) + \mathrm{qk}(H_r[B]) = 1 + 4r > m$ for all $r \ge 3$ (smallest at $r = 3$, $m = 12$: $4 + 9 = 13 > 12$).
2. *(Exact $n = 29$ Case 4 complete join where BOTH $\mathrm{qk}(H_1) > \lfloor n/2 \rfloor$ AND $\mathrm{qk}(C[B]) > \lfloor n/2 \rfloor$):*  
   Let $C_{29} = H_1 \bowtie \{u\}$ ($m_1 = 28$, $m_2 = 1$, $\lfloor n/2 \rfloor = 14$) with $V(H_1) = S_1 \sqcup A_2 \sqcup B_0 \sqcup B_1 \sqcup B_2 \sqcup \{z\}$ ($|S_1| = 9$, $A_2 = C_3$, $|B_i| = 5$, $a_i \to B_i$, $b_0 \to z$ for one $b_0 \in B_0$), and oriented complete-join cross arcs $u \to S_1 \cup A_2$, $B = B_0 \cup B_1 \cup B_2 \cup \{z\} \to u$. Then:
   - $C_{29}$ is a source-free oriented complete join in Case 4: $\{u\} \notin \mathcal{Q}(C_{29})$ (fails to 2-reach $z$), $|S_1| = 9 > 0 + 1 = |N^+_{H_1}(S_1)| + m_2$, $U_P = \{u\} \neq \emptyset$, $|B| = 16 > 14$, and $C_{29}[B]$ has $15$ sources.
   - **Both** candidate subgraphs fail the half-order threshold: $\mathrm{qk}(H_1) = 15 > 14$ and $\mathrm{qk}(C_{29}[B]) = 15 > 14$.
   - Nevertheless, $Q_B = \{a_0\} \cup B_2$ (a QK of $H_1 - S_1$) is a valid QK of $C_{29}$ of size $6 \le 14$.

#### Theorem 1.2 (Case 4 Reduction via $Q_B$-Contact Criterion)
In any Case 4 complete join $C = H_1 \bowtie H_2'$ (hereditary $\mathcal{F}$, arbitrary digons & sinks) with $\mathrm{qk}(H_1) > \lfloor n/2 \rfloor$, let $Q_B$ be the Lemma 3.A QK of $H_1 - S_1$ (satisfying $|Q_B| \le m_1 - \mathrm{qk}(H_1) \le \lfloor n/2 \rfloor - 1$).
- If $N^+_C(Q_B) \cap U_P \neq \emptyset$ and $H_2' \subseteq N^{+2}_C[Q_B]$, then $Q_B$ is a QK of $C$ of size $\le \lfloor n/2 \rfloor - 1$.
- In particular, when $m_2 = 1$ ($H_2' = \{u\} = U_P$), $Q_B \cap B \neq \emptyset$ immediately implies $Q_B \to u \to S_1$, closing Case 4 unconditionally; the only remaining $m_2 = 1$ subcase is $Q_B \subseteq N^+_C(u) \setminus S_1$.

**Proof:** Pick $q \in Q_B$ and $u \in U_P$ with $q \to u$. Since $u \in U_P = V(H_2') \setminus N^+_C(S_1)$ and $C$ is a complete join, $u \to s$ for every $s \in S_1$, so $q \to u \to s$ 2-reaches all of $S_1$. Since $Q_B$ is a QK of $H_1 - S_1$ and 2-reaches $H_2'$, $Q_B$ is a QK of $C$ of size $\le \lfloor n/2 \rfloor - 1$. For $m_2 = 1$, $Q_B \cap B \neq \emptyset$ gives $q \to u$, which 1-reaches $H_2' = \{u\}$. $\square$

*Open frontier on Case 4:* Full closure of Case 4 (when $Q_B$ has no arc into $U_P$, or $m_2 \ge 2$ with $H_2' \not\subseteq N^{+2}_C[Q_B]$) remains open for general hereditary $\mathcal{F}$ and arbitrary-depth directed cographs.

---

### 4. Target 2 — Universal `StrongSim(D)` Reductions for $d^+(v) = 1$ and $d^-(v) = 1$

#### Theorem 2.A (Exact Out-Degree-1 `StrongSim` Lifting Criterion — Arbitrary Digons & Sinks)
Let $C$ be a source-free digraph with a vertex $v$ such that $N^+_C(v) = \{w\}$ and $d^-_C(w) \ge 2$ (so $C' = C - \{v\}$ is source-free). Suppose $C'$ admits a `StrongSim(C')` distribution $\mu'$ with $\mu'(C_{\mathrm{bad}}) = 0$, where

```math
C_{\mathrm{bad}} := \{Q' \in \mathcal{Q}(C') : w \in Q' \text{ and } N^+_{C'}[Q'] \cap N^-_C(v) = \emptyset\}.
```

Then $C$ satisfies `StrongSim(C)`.

**Proof:** Partition $\mathrm{supp}(\mu')$ into $A = \{Q' : Q' \cap N^-_C(v) \neq \emptyset\}$, $B_0 = \{Q' : w \notin Q',\ N^+_{C'}[Q'] \cap N^-_C(v) = \emptyset\}$, $B_1 = \{Q' : w \notin Q',\ Q' \cap N^-_C(v) = \emptyset,\ N^+_{C'}(Q') \cap N^-_C(v) \neq \emptyset\}$, and $C_{\mathrm{ok}} = \{Q' : w \in Q',\ N^+_{C'}[Q'] \cap N^-_C(v) \neq \emptyset\}$.
1. Pick any $x \in N^-_C(v)$ (exists since $C$ is source-free). Whenever $x \in N^+_{C'}[Q']$, $Q'$ 1- or 2-reaches $v$; hence $\Pr[B_0] \le \Pr[x \notin N^+_{C'}[Q']] = 1 - \Pr[x \in N^+_{C'}[Q']] \le \tfrac{1}{2}$.
2. Since $C_{\mathrm{ok}} \subseteq \{w \in Q'\}$, $\Pr[A \cup B_0 \cup B_1] = 1 - \Pr[C_{\mathrm{ok}}] \ge 1 - \Pr[w \in Q'] \ge \tfrac{1}{2}$.
3. Set $\theta := 0$ if $\Pr[A] + \Pr[B_0] \ge \tfrac{1}{2}$, else $\theta := (\tfrac{1}{2} - \Pr[A] - \Pr[B_0]) / \Pr[B_1] \in (0, 1]$. Keep $Q'$ on $A \cup C_{\mathrm{ok}}$, replace $Q'$ by $Q' \cup \{v\}$ on $B_0$, and on $B_1$ output $Q' \cup \{v\}$ with probability $\theta$ and $Q'$ with probability $1 - \theta$. Every output is a valid QK of $C$; every $z \in V(C')$ preserves $\Pr[z \in Q] \le \tfrac{1}{2}$ and $\Pr[z \in N^+_C[Q]] \ge \tfrac{1}{2}$; and for $v$, $\Pr[v \in Q] = \Pr[B_0] + \theta \Pr[B_1] \le \tfrac{1}{2}$ and $\Pr[v \in N^+_C[Q]] = \Pr[A] + \Pr[B_0] + \theta \Pr[B_1] \ge \tfrac{1}{2}$. $\square$

**Corollary 2.A.2 (Non-Triangle Structural Exclusion for $d^+_C(v) = 1$):**  
Let $C$ be a minimum-$(|V|, |A|)$ counterexample to Universal `StrongSim(D)` and let $v \in V(C)$ have $N^+_C(v) = \{w\}$, $d^-_C(w) \ge 2$. Let $U_w := V(C') \setminus (N^+_{C'}[w] \cup N^-_{C'}(w))$. Then for **every** $x \in N^-_C(v) \cap U_w$, there exists $y \in N^-_{C'}(x)$ with $N^-_{C'}(y) \cap (U_w \cup \{w\}) \neq \emptyset$.  
*Proof:* Otherwise, for any QK $Q'$ of $C'$ with $w \in Q'$, we have $Q' \subseteq \{w\} \cup U_w$, so no $y \in N^-_{C'}(x)$ lies in $N^+_{C'}(Q')$; thus $x$ cannot be at distance $2$ from $Q'$, forcing $x \in N^+_{C'}[Q']$ and $C_{\mathrm{bad}} = \emptyset$, contradicting minimality of $C$ by Theorem 2.A. $\square$

#### Theorem 2.C (Exact In-Degree-1 `StrongSim` Lifting Criterion — Arbitrary Digons & Sinks)
Let $C$ be a source-free digraph with $N^-_C(v) = \{u\}$ such that $C' = C - \{v\}$ is source-free. Partition $\mathcal{Q}(C')$ into $A = \{u \in Q'\}$, $B_0 = \{u \notin N^+_{C'}[Q'],\ Q' \cap N^+_C(v) = \emptyset\}$, $B_1 = \{u \in N^+_{C'}(Q'),\ Q' \cap N^+_C(v) = \emptyset\}$, $C_{\mathrm{ok}} = \{u \in N^+_{C'}(Q'),\ Q' \cap N^+_C(v) \neq \emptyset\}$, and $C_{\mathrm{bad}} = \{u \notin N^+_{C'}[Q'],\ Q' \cap N^+_C(v) \neq \emptyset\}$. If $C'$ admits a `StrongSim(C')` distribution $\mu'$ with $\mu'(C_{\mathrm{bad}}) = 0$ and $\mu'(C_{\mathrm{ok}}) \le \tfrac{1}{2}$, then the exact fractional-$\theta$ lift on $B_1$ yields `StrongSim(C)`.  
*Proof:* $\Pr[B_0] \le \Pr[u \notin N^+_{C'}[Q']] \le \tfrac{1}{2}$ and $\Pr[A \cup B_0 \cup B_1] = 1 - \Pr[C_{\mathrm{ok}}] \ge \tfrac{1}{2}$; the same $\theta$-lift as Theorem 2.A satisfies all `StrongSim(C)` inequalities. $\square$

#### Theorem 2.B (Exact Refutation of Naive Restricted-Support Lifting for BOTH $d^-(v) = 1$ and $d^+(v) = 1$)
Define the restricted support $\mathcal{Q}_{\mathrm{restr}}(C, v) := \{Q \in \mathcal{Q}(C) : Q \setminus \{v\} \in \mathcal{Q}(C - \{v\})\}$. Even for $n = 6$ oriented source-free digraphs with $C - \{v\}$ source-free and $C$ satisfying `StrongSim(C)`, **no `StrongSim(C)` distribution exists on $\mathcal{Q}_{\mathrm{restr}}(C, v)$**:
- **Witness 5A ($d^-(v) = 1, d^+(v) = 4$, $n = 6$, $v = 5$, $u = 0$):** Arcs `(0,1),(0,5),(1,2),(1,4),(2,4),(4,0),(4,3),(5,1),(5,2),(5,3),(5,4)`. Exact Farkas dual $w = (1,0,0,0,0,0)$, $c = \mathbf{0}$ certifies $\max_{Q \in \mathcal{Q}_{\mathrm{restr}}} (-w_0 \mathbf{1}_{0 \in Q}) = -1 < -\tfrac{1}{2}$ (every restricted QK contains $0$), whereas on full $\mathcal{Q}(C)$, $\mu = \tfrac{1}{2}\{0,3\} + \tfrac{1}{2}\{5\}$ satisfies `StrongSim(C)`.
- **Witness 5B ($d^+(v) = 1, d^-(v) = 1$, $n = 6$, $v = 2$, $u = 5$, $w = 1$, $d^-(1) = 2$, $1 \not\to 5$):** Arcs `(1,3),(1,4),(2,1),(3,5),(4,3),(5,0),(5,1),(5,2)`. Exact Farkas dual $w = (0,0,0,0,0,1)$, $c = \mathbf{0}$ certifies $-1 < -\tfrac{1}{2}$ (every restricted QK contains $5$), whereas on full $\mathcal{Q}(C)$, $\mu = \tfrac{1}{2}\{5\} + \tfrac{1}{2}\{0,2,4\}$ satisfies `StrongSim(C)`.

*Implication for Target 2:* Any unconditional proof excluding all $d^-(v) = 1$ or all deg-$(1,1)$ vertices from a Universal `StrongSim(D)` minimum counterexample **cannot** rely solely on lifting QKs of $C - \{v\}$; it must incorporate non-restricted QKs of $C$ containing $v$ (such as $\{v\} \cup Q''$ from $C - N^+_C[v]$). Full $\delta^-(C) \ge 2$ and $\delta^+(C) \ge 2$ remain open.

---

## Part B — Exact Finite Certificates (`verify_all.py`)

All five suites in `scratch/sqk-lane-complete-join-and-delta2-strongsim/verify_all.py` run in pure integer / `fractions.Fraction` arithmetic and pass with exit code `0`:
1. **Suite 1:** Exact `Fraction` verification of Theorem 2.3 on $C_4 \bowtie C_4 \bowtie C_4$ ($n = 12$, empty $S_{\mathrm{QK}}$, $\alpha_{i \to j} = \tfrac{1}{2}$) and on an $n = 5$ source-bearing digon join (confirming $\Pr_{\lambda_0}[s \in Q] = \tfrac{1}{2}$).
2. **Suite 2:** Constructive verification of Lemma 3.A on $120/120$ digraphs (DAGs, digons, sinks); exact $n = 13$ Regime 5 naive failure ($7 > 6$) and repaired $P \cup R_B \cup Q''$ lift ($2 \le 6$); exact $n = 12$ Regime 4 lift on $I_9 \bowtie C_3$ ($2 \le 6$).
3. **Suite 3:** Exact integer verification of $m = 12$ ($\mathrm{qk}(H) + \mathrm{qk}(H[B]) = 4 + 9 = 13 > 12$) and the $n = 29$ Case 4 complete join ($\mathrm{qk}(H_1) = 15 > 14$, $\mathrm{qk}(C[B]) = 15 > 14$, $\{u\} \notin \mathcal{Q}(C)$, $|Q_B| = 6 \le 14$).
4. **Suite 4:** Exact `Fraction` lifts for Theorem 2.A (Corollary 2.A.2 non-triangle $n = 6$ witness and strictly fractional $\theta = \tfrac{1}{2}$ witness) and Theorem 2.C (strictly fractional $\theta = \tfrac{1}{2}$ witness).
5. **Suite 5:** Exact `Fraction` Farkas dual refutations ($-1 < -\tfrac{1}{2}$) and full-support `StrongSim(C)` primal witnesses for Witnesses 5A and 5B.

---

## Part C — Empirical Search Evidence (Not Proofs)

The following C++17 exploratory searches were run under `scratch/sqk-lane-complete-join-and-delta2-strongsim/` to guide conjectures; **none of these constitute proofs**, and the MWU probes use floating-point heuristics (`probe_target2_lp.py` was not executed because `scipy` is not installed):
- `probe_lemma3a_and_B.cpp`: $0/5{,}000$ DAG and $0/5{,}000$ general-digraph failures of Lemma 3.A; $0/10{,}000$ random-$B$ failures (contrast Theorem 1.1's structured $m = 12$ counterexample!).
- `probe_case4.cpp`, `probe_case4_subcaseB.cpp`, `probe_case4_adversarial.cpp`: $0$ small-QK failures across $20{,}887$ Case-4-like samples, $3{,}563$ filtered true Case-4 samples, and $17{,}144$ random $m_2 = 1$ samples.
- `probe_target2_simplex.cpp`, `probe_target2_deep.cpp`, `probe_forced_w_and_case4.cpp` (MWU floating-point heuristic): for $d^-(v) = 1$, $34/733$ restricted-support failures and $0/733$ plus-$v$ failures; for $d^+(v) = 1, d^-(v) = 1$, $8/75$ forced-$w$ restricted-support failures (leading to exact Witness 5B); for $d^+(v) = 1, d^-(v) \ge 2$, $0/1{,}753$ random and $0/75$ forced-$w$ restricted-support failures observed empirically (open whether a restricted-support failure exists at $d^+(v) = 1, d^-(v) \ge 2$).
