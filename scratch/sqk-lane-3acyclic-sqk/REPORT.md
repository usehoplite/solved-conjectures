# Lane 102: Attacking 3-Acyclic Digraphs ($\vec{\chi}(D) \le 3$) for Full Integral SQK, Full FSQK ($\le 1/2$), and Plain WLQK ($\ge 1/2$)

**Scope & Conventions.** All digraphs $D = (V, A)$ are finite and loopless; digons are allowed unless explicitly stated as *oriented*. A digraph is *source-free* if $\delta^-(D) \ge 1$, and *3-acyclic* ($\vec{\chi}(D) \le 3$) if $V(D) = A_1 \sqcup A_2 \sqcup A_3$ with each induced subdigraph $D[A_i]$ acyclic (a DAG, hence having a unique out-kernel $\mathrm{OK}(D[A_i])$). More generally, a *3-OKP* digraph admits $V = A_1 \sqcup A_2 \sqcup A_3$ with each $D[A_i]$ out-kernel-perfect (hereditary). A *quasi-kernel* (QK) is an independent set $Q \subseteq V$ with $N^+_D[N^+_D[Q]] = V$.
- **Full Integral SQK:** $|Q| \le \lfloor n/2 \rfloor$ for some $Q \in \mathcal{Q}(D)$.
- **Full FSQK ($\le 1/2$):** $\exists \mu \in \Delta(\mathcal{Q}(D))$ with $\mathbb{P}_{Q \sim \mu}[v \in Q] \le 1/2$ for all $v \in V$ (equivalently $\min_{Q \in \mathcal{Q}(D)} w(Q) \le \frac{1}{2} w(V)$ for all $w \ge 0$).
- **Plain WLQK ($\ge 1/2$):** $\exists \mu \in \Delta(\mathcal{Q}(D))$ with $\mathbb{P}_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$ (equivalently $\max_{Q \in \mathcal{Q}(D)} w(N^+_D[Q]) \ge \frac{1}{2} w(V)$ for all $w \ge 0$).

---

## 1. Unconditional Theorems Proved for 3-Acyclic (and 3-OKP) Digraphs

### Theorem 1 (Validity of 3-Stage Out-Kernel QKs, incl. Digons & Sources)
Let $D$ be any loopless 3-OKP (in particular 3-acyclic) digraph with partition $V = A_1 \sqcup A_2 \sqcup A_3$. For every permutation $\pi = (i, j, k) \in S_3$, define
$$K_1 = \mathrm{OK}(D[A_i]), \quad K_2 = \mathrm{OK}(D[A_j \setminus N^+_D(K_1)]), \quad K_3 = \mathrm{OK}(D[A_k \setminus N^+_D(K_1 \cup K_2)]),$$
and right-to-left pruned sets
$$Q_3 = K_3, \quad Q_2 = K_2 \setminus N^+_D(Q_3), \quad Q_1 = K_1 \setminus N^+_D(Q_2 \cup Q_3), \quad Q_\pi^{(A)} = Q_1 \cup Q_2 \cup Q_3.$$
Then $Q_\pi^{(A)}$ is always a valid quasi-kernel of $D$ satisfying $K_1 \cup K_2 \cup K_3 \subseteq N^+_D[Q_\pi^{(A)}]$.

*Proof.*
1. **Independence:** Each $Q_r \subseteq K_r$ is independent. There are no forward arcs $Q_1 \to Q_2$, $Q_1 \to Q_3$, or $Q_2 \to Q_3$ because $K_2 \cap N^+_D(K_1) = \emptyset$ and $K_3 \cap N^+_D(K_1 \cup K_2) = \emptyset$. Backward arcs $Q_3 \to Q_2$ and $(Q_2 \cup Q_3) \to Q_1$ are explicitly deleted. Hence $Q_\pi^{(A)}$ is independent even when digons exist between parts.
2. **2-Domination:** By construction, $A_i \subseteq N^+_D[K_1]$, $A_j \subseteq N^+_D[K_1 \cup K_2]$, and $A_k \subseteq N^+_D[K_1 \cup K_2 \cup K_3]$, so $V = N^+_D[K_1 \cup K_2 \cup K_3]$. Every evicted vertex of $K_2 \setminus Q_2$ lies in $N^+_D(Q_3)$, and every evicted vertex of $K_1 \setminus Q_1$ lies in $N^+_D(Q_2 \cup Q_3)$; hence $K_1 \cup K_2 \cup K_3 \subseteq N^+_D[Q_\pi^{(A)}]$, and therefore $V = N^+_D[K_1 \cup K_2 \cup K_3] \subseteq N^+_D[N^+_D[Q_\pi^{(A)}]]$. $\square$

---

### Theorem 2 (3-Acyclic / 3-OKP Kernel-Plus-2-OKP Lift & Exact $K$-Duality, incl. Digons)
Let $D$ be a finite loopless 3-OKP (in particular 3-acyclic) digraph with $V = A_1 \sqcup A_2 \sqcup A_3$, let $A \subseteq V$ be any OKP set whose complement $V \setminus A$ is 2-OKP (for example $A = A_k$ or any cascade-shifted $\hat{A}_k$), let $K = \mathrm{OK}(D[A])$, and let $R = D - N^+_D[K] \subseteq V \setminus A$ (which is 2-OKP). Let $w : V \to \mathbb{R}_{\ge 0}$ be any weight function.

1. **Unconditional Plain WLQK Lift (sources & digons allowed):** There exists a QK $Q_R$ of $D[R]$ with $w(N^+_R[Q_R]) \ge \frac{1}{2} w(R)$ such that $Q := (K \setminus N^+_D(Q_R)) \cup Q_R$ is a valid QK of $D$ satisfying
   $$w(N^+_D[Q]) \ge \frac{1}{2} w(V) + \frac{1}{2}\big(w(K) - w(N^+_D(K))\big) + w\Big(N^+_D(K \setminus N^+_D(Q_R)) \setminus N^+_R[Q_R]\Big).$$
   In particular, if $w(K) \ge w(N^+_D(K))$ OR $K \cap N^+_D(Q_R) = \emptyset$ (e.g., $N^-_D(K) \cap R = \emptyset$), then $w(N^+_D[Q]) \ge \frac{1}{2} w(V)$.

2. **Source-Free Remainder FSQK & SQK Lift (digons allowed):** If $D$ is source-free and $R$ is source-free, then $D[R]$ admits two disjoint QKs $Q_{R,1}, Q_{R,2}$ ($Q_{R,1} \cap Q_{R,2} = \emptyset$) whose lifts $Q_j = (K \setminus N^+_D(Q_{R,j})) \cup Q_{R,j}$ ($j \in \{1, 2\}$) are valid QKs of $D$ satisfying
   $$w(Q_1) + w(Q_2) \le w(V) + w(K) - w(N^+_D(K)) - w(K \cap N^+_D(Q_{R,1})) - w(K \cap N^+_D(Q_{R,2})).$$
   In particular, if $w(K) \le w(N^+_D(K))$, then $\min(w(Q_1), w(Q_2)) \le \frac{1}{2} w(V)$; for unit weights, $|K| \le |N^+_D(K)| \implies \min(|Q_1|, |Q_2|) \le \lfloor n/2 \rfloor$.

3. **Backward-Isolated Covered-Source SQK Lift (digons allowed):** If $D$ is source-free, $N^-_D(K) \cap R = \emptyset$, and $|K| \le |N^+_D(K)|$, then $D$ has a QK $Q = K \cup Q_R$ of size $|Q| \le \lfloor (n + |K| - |N^+_D(K)|)/2 \rfloor \le \lfloor n/2 \rfloor$ (even when $R$ has sources).

*Proof.*
Since $A \subseteq N^+_D[K]$, we have $R = V \setminus N^+_D[K] \subseteq V \setminus A$, which is 2-OKP because OKP is hereditary.
- For any QK $Q_R$ of $D[R]$, $Q = (K \setminus N^+_D(Q_R)) \cup Q_R$ is independent (no arcs from $K$ to $R$, and $K \cap N^+_D(Q_R)$ is removed) and 2-dominates $V$ ($Q_R$ 2-dominates $R$, and $K \subseteq N^+_D[Q] \implies N^+_D[K] \subseteq \mathrm{Reach}_2^+(Q)$).
- **(1):** By 2-OKP Plain WLQK ($\ge 1/2$) (which holds with sources by Universal Source-Deletion + Lane 71 2-OKP Disjoint Pair-Covering), $D[R]$ has a QK $Q_R$ with $w(N^+_R[Q_R]) \ge \frac{1}{2} w(R)$. Since $K \subseteq N^+_D[Q]$ and $N^+_R[Q_R] \subseteq N^+_D[Q]$ are disjoint,
  $$w(N^+_D[Q]) \ge w(K) + \frac{1}{2} w(R) = w(K) + \frac{1}{2}\big(w(V) - w(K) - w(N^+_D(K))\big) = \frac{1}{2} w(V) + \frac{1}{2}\big(w(K) - w(N^+_D(K))\big),$$
  plus any additional weight in $N^+_D(K \setminus N^+_D(Q_R)) \setminus N^+_R[Q_R]$. If $K \cap N^+_D(Q_R) = \emptyset$, then $N^+_D[K] \cup N^+_R[Q_R] \subseteq N^+_D[Q]$, giving $\frac{1}{2} w(V) + \frac{1}{2} w(N^+_D[K]) \ge \frac{1}{2} w(V)$.
- **(2):** When $R$ is source-free, Lane 71's 2-OKP Disjoint Pair-Covering Theorem yields disjoint QKs $Q_{R,1}, Q_{R,2}$ of $D[R]$, so $w(Q_{R,1}) + w(Q_{R,2}) \le w(R) = w(V) - w(K) - w(N^+_D(K))$. Adding $w(K \setminus N^+_D(Q_{R,1})) + w(K \setminus N^+_D(Q_{R,2}))$ yields the stated inequality.
- **(3):** By Covered-Source Half Completion for hereditary source-free SQK classes (5-line induction on $|R|$: delete any isolated source $s \in \mathrm{Src}(R)$ with $d^+_R(s) = 0$; if $d^+_R(s) \ge 1$, put $s \in Q_R$ and recurse on $R - N^+_R[s]$ of size $\le |R| - 2$; when $\mathrm{Src}(R) = \emptyset$, apply 2-OKP SQK), $D[R]$ admits an independent set $Q_R$ of size $\le \lfloor |R|/2 \rfloor$ that 2-dominates $R \setminus \mathrm{Src}(R)$. Because $N^-_D(K) \cap R = \emptyset$, $Q = K \cup Q_R$ is independent and keeps all of $K$. Since $D$ is source-free and $R = V \setminus N^+_D[K]$, every $s \in \mathrm{Src}(R)$ has a $D$-in-neighbor in $N^+_D(K)$, so $s \in N^{++}_D(K) \subseteq \mathrm{Reach}_2^+(Q)$. Thus $Q$ is a valid QK of $D$ of size $|K| + |Q_R| \le |K| + \lfloor |R|/2 \rfloor = \lfloor (n + |K| - |N^+_D(K)|)/2 \rfloor \le \lfloor n/2 \rfloor$. $\square$

### Corollary 2.1 (2-OKP + 1 Sink Full Integral SQK & Full FSQK $\le 1/2$, incl. Digons)
Every source-free digraph $D = B \sqcup \{z\}$ where $D[B]$ is 2-OKP and $z$ is a sink ($d^+_D(z) = 0$) satisfies Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$).

*Proof.* Since $z$ is a sink and $D$ is source-free, $D[B]$ is source-free 2-OKP, so by Lane 71 $D[B]$ admits disjoint QKs $Q_1, Q_2$ with $N^+_B[Q_1] \cup N^+_B[Q_2] = B$. Since $d^-_D(z) \ge 1$, $z$ has an in-neighbor $u \in B$; WLOG $u \in N^+_B[Q_1]$, so $Q_1$ is already a QK of $D$. If $|Q_1| \le \lfloor n/2 \rfloor$ we are done. Otherwise $|Q_1| \ge \lfloor n/2 \rfloor + 1$, so $|Q_2| \le (n-1) - |Q_1| \le \lfloor n/2 \rfloor - 1$. If $z \in N^+_D(Q_2)$ then $Q_2$ is a QK of $D$; otherwise $Q_2 \cup \{z\}$ is independent and a QK of $D$ of size $|Q_2| + 1 \le \lfloor n/2 \rfloor$. $\square$

### Corollary 2.2 (3-Acyclic Arc-Criticality Reduction)
Because 3-acyclic digraphs are arc-hereditary, by Lane 101 Arc-Criticality any minimum-order, minimum-arc Integral SQK counterexample $D$ among 3-acyclic digraphs is oriented (0 digons), transitive-arc-free, has $d^-(z) = 1$ for every sink $z$, and in every 3-acyclic partition $V = A_1 \sqcup A_2 \sqcup A_3$ admits no $K = \mathrm{OK}(D[A_k])$ (nor cascade-shifted $\hat{K}$) with $|K| \le |N^+_D(K)|$ and ($R$ source-free or $N^-_D(K) \cap R = \emptyset$).

---

## 2. Sharp Refutations of Candidate 3-Acyclic Partition Engines

All witnesses below are verified with exact integer/`Fraction` arithmetic in `verify_all.py`.

### Theorem 3 (Asymptotic $\to 1$ Refutation of Raw 6-Permutation QKs and Raw Full-Lift)
For every $t \ge 2$, let $C_6^{(t)}$ ($n = 3t + 3$) be the blown-up directed 6-cycle with parts $A_k = K_k \sqcup \{b_k\}$ ($k \in \mathbb{Z}_3$, $|K_k| = t$) and arcs $K_k \to b_k \to K_{k+1}$. Then $C_6^{(t)}$ is **oriented, strongly connected, bipartite, and 3-acyclic**, yet:
1. Every permutation $\pi \in S_3$ yields the **exact same** 3-stage QK $Q_\pi^{(A)} = K_0 \cup K_1 \cup K_2$ of size $3t$.
2. Every $k \in \mathbb{Z}_3$ has $K_k = \mathrm{OK}(D[A_k])$, $R_k = A_{k+1} \cup A_{k+2}$, whose **unique** QK is $K_{k+1} \cup K_{k+2}$, so the **entire raw Kernel-Plus-2-OKP Full-Lift family** $\mathcal{F}_{\mathrm{lift}}^{\mathrm{raw}} = \bigcup_k \{(K_k \setminus N^+_D(Q_R)) \cup Q_R : Q_R \in \mathcal{Q}(R_k)\}$ also collapses to the single QK $K_0 \cup K_1 \cup K_2$.
3. Consequently, for both $\{Q_\pi^{(A)} : \pi \in S_3\}$ and $\mathcal{F}_{\mathrm{lift}}^{\mathrm{raw}}$:
   $$\min_Q \frac{|Q|}{n} = \frac{3t}{3t+3} \xrightarrow{t \to \infty} 1, \qquad \mathrm{FSQK} = 1, \qquad \min_{k \in \{0,1,2\}} \big(|K_k| - |N^+_D(K_k)|\big) = t - 1 \xrightarrow{t \to \infty} +\infty.$$
   Minimal oriented SC instance: $(|K_0|, |K_1|, |K_2|) = (2, 1, 1)$ ($n = 7$, unique QK size $4 > 3 = \lfloor 7/2 \rfloor$).

### Theorem 4 (Asymptotic $\to 1$ Refutation of Cascade-Shifted 6-Perm QKs & Shifted Out-Kernel Averaging)
Define the **3-Acyclic Cascade Shift** of $(A_1, A_2, A_3)$ by $\tilde{A}_1 = A_1 \cup (A_2 \setminus N^+(A_1))$, $\tilde{A}_2 = A_2 \cap N^+(A_1)$, $\hat{A}_1 = \tilde{A}_1 \cup (A_3 \setminus N^+(\tilde{A}_1))$, $\tilde{A}_3 = A_3 \cap N^+(\tilde{A}_1)$, $\hat{A}_2 = \tilde{A}_2 \cup (\tilde{A}_3 \setminus N^+(\tilde{A}_2))$, $\hat{A}_3 = \tilde{A}_3 \cap N^+(\tilde{A}_2)$ (preserving 3-acyclicity and forcing $\hat{A}_2 \cup \hat{A}_3 \subseteq N^+(\hat{A}_1)$ and $\hat{A}_3 \subseteq N^+(\hat{A}_2)$).

For every $t \ge 4$, define $G_{\mathrm{shift}}^{(t)}$ ($n = 3t + 9$) with $A_k = K_k \sqcup \{b_k, c_k, d_k\}$ ($|K_k| = t$, $k \in \mathbb{Z}_3$) and oriented arcs:
- $K_k \to \{b_k, c_k, d_k\}$ (intra-part DAG, $\mathrm{OK}(D[A_k]) = K_k$, $N^+_D(K_k) = \{b_k, c_k, d_k\}$),
- $b_k \to K_{k+1} \cup \{b_{k+1}, c_{k+1}\}$, $c_k \to \{d_{k+1}, c_{k-1}\}$, $d_k \to K_{k-1} \cup \{b_{k-1}, d_{k-1}\}$.

Then $G_{\mathrm{shift}}^{(t)}$ is **oriented, strongly connected, and 3-acyclic**, and satisfies $A_j \subseteq N^+_D(A_k)$ for all $j \neq k$. Hence:
1. Cascade-Shift is the **identity** for all 6 permutations $\pi \in S_3$.
2. $\min_{\pi \in S_3} (|\hat{K}_1^{(\pi)}| - |N^+_D(\hat{K}_1^{(\pi)})|) = t - 3 \to +\infty$ (refuting universal out-kernel averaging even after cascade-shifting).
3. All 6 cascade-shifted QKs collapse to $K_0 \cup K_1 \cup K_2$, giving $\min_\pi |Q_\pi^{\mathrm{sh}}| / n = \frac{3t}{3t+9} \to 1$ and $\mathrm{FSQK} = 1$.

### Theorem 5 (Minimal Oriented Source-Free 3-Acyclic Refutations: WLQK $= 0$, Comp-Stage Invalid, Shifted Full-Lift)
- **Complement-Stage QK invalid ($n = 5$, oriented, sf, 3-acyclic `D5a`):** $A_1 = \{0,3\}, A_2 = \{1,4\}, A_3 = \{2\}$, arcs `[(0,1),(0,3),(2,0),(2,1),(2,4),(3,2),(4,0)]`. Applying 3-stage out-kernel to $V \setminus Q_{(0,1,2)}^{(A)}$ produces a non-QK of $D$ (invalid on 341/4,000 random 3-acyclic digraphs). The same `D5a` also refutes `6perm_sh` Integral SQK ($\min |Q| = 3 > 2$).
- **`6perm_sh` Plain WLQK $= 0$ ($n = 5$, oriented, sf, 3-acyclic `D5b`):** $A_1 = \{0,3\}, A_2 = \{1,4\}, A_3 = \{2\}$, arcs `[(0,2),(0,3),(1,0),(1,2),(1,4),(2,3),(2,4),(3,1),(4,0)]`. Vertex $3$ is uncovered ($v \notin N^+_D[Q]$) by **all 6** cascade-shifted QKs, so exact WLQK $= 0$.
- **`6perm_raw` Plain WLQK $= 0$ ($n = 6$, oriented, sf, 3-acyclic `D6`):** $A_1 = \{0,3\}, A_2 = \{1,4\}, A_3 = \{2,5\}$, arcs `[(0,3),(0,4),(0,5),(1,0),(1,2),(2,4),(2,5),(3,4),(4,5),(5,1),(5,3)]`. Vertex $4$ is uncovered by **all 6** raw 3-stage QKs, so exact WLQK $= 0$ (and on $P_7$ ($n = 7$), `6perm_raw` gives exact WLQK $= 1/3$).
- **Cascade-Shifted Full-Lift Integral SQK CE ($n = 7$, oriented, sf, 3-acyclic `D7s`):** $A_1 = \{0,3,6\}, A_2 = \{1,4\}, A_3 = \{2,5\}$, arcs `[(0,5),(0,6),(2,0),(3,1),(3,2),(4,0),(4,3),(5,3),(5,4),(6,5)]`. Even lifting **all** QKs of $R_k = V \setminus N^+_D[\hat{K}_1^{(\pi)}]$ over all 6 cascade-shifted permutations yields $\min |Q| = 4 > 3 = \lfloor 7/2 \rfloor$.

---

## 3. Benchmarks & Deep SA Evidence on ALL-QK 3-Acyclic Digraphs

| Benchmark / Search | Class & Size | Exact / Empirical Result |
|---|---|---|
| $P_7^+$ (Paley + 1 sink/v) | Oriented, sf, 3-acyclic, $n = 14$ (56 QKs, **0 disjoint pairs**) | **ALL-QK:** $\min\|Q\| = 4 \le 7$, **FSQK $\le 3/7$**, **WLQK $\ge 4/7$**, Triple-Disjoint ($Q_0 \cap Q_1 \cap Q_2 = \emptyset$) |
| $O(P_7, m)$ ($m \ge 1$) | Oriented, sf, 3-acyclic, $n = 7(1+m)$ (0 disjoint pairs) | **ALL-QK:** $\min\|Q\| = 1 + 3m \le \lfloor n/2 \rfloor$, **FSQK $\le 3/7$**, **WLQK $\ge 4/7$** |
| $C_{15}(1,2,4,8)$ | Oriented, SC, 4-reg, 3-acyclic, $n = 15$ (68 QKs) | **ALL-QK:** $\min\|Q\| = 2 \le 7$, **FSQK $\le 2/15$**, **WLQK $= 1$** |
| $O(T_5, m)$ ($m = 4, 5$) | Oriented, sf, 2-acyclic ($\subseteq$ 3-acyclic), $n = 25, 30$ | **ALL-QK:** $\min\|Q\| = 1 + 2m \le \lfloor n/2 \rfloor$, **FSQK $\le 2/5$**, **WLQK $\ge 3/5$** |
| Random + SA ALL-QK ($n = 6 \dots 16$, ori + digons) | **54,074** exact-LP evaluations (43,612 SA $n=7..13$ + 8,962 SA $n=14..16$ + 1,500 random) | **0 SQK CEs**, **0 FSQK CEs** (worst $= 0.50000$), **0 WLQK CEs** (worst $= 0.60000$), **0 Triple-Disjoint CEs** |

---

## 4. Exact Sharp Boundary & Open Frontier

- **Proved & Closed:**
  - All 2-acyclic / 2-OKP digraphs (Lane 71: Two Disjoint QKs, Full SQK, Full FSQK $\le 1/2$, Plain WLQK $\ge 1/2$) and 2-OKP + 1 sink (Corollary 2.1).
  - 3-acyclic / 3-OKP Kernel-Plus-2-OKP Lift & Exact $K$-Duality (Theorem 2): whenever $R = V \setminus N^+_D[K]$ is source-free or $N^-_D(K) \cap R = \emptyset$, $w(K) \le w(N^+_D(K))$ closes FSQK/SQK while $w(K) \ge w(N^+_D(K))$ unconditionally closes Plain WLQK $\ge 1/2$.
- **Sharply Refuted:** All partition-locked 3-acyclic QK families (`6perm_raw`, `6perm_sh`, `Complement-Stage QK`, `Full-Lift raw`, `Full-Lift sh`, and raw/shifted out-kernel averaging $\min(|K| - |N^+(K)|) \le 0$).
- **Surviving Open Frontier (0 CEs in 54k+ exact-LP evals):** ALL-QK Full Integral SQK ($\le \lfloor n/2 \rfloor$), ALL-QK Full FSQK ($\le 1/2$), ALL-QK Plain WLQK ($\ge 1/2$), and ALL-QK Triple-Disjoint QKs ($Q_1 \cap Q_2 \cap Q_3 = \emptyset$) on general source-free 3-acyclic digraphs (with $P_7^+$ proving that 3-set or larger averaging is strictly necessary since 2-set disjointness fails).

---

## 5. Artifacts
- `scratch/sqk-lane-3acyclic-sqk/verify_all.py` — exact integer/`Fraction` verification script (exit 0).
- `scratch/sqk-lane-3acyclic-sqk/probe_3acyclic.cpp` — initial 3-acyclic engine sweep (4,000 random instances + $P_7, P_7^+$).
- `scratch/sqk-lane-3acyclic-sqk/probe_deep_3acyclic.cpp` — ALL-QK benchmarks and minimal CE search.
- `scratch/sqk-lane-3acyclic-sqk/probe_theorems.cpp` — out-kernel averaging and full-lift sweep.
- `scratch/sqk-lane-3acyclic-sqk/sa_3acyclic.cpp` — SA on Full-Lift SQK and ALL-QK FSQK/WLQK/Triple-Disjoint ($n = 7 \dots 13$).
- `scratch/sqk-lane-3acyclic-sqk/probe_gshift_and_sa.cpp` — $G_{\mathrm{shift}}^{(t)}$ verification, Shifted Full-Lift SA, and ALL-QK SA ($n = 14 \dots 16$).
