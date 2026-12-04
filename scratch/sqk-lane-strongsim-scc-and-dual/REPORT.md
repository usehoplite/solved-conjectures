# Lane 122: Audit of Lane 119 `StrongSim(D)`, Universal SCC Reduction & Forced-Seed `StrongSim(C, A_1)`, Quasi-Transitive / 2-OKP / Directed-Cograph `StrongSim(D)`, and 3-Acyclic / Global $(w, c)$-Dual Probe

**Directory:** `scratch/sqk-lane-strongsim-scc-and-dual/` (zero tracked repository file modifications).
**Verification:** `python3 scratch/sqk-lane-strongsim-scc-and-dual/verify_all.py` (exact `Fraction` arithmetic, 4 suites, exit code 0).

---

## 0. Definitions and Exact $(w, c)$-Farkas Dual

Let $D = (V, A)$ be a finite loopless digraph (digons allowed unless explicitly stated oriented). Let $N^+_D(v) = \{u \in V : v \to u\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, and $N^-_D(v) = \{u \in V : u \to v\}$. A vertex $v$ is a **source** if $N^-_D(v) = \emptyset$; $D$ is **source-free** if every vertex has $d^-_D(v) \ge 1$. A **quasi-kernel (QK)** $Q \subseteq V$ is an independent set ($u \not\to v$ for all $u, v \in Q$) such that every $v \in V$ is reachable from $Q$ by a directed path of length $\le 2$; let $\mathcal{Q}(D)$ be the set of all QKs of $D$.

A digraph $D$ satisfies **`StrongSim(D)`** if there exists a probability distribution $\lambda \in \Delta(\mathcal{Q}(D))$ such that for every $v \in V(D)$:
$$\Pr_{Q \sim \lambda}[v \in Q] \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{Q \sim \lambda}[v \in N^+_D[Q]] \ge \frac{1}{2}.$$
Equivalently, $\beta_{\text{strong}}(D) := \max_{\lambda \in \Delta(\mathcal{Q}(D))} \min_{v \in V} \min\bigl(1 - \Pr_\lambda[v \in Q],\; \Pr_\lambda[v \in N^+_D[Q]]\bigr) \ge \frac{1}{2}$.

**Immediate Consequences of `StrongSim(D)`:**
1. `Sim(D)`: $\mathbb{E}_\lambda[|Q|] = \sum_{v \in V} \Pr_\lambda[v \in Q] \le n/2$ and $\Pr_\lambda[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$.
2. Full FSQK $\le 1/2$, Plain WLQK $\ge 1/2$, and **Full Integral SQK** ($\exists Q \in \mathcal{Q}(D)$ with $|Q| \le \lfloor n/2 \rfloor$).

**Exact $(w, c)$-Farkas Dual:** By Farkas' Lemma / LP duality, `StrongSim(D)` holds if and only if for every $w, c \in \mathbb{R}_{\ge 0}^{V(D)}$, there exists $Q \in \mathcal{Q}(D)$ with
$$\Psi_{w, c}(Q) := \bigl(2w(N^+_D[Q]) - w(V)\bigr) + \bigl(c(V) - 2c(Q)\bigr) \ge 0.$$
Equivalently, $w(N^+_D[Q]) + c(V \setminus Q) \ge \frac{1}{2}(w(V) + c(V))$. Note the useful identity $\Psi_{e_v, e_v}(Q) = 2 \cdot \mathbf{1}[v \in N^+_D(Q)] \ge 0$ (equality iff $v \notin N^+_D(Q)$).

---

## 1. Target 1 — Independent Line-by-Line Audit of Lane 119 Theorems 1–3

All three theorems of Lane 119 (`thr_c7da693daa854e13b7639012bf64c7be`) are **100% airtight** with zero mathematical gaps.

### Audit of Lane 119 Theorem 1 (All Source-Free Semicomplete Digraphs Satisfy `StrongSim`)
**Theorem (Lane 119 Thm 1, verified).** Every finite loopless source-free semicomplete digraph $D$ ($n \ge 2$, digons allowed) satisfies `StrongSim(D)`.

*Line-by-line audit & edge cases:*
1. Fix arbitrary $w, c \in \mathbb{R}_{\ge 0}^{V(D)}$. Choose $k^* \in \arg\max_{v \in V} \bigl(w(N^+_D[v]),\; |N^+_D(v)|\bigr)$ lexicographically.
   - *King check (handles zero weights and ties):* If $\text{dist}_D(k^*, u) \ge 3$, then $u \notin N^+_D[k^*]$ and $x \not\to u$ for all $x \in N^+_D(k^*)$. By semicompleteness, $u \to k^*$ and $u \to x$ for all $x \in N^+_D(k^*)$, so $N^+_D[k^*] \subseteq N^+_D(u) \subsetneq N^+_D[u]$. Thus $w(N^+_D[u]) \ge w(N^+_D[k^*])$ and $|N^+_D(u)| \ge |N^+_D(k^*)| + 1$, contradicting lexicographic maximality of $k^*$. Hence $\{k^*\} \in \mathcal{Q}(D)$.
   - *Lower bound on $A := w(N^+_D[k^*])$:* By semicompleteness ($\mathbf{1}[u \to v] + \mathbf{1}[v \to u] \ge 1$, $\ge 2$ on digons),
     $$\sum_{v \in V} w(v)\, w(N^+_D[v]) = \sum_{v \in V} w(v)^2 + \sum_{\{u, v\}} w(u)w(v)(\mathbf{1}[u \to v] + \mathbf{1}[v \to u]) \ge \frac{1}{2} w(V)^2 + \frac{1}{2}\sum_{v \in V} w(v)^2 \ge \frac{1}{2} w(V)^2.$$
     Hence $A \ge \frac{1}{2} w(V)$ (trivially $0 \ge 0$ if $w(V) = 0$).
2. Let $R := \{v \in V \setminus \{k^*\} : \text{dist}_D(v, k^*) \le 2\}$. Because $D$ is **source-free**, $N^-_D(k^*) \neq \emptyset$, and $N^-_D(k^*) \subseteq R$, so **$R \neq \emptyset$** (including $n = 2$, where $D = K_2^{\leftrightarrow}$ and $|R| = 1$).
3. Choose $k_2 \in \arg\max_{v \in R} \bigl(w(N^+_D[v]),\; |N^+_D(v) \cap R|\bigr)$ lexicographically.
   - *King check for $k_2$ in $D$:* (i) $k_2 \in R \implies \text{dist}_D(k_2, k^*) \le 2$. (ii) For $y \in U := V \setminus (R \cup \{k^*\})$, either $k_2 \to k^*$ (then $y \not\to k_2$ else $y \in R$, so $k_2 \to y$) or $\exists x \in N^-_D(k^*)$ with $k_2 \to x$ (then $y \not\to x$ else $y \in R$, so $x \to y$ and $k_2 \to x \to y$). (iii) If $r \in R$ had $\text{dist}_D(k_2, r) \ge 3$ in $D$, then $r$ beats $k_2$ and all of $N^+_D(k_2)$, so $N^+_D[k_2] \subseteq N^+_D(r)$, giving $w(N^+_D[r]) \ge w(N^+_D[k_2])$ and $|N^+_D(r) \cap R| \ge |N^+_D(k_2) \cap R| + 1$, contradicting maximality of $k_2$ in $R$. Hence $\{k_2\} \in \mathcal{Q}(D)$ with $k_2 \neq k^*$.
4. *Exact perfect-square bound:* Partition $V = \{k^*\} \sqcup U \sqcup S_R \sqcup T_R$, where $S_R = R \cap N^+_D(k^*)$ and $T_R = R \setminus N^+_D(k^*)$. Note every $u \in U$ has $k^* \to u$ (since $u \notin R \implies u \not\to k^*$), so $N^+_D[k^*] = \{k^*\} \sqcup U \sqcup S_R$ and $V \setminus N^+_D[k^*] = T_R$. Moreover, every $x \in T_R$ has $x \to k^*$ and $x \to u$ for all $u \in U$ (else $u \to x \to k^*$ puts $u \in R$).
   Let $a = w(k^*), u = w(U), s = w(S_R), t = w(T_R)$, and $B = w(N^+_D[k_2])$. From $A = a + u + s \ge \frac{1}{2}(a + u + s + t)$ we get $a + u \ge t - s$.
   - If $s + t = 0$, then $t = 0$, so $A + B \ge w(V)$ trivially.
   - If $s + t > 0$, summing $w(v)\,w(N^+_D[v])$ over $v \in R$ gives $(s + t)B \ge \frac{1}{2}(s + t)^2 + t(a + u)$, hence
     $$(s + t)(B - t) \ge \frac{1}{2}(s^2 - t^2) + t(a + u) \ge \frac{1}{2}(s^2 - t^2) + t(t - s) = \frac{1}{2}(s - t)^2 \ge 0.$$
     Thus $B \ge t$, so $A + B \ge a + u + s + t = w(V)$.
   *(Audit note: in Lane 119's summary text, the square was written $\frac{1}{2}(w(S_R) - w(U))^2$ with $U$ denoting $V \setminus N^+[k^*]$; in the partition above $T_R = V \setminus N^+[k^*]$, so the exact square is $\frac{1}{2}(w(S_R) - w(T_R))^2 \ge 0$.)*
5. Since $k^* \neq k_2$, $c(k^*) + c(k_2) \le c(V)$, so $\Psi_{w,c}(k^*) + \Psi_{w,c}(k_2) = 2(A + B - w(V)) + 2(c(V) - c(k^*) - c(k_2)) \ge 0$, hence $\max(\Psi_{w,c}(k^*), \Psi_{w,c}(k_2)) \ge 0$ (covering $c(V) = 0$ and $w(V) = 0$ uniformly). $\square$

### Audit of Lane 119 Theorem 2 (Lexicographic Kernel-Blowup Lifting)
**Verified airtight.** If $D$ satisfies `StrongSim(D)` via $\lambda$ and each $H_v$ is a nonempty digraph admitting an **out-kernel** $K_v$ ($K_v$ independent and $N^+_{H_v}[K_v] = V(H_v)$), then $\widehat{Q} = \bigcup_{v \in Q} K_v$ is a valid QK of $G = D[\{H_v\}]$ (independence follows from independence of $Q$ and $K_v$; 2-domination uses $K_v \neq \emptyset$ and $N^+_{H_v}[K_v] = V(H_v)$), and for every $x \in V(H_u)$: $\Pr[x \in \widehat{Q}] \le \Pr[u \in Q] \le 1/2$ and $\Pr[x \in N^+_G[\widehat{Q}]] = \Pr[u \in N^+_D[Q]] \ge 1/2$.

### Audit of Lane 119 Theorem 3 (Downstream-DAG & Twin-Partner Lifting)
**Verified airtight.** For a sink $z$ in a source-free digraph $D$ with $D_0 = D - z$ satisfying `StrongSim(D_0)`, any $u \in N^-_D(z) \neq \emptyset$ gives $p_1 + p_2 \ge \Pr[u \in N^+_{D_0}[Q_0]] \ge 1/2 \implies p_3 \le 1/2$. Setting $\alpha_z = \min(1, (1/2 - p_3)/p_2)$ (or $0$ if $p_2 = 0$) satisfies both $p_3 + \alpha_z p_2 \le 1/2$ and $p_1 + p_3 + \alpha_z p_2 \ge 1/2$, preserving all $D_0$-marginals. For an independent partner set $L$ with nonempty $N^-_D(l) \subseteq V_0$ and $N^+_D(l) \cap Q_0 = \emptyset$ whenever $l \notin N^+_D(Q_0)$, the exact same $\alpha_l$ randomization preserves independence, 2-domination, and all `StrongSim` marginals.

---

## 2. Target 2 — NEW LANDMARK THEOREM A: Universal Hereditary SCC Reduction & Forced-Seed `StrongSim(C, A_1)`

**Theorem A (Universal Hereditary SCC Reduction & Forced-Seed `StrongSim`).**
*Let $\mathcal{F}$ be any hereditary class of finite loopless digraphs (closed under induced subdigraphs; in particular, the class of all finite loopless digraphs). Suppose that every **strongly connected** digraph $C \in \mathcal{F}$ of order $|C| \ge 2$ satisfies `StrongSim(C)`. Then:*
1. *(Forced-Seed `StrongSim(H, S)`)* For **every** digraph $H \in \mathcal{F}$ ($|V(H)| \ge 1$) and **every** subset $S \subseteq V(H)$ with $\mathrm{Src}(H) \subseteq S$, there exists a probability distribution $\lambda_{H, S}$ over independent sets $Q \subseteq V(H)$ such that:
   - every $Q \in \mathrm{supp}(\lambda_{H, S})$ 2-dominates every vertex of $V(H) \setminus S$ inside $H$;
   - $\Pr_{Q \sim \lambda_{H, S}}[v \in Q] \le \frac{1}{2}$ for all $v \in V(H)$;
   - $\Pr_{Q \sim \lambda_{H, S}}[v \in N^+_H[Q]] \ge \frac{1}{2}$ for all $v \in V(H)$.
2. *(Forced-Seed `StrongSim(C, A_1)`)* For every strongly connected $C \in \mathcal{F}$ ($|C| \ge 2$) and every nonempty proper subset $A_1 \subsetneq V(C)$, setting $H = C - A_1$ and $S = N^+_C(A_1) \cap V(H)$ gives $\mathrm{Src}(H) \subseteq S$, so Forced-Seed `StrongSim(C, A_1)` holds.
3. *(Universal SCC Reduction)* Every **source-free** digraph $D \in \mathcal{F}$ satisfies `StrongSim(D)` (take $H = D$, $S = \emptyset = \mathrm{Src}(D)$).

**Proof (by strong induction on $n = |V(H)|$).**
- **Base case $n = 1$:** $V(H) = \{v\}$, so $v \in \mathrm{Src}(H) \subseteq S$. Set $\lambda_{H, S} = \frac{1}{2}\delta_{\{v\}} + \frac{1}{2}\delta_\emptyset$. All three conditions hold trivially ($V(H) \setminus S = \emptyset$, $\Pr[v \in Q] = \Pr[v \in N^+_H[Q]] = 1/2$).
- **Inductive step ($n \ge 2$):** Assume (1) holds for all induced subdigraphs of order $< n$. Let $H \in \mathcal{F}$ have $|V(H)| = n$ and $\mathrm{Src}(H) \subseteq S$.
  - **Case 1: $H$ is strongly connected.** Since $n \ge 2$, `StrongSim(H)` holds by hypothesis; any $\lambda_H \in \Delta(\mathcal{Q}(H))$ witnessing `StrongSim(H)` 2-dominates all of $V(H) \supseteq V(H) \setminus S$ and satisfies all three conditions.
  - **Case 2: $H$ is not strongly connected.** Decompose $H$ into its strongly connected components $B_1, B_2, \dots, B_k$ ($k \ge 2$, hence $1 \le |B_i| < n$ for all $i$) in topological order (all arcs between distinct SCCs go from $B_i$ to $B_j$ with $i < j$). We construct a random independent set $Q = Q_1 \cup \dots \cup Q_k$ ($Q_i \subseteq B_i$) sequentially for $i = 1, \dots, k$, maintaining on $V_{\le i} := B_1 \cup \dots \cup B_i$ and $Q_{\le i} := Q_1 \cup \dots \cup Q_i$:
    - (I1) $Q_{\le i}$ is independent in $H[V_{\le i}]$ and 2-dominates every vertex of $V_{\le i} \setminus S$ inside $H[V_{\le i}]$;
    - (I2) $\Pr[v \in Q_{\le i}] \le \frac{1}{2}$ for all $v \in V_{\le i}$;
    - (I3) $\Pr[v \in N^+_H[Q_{\le i}]] \ge \frac{1}{2}$ for all $v \in V_{\le i}$.

    Given $Q_{<i}$ satisfying (I1)–(I3) on $V_{<i}$:
    - **Subcase 2a: $|B_i| = 1$, say $B_i = \{v\}$.**
      - If $N^-_H(v) = \emptyset$, then $v \in \mathrm{Src}(H) \subseteq S$ and $v$ has no arcs to or from $V_{<i}$. Set $Q_i = \{v\}$ with probability $1/2$ and $Q_i = \emptyset$ with probability $1/2$ (independently of $Q_{<i}$). Then (I1)–(I3) hold immediately.
      - If $N^-_H(v) \neq \emptyset$, then by topological ordering $N^-_H(v) \subseteq V_{<i}$ and $v$ has no out-arcs to $V_{<i}$. Pick any $u \in N^-_H(v) \subseteq V_{<i}$. Partition the sample space of $Q_{<i}$ into:
        - Event 1 ($p_1$): $v \in N^+_H(Q_{<i})$;
        - Event 2 ($p_2$): $v \notin N^+_H(Q_{<i})$ and $N^-_H(v) \cap N^+_H(Q_{<i}) \neq \emptyset$;
        - Event 3 ($p_3 = 1 - p_1 - p_2$): $N^-_H(v) \cap N^+_H[Q_{<i}] = \emptyset$.

        Whenever $u \in N^+_H[Q_{<i}]$, either Event 1 or Event 2 occurs, so by (I3) on $u$, $p_1 + p_2 \ge \Pr[u \in N^+_H[Q_{<i}]] \ge 1/2$, hence $p_3 \le 1/2$. Set $\alpha_v := \min\bigl(1, \frac{1/2 - p_3}{p_2}\bigr)$ if $p_2 > 0$ (else $0$). Set $Q_i = \emptyset$ on Event 1, $Q_i = \{v\}$ on Event 3, and $Q_i = \{v\}$ with probability $\alpha_v$ (else $\emptyset$) on Event 2. Then $Q_{\le i}$ is independent, 2-dominates $v$, leaves $V_{<i}$ marginals unchanged, and gives $\Pr[v \in Q_{\le i}] = p_3 + \alpha_v p_2 \le 1/2$ and $\Pr[v \in N^+_H[Q_{\le i}]] = p_1 + p_3 + \alpha_v p_2 \ge 1/2$.
    - **Subcase 2b: $|B_i| \ge 2$ ($B_i$ is strongly connected with $|B_i| < n$).**
      Condition on the realized $Q_{<i}$, and let $A'_1 := N^+_H(Q_{<i}) \cap B_i$.
      - If $A'_1 = \emptyset$: sample $Q_i \sim \lambda_{B_i}$ from `StrongSim(B_i)`.
      - If $A'_1 = B_i$: set $Q_i = \emptyset$. Every $v \in B_i$ is 1-dominated by $Q_{<i}$, with $\Pr[v \in Q_i \mid Q_{<i}] = 0 \le 1/2$ and $\Pr[v \in N^+_H[Q_{\le i}] \mid Q_{<i}] = 1 \ge 1/2$.
      - If $\emptyset \neq A'_1 \subsetneq B_i$: set $H' := H[B_i \setminus A'_1] \in \mathcal{F}$ and $S' := N^+_{B_i}(A'_1) \cap V(H')$. Because $B_i$ is strongly connected of order $\ge 2$, every source of $H'$ has an in-neighbor in $A'_1$, so $\mathrm{Src}(H') \subseteq S'$. Since $|V(H')| < |B_i| < n$, by the induction hypothesis sample $Q_i \sim \lambda_{H', S'}$.
        - *Independence:* $Q_i \subseteq B_i \setminus A'_1$ is independent in $H'$, has no in-arcs from $Q_{<i}$ (disjoint from $A'_1$), and has no out-arcs to $V_{<i}$ (topological order).
        - *2-domination of $B_i$:* $A'_1$ is 1-dominated by $Q_{<i}$; $S' = N^+_{B_i}(A'_1) \cap V(H')$ is 2-dominated by $Q_{<i}$; $V(H') \setminus S'$ is 2-dominated by $Q_i$ inside $H'$.
        - *Conditional marginals:* For $v \in A'_1$, $\Pr[v \in Q_i \mid Q_{<i}] = 0 \le 1/2$ and $\Pr[v \in N^+_H[Q_{\le i}] \mid Q_{<i}] = 1 \ge 1/2$. For $v \in V(H')$, $\Pr[v \in Q_i \mid Q_{<i}] \le 1/2$ and $\Pr[v \in N^+_H[Q_{\le i}] \mid Q_{<i}] \ge \Pr[v \in N^+_{H'}[Q_i] \mid Q_{<i}] \ge 1/2$.

      Averaging over $Q_{<i}$ by the law of total probability preserves (I2)–(I3) on $B_i$ and leaves $V_{<i}$ unchanged.

This completes the induction. Part (2) follows since every source of $C - A_1$ has an in-neighbor in $A_1$, and Part (3) is $S = \emptyset$. $\square$

**Proposition A1 (Unconditional 2-Element Forced-Seed `StrongSim(H, S)` for All OKP Digraphs).**
If $H$ is out-kernel-perfect (e.g., any DAG or bipartite digraph) and $\mathrm{Src}(H) \subseteq S$, let $Q_1 = \mathrm{OK}(H)$ and $Q_2 = \mathrm{OK}(H - Q_1)$. Then $Q_1 \cap Q_2 = \emptyset$, $N^+_H[Q_1] = V(H)$, and every $u \in Q_1 \setminus S$ has an in-neighbor in $V(H) \setminus Q_1 \subseteq N^+_H[Q_2]$ (so $Q_2$ 2-dominates $V(H) \setminus S$). Hence $\lambda = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ unconditionally witnesses Forced-Seed `StrongSim(H, S)`. $\square$

---

## 3. Target 3 — NEW LANDMARK THEOREM B: Unconditional `StrongSim(D)` for All Source-Free Quasi-Transitive Digraphs, 2-OKP, & Directed Cographs

### Lemma B1 (Half-Self Semicomplete Theorem)
**Lemma B1.** *Every finite loopless source-free semicomplete digraph $S$ ($n \ge 2$, digons allowed) admits a distribution $\lambda_S \in \Delta(\mathrm{Kings}(S))$ such that for every $u \in V(S)$:*
$$\lambda_S(u) \le \frac{1}{2} \qquad \text{and} \qquad \Pr_{k \sim \lambda_S}[u \in N^+_S(k)] + \frac{1}{2}\lambda_S(u) \ge \frac{1}{2}.$$

**Proof.** By Farkas' Lemma, it suffices to show that for every $w, c \in \mathbb{R}_{\ge 0}^{V(S)}$, there exists a king $k$ of $S$ with
$$\widetilde{\Psi}_{w, c}(k) := \bigl(2w(N^+_S(k)) + w(k) - w(V)\bigr) + \bigl(c(V) - 2c_k\bigr) \ge 0.$$
Define $f(v) := w(N^+_S(v)) + \frac{1}{2}w(v)$. Choose $k^* \in \arg\max_{v \in V} (f(v), |N^+_S(v)|)$ lexicographically.
1. *$k^*$ is a king:* If $\text{dist}_S(k^*, u) \ge 3$, then $u$ beats $k^*$ and all of $N^+_S(k^*)$, so $f(u) \ge w(k^*) + w(N^+_S(k^*)) + \frac{1}{2}w(u) \ge f(k^*)$ and $|N^+_S(u)| \ge |N^+_S(k^*)| + 1$, contradiction.
2. *$A' := f(k^*) \ge \frac{1}{2}w(V)$:* Summing $w(v) f(v)$ over $v \in V$ gives
   $$\sum_{v \in V} w(v)\Bigl(w(N^+_S(v)) + \frac{1}{2}w(v)\Bigr) = \frac{1}{2}\sum_{v \in V} w(v)^2 + \sum_{\{u, v\}} w(u)w(v)(\mathbf{1}[u \to v] + \mathbf{1}[v \to u]) \ge \frac{1}{2}w(V)^2.$$
3. Let $R := \{v \in V \setminus \{k^*\} : \text{dist}_S(v, k^*) \le 2\} \neq \emptyset$ (since $N^-_S(k^*) \neq \emptyset$), and choose $k_2 \in \arg\max_{v \in R} (f(v), |N^+_S(v) \cap R|)$ lexicographically. By the same argument as in Theorem 1, $k_2$ is a king of $S$ with $k_2 \neq k^*$.
4. Let $U = V \setminus (R \cup \{k^*\})$, $S_R = R \cap N^+_S(k^*)$, $T_R = R \setminus N^+_S(k^*)$, and set $a = w(k^*), u = w(U), s = w(S_R), t = w(T_R)$, $B' = f(k_2)$. We show $A' + B' \ge w(V)$, equivalently $B' \ge \frac{1}{2}a + t$:
   - **Bound 1 (source-free in-neighbor):** Since $N^-_S(k^*) \neq \emptyset$, pick $x \in N^-_S(k^*) \subseteq R$; then $x \to k^*$ gives $B' \ge f(x) \ge w(k^*) = a$.
   - **Bound 2 (averaging on $R$):** Every $x \in T_R$ beats $k^*$ and all of $U$, so $(s + t) B' \ge \sum_{v \in R} w(v) f(v) \ge \frac{1}{2}(s + t)^2 + t(a + u)$.
   - From $A' = \frac{1}{2}a + u + s \ge \frac{1}{2}(a + u + s + t)$, we have $u \ge t - s$.
   Now check all three cases:
   - *Case 1 ($s + t = 0$):* $t = 0$, so Bound 1 gives $B' \ge a \ge \frac{1}{2}a + t$.
   - *Case 2 ($s < t$):* $s + t > 0$ and $u \ge t - s > 0$. By Bound 2:
     $$(s + t)\Bigl(B' - \frac{1}{2}a - t\Bigr) \ge \frac{1}{2}(s^2 - t^2) + t(t - s) + \frac{1}{2}a(t - s) = \frac{1}{2}(t - s)^2 + \frac{1}{2}a(t - s) \ge 0.$$
   - *Case 3 ($s \ge t$ and $s + t > 0$):* If $a \ge 2t$, Bound 1 gives $B' \ge a \ge \frac{1}{2}a + t$. If $a < 2t$, then $s + t \ge 2t > a$, so Bound 2 gives
     $$B' - \Bigl(\frac{1}{2}a + t\Bigr) \ge \frac{1}{2}(s + t) + \frac{t}{s + t}a - \frac{1}{2}a - t = \frac{s - t}{2(s + t)}(s + t - a) \ge 0.$$
5. Since $k^* \neq k_2$, $c(k^*) + c(k_2) \le c(V)$, so $\widetilde{\Psi}_{w,c}(k^*) + \widetilde{\Psi}_{w,c}(k_2) = 2(A' + B' - w(V)) + 2(c(V) - c(k^*) - c(k_2)) \ge 0$. $\square$

### Lemma B2 (Universal Source-Peeling Plain WLQK $\ge 1/2$)
**Lemma B2.** *Let $\mathcal{F}$ be a hereditary class such that every source-free digraph in $\mathcal{F}$ of order $\le m$ satisfies Plain WLQK $\ge 1/2$ (in particular `StrongSim`). Then **every** digraph $H \in \mathcal{F}$ of order $\le m$ (even with sources!) satisfies Plain WLQK $\ge 1/2$.*

**Proof (by induction on $|V(H)|$).** If $H$ is source-free, done. Otherwise let $S_0 = \mathrm{Src}(H) \neq \emptyset$ and $H' = H - N^+_H[S_0] \in \mathcal{F}$. By induction $H'$ has $\mu' \in \Delta(\mathcal{Q}(H'))$ with $\Pr[x \in N^+_{H'}[Q']] \ge 1/2$ for all $x \in V(H')$. For every $Q' \in \mathrm{supp}(\mu')$, $Q = S_0 \cup Q'$ is a valid QK of $H$ (independent since $S_0$ has no in-arcs and $N^+_H(S_0)$ was deleted; 2-dominating since $S_0$ 1-dominates $N^+_H[S_0]$), covering $N^+_H[S_0]$ with probability $1$ and $V(H')$ with probability $\ge 1/2$. $\square$

### Theorem B (All Source-Free Quasi-Transitive Digraphs Satisfy `StrongSim(D)`)
**Theorem B.** *Every finite loopless source-free quasi-transitive digraph $D$ (arbitrary digons, arbitrary sinks) satisfies `StrongSim(D)` (and hence `Sim(D)`, Full FSQK $\le 1/2$, Plain WLQK $\ge 1/2$, and Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$).*

**Proof (by strong induction on $n = |V(D)|$).** Quasi-transitive digraphs form a hereditary class. Assume every source-free quasi-transitive digraph of order $< n$ satisfies `StrongSim`. By Theorem A (Hereditary SCC Reduction), it suffices to prove `StrongSim(C)` when $C$ is **strongly connected** of order $n \ge 2$.

By the Bang-Jensen–Huang (1995) Decomposition Theorem for strongly connected quasi-transitive digraphs, $C = S[H_1, \dots, H_k]$ where $S$ is a strongly connected semicomplete digraph of order $k \ge 2$ and each $H_i$ is a nonempty quasi-transitive digraph with $|V(H_i)| < n$.
- By Lemma B1, $S$ admits $\lambda_S \in \Delta(\mathrm{Kings}(S))$ with $\lambda_S(u) \le 1/2$ and $\Pr_{i \sim \lambda_S}[u \in N^+_S(i)] + \frac{1}{2}\lambda_S(u) \ge 1/2$ for all $u \in V(S)$.
- By the induction hypothesis and Lemma B2, each $H_i$ (even if $H_i$ has sources!) admits $\mu_i \in \Delta(\mathcal{Q}(H_i))$ with $\Pr_{Q_i \sim \mu_i}[x \in N^+_{H_i}[Q_i]] \ge 1/2$ for all $x \in V(H_i)$.
- Sample $i \sim \lambda_S$ and independently $Q_i \sim \mu_i$. Since $Q_i \neq \emptyset$ is a QK of $H_i$ and $i$ is a king of $S$, $Q_i$ is a valid QK of $C$ (independent in $H_i$, 2-dominating $H_i$, 1-dominating $H_j$ for $i \to_S j$, and 2-dominating $H_\ell$ for $i \to_S j \to_S \ell$).
- For every $x \in V(H_u)$:
  $$\Pr[x \in Q] = \lambda_S(u)\Pr_{\mu_u}[x \in Q_u] \le \lambda_S(u) \le \frac{1}{2},$$
  $$\Pr[x \in N^+_C[Q]] = \Pr_{i \sim \lambda_S}[u \in N^+_S(i)] + \lambda_S(u)\Pr_{\mu_u}[x \in N^+_{H_u}[Q_u]] \ge \Pr_{i \sim \lambda_S}[u \in N^+_S(i)] + \frac{1}{2}\lambda_S(u) \ge \frac{1}{2}.$$
Hence `StrongSim(C)` holds, closing the induction. $\square$

### Corollaries C1–C3 (2-OKP, Directed Cographs, & Hybrid SCC Closure)
- **Corollary C1 (All 2-OKP Digraphs — 2-Line Proof):** Let $D = A_1 \sqcup A_2$ be any finite loopless source-free 2-OKP digraph (including all 2-acyclic, 4-colorable, planar, bipartite, $\Delta^+ \le 2$, and $\Delta^- \le 2$ digraphs; arbitrary digons & sinks). By the audited Lane 104/106 15-line Shift + OKP-pair construction ($X = A_2 \setminus N^+(A_1)$, $\tilde{A}_1 = A_1 \cup X$, $\tilde{A}_2 = A_2 \setminus X$, $U = \tilde{A}_1 \setminus N^+(\tilde{A}_2)$, $Q_1 = K_U \cup K_{\tilde{A}_2 \setminus N^+(K_U)}$, $B_1 = \tilde{A}_1 \setminus K_U$, $Y = \tilde{A}_2 \setminus N^+(B_1)$, $Q_2 = K_Y \cup K_{B_1 \setminus N^+(K_Y)}$), $D$ admits two QKs $Q_1, Q_2$ with $Q_1 \cap Q_2 = \emptyset$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$. Setting $\lambda = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$ gives $\Pr_\lambda[v \in Q] \le 1/2$ and $\Pr_\lambda[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V(D)$, proving **`StrongSim(D)`** unconditionally.
- **Corollary C2 (All Directed Cographs):** Every strongly connected directed cograph $C$ ($|C| \ge 2$) is a full two-way join $D_1 \Leftrightarrow D_2$ ($D_1, D_2 \neq \emptyset$). Picking any $u \in D_1, v \in D_2$, both $\{u\}$ and $\{v\}$ are QKs of $C$ with $N^+_C[\{u\}] \cup N^+_C[\{v\}] = V(C)$, so $\frac{1}{2}\delta_{\{u\}} + \frac{1}{2}\delta_{\{v\}}$ proves `StrongSim(C)`. By Theorem A, **every source-free directed cograph** satisfies `StrongSim(D)`.
- **Corollary C3 (Hybrid SCC Closure):** By Theorem A, every finite loopless source-free digraph whose every non-trivial SCC ($|C| \ge 2$) is 2-OKP, semicomplete, quasi-transitive, a directed cograph, or a kernel-blowup / twin-partner lift of such digraphs satisfies `StrongSim(D)`.

---

## 4. 3-Acyclic Digraphs ($\vec{\chi}(D) \le 3$) & Finite Exact-LP SA Evidence (Not Proof)

1. **Refutation of 6-Permutation Distributions for 3-Acyclic `StrongSim`:** Matching Lane 102, both raw 6-permutation and cascade-shifted 6-permutation distributions fail `StrongSim(D)` on 3-acyclic digraphs (for instance, on $P_7$ with 3-acyclic partition $\{0,1,2\} \sqcup \{3,4\} \sqcup \{5,6\}$, the raw 6-permutation distribution has $\min_v \Pr[v \in N^+[Q]] = 1/3 < 1/2$, verified in `verify_all.py`).
2. **Exact-LP SA Search (93,037 Total Evaluations, 0 Counterexamples — Finite Evidence Only):**
   Using our exact dual-simplex C++17 solvers (`probe_strongsim.cpp` and `sa_deep_and_duals.cpp`):
   - Half-Self Semicomplete ($n = 2 \dots 10$, oriented & digons): **0 / 1,679** failures (`min_beta = 0.500000`).
   - Forced-Seed `StrongSim(C, A_1)` ($n = 4 \dots 10$): **0 / 2,100** failures (`min_beta = 0.500000`).
   - 3-Acyclic SC `StrongSim` ($n = 5 \dots 11$, oriented & digons + SA): **0 / 9,444** failures (`min_beta = 0.500000`).
   - $\Delta^-(D) \le 3$ SC `StrongSim` ($n = 5 \dots 11$): **0 / 1,700** failures (`min_beta = 0.500000`).
   - $\Delta^+(D) \le 3$ SC `StrongSim` ($n = 5 \dots 11$): **0 / 1,700** failures (`min_beta = 0.500000`).
   - Oriented Cographs SC `StrongSim` ($n = 4 \dots 10$, arbitrary orientations & digons on $P_4$-free graphs): **0 / 2,300** failures (`min_beta = 0.500000`).
   - Co-Bipartite ($\alpha \le 2$) SC `StrongSim` SA ($n = 5 \dots 11$): **0 / 32,088** failures (`min_beta = 0.500000`).
   - General Strongly Connected Cores `StrongSim` SA ($n = 6 \dots 11$): **0 / 42,026** failures (`min_beta = 0.500000`).

3. **Remaining Open Frontier:** Proving `StrongSim(D)` for general strongly connected digraphs (and specifically for strongly connected 3-acyclic, $\Delta^\pm \le 3$, $\alpha \le 2$, and oriented cograph cores). By Theorem A, any unconditional proof for strongly connected digraphs immediately settles Universal `StrongSim(D)`, `Sim(D)`, Full FSQK $\le 1/2$, Plain WLQK $\ge 1/2$, and Full Integral SQK for **all** finite loopless source-free digraphs.
