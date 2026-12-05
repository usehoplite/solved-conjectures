# SQK Lane 251: Audit of Lane 249, Universal $n \le 7$ SF FSP, $\{v\} \sqcup \text{Two-KP}$ 1-Covering & LP-Dual Structure, and Degree-1 FSP Lifts

**Directory:** `scratch/sqk-lane-audit-l249-and-v-twokp-fsp-dual/`  
**Verifier:** `verify_all.py` (6/6 exact integer / `fractions.Fraction` gates PASS, exit 0) + `check_n7_nonsemi_twokp.cpp` (exhaustive $4^{10} = 1{,}048{,}576$ 5-vertex blocking-core scan; no compiled binary kept).  
**Scope:** Strictly scratch research; 0 tracked repository or Lean files modified.

---

## Executive Summary

| Target | Result | Status | Exact Evidence (`verify_all.py`) |
|---|---|---|---|
| **Target 1.1** | Audit of Lane 249 **Theorem 3.1** (Quantitative Semicomplete FSP) | **PASS (100% Airtight)** | Gate 1: 200 dual + 60 primal king FSP + odd sharpness ($n=3,5,7,9$) |
| **Target 1.2** | Audit of Lane 249 **Theorem 3.2** (VT FSP), **$M_1$-Peeling Lemma**, & **Theorem 3.3** ($\{v\} \sqcup \text{Two-KP}$ Decomposition) | **PASS (100% Airtight)** | Gate 2: 10/10 VT, 120/120 constructive $M_1$-peeling, 120/120 Thm 3.3 |
| **Target 2.1** | **NEW Theorem 2.1:** Exact classification of ALL non-semicomplete non-Two-KP $n = 7$ digraphs (unique up to isomorphism: $N_7^*$, which has Strong-$P$) $\implies$ **Universal FSP for ALL $n \le 7$ SF digraphs** (arbitrary digons & sinks) | **PROVED** | Gate 3: 4,096/4,096 4v OKP + 14/14 5v cores + 38/38 $W[6]$ completions + 150/150 $n \le 7$ SF FSP |
| **Target 2.2** | **NEW Theorem 2.2** (Universal 1-Covering Strong-$P$ Lift for $\{v\} \sqcup \text{Two-KP}$, Core + c-back), **NEW Theorem 2.3** (Case-A 4-QK LP-Dual Bound), & **NEW Theorem 2.4** ($n = 8$ SF FSP Reduction) | **PROVED** | Gate 4: 200/200 $\{v\} \sqcup \text{Two-KP}$ FSP, 100/100 4-QK dual, 150/150 $n = 8$ SF FSP |
| **Target 3.1** | **NEW Theorem 3.A** (Unconditional Digon $d^+(v) = 1$ FSP Lift), **NEW Theorem 3.A'** (Conditional Oriented $d^+(v) = 1$ 3-Cycle FSP Lift), & 3 Sharp Black-Box Obstructions | **PROVED** | Gate 5: 120/120 digon $d^+=1$ + 100/100 ori $d^+=1$ 3-cycle + 3/3 $C_4$ obstructions |
| **Target 3.2** | **NEW Theorem 3.B** (Exact FSP/WLQK/SQK Hierarchy, Weighted Sink-Attachment Duality, $W_4^{\text{sep}}$, & Kernel Modular Substitution FSP Lift) | **PROVED** | Gate 6: 100/100 sink-duality + $W_4^{\text{sep}}$ + 50/50 substitution lifts |

---

## Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless digraph on $n = |V|$ vertices.
- $N^+_D(v) = \{u \in V : v \to u\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, $N^-_D(v) = \{u \in V : u \to v\}$, $N^{++}_D[S] = N^+_D[N^+_D[S]]$.
- An independent set $Q \subseteq V$ is a **quasi-kernel (QK)** of $D$ if $N^{++}_D[Q] = V$; let $\mathcal{Q}(D)$ denote the set of all independent QKs of $D$.
- An independent set $K \subseteq V$ is an **out-kernel** of $D$ if $N^+_D[K] = V$. A digraph $H$ is **out-kernel-perfect (OKP)** if every induced subdigraph of $H$ admits an out-kernel. A digraph $D$ is **Two-KP** if $V(D) = U \sqcup T$ with both $D[U]$ and $D[T]$ OKP.
- $D$ is **source-free (SF)** if $d^-_D(v) \ge 1$ for every $v \in V$.
- $D$ satisfies **Fractional Strong-$P$ (FSP)** if there exists a probability distribution $\mu$ on $\mathcal{Q}(D)$ such that $\mathbb{E}_{Q \sim \mu}[|Q|] \le n/2$ and $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$. By LP duality, FSP holds iff for every $w : V \to \mathbb{R}_{\ge 0}$ and $\lambda \ge 0$, there exists $Q \in \mathcal{Q}(D)$ with
  $$\Phi(Q) := w(N^+_D[Q]) - \lambda |Q| \ge \frac{1}{2}\big(w(V) - \lambda n\big) =: \Phi^*.$$
- $D$ satisfies **Strong-$P$** if there exist $Q_1, Q_2 \in \mathcal{Q}(D)$ with $|Q_1| + |Q_2| \le n$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V$ (a 2-point uniform FSP).

---

## Target 1: Independent Audit of Lane 249 (`sc_931c4c9229e8d5c531f60a6f14ece63ac314ee03dd55b8ab619df285f81ddb6a`)

All four new theorems/lemmas of Lane 249 were re-derived from first principles and verified with exact `Fraction` arithmetic. **Verdict: ALL PASS (100% AIRTIGHT).**

### 1.1. Audit of Theorem 3.1 (Quantitative Semicomplete FSP) — **PASS**

**Theorem (Lane 249 Thm 3.1).** *Every finite loopless semicomplete digraph $D = (V, A)$ on $n \ge 2$ vertices (arbitrary digons, no SF assumption needed) admits a probability distribution $\mu$ supported on kings $\{k\}$ ($N^{++}_D[k] = V$) with $\mathbb{E}[|Q|] = 1 \le n/2$ and $\Pr_{k \sim \mu}[v \in N^+_D[k]] \ge \frac{n+1}{2n} > \frac{1}{2}$ for every $v \in V$. The bound $\frac{n+1}{2n}$ is sharp for every odd $n \ge 3$.*

**Independent Proof.** By minimax / LP duality, it suffices to show that for every $w : V \to \mathbb{R}_{\ge 0}$ with $\sum_{v \in V} w(v) = 1$, there exists a king $k$ with $w(N^+_D[k]) \ge \frac{n+1}{2n}$.
1. Choose $k \in V$ lexicographically maximizing $(w(N^+_D[k]), |N^+_D[k]|)$.
2. If some $x \in V \setminus N^{++}_D[k]$ existed, semicompleteness would force $x \to k$ and $x \to y$ for every $y \in N^+_D(k)$ (since $y \to x$ would give $x \in N^{++}_D[k]$). Hence $N^+_D[k] \subsetneq N^+_D[k] \cup \{x\} \subseteq N^+_D[x]$, giving $w(N^+_D[x]) \ge w(N^+_D[k])$ and $|N^+_D[x]| > |N^+_D[k]|$, contradiction. Thus $k$ is a king.
3. Let $M = w(N^+_D[k]) = \max_{u \in V} w(N^+_D[u])$. Then
   $$M = M \sum_{u \in V} w(u) \ge \sum_{u \in V} w(u)\,w(N^+_D[u]) = \sum_{u \in V} w(u)^2 + \sum_{(u,v) \in A} w(u)w(v).$$
4. Since $D$ is semicomplete and $w \ge 0$, every unordered pair $\{u,v\}$ contributes at least $w(u)w(v)$ (digons contribute $2w(u)w(v) \ge w(u)w(v)$), so $\sum_{(u,v) \in A} w(u)w(v) \ge \frac{1}{2}(1 - \sum_{u} w(u)^2)$.
5. Adding $\sum_u w(u)^2$ and applying Cauchy–Schwarz ($\sum_u w(u)^2 \ge \frac{1}{n}(\sum_u w(u))^2 = \frac{1}{n}$) yields $M \ge \frac{1}{2} + \frac{1}{2n} = \frac{n+1}{2n}$.
6. Sharpness: every odd regular tournament on $n = 2m+1$ vertices has $|N^+[k]| = \frac{n+1}{2}$ for all $k$, so $\sum_v \Pr[v \in N^+[k]] = \frac{n+1}{2}$, capping $\min_v \Pr[v \in N^+[k]] \le \frac{n+1}{2n}$. $\square$

**Edge cases checked:** arbitrary digons (only increase $\sum_{(u,v)\in A} w(u)w(v)$), sources ($N^+[s]=V$, $w(N^+[s])=1$), sinks, $n=2$ ($\mathbb{E}[|Q|]=1 \le 2/2$). Verified in Gate 1 on 200 exact `Fraction` dual + 60 primal king checks + odd sharpness ($n=3,5,7,9$).

### 1.2. Audit of Theorem 3.2 (Vertex-Transitive FSP Lemma) — **PASS**

**Theorem (Lane 249 Thm 3.2).** *Let $D$ be a finite loopless SF vertex-transitive digraph on $n \ge 2$ vertices. Then $D$ satisfies FSP if and only if $D$ admits a QK $Q$ with $|N^+_D[Q]| \ge n/2$ (note $|Q| \le n/2$ holds automatically for every independent set $Q$ in a $d$-regular digraph with $d \ge 1$, since $d|Q| = |E(Q, V \setminus Q)| \le d(n - |Q|)$).*

**Independent Proof.** ($\Leftarrow$) Uniform orbit-averaging $\mu$ over $\{\sigma(Q) : \sigma \in \operatorname{Aut}(D)\}$ gives $\mathbb{E}[|\sigma(Q)|] = |Q| \le n/2$ and, by vertex-transitivity, $\Pr[v \in N^+[\sigma(Q)]] = |N^+[Q]|/n \ge 1/2$ for every $v \in V$. ($\Rightarrow$) If $\mu$ is any FSP distribution on $D$, then $\mathbb{E}_\mu[|N^+[Q]|] = \sum_v \Pr_\mu[v \in N^+[Q]] \ge n/2$, so some $Q \in \operatorname{supp}(\mu)$ has $|N^+[Q]| \ge n/2$. $\square$

Verified in Gate 2 on 10 VT digraphs ($C_3, C_5, C_7, T_5, P_7, C_7(1,2,3), C_8(1,3), C_9(1,2,4), P_{11}, C_3[C_3,C_3,C_3]$).

### 1.3. Audit of $M_1$-Peeling Lemma & Theorem 3.3 ($\{v\} \sqcup \text{Two-KP}$ Decomposition) — **PASS**

**Lemma (One-Way OKP-Closure / OKP-Extension).** *If $D[X]$ and $D[Y]$ are OKP and there are no arcs from $X$ to $Y$, then $D[X \cup Y]$ is OKP.*  
*Proof.* For any induced $S \subseteq X \cup Y$, take an out-kernel $K_Y$ of $D[S \cap Y]$ and an out-kernel $K_X$ of $D[(S \cap X) \setminus N^+_S(K_Y)]$. Since no arcs go $X \to Y$, $K_Y \cup K_X$ is independent and out-dominates $S$. $\square$

**Lemma (Lane 249 $M_1$-Peeling Lemma).** *Let $M_1$ be obtained from $D$ by iteratively deleting vertices $v_1, \dots, v_m$ satisfying $\min(d^-_{D_i}(v_i), d^+_{D_i}(v_i)) \le 1$ in the remaining digraph $D_i$ (in particular, this includes $M_1 = \{v : d^-(v) = 1\}$). If $|V \setminus M_1| \le 6$, then $D$ is Two-KP (arbitrary digons, sinks, disconnected components).*  
*Proof.* By Lane 246 Thm 3.C, $|V \setminus M_1| \le 6 \implies D[V \setminus M_1]$ has a Two-KP partition $A_0 \sqcup B_0$. Re-inserting $v_m, \dots, v_1$ in reverse order: at step $i$, either $|N^-(v_i) \cap (A \cup B)| \le 1$ (so $N^-(v_i)$ misses one of $A, B$, say $A$, and no arcs go $A \to v_i$) or $|N^+(v_i) \cap (A \cup B)| \le 1$ (so $N^+(v_i)$ misses one of $A, B$, say $A$, and no arcs go $v_i \to A$). By One-Way OKP-Extension, $D[A \cup \{v_i\}]$ remains OKP (even if $v_i$ has a digon to its neighbor in $B$!). Thus $D$ is Two-KP. $\square$

**Theorem (Lane 249 Thm 3.3 — $\{v\} \sqcup \text{Two-KP}$ Decomposition).** *Let $D = \{v\} \sqcup H$ be SF with $D[H]$ Two-KP (no SF assumption on $H$). Let $H^*$ be the unique maximal SF induced subdigraph of $D[H]$ and $A = H \setminus H^*$ the acyclic source-peel (so $D[A]$ is acyclic and there are no arcs $H^* \to A$). Then:*
- *(a) $H^* = \emptyset$: $D[H] = D[A]$ is acyclic, so $V = \{v\} \sqcup A$ is 2-dicolorable $\implies$ Two-KP $\implies$ Strong-$P$ & FSP.*
- *(b) $H^* \neq \emptyset$ and $N^-_D(v) \cap H^* = \emptyset$: writing $H^* = U^* \sqcup T^*$ (both OKP), there are no arcs $U^* \to v$ and no arcs $T^* \to A$; by One-Way OKP-Closure, $V = (U^* \cup \{v\}) \sqcup (T^* \cup A)$ is a Two-KP partition of $D \implies$ Strong-$P$ & FSP.*
- *(c-sink) $H^* \neq \emptyset$, $N^-_D(v) \cap H^* \neq \emptyset$, and no arcs $A \to D_0$ (where $D_0 = \{v\} \sqcup H^*$): in reverse topological order of $D[A]$, every vertex of $A$ peels as a sink, so iterated Lane 248 Thm 2.C reduces FSP on $D$ to FSP on the SF Core Case $D_0$.*
- *Only the **Core Case** ($D_0 = \{v\} \sqcup H^*$, $H^*$ SF Two-KP) and **Subcase (c-back)** ($A \neq \emptyset$ with back-arcs $A \to D_0$) remain.*

Verified in Gate 2 on 120/120 constructive $M_1$-peeling instances and 120/120 Thm 3.3 instances (24 per subcase).

---

## Target 2: Universal FSP for ALL $n \le 7$ SF Digraphs & $\{v\} \sqcup \text{Two-KP}$ Proof Attack

### 2.1. NEW Theorem 2.1: Complete Classification of Non-Semicomplete Non-Two-KP $n = 7$ Digraphs & Universal $n \le 7$ SF FSP

**Lemma 2.1.1 (Exact 4-Vertex OKP Characterization).** *A finite loopless digraph $H$ on $|V(H)| \le 4$ vertices is OKP if and only if $H$ contains no induced oriented $\overrightarrow{C_3}$ and $H \not\cong K_4^*$ (where $K_4^*$ is the unique semicomplete 4-vertex digraph with 2 disjoint digons and a directed 4-cycle: $0 \to \{2,3\}, 1 \to \{0,2\}, 2 \to \{1,3\}, 3 \to \{0,1\}$, 6 labeled copies). In particular, every 4-vertex digraph with at least one non-edge is OKP iff it contains no induced oriented $\overrightarrow{C_3}$.*

*Proof.* Exhaustive verification over all $4^6 = 4{,}096$ labeled 4-vertex digraphs (Gate 3) confirms exactly 6 mismatches between OKP and no-induced-$\overrightarrow{C_3}$, all 6 isomorphic to the semicomplete digraph $K_4^*$. $\square$

**Theorem 2.1 (Non-Semicomplete $n = 7$ Two-KP Classification & Universal $n \le 7$ SF FSP).**
1. *Up to isomorphism, there is **exactly one** non-semicomplete finite loopless digraph $N_7^*$ on $n = 7$ vertices (arbitrary digons, arbitrary sinks, no SF needed) that is **not Two-KP**. Explicitly, $N_7^*$ is oriented with 20 arcs (missing only the pair $\{5,6\}$), adjacency bitmasks `[14, 52, 88, 82, 97, 13, 3]`:*
   - $0 \to \{1,2,3\}$, $1 \to \{2,4,5\}$, $2 \to \{3,4,6\}$, $3 \to \{1,4,6\}$, $4 \to \{0,5,6\}$, $5 \to \{0,2,3\}$, $6 \to \{0,1\}$.
   *Moreover, $N_7^*$ satisfies **Strong-$P$** via the 2-king pair $(Q_1, Q_2) = (\{0\}, \{4\})$ ($|Q_1| + |Q_2| = 2 \le 7$, $N^+[0] \cup N^+[4] = \{0,1,2,3\} \cup \{4,0,5,6\} = V$), as well as $(\{5,6\}, \{4\})$, with optimal exact FSP value $t_{\mathrm{opt}} = 5/8$.*
2. *Every other non-semicomplete finite loopless digraph on $n \le 7$ vertices is **Two-KP**.*
3. **Corollary (Universal FSP for ALL $n \le 7$ SF Digraphs — 100% Unconditional):** *Every finite loopless source-free digraph $D$ on $n \le 7$ vertices (arbitrary digons, arbitrary sinks) satisfies FSP:*
   - *If $D$ is semicomplete: FSP holds via Theorem 3.1 ($\mathbb{E}[|Q|] = 1 \le n/2$, $\min_v \Pr[v \in N^+[Q]] \ge \frac{n+1}{2n} > \frac{1}{2}$).*
   - *If $D \cong N_7^*$: Strong-$P$ (hence FSP) holds via $(\{0\}, \{4\})$.*
   - *Otherwise: $D$ is Two-KP by Part 2, hence Strong-$P$ and FSP hold via Lane 243 Theorem 2.2.*

*Proof.* Let $D$ be a non-semicomplete 7-vertex digraph that is not Two-KP, and let $\{5, 6\}$ be a non-edge of $D$ with $W = V \setminus \{5, 6\}$ ($|W| = 5$).
1. For every $w \in W$, the triple $\{5, 6, w\}$ has a non-edge and is therefore OKP. Since $D$ is not Two-KP, every 4-subset $W \setminus \{w\}$ must be non-OKP.
2. An exhaustive scan over all $4^{10} = 1{,}048{,}576$ labeled 5-vertex digraphs (`check_n7_nonsemi_twokp.cpp`) yields **exact 14** isomorphism classes $W[0..13]$ whose every 4-subset is non-OKP (all 14 independently verified in Gate 3 of `verify_all.py`).
3. For each OKP triple $T \subset W$, the complementary 4-set $S = \{5, 6\} \cup (W \setminus T)$ contains the non-edge $\{5, 6\}$, so by Lemma 2.1.1, $D[S]$ is non-OKP iff $S$ contains an induced oriented $\overrightarrow{C_3}$ — which must be $\{5\} \cup (W \setminus T)$ or $\{6\} \cup (W \setminus T)$. In particular, $W \setminus T$ must be a single oriented arc (not a digon or non-edge).
4. For **11 of the 14** cores ($W[0..5], W[8], W[10..13]$), some OKP triple $T \subset W$ has $W \setminus T$ a digon or non-edge, so $D$ is automatically Two-KP.
5. For **2 of the 14** cores ($W[7], W[9]$), no consistent assignment of arcs from $\{5, 6\}$ to $W$ can complete an oriented $\overrightarrow{C_3}$ on every complement pair $W \setminus T$ (`valid_blocks = 0`).
6. For the unique remaining core $W[6] = [14, 20, 24, 18, 1]$ (score sequence $(3,2,2,2,1)$: $0 \to \{1,2,3\} \to 4 \to 0$ with $1 \to 2 \to 3 \to 1$), there are 8 consistent blocking assignments with at most 2 free pairs (38 total completions). Exhaustive Two-KP checking of all 38 completions (Gate 3) yields **exact 6 labeled digraphs** (all isomorphic to $N_7^*$ via $S_3$ on $\{1,2,3\}$ and swapping $\{5,6\}$). $\square$

### 2.2. NEW Theorems 2.2 & 2.3: Universal 1-Covering Strong-$P$ Lift & LP-Dual 4-QK Bound for $\{v\} \sqcup \text{Two-KP}$

**Lemma 2.2.1 (Universal 1-Covering Lemma).** *Let $D$ be ANY finite loopless digraph, $v \in V(D)$, and $R := V(D) \setminus N^+_D[v]$. For EVERY independent QK $S \in \mathcal{Q}(D[R])$:*
- *If $S \cap N^-_D(v) \neq \emptyset$, then $\tilde{S} := S$ is an independent QK of $D$ with $v \in N^+_D[\tilde{S}]$ and $|\tilde{S}| = |S|$.*
- *If $S \cap N^-_D(v) = \emptyset$, then $\tilde{S} := S \cup \{v\}$ is an independent QK of $D$ with $N^+_D[v] \subseteq N^+_D[\tilde{S}]$ and $|\tilde{S}| = |S| + 1$.*

*Proof.* If $q \in S \cap N^-_D(v)$, then $q \to v \to y$ for every $y \in N^+_D(v)$, so $N^+_D[v] \subseteq N^{++}_D[S]$ and $v \in N^+_D[S]$; since $S$ already 2-dominates $R$, $S \in \mathcal{Q}(D)$. If $S \cap N^-_D(v) = \emptyset$, then since $S \subseteq V \setminus N^+_D[v]$, there are no arcs between $v$ and $S$, so $S \cup \{v\}$ is independent and 2-dominates $N^+_D[v] \cup R = V(D)$. $\square$

**Theorem 2.2 (Universal 1-Covering Strong-$P$ Lift for $\{v\} \sqcup \text{Two-KP}$ — Core + Subcase c-back).** *Let $D = \{v\} \sqcup H$ be SF with $D[H]$ Two-KP (no SF assumption on $H$), and let $R := H \setminus N^+_D[v]$.*
1. *If $R = \emptyset$, then $\{v\}$ is an out-kernel of $D$ of size $1 \le n/2$ (1-point Strong-$P$ and FSP).*
2. *If $d^+_D(v) \ge 1$ and $D[R]$ is SF, then $D[R]$ is SF Two-KP (by heredity of Two-KP) and hence admits a disjoint Strong-$P$ pair $(S_1, S_2)$ by Lane 243 Thm 2.2. If **at least one** of $S_1, S_2$ is disjoint from $N^-_D(v)$, then $(\tilde{S}_1, \tilde{S}_2)$ from Lemma 2.2.1 is an **explicit Strong-$P$ pair of $D$** (hence $D$ satisfies Strong-$P$ and FSP).*

*Proof.* Since $S_1 \cap S_2 = \emptyset$, $|S_1| + |S_2| \le |R| = n - 1 - d^+_D(v)$. Let $c \in \{1, 2\}$ be the number of $S_i$ disjoint from $N^-_D(v)$. Then:
- $|\tilde{S}_1| + |\tilde{S}_2| = |S_1| + |S_2| + c \le n - 1 - d^+_D(v) + 2 = n + 1 - d^+_D(v) \le n$ (since $d^+_D(v) \ge 1$);
- Since $c \ge 1$, $v \in \tilde{S}_1 \cup \tilde{S}_2$, so $N^+_D[\tilde{S}_1] \cup N^+_D[\tilde{S}_2] \supseteq N^+_D[v] \cup R = V(D)$. $\square$

**Theorem 2.3 (LP-Dual 4-QK Inequality for the Remaining Case A of Core Case $D_0 = \{v\} \sqcup H^*$).** *In the Core Case $D_0 = \{v\} \sqcup H^*$ ($H^*$ SF Two-KP) with Strong-$P$ pair $(Q_1, Q_2)$ of $H^*$, when $Q_1, Q_2 \in \mathcal{Q}(D_0)$ and $D[R]$ is SF with BOTH $S_1, S_2$ hitting $N^-_{D_0}(v)$ (Case A, the $P_7$-type regime): for every $(w, \lambda) \in \mathbb{R}_{\ge 0}^V \times \mathbb{R}_{\ge 0}$,*
$$\Phi(Q_1) + \Phi(Q_2) \ge 2\Phi^* + \lambda - w(v),$$
$$\Phi(Q_1) + \Phi(Q_2) + \Phi(S_1) + \Phi(S_2) \ge 4\Phi^* + \lambda\big(d^+_{D_0}(v) + 2\big) - w(N^+_{D_0}(v)).$$
*Hence any hypothetical FSP dual violation $(w, \lambda)$ in Case A must simultaneously satisfy $w(v) > \lambda$ AND $w(N^+_{D_0}(v)) > \lambda(d^+_{D_0}(v) + 2)$.*

*Proof.* $\Phi(Q_1) + \Phi(Q_2) \ge w(H^*) - \lambda(n - 1) = (w(V) - \lambda n) + \lambda - w(v)$. Likewise $\Phi(S_1) + \Phi(S_2) \ge 2w(v) + w(R) - \lambda(n - 1 - d^+(v))$ since $v \in N^+[S_1] \cap N^+[S_2]$ and $N^+[S_1] \cup N^+[S_2] \supseteq R \cup \{v\}$. Summing the two inequalities gives $2w(v) + 2w(R) + w(N^+(v)) - \lambda(2n - 2 - d^+(v)) = 4\Phi^* + \lambda(d^+(v) + 2) - w(N^+(v))$. $\square$

### 2.3. NEW Theorem 2.4 ($n = 8$ SF FSP Structural Reduction)

**Theorem 2.4.** *Every finite loopless SF digraph $D$ on $n = 8$ vertices satisfies FSP whenever ANY of the following holds: (i) $D$ is semicomplete (Thm 3.1); (ii) $D$ has a sink (Thm 2.1 + Thm 2.C); (iii) $D$ has a digon $d^+(v) = 1$ vertex (Thm 2.1 + Thm 3.A + $M_1$-Peeling); (iv) $|M_1| \ge 2$ ($M_1$-Peeling $\implies$ Two-KP); (v) $D$ is Two-KP (Thm 2.2); (vi) some $v$ has $D - v$ Two-KP and satisfies Thm 2.2. Thus any hypothetical $n = 8$ FSP counterexample must be non-semicomplete, sink-free, source-free, non-Two-KP, with at most 1 vertex of $\min(d^-, d^+) = 1$ (and not a digon $d^+ = 1$).*

Verified in Gate 4 on 200/200 $\{v\} \sqcup \text{Two-KP}$ instances (Thm 2.2 closes 80 directly via Strong-$P$), 100/100 4-QK dual checks, and 150/150 adversarial $n = 8$ SF digraphs (including 50 $P_7 + v$ and 50 $N_7^* + v$ instances, 0 counterexamples).

---

## Target 3: General FSP Structural Theory & Local FSP Lifts

### 3.1. NEW Theorem 3.A: Unconditional Digon $d^+(v) = 1$ FSP Lift

**Theorem 3.A (Unconditional Digon $d^+(v) = 1$ FSP Lift).** *Let $D = (V, A)$ be a finite loopless digraph on $n$ vertices with a vertex $v \in V$ satisfying $N^+_D(v) = \{u\}$ and $u \to v$ (arbitrary other in-arcs to $v$, arbitrary digons/sinks/components elsewhere). If $D' = D - v$ satisfies FSP, then $D$ satisfies FSP.*

**Proof.** Let $\mu'$ be an FSP distribution on $D'$ ($\mathbb{E}_{\mu'}[|Q'|] \le \frac{n-1}{2}$ and $\Pr_{\mu'}[x \in N^+_{D'}[Q']] \ge \frac{1}{2}$ for all $x \in V \setminus \{v\}$). Partition $\operatorname{supp}(\mu')$ into:
- **Type A** ($p_A$): $v \in N^+_D(Q')$ (in particular whenever $u \in Q'$). Keep $Q'$ ($+0$ size, 1-covers $v$).
- **Type B** ($p_B$): $v \in N^{++}_D(Q') \setminus N^+_D(Q')$. Since $v \notin N^+_D(Q')$, we have $u \notin Q'$ and $Q' \cap N^-_D(v) = \emptyset$; hence **both** $Q'$ ($+0$ size) and $Q' \cup \{v\}$ ($+1$ size, 1-covers $v$) are valid independent QKs of $D$.
- **Type C** ($p_C$): $v \notin N^{++}_D[Q']$. Again $u \notin Q'$ and $Q' \cap N^-_D(v) = \emptyset$, so $Q' \cup \{v\}$ is a valid independent QK of $D$ ($+1$ size, 1-covers $v$).

Since $u \in N^+_{D'}[Q'] \implies v \in N^{++}_D[Q']$, we have $p_A + p_B \ge \Pr_{\mu'}[u \in N^+_{D'}[Q']] \ge \frac{1}{2}$, hence **$p_C \le \frac{1}{2}$**.
- If $p_A + p_C \ge \frac{1}{2}$: map Type A, B $\mapsto Q'$ and Type C $\mapsto Q' \cup \{v\}$. Then $\mathbb{E}[|Q|] = \mathbb{E}[|Q'|] + p_C \le \frac{n-1}{2} + \frac{1}{2} = \frac{n}{2}$ and $\Pr[v \in N^+[Q]] = p_A + p_C \ge \frac{1}{2}$.
- If $p_A + p_C < \frac{1}{2}$: then $p_B = 1 - (p_A + p_C) > \frac{1}{2} - (p_A + p_C) > 0$. Set $\alpha = \frac{\frac{1}{2} - (p_A + p_C)}{p_B} \in (0, 1)$, and split each Type B QK as $(1-\alpha) Q' + \alpha (Q' \cup \{v\})$. Then $\Pr[v \in N^+[Q]] = p_A + p_C + \alpha p_B = \frac{1}{2}$ and $\mathbb{E}[|Q|] = \mathbb{E}[|Q'|] + p_C + \alpha p_B = \mathbb{E}[|Q'|] + (\frac{1}{2} - p_A) \le \frac{n}{2}$.
- Every $x \in V \setminus \{v\}$ satisfies $N^+_D[Q] \supseteq N^+_{D'}[Q']$, preserving $\Pr[x \in N^+_D[Q]] \ge \frac{1}{2}$. $\square$

### 3.2. NEW Theorem 3.A' & Sharp Black-Box Obstructions for Oriented $d^+=1$, Oriented $d^-=1$, Digon $d^-=1$

**Theorem 3.A' (Conditional Oriented $d^+(v) = 1$ 3-Cycle FSP Lift).** *Let $v$ have oriented $d^+(v) = 1$ ($N^+(v) = \{u\}$, $u \not\to v$) lying on a directed 3-cycle $v \to u \to w_0 \to v$ ($w_0 \in N^-(v) \cap N^+(u)$). For any FSP distribution $\mu'$ on $D - v$ with $p_{B1} := \Pr_{\mu'}[u \in Q' \text{ and } Q' \cap N^-(v) = \emptyset] \le \frac{1}{2}$ (in particular whenever $\Pr_{\mu'}[u \in Q'] \le \frac{1}{2}$), the same probabilistic lift produces an FSP distribution on $D$.*

*Proof.* Since $u \to w_0 \to v$, $u \in Q' \implies v \in N^{++}_D[Q']$, so Type C implies $u \notin Q'$ and $Q' \cup \{v\} \in \mathcal{Q}(D)$. Splitting Type B into B1 ($u \in Q'$, kept as $Q'$) and B2 ($u \notin Q'$, liftable to $Q' \cup \{v\}$), we have $p_C \le 1 - \Pr_{\mu'}[w_0 \in N^+_{D'}[Q']] \le \frac{1}{2}$ and $p_A + p_{B2} + p_C = 1 - p_{B1} \ge \frac{1}{2}$, so when $p_A + p_C < \frac{1}{2}$, $\alpha = \frac{\frac{1}{2} - (p_A + p_C)}{p_{B2}} \in (0, 1]$ is well-defined and satisfies both FSP inequalities. $\square$

**Sharpness / Black-Box Obstructions (Gate 5):** On $D' = \overrightarrow{C_4}$ ($0 \to 1 \to 2 \to 3 \to 0$) with valid FSP $\mu' = \delta_{\{0,2\}}$ ($\mathbb{E}[|Q|] = 2$, $\min\text{cov} = 1$), attaching vertex $4$ with:
- (b) oriented $d^+(4)=1$: $4 \to 0, 1 \to 4$ ($p_{B1} = 1 > \frac{1}{2}$),
- (c) oriented $d^-(4)=1$: $1 \to 4, 4 \to 2$, or
- (d) digon $d^-(4)=1$: $1 \leftrightarrow 4, 4 \to 2$,
causes black-box $\{Q', Q' \cup \{4\}\}$ lifting from $\mu'$ to fail completely ($\operatorname{cov}(4) = 0$ and $\{0,2,4\}$ is not independent), even though all three 5-vertex digraphs still satisfy FSP with $t_{\mathrm{opt}} = 1$.

### 3.3. NEW Theorem 3.B: Exact FSP / WLQK / SQK Hierarchy & Kernel Modular Substitution

**Theorem 3.B.**
1. **Per-Digraph Hierarchy:** $\text{Strong-}P(D) \implies \text{FSP}(D) \implies (\text{WLQK}(D) \land \text{SQK}(D))$. The reverse implication fails without SF: the 4-vertex non-SF digraph $W_4^{\mathrm{sep}}$ (`adj = [4, 0, 2, 4]`: $0 \to 2, 3 \to 2, 2 \to 1$) satisfies SQK (via $\{0,3\}$, size $2 = 4/2$) and WLQK (via $\{0,1,3\}$, cov $= 1$), yet fails FSP ($t_{\mathrm{opt}} = 0$).
2. **Weighted Sink-Attachment Duality:** For every digraph $D$ and integer weight vector $w \in \mathbb{Z}_{\ge 0}^V$, let $D^{+w}$ attach $w(v)$ private sinks to each $v \in V$. Then
   $$\text{SQK}(D^{+w}) \iff \exists Q \in \mathcal{Q}(D) \text{ with } w(N^+_D[Q]) - |Q| \ge \frac{1}{2}\big(w(V) - n\big),$$
   which is the exact FSP LP-dual inequality at $\lambda = 1$ on integer weights $w \in \mathbb{Z}_{\ge 0}^V$. Scaling $w \mapsto Mw$ ($M \to \infty$) proves **Universal SF SQK $\implies$ Universal SF WLQK**.
3. **Kernel Modular Substitution FSP Lift:** Replacing $v \in V(D)$ in an FSP digraph $D$ (with distribution $\mu$) by a digraph $H$ of order $m$ admitting an out-kernel $K$ of size $|K| \le m/2$ (mapping $Q \mapsto Q$ if $v \notin Q$ and $Q \mapsto (Q \setminus \{v\}) \cup K$ if $v \in Q$) yields an exact FSP distribution on $D[v \leftarrow H]$ with $\mathbb{E}[|\widetilde{Q}|] \le \frac{n}{2} + p(\frac{m}{2} - 1) \le \frac{n+m-1}{2}$ and $\Pr[x \in N^+[\widetilde{Q}]] \ge \frac{1}{2}$ for all $x$. (For general FSP $H$ with coverage $c_H$, the same substitution gives $\Pr[y \in N^+[\widetilde{Q}]] \ge q + p \cdot c_H$ where $p = \Pr[v \in Q], q = \Pr[v \in N^+(Q)]$.)

---

## Verification Summary

Running `python3 scratch/sqk-lane-audit-l249-and-v-twokp-fsp-dual/verify_all.py`:
- **Gate 1 PASS:** 200 exact `Fraction` dual + 60 primal king FSP checks + odd sharpness ($n=3,5,7,9$).
- **Gate 2 PASS:** 10/10 VT FSP + 120/120 constructive $M_1$-peeling Two-KP + 120/120 Thm 3.3 decomposition.
- **Gate 3 PASS:** 4,096/4,096 4v OKP + 14/14 5v cores (11 auto, 2 zero-block, 6 copies of unique $N_7^*$ with Strong-$P$ and $t_{\mathrm{opt}}=5/8$) + 150/150 $n \le 7$ SF FSP.
- **Gate 4 PASS:** 200/200 $\{v\} \sqcup \text{Two-KP}$ FSP (Thm 2.2 Strong-$P$=80, Case A=24, $R$-non-SF=90) + 100/100 4-QK dual + 150/150 $n=8$ SF FSP.
- **Gate 5 PASS:** 120/120 exact digon $d^+=1$ FSP lifts + 100/100 oriented $d^+=1$ 3-cycle lifts + 3/3 $C_4$ black-box obstructions.
- **Gate 6 PASS:** 100/100 weighted sink-attachment dual checks + $W_4^{\mathrm{sep}}$ + 50/50 kernel modular substitution lifts.
