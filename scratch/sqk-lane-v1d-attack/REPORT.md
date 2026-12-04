# SQK Lane: V1D-SQK & Strict Even-Order SQK — Adversarial Attack, Unconditional Classes, and V1D Arc-Pinning

## Executive Summary
We subjected **Vertex 1-Domination SQK (V1D-SQK)** and its sharpest consequence **Strict Even-Order SQK** ($\gamma_{QK}(D) \le \frac{n}{2} - 1$ for every non-cycle-union source-free digraph of even order $n$) to a two-pronged campaign: aggressive C++17 adversarial search (Target 1) and unconditional class proofs + V1D Arc-Deletion Pinning on a minimum counterexample (Target 2).

- **Target 1 (Adversarial Attack): 0 Counterexamples.**
  - Independently verified V1D-SQK exhaustively over all $761,804$ source-free digraphs (including digons) for $n \le 5$ (`exhaustive_n5_v1d.cpp`, 31.5 ms, 0 failures), which by Lane 57's Non-Essential Vertex Theorem proves **Strict Even-Order SQK for all $2^{30}$ digraphs at $n = 6$ (including digons)**.
  - Tested 36 structured even-order gluings of $T(K_2^*, k)$, $T(C_4, k)$, digon rings, and $C_4$-blowups, plus high-$\gamma$ C++17 SA (`sa_adversarial_v2.cpp`) for non-cycle-union even-order digraphs ($n = 8, 10, 12, 14, 16, 18$, both oriented and with digons) and direct V1D-SQK with essential-$N^+(t)$ enforced ($n = 7..16$, oriented and digons): **0 counterexamples** (all tight ceilings hit with $\ge 2$ surviving QKs).
- **Target 2.1 (Unconditional V1D-SQK & V1D-FSQK Classes):**
  - **Proved unconditionally (Theorem 1):** **V1D-SQK holds for all finite loopless source-free digraphs with $\alpha(D) \le 3$ (incl. digons)** via a 3-line Chvátal–Lovász-at-$t$ Lemma (Lemma 0) for $n \ge 6$ and exhaustive $n \le 5$.
  - **Proved unconditionally (Theorems 2 & 3):** **Every finite loopless source-free quasi-transitive digraph (incl. digons) has TWO VERTEX-DISJOINT QUASI-KERNELS $Q_1, Q_2$ BOTH 1-DOMINATING $t$**, hence **V1D-FSQK ($\mathrm{val}_{\mathrm{V1D-FSQK}}(D, t) \le 1/2$) and V1D-SQK** hold unconditionally for all source-free quasi-transitive digraphs! Proof uses a new **Two-King Theorem for $N^-[t]$** in source-free semicomplete digraphs (Theorem 2) plus the Bang-Jensen–Huang decomposition.
  - **Sharp Separation (V1D-FSQK vs V1D-SQK):** The 4-vertex 3-colorable out-kernel-perfect cograph $D_4 = (K_2^* \sqcup K_1) \vee K_1$ (`out=[6,5,8,0]`) at sink $t=3$ has **exact $\mathrm{val}_{\mathrm{V1D-FSQK}}(D_4, 3) = 1 > 1/2$** (every V1D-QK contains $3$: $\{0,3\}$ and $\{1,3\}$), proving V1D-FSQK $\le 1/2$ fails on cographs, out-kernel-perfect, 2-KP, and 3-/4-colorable digraphs (while integral V1D-SQK holds).
  - **Unblocked & Local-In-King-Covered Digraphs:** Exact `Fraction` LP checks across exhaustive $n \le 4$ (all 2,428 sf digraphs), 10,600+ random $n = 5..8$, and 6,000+ SA LP evaluations ($n = 5..8$) found **0 failures of V1D-FSQK $\le 1/2$** (max value exactly $1/2$). A 3-option constructive lift engine (using Lemma 1 + 2-step lift + CL-at-$t$) passed 6,664/6,664 unblocked instances ($n = 4..8$) and proves V1D-FSQK $\le 1/2$ unconditionally whenever $t \notin I$ and either $w'(U^+) \ge w'(U^-)$ or Lemma 1's $S_0$ avoids $U^+$ (and in particular whenever $t \notin I$ is a sink).
  - **Complete Joins $D_1 \vee D_2$ (Cographs):** Proved V1D-SQK unconditionally for complete joins when $V_2^{\text{dom}} \ne \emptyset$ and $t \in V_1 \cup V_2^{\text{dom}}$ (and verified 0 failures across 22,287 general joins $n = 4..10$).
- **Target 2.2 (V1D Arc-Deletion Pinning on a Minimum Counterexample $(D, t)$):**
  - Proved **V1D Arc-Deletion Pinning (Theorem P1)**, **Digon In-Degree-1 (Theorem P2)**, **2-Reach Subsumption & Sink In-Degree-1 (Theorem P3)** (noting the sharp distinction when $v \in N^-(t)$), **Local-In-King Obstruction in $N^-[t]$ (Theorem P4)** ($\Delta^*(\{u\}) \ge 2 - (n \bmod 2)$ and $|N^{++}[u]| \ge 3$ for every local-in-king $u \in N^-[t]$), and **Unconditional Target-Sink Elimination (Theorem P5)**: **$d^+_D(t) \ge 1$ ALWAYS** (for both even and odd $n$!), and for **even $n$, $D$ has ZERO sinks anywhere** ($d^+_D(v) \ge 1\;\forall v \in V(D)$).

---

## 1. Target 1 — Adversarial Attack Results

### 1.1 Exhaustive $n \le 5$ V1D-SQK & $n = 6$ Strict Even-Order Corollary
`exhaustive_n5_v1d.cpp` enumerates all $(2^{n-1}-1)^n$ source-free digraphs (including digons) for $n = 2..5$:
- $n = 2$: $1$ sf digraph, $0$ V1D-SQK failures.
- $n = 3$: $27$ sf digraphs, $0$ V1D-SQK failures.
- $n = 4$: $2,401$ sf digraphs, $0$ V1D-SQK failures.
- $n = 5$: $759,375$ sf digraphs, $0$ V1D-SQK failures (31.5 ms).

**Corollary (Exact $n = 6$ Strict Even-Order SQK, incl. digons):** Every finite loopless source-free digraph $D$ on $n = 6$ vertices (all $2^{30}$ digraphs, digons allowed) that is not a disjoint union of directed cycles has a non-essential vertex $x$ ($D - x$ source-free of order 5). Picking $v \in N^-_D(x)$ and applying V1D-SQK to $(D - x, v)$ yields $Q \in \mathcal{Q}(D - x)$ with $|Q| \le 2$ and $v \in N^+_{D-x}[Q]$, whence $Q \in \mathcal{Q}(D)$ and $\gamma_{QK}(D) \le 2 = \frac{6}{2} - 1$.

### 1.2 Structured Even-Order Families & High-$\gamma$ C++17 SA
- **Structured even-order families (`sa_even_tight.cpp`):** 36 constructions (overlapping gluings of $T(K_2^*, k_1)$ and $T(K_2^*, k_2)$ with cross/back-arcs, gluings of $T(C_4, k_1)$ and $T(C_4, k_2)$, digon rings, $C_4$-blowups): **0 counterexamples**.
- **High-$\gamma$ SA for even-order non-cycle-unions (`sa_adversarial_v2.cpp`, maximizing $\gamma_{QK}$ primary, minimizing count at $\gamma_{QK}$ secondary):**
  - $n = 8, 10, 12, 14, 16, 18$ (both digons and oriented): SA reached the tight ceiling $\gamma_{QK} = n/2 - 1$ at every order, with **0 counterexamples** (`min_QKs_at_max >= 2` for $n=8,10$, `>= 4` for $n=12$, `>= 12` for $n=14,16$, `>= 24` for $n=18$).
- **High-$\gamma$ SA for direct V1D-SQK with essential $N^+(t)$ enforced (`sa_adversarial_v2.cpp`):**
  - $n = 7..16$ (both digons and oriented): SA reached $\gamma_{\mathrm{V1D}} = \lfloor n/2 \rfloor$ across the board, with **0 counterexamples** (`min_V1D_QKs >= 2` everywhere).

---

## 2. Target 2.1 — Unconditional V1D-SQK & V1D-FSQK Theorems

### Lemma 0 (3-Line Chvátal–Lovász-at-$t$)
For **every** finite loopless digraph $D = (V, A)$ (sources and digons allowed) and **every** $t \in V$, there exists $Q \in \mathcal{Q}(D)$ with $t \in N^+_D[Q]$ (and $|Q| \le \alpha(D)$).

*Proof.* Let $Q' \in \mathcal{Q}(D - N^+_D[t])$ (exists by Chvátal–Lovász). If $N^-_D(t) \cap Q' \ne \emptyset$, then $Q := Q'$ is independent, 2-dominates $V \setminus N^+_D[t]$, 1-dominates $t$, and hence 2-dominates $N^+_D(t)$, so $Q \in \mathcal{Q}(D)$ with $t \in N^+_D(Q)$. Otherwise $N^-_D(t) \cap Q' = \emptyset$, so $Q := Q' \cup \{t\}$ is independent and 2-dominates $V$ with $t \in Q$. $\square$

### Theorem 1 (Unconditional V1D-SQK for $\alpha(D) \le 3$, incl. digons)
Every finite loopless source-free digraph $D$ with $\alpha(D) \le 3$ satisfies V1D-SQK.

*Proof.* For $n \ge 6$, Lemma 0 yields $Q \in \mathcal{Q}(D)$ with $t \in N^+_D[Q]$ and $|Q| \le \alpha(D) \le 3 \le \lfloor n/2 \rfloor$. For $2 \le n \le 5$, V1D-SQK holds exhaustively over all $761,804$ source-free digraphs (Suite 1). $\square$

### Theorem 2 (Two-King Theorem for $N^-[t]$ in Semicomplete Digraphs, incl. digons)
For every finite loopless source-free semicomplete digraph $Q^*$ and every $t \in V(Q^*)$, the closed in-neighborhood $N^-_{Q^*}[t]$ contains **at least two distinct out-kings** of $Q^*$.

*Proof.* Let $A := N^-_{Q^*}(t) \ne \emptyset$ and $B := V(Q^*) \setminus N^-_{Q^*}[t]$; since $Q^*$ is semicomplete, $t \to b$ for every $b \in B$. Every out-king $u^*$ of $Q^*[A]$ is an out-king of $Q^*$ (it 2-dominates $A$, 1-dominates $t$, and 2-dominates $B$ via $u^* \to t \to B$). If $Q^*[A]$ has $\ge 2$ out-kings, we are done. Otherwise $Q^*[A]$ has a unique out-king $u^*$, which must be the unique source of $Q^*[A]$ (every source-free semicomplete digraph has $\ge 2$ out-kings). Since $Q^*$ is source-free, $u^*$ has an in-neighbor $w \in V(Q^*) \setminus A$.
- If $w = t$ ($t \leftrightarrow u^*$), then $t \to u^* \to (A \setminus \{u^*\})$ and $t \to B$, so $t$ is an out-king of $Q^*$, giving $\{t, u^*\} \subseteq N^-_{Q^*}[t]$.
- If $w \in B$ ($t \to w \to u^*$), and $t$ is an out-king of $Q^*$, we have $\{t, u^*\}$. Otherwise $A_{\text{far}} := \{a \in A \setminus \{u^*\} : a \notin N^{++}_{Q^*}[t]\} \ne \emptyset$. For every $a \in A_{\text{far}}$ and $b \in B$, we cannot have $b \to a$ (else $t \to b \to a$), so semicompleteness gives $a \to b$; in particular $a \to w \to u^*$. Let $a^*$ be an out-king of $Q^*[A_{\text{far}}]$. Then $a^*$ 1-dominates $t$ and $B$, 2-dominates $u^*$ (via $w$), 2-dominates $A_{\text{far}}$, and 2-dominates $(A \setminus \{u^*\}) \setminus A_{\text{far}} \subseteq N^{++}_{Q^*}[t]$ (via $a^* \to t \to a'$ or $a^* \to b \to a'$). Thus $\{u^*, a^*\} \subseteq N^-_{Q^*}[t]$ are two distinct out-kings of $Q^*$. $\square$

### Theorem 3 (Two Disjoint V1D-QKs $\implies$ V1D-FSQK $\le 1/2$ & V1D-SQK for ALL Quasi-Transitive Digraphs, incl. digons)
Every finite loopless source-free quasi-transitive digraph $D$ and every $t \in V(D)$ has **two vertex-disjoint quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$ with $t \in N^+_D[Q_1] \cap N^+_D[Q_2]$**.

*Proof.* By strong induction on $n \ge 2$ (base $n=2$ is $K_2^*$ with $\{0\}, \{1\}$) and the Bang-Jensen–Huang canonical decomposition $D = Q^*[H_1, \dots, H_q]$ ($q \ge 2$):
- **Case A ($D$ not strong, $Q^*$ transitive):** Let $U_1, \dots, U_k$ be the sources of $Q^*$. Since $D$ is source-free, each $H_{U_i}$ is source-free (order $\ge 2$, strictly smaller than $n$). Any union $\bigcup_{i=1}^k Q_i$ ($Q_i \in \mathcal{Q}(H_{U_i})$) is in $\mathcal{Q}(D)$ and 1-dominates every non-source block $H_X$ (by transitivity of $Q^*$). Applying induction gives two disjoint QKs in each $H_{U_i}$ (both 1-dominating $t$ if $t \in H_{U_i}$); their unions are two disjoint V1D-QKs of $(D, t)$.
- **Case B ($D$ strong, $Q^*$ strongly connected semicomplete):** Let $t \in H_1$. By Theorem 2, $N^-_{Q^*}[1]$ contains two distinct out-kings $k_1, k_2$ of $Q^*$. For each $i \in \{1, 2\}$, pick $Q_i \in \mathcal{Q}(H_{k_i})$ (using Lemma 0 so $t \in N^+_{H_1}[Q_i]$ if $k_i = 1$). Then $Q_1 \subseteq H_{k_1}$ and $Q_2 \subseteq H_{k_2}$ are vertex-disjoint V1D-QKs of $(D, t)$. $\square$

### Sharp Separation & Unblocked / Complete Join Status
- **V1D-FSQK Fails on Cographs / 3-Colorable / Out-KP / 2-KP:** On $D_4 = (K_2^* \sqcup K_1) \vee K_1$ (`out=[6,5,8,0]`, $0 \leftrightarrow 1$, $0 \to 2$, $1 \to 2$, $2 \to 3$), the unique V1D-QKs for $t = 3$ are $\{0, 3\}$ and $\{1, 3\}$, so $\mathrm{val}_{\mathrm{V1D-FSQK}}(D_4, 3) = 1 > 1/2$, while integral V1D-SQK holds ($2 \le 4/2$).
- **Unblocked & Local-In-King-Covered Digraphs:** Exact `Fraction` LP checks found **0 failures** of $\mathrm{val}_{\mathrm{V1D-FSQK}}(D, t) \le 1/2$ across exhaustive $n \le 4$, 10,600+ random $n = 5..8$, and 6,000+ SA LP evaluations ($n = 5..8$). Via arc-peeling IS-support reduction + Lemma 1 + 2-step lift + Lemma 0 (CL-at-$t$), V1D-FSQK $\le 1/2$ is proved unconditionally for any $(D, t, I, w)$ whenever $t \notin I$ and either $w'(U^+) \ge w'(U^-)$ (Option 1: $\{t\} \cup S'$) or Lemma 1's $S_0 \subseteq U$ avoids $U^+$ (Option 0 + Subcase 3a); closing the remaining balanced-$U^+/U^-$ overlap case unconditionally remains open.
- **Complete Joins $D_1 \vee D_2$ ($|V_2| \le \lfloor n/2 \rfloor$):** Proved V1D-SQK unconditionally whenever $V_2^{\text{dom}} \ne \emptyset$ and $t \in V_1 \cup V_2^{\text{dom}}$ (and verified 0 failures across 22,287 general joins $n = 4..10$).

---

## 3. Target 2.2 — V1D Arc-Deletion Pinning on a Minimum Counterexample $(D, t)$

Let $(D, t)$ be an order-minimal, then arc-minimal counterexample to V1D-SQK ($n \ge 6$, or $n \ge 7$ if oriented).

- **Theorem P1 (V1D Arc-Deletion Pinning):** For every deletable arc $e = (u, v)$ ($d^-_D(v) \ge 2$), there exists $Q_e \in \mathcal{Q}(D - e)$ with $|Q_e| \le \lfloor n/2 \rfloor$ and $t \in N^+_{D-e}[Q_e]$. Any such $Q_e$ satisfies $\{u, v\} \subseteq Q_e$ (unique internal arc $e$, so $v \not\to u$), $Q_e \cap N^-_D(v) = \{u\}$, $Q_e \cap N^+_D(v) = \emptyset$, and $P_e := Q_e \setminus \{v\}$ is an independent set in $D$ of size $\le \lfloor n/2 \rfloor - 1$. Whenever $t \notin N^+_D(v) \setminus N^+_D[P_e]$ (in particular whenever $t = v$ or $t \notin N^+_D(v)$), $P_e$ already 1-dominates $t$, forcing a nonempty uncovered set $L_e \subseteq N^{++}_D(v) \setminus (N^+_D[v] \cup N^{++}_D[P_e])$.
- **Theorem P2 (Digon In-Degree-1):** Every digon $a \leftrightarrow b$ satisfies $d^-_D(a) = d^-_D(b) = 1$, digons are pairwise vertex-disjoint, and no digon is an isolated $K_2^*$ component.
- **Theorem P3 (2-Reach Subsumption & Sink In-Degree-1):** For every deletable arc $(u, v)$ with $t \notin N^+_D(v)$ (including every deletable arc $(u, t)$ into $t$, and every deletable arc $(t, x)$ out of $t$ since $(x, t) \notin A(D)$ by Theorem P2), $N^{++}_D(v) \not\subseteq N^+_D[v]$ and $N^{++}_D(v) \not\subseteq N^{++}_D[u]$. In particular, **every sink $v \in V(D)$ has $d^-_D(v) = 1$**. (Sharp nuance: when $v \in N^-_D(t)$, $P_e$ may fail only $t \in N^+_D[P_e]$ rather than 2-domination.)
- **Theorem P4 (Local-In-King Obstruction in $N^-_D[t]$):** Every local-in-king $u \in N^-_D[t]$ satisfies $|N^{++}_D[u]| \ge 3$ and $D - N^{++}_D[u]$ must have sources with iterated peeling surplus $\Delta^*(\{u\}) \ge 2 - (n \bmod 2)$ (in particular, no $u \in N^-_D[t]$ can be a universal out-king or leave $D - N^{++}_D[u]$ source-free).
- **Theorem P5 (Unconditional Target-Sink Elimination & Even-Order Zero-Sink Theorem):**
  1. **For ALL $n$ (both even and odd): $d^+_D(t) \ge 1$ ($t$ can NEVER be a sink!).**
     *Proof.* If $d^+_D(t) = 0$, then $D' := D - t$ is source-free of order $n - 1$. If $n = 2k$ is even, order-minimality gives $Q' \in \mathcal{Q}(D')$ with $|Q'| \le k - 1$; then $Q'$ (if $N^-_D(t) \cap Q' \ne \emptyset$) or $Q' \cup \{t\}$ (if not) is in $\mathcal{Q}_{\mathrm{V1D}}(D, t)$ of size $\le k$, contradiction. If $n = 2k + 1$ is odd and $D'$ is not a disjoint union of directed cycles, Lane 57's Non-Essential Vertex Theorem (using V1D-SQK at order $n - 2$) gives $\gamma_{QK}(D') \le k - 1$, yielding the same contradiction. If $D' = C_{l_1} \sqcup \dots \sqcup C_{l_r}$ is a disjoint union of directed cycles, pick $u \in N^-_D(t) \cap V(C_{l_1})$, choose $Q_1 \in \mathcal{Q}(C_{l_1})$ containing $u$ of size $\lceil l_1/3 \rceil \le l_1/2$ and $Q_i \in \mathcal{Q}(C_{l_i})$ of size $\lceil l_i/3 \rceil \le l_i/2$ ($i \ge 2$); then $Q = \bigcup Q_i \in \mathcal{Q}_{\mathrm{V1D}}(D, t)$ has $|Q| \le \sum l_i/2 = k = \lfloor n/2 \rfloor$, contradiction! $\square$
  2. **For EVEN $n$: $D$ has ZERO sinks anywhere ($d^+_D(v) \ge 1$ for all $v \in V(D)$).**
     *Proof.* For any sink $s \ne t$, $(D - s, t)$ has a V1D-QK $Q'$ of size $\le n/2 - 1$; either $Q'$ (if $s \in N^{++}_D[Q']$) or $Q' \cup \{s\}$ (if not) is in $\mathcal{Q}_{\mathrm{V1D}}(D, t)$ of size $\le n/2$, contradiction. $\square$

---

## 4. Verification
All exact integer and `Fraction` checks pass in `python3 scratch/sqk-lane-v1d-attack/verify_all.py` (exit code 0, all 3 suites passed). No tracked repository files or Lean files were modified.
