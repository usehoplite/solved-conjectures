# Direct Integral SQK: Strict Even-Order SQK & `Hd3_any` on Non-OKP Cores

## Executive Summary

1. **Target 1A — Strict Even-Order SQK via Two Disjoint QKs (Theorem 1.1, Unconditional incl. Digons):**
   Formalized the **3-line Two-Disjoint-QK $\implies$ Strict Even-Order SQK Theorem** together with a self-contained **5-line Bipartite Strict Even-Order SQK Proof** (Lemma 1.1A). Combined with Lanes 32, 49, and 68, this immediately proves $\gamma_{QK}(D) \le \frac{n}{2} - 1$ (for all non-even-cycle-unions) unconditionally (including digons) for **ALL 2-KP, 2-acyclic ($\vec{\chi} \le 2$), 4-colorable ($\chi \le 4$), OKP-FVS, cographs, quasi-transitive, and $\alpha(D) \le 3$** source-free digraphs.
2. **Target 1B — Unblocked / Local-In-King-Covered Strict Even-Order SQK (Theorem 1.2, Unconditional incl. Digons):**
   **PROVED** that EVERY finite loopless **local-in-king-covered** digraph (in particular, EVERY finite loopless source-free **unblocked** digraph) of even order $n = 2k$ satisfies $\gamma_{QK}(D) \le k - 1$ **unless $D \cong k C_2$** (a disjoint union of digons)! In particular, **EVERY oriented (digon-free) local-in-king-covered / unblocked digraph of even order satisfies $\gamma_{QK}(D) \le \frac{n}{2} - 1$ with ZERO exceptions.** The proof combines Maximal-Matching Peeling, Lane 56's Strict Weighted IS 1-Domination + 2-Step Lift, a self-contained proof of Sumner's Theorem (1979) on randomly matchable graphs ($K_{2r}$ or $K_{r,r}$), and Lemma 1.1A.
3. **Target 2A — Definitive Non-OKP Attack on `Hd3_any` & Exact Reduction to `Weighted-Hall-WLQK`:**
   - **Exact Sink-Bag Reduction (Theorem 2.0):** Any multi-step sink-bag attachment with pairwise distance $\ge 4$ between bags forces the hub set $W$ to be independent (hence OKP), which is already killed by Lane 64 Theorem 1.1. Thus any sink-bag refutation of `Hd3_any` MUST use a **non-OKP** hub set $W$ with distance-3 cross-bag edges, and `Hd3_any(H^+(M*m))` for large $M$ is **exact-equivalent** to **`Weighted-Hall-WLQK(H, m)`**: $\exists Q_H \in \mathcal{Q}(H)$ such that $\forall A \subseteq V(H) \setminus N^+_H[Q_H],\; m(A) \le m(N_{U(H)}(A) \cap N^+_H[Q_H])$ (strictly stronger than Plain WLQK $\ge 1/2$).
   - **0 Counterexamples** across **471,200** random sparse `(H, m)` pairs, **161,254** strictly non-OKP constrained SA instances ($n = 7..14$, where NO QK 1-dominates $\mathrm{supp}(m)$ — remarkably, `best_pass` NEVER dropped below **2**!), **82** structured non-OKP circulants ($n = 7..13$, $\times 25$ weights), **1,581** even local-in-king-covered digraphs, **3,000** 2-KP digraphs, general `Hd3_any` SA ($n = 12..20$), and **3,239** tight odd digraphs (`H2_allmin` / `Hd2_allmin`: 0 fails).
4. **Target 2B — Three New Unconditional `Hd2_any` / `Hd3_any` Theorems + Sharp Obstruction:**
   - **Theorem 2.1 (`Hd2_any` for Cographs):** Unconditional (incl. digons), 3-line proof ($\mathrm{diam}(U(D_1 \bowtie D_2)) \le 2$ + Lane 49 SQK).
   - **Theorem 2.2 (`Hd2_any` for Quasi-Transitive Digraphs):** Unconditional (incl. digons), 6-line proof via Bang-Jensen–Huang decomposition (strongly connected components have $\mathrm{diam} \le 2$; in non-strong transitive poset substitutions, source-block QKs 1-dominate all non-source blocks).
   - **Theorem 2.3 (`Hd3_allmin` for $\alpha(D) \le 3$):** Unconditional (incl. digons), 5-line proof; generalizes to ANY QK $Q$ with $|Q| \le 3$ and $2|Q| \le |V(C)|$ in any connected component $C$ (sharp at distance 3 vs distance 2).
   - **Proposition 2.4 (Obstruction):** Even in a **bipartite** digraph ($n = 14$), BOTH disjoint out-kernels $(X, Y)$ can fail `Hd3` simultaneously (match sizes $6, 6 < 7$), and in a 12-vertex 2-KP digraph, two disjoint QKs of size $5 \le 6$ can BOTH fail `Hd3`.

---

## Target 1: Strict Even-Order SQK Proofs

### Lemma 1.1A (Bipartite Strict Even-Order SQK — 5 Lines, Self-Contained)
Let $D = (X \sqcup Y, A)$ be a finite loopless source-free bipartite digraph of even order $n = 2k$. Then $\gamma_{QK}(D) \le k - 1$ unless $D$ is a disjoint union of directed even cycles ($C_{2m}$, $m \ge 1$).

**Proof.**
1. If $|X| \ne |Y|$, WLOG $|X| \le k - 1$. Since $D$ is source-free and $Y$ is independent, every $y \in Y$ has an in-neighbor in $X$, so $X$ is a kernel (hence QK) of size $\le k - 1$.
2. Otherwise $|X| = |Y| = k$. Suppose $\gamma_{QK}(D) \ge k$. For any $y \in Y$, $Q = Y \setminus \{y\}$ is independent of size $k - 1$. If no $x \in X$ has $N^-(x) = \{y\}$, then every $x \in X$ has an in-neighbor in $Q$, and $y$ has an in-neighbor $x^* \in X$ which in turn has an in-neighbor in $Q$, so $Q$ is a QK of size $k - 1$, contradiction.
3. Hence every $y \in Y$ has a vertex $x_y \in X$ with $N^-(x_y) = \{y\}$. Distinct $y$ yield distinct $x_y$; since $|X| = |Y| = k$, every $x \in X$ has $d^-(x) = 1$, and since $\sum_{y \in Y} d^+(y) = \sum_{x \in X} d^-(x) = k$ with $d^+(y) \ge 1$, every $y \in Y$ has $d^+(y) = 1$.
4. Symmetrically (testing $X \setminus \{x\}$), every $y \in Y$ has $d^-(y) = 1$ and every $x \in X$ has $d^+(x) = 1$.
5. Thus $d^+(v) = d^-(v) = 1$ for all $v \in V(D)$, so $D$ is a disjoint union of directed cycles; being bipartite, every cycle is even. $\blacksquare$

### Theorem 1.1 (Two-Disjoint-QK $\implies$ Strict Even-Order SQK — 3 Lines)
Let $D$ be a finite loopless source-free digraph of even order $n = 2k$ admitting two vertex-disjoint QKs $Q_1, Q_2 \in \mathcal{Q}(D)$. Then $\gamma_{QK}(D) \le k - 1$ unless $D$ is a disjoint union of directed even cycles.

**Proof.**
1. Since $Q_1 \cap Q_2 = \emptyset$, $|Q_1| + |Q_2| \le 2k$.
2. If $|Q_1| + |Q_2| < 2k$, then $\min(|Q_1|, |Q_2|) \le k - 1$.
3. If $|Q_1| + |Q_2| = 2k$, then $V(D) = Q_1 \sqcup Q_2$ is a bipartition of $D$ into independent sets, so Lemma 1.1A applies. $\blacksquare$

**Corollary 1.1:** Strict Even-Order SQK holds unconditionally (including digons) for **ALL 2-KP** (hence **ALL 2-acyclic**, **ALL 4-colorable**, **ALL OKP-FVS**, **ALL 1-KP**), **ALL cographs**, **ALL quasi-transitive**, and **ALL $\alpha(D) \le 3$** source-free digraphs (for $\alpha(D) \le 3$: $\gamma_{QK}(D) \le 3 \le n/2 - 1$ trivially for all even $n \ge 8$, and all $n \le 6$ are exhaustively proved).

### Theorem 1.2 (Unblocked / Local-In-King-Covered Strict Even-Order SQK — Unconditional)
Let $D = (V, A)$ be a finite loopless local-in-king-covered digraph (i.e., every $v \in V$ has an in-neighbor in $K(D) = \{u \in V : N^-(u) \subseteq N^+[u] \cup N^{++}[u]\}$; in particular, any finite loopless source-free unblocked digraph) of even order $n = 2k$ ($k \ge 1$). Then:
$$\gamma_{QK}(D) \le k - 1 \quad \text{unless } D \cong k C_2 \text{ (disjoint union of digons).}$$
In particular, every **oriented** (digon-free) even-order local-in-king-covered digraph satisfies $\gamma_{QK}(D) \le k - 1$ with **zero exceptions**.

**Proof.**
Suppose $\gamma_{QK}(D) \ge k$.
- **Step 1 (Maximal-Matching Peeling $\implies$ Randomly Matchable $U(D)$):**
  Let $M$ be any maximal matching of the underlying undirected graph $G = U(D)$, and let $I = V \setminus V(M)$. Since $M$ is maximal, $I$ is an independent set of $D$.
  Suppose $I \ne \emptyset$. Because $D$ is local-in-king-covered and $I$ is independent, every $q \in I$ has an in-neighbor $f(q) \in K(D) \setminus I$. Define $H = D[K(D) \setminus I]$ with integer weights $w_H(u) = |\{q \in I : f(q) = u\}|$ ($\sum w_H = |I| > 0$). By Lane 56 Lemma 1 (Weighted Independent 1-Domination), there is an independent set $S \subseteq V(H) = K(D) \setminus I$ with $w_H(N^+_H[S]) > |I|/2$.
  Let $R_2 = V \setminus (N^+[S] \cup N^{++}[S] \cup N^-(S))$, let $Q'$ be any QK of $D[R_2]$, and set $Q = S \cup Q'$. Since $S \subseteq K(D)$, every $v \in N^-(S)$ is 2-dominated by $S$, so $Q \in \mathcal{Q}(D)$. Moreover $S \cap I = \emptyset$, and every $q \in I$ with $f(q) \in N^+_H[S]$ lies in $N^+[S] \cup N^{++}[S]$, hence outside $Q$. Thus $|Q \cap I| \le |I| - w_H(N^+_H[S]) < |I|/2$. Since $Q$ is independent, $|Q \cap V(M)| \le |M|$. Therefore
  $$|Q| = |Q \cap V(M)| + |Q \cap I| < |M| + \frac{|I|}{2} = \frac{2|M| + |I|}{2} = k,$$
  contradicting $\gamma_{QK}(D) \ge k$. Thus $I = \emptyset$: **every maximal matching of $G = U(D)$ is a perfect matching** ($G$ is *randomly matchable*).
- **Step 2 (Sumner's Theorem — Self-Contained):**
  Every connected component $C$ of $G$ is randomly matchable of even order $2r$, and for every edge $xy \in E(C)$, $C - \{x, y\}$ is also randomly matchable (any maximal matching of $C - \{x, y\}$ extends by $xy$ to a maximal, hence perfect, matching of $C$). By induction on $r$: $r = 1 \implies K_2$; $r = 2 \implies K_4$ or $K_{2,2}$; for $r \ge 3$, $C - \{x, y\}$ must be connected (else deleting a cross-edge creates an odd component or a cut-vertex in a $\ge 4$-vertex component, contradicting induction), hence $C - \{x, y\} \in \{K_{2r-2}, K_{r-1,r-1}\}$, which forces $C \in \{K_{2r}, K_{r,r}\}$.
- **Step 3 (Component Classification):**
  Each weakly connected component $D_i$ of $D$ is local-in-king-covered of even order $2r_i$, with $\gamma_{QK}(D_i) \le r_i$ (Lane 56 Thm B2). Since $\gamma_{QK}(D) = \sum \gamma_{QK}(D_i) = k = \sum r_i$, every component must satisfy $\gamma_{QK}(D_i) = r_i$.
  - If $U(D_i) = K_{2r_i}$ with $r_i \ge 2$, then $D_i$ is semicomplete, so $\gamma_{QK}(D_i) = 1 \le r_i - 1$, impossible.
  - If $U(D_i) = K_{r_i, r_i}$ with $r_i \ge 2$, then $D_i$ is bipartite; by Lemma 1.1A, $\gamma_{QK}(D_i) = r_i$ forces $D_i$ to be a directed even cycle, so $r_i = 2$ and $D_i \cong C_4$. But $K(C_4) = \emptyset$, contradicting local-in-king-covered!
  - Hence $r_i = 1$ for every component $D_i$, and since $D_i$ is source-free, $D_i \cong C_2$ (digon). Thus $D \cong k C_2$. $\blacksquare$

---

## Target 2: `Hd3_any` on Non-OKP Cores & New Unconditional `Hd2_any`/`Hd3_any` Classes

### Theorem 2.0 (Exact Sink-Bag Reduction to `Weighted-Hall-WLQK`)
Let $H$ be any finite loopless source-free digraph and $H^+(\mathbf{m})$ be obtained by attaching a sink bag $S_u$ of size $m_u \ge 0$ to each $u \in V(H)$, with $W = \{u : m_u > 0\}$.
1. If $\mathrm{dist}_{U(D)}(S_u, S_v) \ge 4$ for all distinct $u, v \in W$ (including ANY 2-step or $k$-step sink-bag attachment $u \to a_u \to S_u$ on disjoint hubs), then the immediate hub set is an **independent set** (hence OKP), so Lane 64 Theorem 1.1 guarantees `Hd3_any` holds unconditionally.
2. For general (non-OKP) $W \subseteq V(H)$, `Hd3_any(H^+(M * m))` holds for all sufficiently large $M$ **if and only if** `Weighted-Hall-WLQK(H, m)` holds:
   $$\exists Q_H \in \mathcal{Q}(H) \text{ such that } \forall A \subseteq V(H) \setminus N^+_H[Q_H], \quad m(A) \le m\big(N_{U(H)}(A) \cap N^+_H[Q_H]\big).$$
   (Taking $A = V(H) \setminus N^+_H[Q_H]$ shows `Weighted-Hall-WLQK` strictly implies `Plain WLQK >= 1/2`.)

### New Unconditional `Hd2_any` & `Hd3_any` Theorems
- **Theorem 2.1 (Cographs `Hd2_any`):** Every finite loopless source-free cograph satisfies `Hd2_any` (hence `Hd3_any`). *Proof:* Closed under disjoint union; every complete join $D_1 \bowtie D_2$ has $\mathrm{diam}(U(D)) \le 2$, so `Hd2(D, Q)` $\iff 2|Q| \le |V(D)|$, which holds by Lane 49 Master Theorem 2. $\blacksquare$
- **Theorem 2.2 (Quasi-Transitive `Hd2_any`):** Every finite loopless source-free quasi-transitive digraph satisfies `Hd2_any` (hence `Hd3_any`). *Proof:* By Bang-Jensen–Huang (1995), each connected component is either strongly connected ($S[H_1, \dots, H_k]$, $S$ semicomplete $\implies \mathrm{diam}(U(D)) \le 2$, done by Lane 49 Master Theorem 3) or a non-strong transitive poset substitution $T[H_1, \dots, H_t]$ where every source $i \in S(T)$ has $H_i$ strongly connected and source-free (hence has a QK $Q_i \ne \emptyset$ with an `Hd2` matching inside $H_i$). Setting $Q = \bigcup_{i \in S(T)} Q_i$ gives an independent set that 2-dominates all source blocks and (by transitivity of $T$) 1-dominates all non-source blocks, with the union of the `Hd2` matchings inside source blocks. $\blacksquare$
- **Theorem 2.3 ($\alpha(D) \le 3$ `Hd3_allmin` & Universal $|Q| \le 3$ Lemma):** Every finite loopless source-free digraph with $\alpha(D) \le 3$ satisfies `Hd3(D, Q)` for **every minimum QK $Q$** (and more generally, any QK $Q$ with $|Q| \le 3$ and $2|Q| \le |V(C)|$ in a connected component $C$ satisfies `Hd3(C, Q)`). *Proof:* For $|V(C)| \le 5$, $|Q| \le 2$ and Hall holds trivially; for $|V(C)| \ge 6$, $|A|=1$ holds by source-freeness, $|A|=3$ ($A=Q$) has $N^{\le 3}_U(Q) \setminus Q = V(C) \setminus Q$ of size $\ge 3$, and if $|A|=2$ had $N^{\le 3}_U(A) \setminus Q = \{x\}$, then $N_U(A) \subseteq \{x\}$, $N_U(x) \subseteq Q$, and $N_U(Q \cap N_U(x)) \subseteq \{x\}$ (distance 3!), disconnecting $A \cup \{x\} \cup (Q \cap N_U(x))$ from the rest of $C$, forcing $|V(C)| \le |Q| + 1 \le 4 < 6$, contradiction. $\blacksquare$
- **Proposition 2.4 (Two-Disjoint-QK `Hd3` Obstruction):** Admitting two disjoint QKs (even two disjoint out-kernels in a bipartite digraph!) does NOT imply either of the two QKs satisfies `Hd3`: verified on an exact 14-vertex bipartite digraph (out-masks `[3456, 512, 0, 6144, 10368, 3072, 384, 16, 9, 6, 16, 104, 17, 65]`, both $X, Y$ have max `Hd3` matching $6 < 7$) and a 12-vertex 2-KP digraph ($2(C_3 + 3\text{ sinks})$, two disjoint QKs of size $5 \le 6$ both failing `Hd3`).

---

## Summary of Computational & Exact Verification

| Script / Suite | Scope | Instances Tested | CEs / Fails |
|---|---|---:|---:|
| `attack_hd3_nonokp.cpp` | Random sparse `Weighted-Hall-WLQK(H, m)` ($n=5..12$, $\times 31$ weights) | 471,200 `(H, m)` | **0** |
| `attack_hd3_sa.cpp` | Unconstrained SA on `H^+(m)` ($n=7..13$) + general `Hd3_any` ($n=12..20$) | ~140,000 states | **0** |
| `attack_weighted_hall_deep.cpp` | Greedy max-w CL check + zero-weight-connector SA ($n=9..15$) | 20,000 + ~170,000 | **0** (CL fails 381/20k) |
| `attack_nonokp_constrained.cpp` | **Strictly non-OKP** constrained SA (`has_1dom_qk == false`, $n=7..14$) | **161,254** | **0** (`best_pass >= 2`!) |
| `probe_hd3_classes_and_gadgets.cpp` | Bipartite `(X,Y)` `Hd3` check + 2-KP `Hd3_any` ($n=10..18$) | 20,000 + 3,000 | **0** (2-KP `Hd3_any`) |
| `probe_target2_and_tight.cpp` | Non-OKP circulants ($n=7..13$), even local-in-king-covered, tight odd `H2_allmin` | 2,050 + 1,581 + 3,239 | **0** |
| `verify_all.py` | **4 exact integer/`Fraction` verification suites** (Thms 1.1, 1.2, 2.1–2.3, Prop 2.4, non-OKP cores) | 1,000+ exact | **0 (PASS, exit 0)** |
