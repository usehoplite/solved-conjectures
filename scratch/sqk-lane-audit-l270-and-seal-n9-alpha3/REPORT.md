# SQK Lane 272 Report: Independent Audit of Lane 270, Universal $\alpha_2(D) \ge n - 3$ Strong-$P$, $n = 9$ $\alpha(D) = 3$ Structural Classification, and 5-Colorable Frontier

## Notation & Core Definitions
Let $D = (V, A)$ be a finite loopless digraph ($n = |V|$), allowing arbitrary digons ($u \leftrightarrow v$), sinks ($d^+(v) = 0$), and disconnected components unless stated otherwise.
- **Source-free (SF):** $d^-_D(v) \ge 1$ for all $v \in V$.
- **Neighborhoods:** $N^+_D(v) = \{w : v \to w\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, $N^+_D[S] = S \cup \bigcup_{v \in S} N^+_D(v)$, $N^{++}_D[S] = N^+_D[N^+_D[S]]$.
- **Out-kernel (OK):** An independent set $K \subseteq V$ with $N^+_D[K] = V$.
- **Out-kernel-perfect (OKP):** Every induced subdigraph $D[X]$ ($X \subseteq V$) admits an out-kernel.
- **Two-OKP:** $V = B_1 \sqcup B_2$ with both $D[B_1]$ and $D[B_2]$ OKP.
- **Quasi-kernel (QK):** An independent set $Q \subseteq V$ with $N^{++}_D[Q] = V$.
- **Strong-$P$:** There exist two QKs $Q_0, Q_1$ of $D$ with $N^+_D[Q_0] \cup N^+_D[Q_1] = V$ and $|Q_0| + |Q_1| \le n$.
- **FSP (Fractional Small Quasi-kernel Property):** There exists a probability distribution $\mu$ over QKs of $D$ with $\mathbb{E}_\mu[|Q|] \le n/2$ and $\Pr_\mu[v \in N^+_D[Q]] \ge 1/2$ for all $v \in V$. Let $t^*(D)$ denote the maximum achievable $\min_{v \in V} \Pr_\mu[v \in N^+_D[Q]]$ subject to $\mathbb{E}_\mu[|Q|] \le n/2$.
- **WLQK:** Same as FSP without the $\mathbb{E}_\mu[|Q|] \le n/2$ constraint (equivalent to FSP whenever $\alpha(D) \le n/2$, in particular for $n = 9, \alpha(D) \le 4$).

---

## Target 1: Independent Audit of Lane 270 (`sc_b7320434fe1258299754f1c8741e60252384505fc3ea25882ccacc43045da917`)

### 1.1 Corollary D.2 (Universal 4-Colorable Two-OKP Strong-$P$ & FSP) — **AIRTIGHT**
**Statement:** Every finite loopless SF digraph $D$ with $\chi(\mathrm{undir}(D)) \le 4$ (arbitrary digons, sinks, disconnected components) is Two-OKP and therefore satisfies Strong-$P$, FSP, and SQK.

**Proof:** Partition $V = (I_1 \sqcup I_2) \sqcup (I_3 \sqcup I_4) = B_1 \sqcup B_2$ where each $I_j$ is independent. In each $D[B_i]$, every arc connects the two independent parts, so every directed cycle has even length (digons are directed 2-cycles, hence even). By Richardson's Theorem (1953) applied to $D[B_i]^{\mathrm{rev}}$, every induced subdigraph of $D[B_i]$ admits an out-kernel; thus both $D[B_1]$ and $D[B_2]$ are OKP. By the Two-OKP Strong-$P$ Theorem, $D$ satisfies Strong-$P$ (hence FSP and SQK). Consequently, every minimal Strong-$P$/FSP/SQK counterexample has $\chi(\mathrm{undir}(D)) \ge 5$. $\blacksquare$

**Verification (Gate 1):** 200/200 diverse 4-colorable SF digraphs (135 with digons, 99 with sinks, 16 disconnected) confirmed Two-OKP and Strong-$P$.

### 1.2 Theorem 2.1 ($|H| \le 4$ / $\alpha(D) \ge n - 4$ Two-OKP Strong-$P$) — **AIRTIGHT (Arbitrary Digons)**
We first record the exact digon-inclusive characterization on 3 vertices:

**Lemma 1.1 (3-Vertex Digon OKP Lemma):** A 3-vertex loopless digraph $T$ is non-OKP if and only if $T \cong \vec{C}_3$ (an oriented directed 3-cycle with zero digons).
*Proof:* Every induced subdigraph of size $\le 2$ is bipartite, hence has an OK by Richardson. If $T$ has a non-edge $\{u, v\}$ and third vertex $w$: if $w \to u$ and $w \to v$, $\{w\}$ is an OK; if $w \not\to u$ and $u \to w$, $\{u, v\}$ is an OK; if $w \not\to u$ and $u \not\to w$, then $\{u, w\}$ (if $w \to v$ or $u \to v$) or $\{u, v, w\}$ (if neither) or $\{v\}$ is an OK. If $T$ is semicomplete with a digon $u \leftrightarrow v$: if $u \to w$ then $\{u\}$ is an OK; if $v \to w$ then $\{v\}$ is an OK; otherwise $w \to u$ and $w \to v$, so $\{w\}$ is an OK. Exhaustively verified on all $4^3 = 64$ 3-vertex digraphs in Gate 1 (exactly 2 non-OKP: the two orientations of $\vec{C}_3$). $\blacksquare$

**Proof of Theorem 2.1:** Let $D = I \sqcup H$ with $I$ independent and $|H| \le 4$. If $|H| \le 3$, pick any $a \in H$; then $|H - a| \le 2$ is bipartite hence OKP, and $D[I \cup \{a\}]$ is bipartite hence OKP. If $|H| = 4$ and every $H - a$ were non-OKP, then by Lemma 1.1 every 3-vertex induced subdigraph of $H$ is oriented $\vec{C}_3$ (zero digons, out-regular of degree 1). Thus $H$ is a 4-tournament, and double-counting out-arcs of any $v \in H$ across the three 3-vertex subsets containing $v$ yields $2 d^+_H(v) = 3$, impossible. Hence $\exists a \in H$ with $H - a$ OKP, so $D = (I \cup \{a\}) \sqcup (H - a)$ is Two-OKP $\implies$ Strong-$P$. $\blacksquare$

**Verification (Gate 1):** 150/150 diverse $|H| \le 4$ SF digraphs with arbitrary digons passed.

### 1.3 Theorem 2.2 (Non-Semicomplete $|H| = 5$ Strong-$P$) — **AIRTIGHT (Strengthened to All $4^{10}$ Digons + Proof Clarification)**
**Lemma 1.2 (Source-to-OKP Lemma):** If $x$ is a source ($d^-_F(x) = 0$) of a loopless digraph $F$ (arbitrary digons) and $F - x$ is OKP, then $F$ is OKP.
*Proof:* Let $S \subseteq V(F)$. If $x \notin S$, $D[S] \subseteq F - x$ has an OK. If $x \in S$, then $x$ is a source of $D[S]$; let $K'$ be an OK of $D[S \setminus N^+_S[x]] \subseteq F - x$. Since $x$ has no in-neighbors in $S$ and no out-neighbors in $S \setminus N^+_S[x]$, $\{x\} \cup K'$ is an OK of $D[S]$. $\blacksquare$

**Audit Clarification (Star-OKP $|J|=1$ Insufficiency):** Restricting to single-vertex deletions $H - a$ leaves **480** labeled non-$K_5$ 5-vertex OK-free digraphs (360 oriented + 120 digon), e.g., the oriented digraph `H_ce = [6, 20, 8, 3, 1]` where all five 4-vertex deletions contain $\vec{C}_3$. The full proof therefore requires **both** Subcase A (independent pair $\{a, b\}$) and Subcase B (singleton $\{z\}$):

**Proof of Theorem 2.2 (Arbitrary Digons):** Let $D = I \sqcup H$ with $I$ independent, $|H| = 5$, and $\{a, b\}$ a non-edge of $H$.
- If $H$ admits an out-kernel $K$, then $D$ satisfies Strong-$P$ by Theorem D (arbitrary digons).
- **Subcase A:** $H - \{a, b\} \not\cong \vec{C}_3$. By Lemma 1.1, $H - \{a, b\}$ is OKP, and $D[I \cup \{a, b\}]$ is bipartite (parts $I, \{a, b\}$) hence OKP by Richardson (arbitrary digons). Thus $D = (I \cup \{a, b\}) \sqcup (H - \{a, b\})$ is Two-OKP $\implies$ Strong-$P$.
- **Subcase B:** $H - \{a, b\} \cong \vec{C}_3 = (x \to y \to z \to x)$ (oriented, zero digons) and $H$ is OK-free. Since $\{a, b\}$ is independent in $H$, it cannot dominate all of $\vec{C}_3$: WLOG $x \notin N^+_H(\{a, b\})$. In $F := H - z = \{a, b, x, y\}$, vertex $x$ is a source (no in-neighbor in $\{a, b\}$, and $y \not\to x$ in $\vec{C}_3$), and $F - x = \{a, b, y\}$ has non-edge $\{a, b\}$ so it is OKP by Lemma 1.1. By Lemma 1.2, $H - z$ is OKP, and $D[I \cup \{z\}]$ is bipartite hence OKP, so $D = (I \cup \{z\}) \sqcup (H - z)$ is Two-OKP $\implies$ Strong-$P$. $\blacksquare$

**Exhaustive Digon Verification:** Exhaustive C++17 sweep over **all $4^{10} = 1,048,576$** 5-vertex digraphs with arbitrary digons (extending Lane 270's 59,049 oriented check by $17.7\times$) confirmed **0** non-$K_5$ survivors (and 724 labeled $K_5$ survivors). Constructive verification in Gate 2 passed 150/150 diverse digon instances (exercising Theorem D, Subcase A, and Subcase B).

### 1.4 Theorem F1 (Inductive $M_1$-Lifted FSP for 2A/2C) — **SHARP HYPOTHESIS AUDIT CATCH + REPAIRED THEOREM F1'**
**Audit Catch:** Consider the mixture $\mu = \frac{1}{2}\mu_{M_1} + \frac{1}{2}(\mu_{M_1} + S)$ on $V = M_1 \sqcup R$ where $S$ is an out-kernel of $D[R]$.
1. **Non-SF $M_1$:** If $D[M_1]$ is not SF, an FSP distribution $\mu_{M_1}$ on $D[M_1]$ need not exist (e.g., $|M_1| = 1$ forces $\mathbb{E}|Q| = 1 > 1/2$).
2. **Arcs $M_1 \to S$ (Forced in Oriented `10v_2C_CE`):** In any oriented 2C digraph with $|I_1| = |I_2| = 1$ (including `10v_2C_CE` where $I_1=\{0\}, I_2=\{1\}, K_1=\{2\}, M_1=P_7$, $K_2 = S = \{1\} \to \{0, 2\}$, $K_1 \not\to K_2$), vertex $1 \in S$ has no in-neighbors in $R = \{0, 1, 2\}$, so SF **forces** arcs $M_1 \to S$. Whenever $q \in Q \in \mathrm{supp}(\mu_{M_1})$ beats $s \in S$:
   - Plain $Q \cup S$ is **not independent**.
   - Even replacing $Q \cup S$ with the independent shift $Q \oplus S := Q \cup (S \setminus N^+_D(Q))$, the 50/50 mixture $\frac{1}{2}\mu_{M_1} + \frac{1}{2}(\mu_{M_1} \oplus S)$ **fails FSP** on our exact 10-vertex witness `W_F1_fail` (where $M_1 \to 0 \to 2$ and $\{3,4,6\} \to 1$, so every $\{q\}$ and $\{q\} \oplus \{1\}$ is a valid QK of $D$): vertex $2 \in K_1$ receives coverage only $\frac{1}{2} \cdot 0 + \frac{1}{2} \cdot \frac{4}{7} = \mathbf{2/7 < 1/2}$!
3. **Exact Airtight Scope of Theorem F1 ($\lambda = 1/2$):** $\mu = \frac{1}{2}\mu_{M_1} + \frac{1}{2}(\mu_{M_1} + S)$ is **100% airtight** under the exact hypotheses: (i) $D[M_1]$ admits an FSP distribution $\mu_{M_1}$, (ii) $S$ is an OK of $D[R]$, (iii) every $Q \in \mathrm{supp}(\mu_{M_1})$ is a QK of $D$, and (iv) **no arcs between $S$ and $\bigcup_{Q \in \mathrm{supp}(\mu_{M_1})} Q$ in either direction** (in 2A with $S = K_2$, SF then forces $M_2 \neq \emptyset$ with arcs $M_2 \to K_2$). Verified 50/50 in Gate 3.
4. **Repaired Theorem F1' ($\lambda = 1$ Pure Shifted Lift — Closes Oriented `10v_2C_CE`):** Suppose $D[M_1]$ admits an FSP distribution $\mu_{M_1}$, $S$ is an OK of $D[R]$ with **no arcs $S \to M_1$**, $|S| \le |R|/2$ (in 2A with $S = K_2$, this is $|K_2| \le |K_1| + |M_2|$), every $Q \oplus S := Q \cup (S \setminus N^+_D(Q))$ is a QK of $D$, and $\Pr_{Q \sim \mu_{M_1}}[r \in N^+_D[Q \oplus S]] \ge 1/2$ for all $r \in R \setminus S$ (sufficient: $\max_{s \in S} \Pr_{\mu_{M_1}}[s \in N^+_D(Q)] \le 1/2$). Then the pure shifted distribution $\mu = \mu_{M_1} \oplus S$ ($\lambda = 1$) satisfies FSP unconditionally: $\mathbb{E}_\mu[|Q \oplus S|] \le \frac{|M_1|}{2} + |S| \le \frac{|V|}{2}$, every $m \in M_1$ is covered $\ge 1/2$ by $Q$, every $s \in S$ is covered with probability $1$, and every $r \in R \setminus S$ is covered $\ge 1/2$. Verified on exact oriented `10v_2C_CE` (Strong-$P$ = False, only $\{1\}$ in $R$, exact $t^* = 4/7$, $\mathbb{E}|Q| = 11/7 \le 5$) and 100/100 diverse 2C instances in Gate 3.

### 1.5 Theorem 3.1 ($n = 9$ $\alpha = 1$ and $\alpha \ge 4$ Elimination) — **AIRTIGHT**
Combining Semicomplete FSP ($\alpha = 1$), Theorem 2.1 ($\alpha \ge 5$), Theorem 2.2 ($\alpha = 4$, non-semicomplete $H$), and Split-Semicomplete Theorem 4.1 ($\alpha = 4$, $D = I_4 \sqcup S_5$: $|Q| \le \alpha(D) = 4 < 9/2$ pointwise and $\min_v \Pr[v \in N^+_D[Q]] \ge 5/9$) unconditionally eliminates $\alpha(D) = 1$ and all $\alpha(D) \ge 4$ for $n = 9$ SF FSP. Verified in Gate 4 on 60/60 diverse $I_4 \sqcup S_5$ instances (exact `Fraction` Simplex $\min t^* = 2/3 \ge 5/9$).

---

## Target 2: Structural Breakthroughs for General $|H| = 6$ ($\alpha \ge n - 6$) and $n = 9, \alpha(D) = 3$

### 2.1 NEW Theorem 2.4 (Universal $\alpha_2(D) \ge n - 3$ Strong-$P$ Theorem)
Let $\alpha_2(D)$ denote the maximum order of an induced bipartite subdigraph of $D$.

**Theorem 2.4:** Every finite loopless SF digraph $D$ (arbitrary $n$, arbitrary digons, sinks, disconnected components) with $\alpha_2(D) \ge n - 3$ — equivalently $V(D) = I \sqcup J \sqcup T$ where $I, J$ are independent and $|T| \le 3$ — satisfies **Strong-$P$** (via Theorem D or Two-OKP), hence FSP and SQK.

**Proof (6 lines):**
1. If $D[J \sqcup T]$ admits an out-kernel $K$, then $D = I \sqcup (J \sqcup T)$ satisfies Strong-$P$ by Theorem D.
2. If $D[T]$ is OKP (which holds whenever $|T| \le 2$, or $|T| = 3$ and $D[T] \not\cong \vec{C}_3$ by Lemma 1.1), then $D[I \sqcup J]$ is bipartite (hence OKP by Richardson, arbitrary digons) and $D[T]$ is OKP, so $D = (I \sqcup J) \sqcup T$ is Two-OKP $\implies$ Strong-$P$.
3. Otherwise $D[T] \cong \vec{C}_3 = (x \to y \to z \to x)$ (oriented, zero digons) and $D[J \sqcup T]$ is OK-free. Since $J$ is independent in $D[J \sqcup T]$, $J$ fails to dominate some vertex of $T$: WLOG $x \notin N^+_D(J)$. Then in $F := D[J \sqcup \{x, y\}]$, vertex $x$ is a source (no in-neighbor in $J$, and $y \not\to x$ in $\vec{C}_3$), while $F - x = D[J \sqcup \{y\}]$ is bipartite (parts $J, \{y\}$) hence OKP by Richardson. By Lemma 1.2, $F$ is OKP; since $D[I \sqcup \{z\}]$ is bipartite hence OKP, $D = (I \sqcup \{z\}) \sqcup F$ is Two-OKP $\implies$ Strong-$P$. $\blacksquare$

**Corollaries:**
- Theorem 2.4 strictly generalizes Theorem 2.2 ($|J| = 2, |T| = 3$) to all $|I|, |J| \ge 1$.
- Every minimal Strong-$P$/FSP/SQK counterexample satisfies **$\alpha_2(D) \le n - 4$**.
- For $|H_6| = 6$, Theorem 2.4 unconditionally eliminates **all** $\alpha(H_6) \ge 3$; for $n = 9$, it eliminates all $(3, 3, 1, 1, 1)$ 5-colorings.
- **Verification (Gate 5):** 200/200 diverse SF digraphs ($n \le 10$, 197 with digons, all three branches exercised) passed constructively.

### 2.2 Lemma 2.5 (Digon-Plus-Independent OKP Lemma) & NEW Theorem 2.3 (Universal $|H| = 6$ Dichotomy)
**Lemma 2.5 (Digon-Plus-Independent OKP Lemma):** If $I$ is independent and $\{x, y\}$ is a digon ($x \leftrightarrow y$), then $D[I \cup \{x, y\}]$ is OKP.
*Proof:* For any $I' \subseteq I$, let $I'_x = I' \setminus N^+_D(x)$ and $I'_y = I' \setminus N^+_D(y)$. If no arc $I'_x \to x$ exists, $\{x\} \cup I'_x$ is an OK of $D[I' \cup \{x, y\}]$; if no arc $I'_y \to y$ exists, $\{y\} \cup I'_y$ is an OK; otherwise both $x$ and $y$ have in-neighbors in $I'$, so $I'$ itself is an OK. $\blacksquare$

**Lemma 2.6 (Pure-Math 6-Vertex Dichotomy — 4-line proof):** Every non-complete 6-vertex undirected graph $G \neq K_6$ satisfies either $\chi(G) \le 4$ or $\chi(G) = \omega(G) = 5$ (in which case $\overline{G}$ is a star centered at a unique $w \in V(G)$ and $G - w \cong K_5$).
*Proof:* If $\overline{G}$ contains a matching $\{a,b\},\{c,d\}$ or a triangle $\{a,b,c\}$, then $G$ has a 4-coloring ($\{a,b\},\{c,d\},\{e\},\{f\}$ or $\{a,b,c\},\{d\},\{e\},\{f\}$). Otherwise every two edges of $\overline{G}$ intersect and $\overline{G}$ is triangle-free, so $\overline{G}$ is a star centered at some $w \in V(G)$, giving $G - w \cong K_5$ and $\chi(G) = \omega(G) = 5$. $\blacksquare$ (Verified on all $2^{15} - 1 = 32,767$ non-$K_6$ 6-vertex graphs in Gate 6.)

**Theorem 2.3 (Exact $|H| = 6$ / $n = 9, \alpha(D) = 3$ Classification):**
Let $D = I \sqcup H_6$ be any finite loopless SF digraph ($I$ independent, $|H_6| = 6$, arbitrary digons). If $D$ is neither Theorem D nor Two-OKP and $H_6$ is non-semicomplete (for $n = 9, |I| = 3$, semicomplete $H_6 = K_6$ is already sealed for FSP by Split-Semicomplete Theorem 4.1 with $|Q| \le 3 < 9/2$ and $\min\mathrm{cov} \ge 5/9$), then:
1. $H_6$ is OK-free, $\alpha(H_6) = 2$ (by Theorem 2.4), $H_6 - J$ is non-OKP for every independent $J \subseteq H_6$, and $H_6 - \{x, y\}$ is non-OKP for every digon $\{x, y\}$ of $H_6$ (by Lemma 2.5).
2. Exactly two structural cases survive (exhaustively classified across all **12,018,294** orientations-with-digons of the 36 non-isomorphic $\chi \ge 4$ non-$K_6$ 6-vertex graphs):
   - **Case A ($\chi(H_6) = \omega(H_6) = 5$):** $H_6 = S_5 \sqcup \{w\}$ ($S_5$ semicomplete), so $D = (I \sqcup \{w\}) \sqcup S_5$ (**Bipartite $\sqcup$ $S_5$**, $\chi(\mathrm{undir}(D)) \le 6$). Exhaustive count: **258 oriented + 733 digon = 991** non-isomorphic $H_6$ cores.
   - **Case B ($\chi(H_6) = \omega(H_6) = 4$):** $D = I \sqcup H_6$ is **5-colorable** (for $n = 9$, strictly $(3, 2, 2, 1, 1)$-colorable since Theorem 2.4 eliminates $(3, 3, 1, 1, 1)$). Exhaustive count: only **38 oriented + 28 digon = 66** non-isomorphic $H_6$ cores, every one having $|E(\mathrm{undir}(H_6))| \in \{11, 12, 13\}$ (at most 4 non-edges).

**Honest Status of $n = 9, \alpha(D) = 3$ SF FSP:** Since $\alpha(D) = 3 < 9/2$, FSP $\iff$ WLQK pointwise. We certified 3 explicit Case A non-Two-OKP, non-Theorem-D, $\alpha = 3$ SF witnesses (`[142, 52, 472, 274, 225, 140, 35, 10, 35]`, `[78, 244, 184, 306, 481, 128, 0, 9, 7]`, `[390, 108, 472, 49, 451, 276, 41, 42, 10]`; all 3 have $\chi = 6$ and pass Strong-$P$ and FSP with $t^* \in \{5/8, 2/3\}$) and 60/60 diverse Case A/B instances (min $t^* = 2/3$) in Gate 6. Unconditional closure of $n = 9, \alpha(D) = 3$ now reduces cleanly to proving WLQK (or Strong-$P$) for Case A ($B_4 \sqcup S_5$) and Case B (5-colorable $(3, 2, 2, 1, 1)$).

---

## Target 3: 5-Colorable Strong-$P$ vs FSP & Sharp Structural Refutations

1. **Refutation of Universal Strong-$P$ for BOTH $(I \sqcup \text{Two-OKP})$ and $(\text{OKP} \sqcup \text{Semicomplete})$:**
   The 9-vertex oriented SC witness `9v_2A_CE = [14, 168, 98, 292, 1, 449, 283, 93, 135]` (Lane 267) has $\alpha = 2$, **$\chi(\mathrm{undir}(D)) = 8$** (NOT 5-colorable!), 11 QKs, Strong-$P$ = False (no two QKs 1-cover $V$), exact $t^* = 4/7$, AND satisfies:
   - `9v_2A_CE` $\in (I \sqcup \text{Two-OKP})$ via $I = \{1\}$, $B_1 = \{2, 3, 7\}$ (OKP), $B_2 = \{0, 4, 5, 6, 8\}$ (OKP);
   - `9v_2A_CE` $\in (\text{OKP} \sqcup \text{Semicomplete})$ via $B = \{0, 4, 5, 7, 8\}$ (OKP) and $S = \{1, 2, 3, 6\}$ (semicomplete, $|S| = 4$).
   Thus any proof of Strong-$P$ for 5-colorable SF digraphs must exploit the full 5-coloring (all 10 triples of color classes), not merely $I \sqcup \text{Two-OKP}$.
2. **5-Colorable Frontier:** We certified 3 explicit 5-colorable **non-Two-OKP** $n = 9$ SF witnesses (`(3,2,2,1,1)`, `(3,3,1,1,1)`, `(2,2,2,2,1)` — all 3 satisfy Theorem D, Strong-$P$, and FSP with $t^* \in \{3/4, 1\}$) and 50/50 diverse 5-colorable $n = 9$ SF digraphs (min $t^* = 2/3$) in Gate 7. Starting from `9v_2A_CE` ($n = 9$) and `P_7 + 3` ($n = 10$) and minimizing $\chi$ while maintaining SF and Strong-$P$ = False hit a hard floor at **$\chi = 7$** (0 counterexamples at $\chi \in \{5, 6\}$). Whether $\chi = 5$ (and $\chi = 6$) SF digraphs universally satisfy Strong-$P$ — or at least FSP — remains the sharpest open chromatic frontier.
