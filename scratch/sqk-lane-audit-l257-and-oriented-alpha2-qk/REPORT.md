# SQK Lane 259: Independent Audit of Lane 257, Oriented $\alpha(D) \le 2$ QK Half-Coverage Attack ($M^- \neq \emptyset$), and Two-Sided Lemma 6.4 Obstruction

## Executive Summary

All work in Lane 259 is confined to `scratch/sqk-lane-audit-l257-and-oriented-alpha2-qk/` (`REPORT.md` and `verify_all.py`; zero tracked files modified, no compiled binaries left behind). All 7 exact integer/`fractions.Fraction` verification gates in `verify_all.py` pass (exit 0).

1. **Target 1 — Independent Audit of Lane 257 (`sc_33064b0f34b83105c49f643a5ce3beb774b26204f4c13f4d818a9df7fea92b9d`): ALL RESULTS AIRTIGHT (with two new precision findings):**
   - Independently re-derived and verified **Theorem 2.5** (Strict-Arc $C_3$ Obstruction & Exact Strict-Acyclic-$N_{\overline{D}}$ Closure), **Proposition 2.5a** (Digon-Elimination + Theorem 2.1 Non-SC $\to$ SC Reduction), **Proposition 2.5b** (`D6*` and uniform-weight `D8`), **Theorem 2.6** (King-Repair Lemma), and **Target 3 Sharpness of Lemma 6.4 at $n = 9$** (`W_9^cyc` and `W_9^noOK`).
   - **New Audit Finding 1 (QK-FSP* Refutation at $n = 6, 8$):** While Independent-Set $\Phi$-coverage $\ge 1$ holds universally for $\alpha(D) \le 2$ (Lane 253), exact `Fraction` Simplex on Lane 257's own oriented SC witnesses proves that **QK-$\Phi$-coverage $\ge 1$ ($\mathrm{FSP}^*$, with $\Phi(Q, w) = 2w(Q) + w(N^+(Q))$) fails already at $n = 6$**: `D6*` has exact QK-$\Phi$ LP optimum $5/6 < 1$ and `D8` has $11/14 < 1$ (while QK half-coverage LP is $2/3$ on both).
   - **New Audit Finding 2 (Structural Forcing of $M^- \neq \emptyset$ when $|U| = 1$):** In any source-free (hence any SC) digraph $D$, if a non-QK IS-maximizer $S$ leaves a singleton uncovered set $U = \{u^*\}$, then $u^*$'s in-neighbors cannot lie in $A = N^+[S]$ or $U$, so **$M^- \neq \emptyset$ is forced automatically**; the $M^- = \emptyset$ regime of Theorem 2.6 requires $|U| \ge 2$ (e.g., $D[U] = C_3$).

2. **Target 2 — Oriented SC $\alpha(D) \le 2$ QK Half-Coverage Attack ($M^- \neq \emptyset$):**
   - **Theorem 2.7 (Exact Sharpness of 1-Step King-Repair at $M^- \neq \emptyset$):** Constructed the explicit 9-vertex oriented SC $\alpha(D) = 2$, bipartite-$\overline{D}$, $\Delta(\overline{D}) = 4$ witness `G_9^KR` (`adj = [384, 260, 264, 258, 161, 193, 145, 270, 112]`) under $w = (0, \frac{7}{31}, \frac{7}{31}, \frac{7}{31}, \frac{10}{93}, \frac{10}{93}, \frac{10}{93}, 0, 0)$ where $S = \{7\}$ is the unique IS-maximizer ($w(A) = 21/31$, $U = \{0\}$) and **all three** King-Repair pairs $\{0, 1\}, \{0, 2\}, \{0, 3\}$ are QKs yet every one achieves coverage **$14/31 < 1/2$** (while $\{1, 4\} \in B \times M^-$ is a QK of coverage $2/3$ and exact QK LP is $2/3$). This proves 1-step King-Repair (Theorem 2.6) is strictly insufficient for $M^- \neq \emptyset$, even when $\overline{D}$ is bipartite and $\{u^*, k^*\}$ is already a QK.
   - **Theorem 2.8 (3-Pair $C_3$-Averaging King-Repair Closure for $M^- \neq \emptyset$):** Proved unconditionally that whenever $N_{\overline{D}}(u^*) = B \cong C_3$ (automatic for all $\Delta(\overline{D}) \le 3$), all three pairs $P_i = \{u^*, b_i\}$ are QKs, and $D[M^-_0]$ ($M^-_0 = \{m \in M^- : \deg^+_B(m) = 0\}$) has an out-dominating vertex $m_0$ (automatic whenever $|M^-_0| \le 2$ and $D[M^-_0]$ is semicomplete, or $M^-_0 = \emptyset$), the exact 3-pair average satisfies $\max_{i \in \{1,2,3\}} w(N^+[P_i]) \ge \frac{1}{3} \sum_{i=1}^3 w(N^+[P_i]) \ge \frac{1}{2}$. Moreover, `G_9^KR` proves the out-dominating vertex hypothesis on $D[M^-_0]$ is sharp ($D[M^-_0] = C_3$).
   - **Adversarial C++17 & Exact `Fraction` Simplex Landscape:** Across named triangle-free complements (`And(3)(8)`, `Petersen(10)`, `Grotzsch(11)`, `And(4)(11)`, `And(5)(14)`, `Clebsch(16)`), 9,924 random oriented SC $\alpha(D) \le 2$ digraphs ($\times 5$ adversarial weights = 49,620 instances), and simulated annealing ($n = 6..16$), exact QK half-coverage never fell below $3/5 > 1/2$ — and even restricting to the **King-Pair QK family** $\mathcal{K}(D) = \{\{v\} \in \mathrm{QK}(D) : N_{\overline{D}}(v) = \emptyset\} \cup \{\{v, k\} \in \mathrm{QK}(D) : k \text{ king of } D[N_{\overline{D}}(v)]\}$, simulated annealing never fell below $3/5$ (0/49,620 failures). Full universal closure for arbitrary $\Delta(\overline{D}) \ge 3$ with $M^- \neq \emptyset$ remains open.

3. **Target 3 — Two-Sided $W$-Repair Check for Lemma 6.4:**
   - **Proposition 3.1 ($|R| = 1$ One-Side-Direct Lemma):** Whenever $|V \setminus W| = 1$ (as in both Lane 257 $n = 9$ witnesses `W_9^cyc` and `W_9^noOK`), the disjointness of $M_0, M_1 \subseteq R$ forces $U_i = \emptyset$ on at least one side, so at least one side always closes immediately via Direct.
   - **Proposition 3.2 (Two-Sided Iterated Bridge-with-Drop Failure at $n = 11$):** A C++17 search checking 9,801,174 Strong-P pairs (546,370 both-blocked) across $k = 3$ SF-$W$ digraphs ($n = 8..12$, $|R| \in \{2, 3\}$) discovered an explicit **11-vertex** two-sided failure witness `W_11^both` (`adj = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]`, $W = \{0..7\} = \{0..3\} \sqcup \{4..7\}$, $R = \{8, 9, 10\}$) where **both** sides of the Strong-P pair $(Q_W^{(0)}, Q_W^{(1)}) = (\{0, 3\}, \{1, 4\})$ hit kernel-free $D[Y^{(0)}] = C_3(\{2, 5, 7\})$ at step 0 (`no_ok` on both sides). `W_11^both` still satisfies SQK via $Q = \{0, 2\}$ (size $2 \le 5$).

---

## 1. Target 1: Independent Audit of Lane 257 (`sc_33064b0f34b83105c49f643a5ce3beb774b26204f4c13f4d818a9df7fea92b9d`)

### 1.1 Theorem 2.5 (Exact Strict-Arc $C_3$ Obstruction & Strict-Acyclic-$N_{\overline{D}}$ Closure) — AIRTIGHT

**Setup.** Let $D = (V, A)$ be a finite loopless digraph with $\alpha(D) \le 2$, and let $\overline{D} = (V, E_{\overline{D}})$ be its undirected non-adjacency graph ($uv \in E_{\overline{D}} \iff u \neq v, u \not\to v, v \not\to u$). Because $\alpha(D) \le 2$, $\overline{D}$ is triangle-free, so $D[N_{\overline{D}}(u)]$ is **semicomplete** for every $u \in V$. Given a probability distribution $w : V \to \mathbb{R}_{\ge 0}$ ($\sum_{v \in V} w_v = 1$), let $S \in \mathcal{I}_{\le 2}(D)$ maximize $(w(N^+_D[S]), |N^+_D[S]|)$ lexicographically.

**Re-derivation.**
1. **$\Psi$-Potential $\ge \frac{n+1}{2n}$:** For each $x \in V$ with $N_{\overline{D}}(x) \neq \emptyset$, $D[N_{\overline{D}}(x)]$ is semicomplete, so a lexicographic $(w(N^+_{N_{\overline{D}}(x)}[y]), |N^+_{N_{\overline{D}}(x)}[y]|)$-maximizer $k_x \in N_{\overline{D}}(x)$ is a king of $D[N_{\overline{D}}(x)]$ satisfying
   ```math
   w(N^+_D[\{x, k_x\}]) \ge w(N^+_D[x]) + \frac{1}{2} w(N_{\overline{D}}(x)) + \frac{\sum_{y \in N_{\overline{D}}(x)} w_y^2}{2 w(N_{\overline{D}}(x))}.
   ```
   Averaging over $x \in V$ with weight $w_x$ counts each strict arc once, each digon twice, and each unordered non-edge once (as $\frac{1}{2} + \frac{1}{2}$), yielding
   ```math
   w(N^+_D[S]) \ge \sum_{x \in V} w_x \Bigl(w(N^+_D[x]) + \frac{1}{2} w(N_{\overline{D}}(x))\Bigr) \ge \frac{1 + \sum_{x \in V} w_x^2}{2} \ge \frac{n+1}{2n}.
   ```
2. **Uncovered-Set Semicompleteness & Strict-Arc $C_3$ Obstruction:** Suppose $S \notin \mathrm{QK}(D)$, so $U = V \setminus N^{++}_D[S] \neq \emptyset$.
   - If $u_1, u_2 \in U$ were non-adjacent, every $v \in N^+_D[S]$ satisfies $v \not\to u_1, v \not\to u_2$, so by $\alpha(D) \le 2$ we have $u_1 \to v$ or $u_2 \to v$, giving $N^+_D[S] \cup \{u_1, u_2\} \subseteq N^+_D[\{u_1, u_2\}]$, contradicting lexicographic maximality of $S$. Thus $D[U]$ is semicomplete.
   - Fix any $u \in U$ and let $B_u = N_{\overline{D}}(u) \cap N^+_D[S] = N^+_D[S] \setminus N^+_D[u]$. If $B_u = \emptyset$, $N^+_D[S] \cup \{u\} \subseteq N^+_D[u]$ contradicts maximality. If $D[B_u]$ had an out-dominating vertex $b \in B_u$ ($B_u \subseteq N^+_D[b]$), then $\{u, b\} \in \mathcal{I}_2(D)$ would satisfy $N^+_D[S] \cup \{u\} \subseteq N^+_D[\{u, b\}]$, contradicting maximality.
   - In the finite semicomplete digraph $H = D[B_u]$, a vertex $b$ fails to out-dominate $c \in B_u$ iff $c \to b$ is a **strict** arc (not a digon). Hence every vertex in $H$ has in-degree $\ge 1$ in $H_{\mathrm{strict}}$, so $H_{\mathrm{strict}}$ contains a directed cycle. Taking a shortest strict cycle $C = (v_1 \to \dots \to v_\ell \to v_1)$ in $H_{\mathrm{strict}}$: if $\ell = 3$, $C$ is a directed $C_3$ with 3 strict arcs; if $\ell \ge 4$, neither $v_3 \to v_1$ nor $v_1 \to v_3$ can be strict (else a shorter strict cycle exists), so $v_1 \leftrightarrow v_3$ is a digon and $(v_1 \to v_2 \to v_3 \to v_1)$ is a directed $C_3$ in $D[B_u]$ with **$\ge 2$ strict arcs**.
3. **Exact Iff Characterization & Closure:** Every non-empty induced subdigraph $D[B]$ ($B \subseteq N_{\overline{D}}(u)$) has an out-dominating vertex iff $D_{\mathrm{strict}}[N_{\overline{D}}(u)]$ is acyclic. When $D_{\mathrm{strict}}[N_{\overline{D}}(u)]$ is acyclic for all $u \in V$, every IS-maximizer $S$ is automatically a QK with $w(N^+_D[S]) \ge \frac{n+1}{2n}$ (arbitrary $\Delta(\overline{D})$, arbitrary digons, arbitrary sinks/non-SC). For $n \ge 4$, $|Q| \le 2 \le n/2$ yields FSP directly (and $n \in \{2, 3\}$ SF $\alpha \le 2$ trivially has a king covering $\ge \frac{n+1}{2n}$ with $|Q| = 1 \le n/2$). Since strict-acyclicity of $D_{\mathrm{strict}}[N_{\overline{D}}(u)]$ is hereditary, Lane 252 Theorem 5.4 lifts FSP across any such sink-part.

**Verification (Gate 1):** Verified on 40/40 $\Delta(\overline{D}) \ge 3$ strict-acyclic-$N_{\overline{D}}$ digraphs (48 digon-assisted $C_3$ hits) and 40/40 non-QK IS-maximizers with digons.

### 1.2 Proposition 2.5a (Digon-Elimination + Theorem 2.1 Reduction) — AIRTIGHT

**Re-derivation.**
1. **Digon-Elimination:** Deleting one direction of any digon $x \leftrightarrow y$ in $D$ yields $D'$ with $\overline{D'} = \overline{D}$ (so $\alpha(D') = \alpha(D) \le 2$ and $\mathcal{I}(D') = \mathcal{I}(D)$). Every $Q \in \mathrm{QK}(D')$ remains independent in $D$ with $N^+_{D'}[Q] \subseteq N^+_D[Q]$ and $N^{++}_{D'}[Q] \subseteq N^{++}_D[Q]$, so $\mathrm{QK}(D') \subseteq \mathrm{QK}(D)$, $w(N^+_D[Q]) \ge w(N^+_{D'}[Q])$, and $\Phi_D(Q, w) \ge \Phi_{D'}(Q, w)$. Iterating eliminates all digons.
2. **Non-SC $\to$ SC Reduction (Theorem 2.1):** For an oriented non-SC digraph $D'$ with $\alpha(D') \le 2$, consider its source-SCCs:
   - If $D'$ has $\ge 2$ source-SCCs $C_1, C_2$, there are no arcs between $C_1$ and $C_2$, so by $\alpha(D') \le 2$ both $D'[C_1], D'[C_2]$ are tournaments and no third source-SCC exists. Weighted kings $k_1 \in C_1, k_2 \in C_2$ form an independent pair $\{k_1, k_2\}$ that 1-covers all of $V \setminus (C_1 \cup C_2)$ (by $\alpha \le 2$ and no arcs into $C_1 \cup C_2$) and 2-covers $C_1 \cup C_2$, with coverage $\ge \frac{n+1}{2n}$.
   - If $D'$ has a unique source-SCC $C$: if $|C| = 1$, $C = \{s\}$ is a source, so $\{s\}$ (or $\{s, k\}$ with $k$ a weighted king of $D'[N_{\overline{D'}}(s)]$) is a QK covering $\ge \frac{n+1}{2n}$. If $|C| \ge 2$, apply the SC bound to $D'[C]$ with normalized weights $w|_C$: if the returned QK $Q_C$ has $|Q_C| = 2$, $Q_C$ 1-covers all of $V \setminus C$ automatically; if $Q_C = \{q\}$, then since $C$ is a source-SCC, $V \setminus C = (N^+_{D'}(q) \setminus C) \sqcup B$ where $B = N_{\overline{D'}}(q) \setminus C$ is a tournament. Pairing $q$ with a weighted king $k_B$ of $D'[B]$ (if $B \neq \emptyset$) gives a QK $\{q, k_B\}$ of $D'$ with $w(N^+_{D'}[\{q, k_B\}]) \ge w(N^+_C[q]) + w((V \setminus C) \setminus B) + \frac{1}{2} w(B) \ge \frac{1}{2}$ (and $\ge \frac{n+1}{2n}$ if $C$ achieves $\ge \frac{|C|+1}{2|C|}$).

**Verification (Gate 2):** Verified exact `Fraction` Simplex monotonicity ($t^*(D) \ge t^*(D')$ and $\Phi^*(D) \ge \Phi^*(D')$) on 40/40 digon digraphs.

### 1.3 Proposition 2.5b (`D6*` and `D8`) & New QK-FSP* Refutation — AIRTIGHT

- **`D6*`** (`adj = [14, 20, 8, 2, 45, 1]`): 6-vertex oriented SC $\alpha(D) = 2$ digraph. Under $w = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4}, 0, 0)$, the IS-maximizer $S = \{0\}$ is NOT a QK. Exact QK half-coverage LP $t^* = 2/3 \ge 7/12$. For $n \le 5$, any $u \in U$ has $|B_u| \ge 3$ and $|A \setminus B_u| \ge 1$ (since $S \subseteq A$ cannot lie wholly in $B_u$ if $|S|=1$ or else $u$ is non-adjacent to $S$ and $N^+(S)$ — wait: $S \subseteq A$ can intersect $B_u$, and for $n \le 5$ with $u \in U$ and $|B_u| \ge 3$, only 1 vertex remains outside $\{u\} \cup B_u$; since $D$ is SC, $u$ needs an in-neighbor outside $A$, forcing $n \ge |\{u\}| + |B_u| + |M^-| + |A \setminus B_u| \ge 1 + 3 + 1 + 1 = 6$, wait: if $S \subseteq B_u$ with $|S|=2$, $S$ must be independent, impossible inside the tournament $B_u$! If $S = \{s\} \subseteq B_u$, then $s$ out-dominates $B_u$ since $B_u \subseteq N^+[s]$, contradicting no out-dominating vertex in $B_u$! Hence $S \cap B_u = \emptyset$ when $|S|=1$ and $|S \setminus B_u| \ge 1$ always, forcing $|A \setminus B_u| \ge 1$, $|B_u| \ge 3$, $|U| \ge 1$, $|M^-| \ge 1$, so **$n \ge 6$**!).
- **`D8`** (`adj = [60, 52, 8, 2, 108, 78, 143, 49]`): 8-vertex oriented SC $\alpha(D) = 2$ digraph with uniform-weight non-QK IS-maximizer $S = \{0, 1\}$ ($|N^+[S]| = 6$). Exact QK half-coverage LP $t^* = 2/3 \ge 9/16$.
- **NEW Audit Finding (QK-FSP* Refutation):** Exact `Fraction` Simplex shows $\Phi^*_{\mathrm{QK}}(\text{D6*}) = 5/6 < 1$ and $\Phi^*_{\mathrm{QK}}(\text{D8}) = 11/14 < 1$. Thus QK-$\Phi$-coverage $\ge 1$ ($\mathrm{FSP}^*$) fails already at $n = 6$ for oriented SC $\alpha(D) = 2$, confirming that QK half-coverage ($\ge 1/2$, which suffices for FSP and $\alpha(S) \le 2$ sink-part lifting) is the right universal target.

**Verification (Gate 3):** All exact invariants and LP optima verified in `verify_all.py`.

### 1.4 Theorem 2.6 (King-Repair Lemma) — AIRTIGHT (with $|U| = 1$ Precision Note)

**Re-derivation.** For an oriented $\alpha(D) \le 2$ digraph with non-QK IS-maximizer $S$, partition $V = U \sqcup (A \setminus B) \sqcup B \sqcup M^+ \sqcup M^0 \sqcup M^-$ relative to a weighted king $u^* \in U$ of $D[U]$, where $A = N^+[S]$, $M = N^{++}[S] \setminus A$, $B = A \cap N_{\overline{D}}(u^*)$, $M^0 = M \cap N_{\overline{D}}(u^*)$, $M^+ = M \cap N^+(u^*)$, $M^- = M \cap N^-(u^*)$. Let $k^*$ be a weighted king of the tournament $D[N_{\overline{D}}(u^*)] = D[B \sqcup M^0]$. Then $\{u^*, k^*\} \in \mathcal{I}_2(D)$ 2-covers $U \sqcup (A \setminus B) \sqcup B \sqcup M^+ \sqcup M^0 = V \setminus M^-$, so $V \setminus N^{++}[\{u^*, k^*\}] \subseteq M^-$, and
```math
w(N^+_D[\{u^*, k^*\}]) \ge \frac{1}{2} w(U) + w(A \setminus B) + w(M^+) + \frac{1}{2} w(B \sqcup M^0) + \frac{\sum_{v \in U} w_v^2}{2 w(U)} + \frac{\sum_{v \in B \sqcup M^0} w_v^2}{2 w(B \sqcup M^0)}.
```
When $M^- = \emptyset$, $\{u^*, k^*\}$ is a QK with coverage $\ge \frac{1 + \sum_{v \in V} w_v^2}{2} \ge \frac{n+1}{2n}$.

**Precision Note:** In any source-free (hence any SC) digraph, $|U| = 1$ forces $M^- \neq \emptyset$ (as $u^*$'s in-neighbor cannot lie in $A$ or $U$). Thus $M^- = \emptyset$ occurs strictly when $|U| \ge 2$ (e.g., $D[U] = C_3$).

**Verification (Gate 4):** Verified on 80 non-QK oriented SC instances (60 general + 20 $|U| = 3$, $M^- = \emptyset$ auto-closed instances).

### 1.5 Target 3 Sharpness of Lemma 6.4 at $n = 9$ (`W_9^cyc`, `W_9^noOK`) — AIRTIGHT

- **`W_9^cyc`** (`adj = [6, 300, 80, 288, 3, 12, 182, 32, 2]`): $W = \{0,1,2,3,4,5,6,8\}$, $R = \{7\}$, Strong-P pair $(Q_W^{(0)}, Q_W^{(1)}) = (\{2, 3\}, \{4, 5\})$. Side 0 closes immediately (`direct_empty` $\to \{2, 3\}$, size $2 \le 4$). Side 1 enters the exact period-3 cycle $\{4, 7\} \to \{2, 7\} \to \{1, 7\} \to \{4, 7\}$, where at step 1 $C^{(1)} = \{2\} \not\subseteq Q_W^{(1)} = \{4, 5\}$.
- **`W_9^noOK`** (`adj = [16, 384, 16, 320, 296, 15, 273, 16, 33]`): $W = \{0,1,2,3,4,5,6,8\}$, $R = \{7\}$, Strong-P pair $(Q_W^{(0)}, Q_W^{(1)}) = (\{5, 6\}, \{4\})$. Side 0 closes immediately (`direct_empty` $\to \{5, 6\}$). Side 1 drops $\{4\}$ to $Q^{(0)} = \{7\}$ and hits kernel-free $D[Y^{(0)}] = C_3(\{3, 5, 8\})$ ($3 \to 8 \to 5 \to 3$).

**Verification (Gate 6):** Exact traces verified in `verify_all.py`.

---

## 2. Target 2: Attack on $M^- \neq \emptyset$ in Oriented SC $\alpha(D) \le 2$ Digraphs

### 2.1 Theorem 2.7 (Exact Sharpness of 1-Step King-Repair at $M^- \neq \emptyset$)

**Theorem 2.7.** *There exists an oriented strongly connected digraph `G_9^KR` on $n = 9$ vertices with $\alpha(D) = 2$, bipartite non-adjacency graph $\overline{D}$, and $\Delta(\overline{D}) = 4$, together with a probability distribution $w$, such that:*
1. *$S = \{7\}$ is the unique IS-maximizer ($w(N^+[S]) = 21/31$), with $S \notin \mathrm{QK}(D)$ and $U = \{0\}$;*
2. *Every King-Repair pair $\{0, b\}$ ($b \in B = \{1, 2, 3\} \cong C_3$) IS a quasi-kernel of `G_9^KR`, yet achieves coverage $w(N^+[\{0, b\}]) = 14/31 < 1/2$;*
3. *Meanwhile, $\{1, 4\} \in B \times M^-$ is a QK of coverage $2/3 > 1/2$, and the exact QK half-coverage LP optimum of `G_9^KR` is $t^* = 2/3$.*

**Explicit Witness `G_9^KR`:**
- `adj = [384, 260, 264, 258, 161, 193, 145, 270, 112]`
- Vertices: $u^* = 0$, $B = \{1, 2, 3\}$ ($1 \to 2 \to 3 \to 1$), $M^- = \{4, 5, 6\}$ ($4 \to 5 \to 6 \to 4$), $S = \{7\}$, $a = 8$.
- Non-edges: complete bipartite $K_{3,4}$ between $\{1, 2, 3\}$ and $\{0, 4, 5, 6\}$ ($\overline{D}$ bipartite, $\Delta(\overline{D}) = 4$).
- Weights: $w = (0, \frac{7}{31}, \frac{7}{31}, \frac{7}{31}, \frac{10}{93}, \frac{10}{93}, \frac{10}{93}, 0, 0)$.

This proves that 1-step King-Repair (Theorem 2.6) cannot close $M^- \neq \emptyset$ even under bipartite $\overline{D}$ and $M^- \subseteq N^{++}[u^*]$.

### 2.2 Theorem 2.8 (3-Pair $C_3$-Averaging King-Repair Closure for $M^- \neq \emptyset$)

**Theorem 2.8.** *Let $D = (V, A)$ be an oriented digraph with $\alpha(D) \le 2$, $w : V \to \mathbb{R}_{\ge 0}$ ($\sum w = 1$), $S \in \mathcal{I}_{\le 2}(D)$ a lexicographic $(w(N^+[S]), |N^+[S]|)$-maximizer with $U = V \setminus N^{++}[S] \neq \emptyset$, and $u^* \in U$ a weighted king of $D[U]$. Partition $M^- = M^-_1 \sqcup M^-_0$, where $M^-_1 = \{m \in M^- : \deg^+_B(m) \ge 1\}$ and $M^-_0 = \{m \in M^- : \deg^+_B(m) = 0\}$. Suppose:*
1. *$N_{\overline{D}}(u^*) = B = \{b_1, b_2, b_3\} \cong C_3$ (automatic whenever $\deg_{\overline{D}}(u^*) = 3$, e.g., all $\Delta(\overline{D}) \le 3$);*
2. *All three pairs $P_i = \{u^*, b_i\}$ ($i = 1, 2, 3$) are QKs of $D$ (automatic whenever every $m \in M^-_1$ lies in $N^{++}[u^*]$ or has $\deg^+_B(m) \ge 2$);*
3. *$D[M^-_0]$ has an out-dominating vertex $m_0$ (automatic whenever $M^-_0 = \emptyset$, or $|M^-_0| \le 2$ and $D[M^-_0]$ is semicomplete).*

*Then:*
```math
\max_{i \in \{1, 2, 3\}} w(N^+_D[P_i]) \ge \frac{1}{3} \sum_{i=1}^3 w(N^+_D[P_i]) \ge \frac{1}{2}.
```

**Proof.** Let $a = w(A \setminus B)$, $b = w(B)$, $m_1 = w(M^-_1)$, $m_0 = w(M^-_0)$. Since $u^*$ covers $\ge \frac{1}{2} w(U)$ in $U$ and all of $(A \setminus B) \sqcup M^+$, while each $b_i$ covers $2$ of the $3$ vertices in $B$ and its out-neighbors in $M^-_1$, averaging over $i \in \{1, 2, 3\}$ gives
```math
\bar{c} := \frac{1}{3} \sum_{i=1}^3 w(N^+_D[P_i]) \ge \frac{1}{2} w(U) + a + \frac{2}{3} b + w(M^+) + \frac{1}{3} m_1.
```
Subtracting $\frac{1}{2} = \frac{1}{2}(w(U) + a + b + w(M^+) + m_1 + m_0)$ yields
```math
\bar{c} - \frac{1}{2} \ge \frac{1}{2} a + \frac{1}{6} b + \frac{1}{2} w(M^+) - \frac{1}{6} m_1 - \frac{1}{2} m_0.
```
If $M^-_0 = \emptyset$, then $m_0 = 0$ and $m_1 \le 1 - w(A) \le w(A) = a + b$ (since $w(A) \ge \frac{n+1}{2n} > \frac{1}{2}$), so $\frac{1}{2} a + \frac{1}{6} b - \frac{1}{6} m_1 \ge \frac{1}{3} a \ge 0$. Otherwise, let $m_0 \in M^-_0$ out-dominate $D[M^-_0]$. Since $\deg^+_B(m_0) = 0$, there are two cases:
- **Case A ($N_{\overline{D}}(m_0) \supseteq B$):** For each $i \in \{1, 2, 3\}$, $\{m_0, b_i\} \in \mathcal{I}_2(D)$ covers $M^-_0 \sqcup N^+_B[b_i] \sqcup (N^+(b_i) \cap M^-_1)$. By maximality of $S$, averaging over $i = 1, 2, 3$ gives
  ```math
  m_0 + \frac{2}{3} b + \frac{1}{3} m_1 \le \frac{1}{3} \sum_{i=1}^3 w(N^+_D[\{m_0, b_i\}]) \le w(A) = a + b \implies m_0 + \frac{1}{3} m_1 \le a + \frac{1}{3} b.
  ```
  Multiplying by $\frac{1}{2}$ gives $\frac{1}{2} m_0 + \frac{1}{6} m_1 \le \frac{1}{2} a + \frac{1}{6} b$, so $\bar{c} - \frac{1}{2} \ge \frac{1}{2} w(M^+) \ge 0$.
- **Case B ($m_0 \to b_j$ for some $b_j \in B$):** Checking $|N_{\overline{D}}(m_0) \cap B| \in \{0, 1, 2\}$ on the directed $C_3$ $B = (b_1 \to b_2 \to b_3 \to b_1)$ shows there is an independent set $S_{m_0} \in \mathcal{I}_{\le 2}(D)$ (either $\{m_0\}$ or $\{m_0, b'\}$ with $b' \in N_{\overline{D}}(m_0) \cap B$) covering $M^-_0 \sqcup B$. By maximality of $S$, $m_0 + b \le w(N^+_D[S_{m_0}]) \le a + b$, so $m_0 \le a$. Combining $\frac{1}{3}(m_0 \le a)$ with $\frac{1}{6}(m_0 + m_1 \le 1 - w(A) \le a + b)$ gives
  ```math
  \frac{1}{2} m_0 + \frac{1}{6} m_1 \le \frac{1}{2} a + \frac{1}{6} b,
  ```
  so again $\bar{c} - \frac{1}{2} \ge \frac{1}{2} w(M^+) \ge 0$. $\blacksquare$

**Sharpness:** `G_9^KR` satisfies Hypotheses (1) and (2) with $D[M^-_0] = C_3$ (no out-dominating vertex) and has $\bar{c} = 14/31 < 1/2$, proving Hypothesis (3) is exact.

### 2.3 Computational Landscape (C++17 & Exact `Fraction` Simplex)

- **Named triangle-free complements (C++17 SA + exact `Fraction` Simplex in Gate 5):** `And(3)(8)` ($\min t^* \ge 2/3$), `Petersen(10)` ($\ge 2/3$), `Grotzsch(11)` ($\ge 5/8$), `And(4)(11)` ($\ge 2/3$), `And(5)(14)` ($\ge 2/3$), `Clebsch(16)` ($\ge 2/3$).
- **Random triangle-free complements + SA ($n = 6..13$):** Universal QK half-coverage LP never dropped below $3/5 = 0.600$.
- **King-Pair QK Family $\mathcal{K}(D)$:** Across 9,924 random oriented SC $\alpha(D) \le 2$ digraphs ($\times 5$ adversarial weights = 49,620 instances) and SA on $n = 6..12$, $\mathcal{K}(D)$ was never empty (0/9,924) and achieved $\min_w \max_{Q \in \mathcal{K}(D)} w(N^+[Q]) \ge 3/5$.
- **Remaining open frontier:** Closing universal oriented SC $\alpha(D) \le 2$ QK half-coverage when $M^- \neq \emptyset$ and either $D[M^-_0]$ is kernel-free (like `G_9^KR`, where $B \times M^-$ pairs succeed) or some $m \in M^-_1$ is missed by $P_i$.

---

## 3. Target 3: Two-Sided $W$-Repair Check for Lemma 6.4

### 3.1 Proposition 3.1 ($|R| = 1$ One-Side-Direct Lemma)

**Proposition 3.1.** *In any $k = 3$ SF-$W$ digraph with $|R| = |V \setminus W| = 1$ (say $R = \{r\}$) and any Strong-P pair $(Q_W^{(0)}, Q_W^{(1)})$ of $D[W]$, at least one side satisfies $U_i = \emptyset$ and closes immediately via Direct.*

**Proof.** Since $D$ is source-free and $R = \{r\}$, $r$ has an in-neighbor $w \in W$. Since $(Q_W^{(0)}, Q_W^{(1)})$ is a Strong-P pair of $D[W]$, $N^+_W[Q_W^{(0)}] \cup N^+_W[Q_W^{(1)}] = W$, so $w \in N^+_W[Q_W^{(i)}]$ for some $i \in \{0, 1\}$. Then $r \in N^{++}_D[Q_W^{(i)}]$, so $U_i = V \setminus N^{++}_D[Q_W^{(i)}] = \emptyset$. $\blacksquare$

This explains why both `W_9^cyc` and `W_9^noOK` (which have $|R| = 1$) always close on one side via Direct.

### 3.2 Proposition 3.2 (Minimal 11-Vertex Two-Sided Iterated Bridge-with-Drop Failure `W_11^both`)

A C++17 search over $k = 3$ SF-$W$ digraphs ($n = 8..12$, $|R| \in \{2, 3\}$) checking 9,801,174 Strong-P pairs (546,370 both-blocked, 1,614 one-sided failures: 352 `cycle`, 1,262 `no_ok`) found **2 two-sided failures**, yielding the explicit 11-vertex witness **`W_11^both`**:
- `adj = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]`
- Partition: $W = \{0,1,2,3,4,5,6,7\} = V_0 \sqcup V_1$ ($V_0 = \{0,1,2,3\}$ acyclic, $V_1 = \{4,5,6,7\}$ acyclic, $D[W]$ source-free), $R = \{8, 9, 10\}$ acyclic.
- Strong-P pair of $D[W]$: $Q_W^{(0)} = \{0, 3\}$, $Q_W^{(1)} = \{1, 4\}$.
- **Side 0 ($Q_W^{(0)} = \{0, 3\}$):** $Q^{(0)} = \{3, 9, 10\}$ hits kernel-free $D[Y^{(0)}] = C_3(\{2, 5, 7\})$ (`no_ok`).
- **Side 1 ($Q_W^{(1)} = \{1, 4\}$):** $Q^{(0)} = \{1, 10\}$ hits the same kernel-free $D[Y^{(0)}] = C_3(\{2, 5, 7\})$ (`no_ok`).
- **SQK still holds:** $Q = \{0, 2\}$ is an independent QK of `W_11^both` of size $2 \le \lfloor 11/2 \rfloor = 5$.

**Verification (Gate 7):** Verified in `verify_all.py`.
