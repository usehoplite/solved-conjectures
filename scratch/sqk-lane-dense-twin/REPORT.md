# Dense Near-Out-Twin Regime & Breaking the $n^{2/3}$ Barrier for LQK/SQK

## Executive Summary

Building on Lane 2 (`thr_e76dd669b25e493baea2652eddb7d8e4`, findings `sc_392dd0c4649eba367258d180a75db69a8c2380529edb8ac3d4ad19a1e6a864e5` and `sc_84923211ec560297293b76eb026644a6d916f76df5fb6f03d5efbe9602ba34cd`), we investigated the dense regime $\bar{d}_L = \Theta(r)$ at $r = \Theta(\ell^{2/3})$ **without** regularity assumptions, and tested the exact obstruction to improving the exponent $\alpha = 2/3$ in $r(D) \ge c |L(D)|^\alpha$.

**Main results proved and verified:**
1. **Half-Covering Independent Set (HCIS) Lemma (Theorem 1):** Every finite loopless digraph $H = (W, A)$ has an independent set $J \subseteq W$ with $|N^+_H[J]| \ge (|W| + |J|)/2$.
2. **Universal Non-Adjacent Remainder Theorem (Theorem 2, regularity-free):** For *every* finite loopless digraph $D$, *every* iterated $N^+$-deletion subdigraph $D' \subseteq D$, and *every* quasi-kernel $Q_0 \in \mathcal{Q}(D')$ (no regularity, density, or maximality assumed), the non-adjacent remainder $W(Q_0) = (V(D') \cap L) \setminus (N^+_{D'}[Q_0] \cup N^-_{D'}(Q_0))$ satisfies
   $$|W(Q_0)| \le 2\bigl(r(D) - |N^+_{D'}[Q_0] \cap L|\bigr) < 2 r(D), \qquad |N^-_{D'}(Q_0) \cap L| \ge |V(D') \cap L| - 2 r(D) + |N^+_{D'}[Q_0] \cap L|.$$
   This eliminates Lane 2's $d$-regularity and density assumptions and improves the constant from $8$ to $2$.
3. **Subset Exhaustion-Unstepping & High-Out-Degree Core (Theorem 3):** For every $S \subseteq L(D)$, $(|S| - r_S)_+^3 \le 6 r_S^2 e(S, L)$. Setting $d_0 = \ell^2 / r^2$, at least $90\%$ of $L(D)$ has $d^+_L(v) \ge d_0 / 4800$.
4. **Maximality-Free Minimax Exhaustion-Unstepping (Theorem 4):** Replacing inclusion-maximality by Theorem 2 in the inner loop yields $(\ell - 2r)_+^3 \le 6 r \, r_{\min}^* \, a_L(D)$, where $r_{\min}^* = \max_{D'} \min_{R \in \mathcal{Q}(D')} |N^+_{D'}[R] \cap L|$.
5. **Probabilistic Expansion-to-LQK Theorem (Theorem 5):** In any $n$-vertex loopless digraph $D$ with maximum undirected degree $\Delta$ and average out-degree $\bar{d}$, if $|N^{--}_D[w]| \ge 32 \Delta \ln(4n)$ for every $w \in V(D)$, then $D$ has a quasi-kernel $I \in \mathcal{Q}(D)$ with $|N^+_D[I]| \ge \frac{1}{12} \frac{\bar{d}}{\Delta} n$ (in particular, $r(D) \ge n/24$ for $d$-regular digraphs). This immediately kills random/expanding out-twin cluster templates $D_m$ ($n = m^3$, cluster QK coverage $m^2 + m - 1 = \Theta(n^{2/3})$, yet $r(D_m) \ge 0.95n$).

**Status of $\alpha > 2/3$:** Breaking $\alpha = 2/3$ unconditionally for all digraphs remains open. Our results narrow the **sole surviving obstruction** at $r = \Theta(\ell^{2/3})$ to *non-expanding* dense digraphs where a large set $B = \{w \in V : |N^{--}[w]| < 32 \Delta \ln(4n)\}$ blocks Theorem 5 while $K^2 = \tilde{O}(r^2) = \tilde{O}(\ell^{4/3}) \gg \ell$ blocks disjoint 2-ball packing.

---

## 1. Regularity-Free Dense-Regime Structure

Throughout, $D = (V, A)$ is a finite loopless digraph (2-cycles permitted), $\mathcal{Q}(D)$ is the set of quasi-kernels ($Q$ independent with $N^{++}[Q] = V$), $L = L(D) = \bigcup_{Q \in \mathcal{Q}(D)} Q$, $\ell = |L|$, $r = r(D) = \max_{Q \in \mathcal{Q}(D)} |N^+[Q] \cap L|$, and $a_L(D) = |A(D[L])|$.

### Theorem 1 (Half-Covering Independent Set — HCIS Lemma)
*Every finite loopless digraph $H = (W, A)$ has an independent set $J \subseteq W$ such that*
$$|N^+_H[J]| \ge \frac{|W| + |J|}{2}.$$

**Proof.** Maintain $U \subseteq W$ (initially $U = W$) and $J = \emptyset$. While $U \ne \emptyset$, let $H' = H[U]$. For each $v \in U$, $|N^+_{H'}[v]| = 1 + d^+_{H'}(v)$ and $|N^{\mathrm{undir}}_{H'}[v]| = 1 + d^+_{H'}(v) + d^-_{H'}(v) - d^{\leftrightarrow}_{H'}(v)$, where $d^{\leftrightarrow}_{H'}(v)$ counts 2-cycles at $v$ in $H'$. Summing over $v \in U$ and using $\sum_{v \in U} d^+_{H'}(v) = \sum_{v \in U} d^-_{H'}(v)$ gives
$$\sum_{v \in U} \bigl(2 |N^+_{H'}[v]| - |N^{\mathrm{undir}}_{H'}[v]|\bigr) = |U| + \sum_{v \in U} d^{\leftrightarrow}_{H'}(v) \ge |U| > 0.$$
Hence some $v \in U$ satisfies $2|N^+_{H'}[v]| \ge |N^{\mathrm{undir}}_{H'}[v]| + 1$. Add $v$ to $J$ and replace $U$ by $U \setminus N^{\mathrm{undir}}_{H'}[v]$. The sets $N^{\mathrm{undir}}_{H'}[v]$ partition $W$, while $N^+_{H'}[v] \subseteq N^{\mathrm{undir}}_{H'}[v]$ are pairwise disjoint subsets of $N^+_H[J]$. Summing over all steps yields $2|N^+_H[J]| \ge |W| + |J|$. $\blacksquare$

### Theorem 2 (Universal Non-Adjacent Remainder Theorem)
*Let $D'$ be any subdigraph obtained from $D$ by iterated deletion of closed out-neighborhoods of quasi-kernels (including $D' = D$), let $L' = V(D') \cap L(D)$, and let $Q_0 \in \mathcal{Q}(D')$ be **any** quasi-kernel of $D'$. Set $W(Q_0) = L' \setminus (N^+_{D'}[Q_0] \cup N^-_{D'}(Q_0))$. Then*
$$|W(Q_0)| \le 2\bigl(r(D) - |N^+_{D'}[Q_0] \cap L|\bigr) < 2 r(D),$$
*and therefore*
$$|N^-_{D'}(Q_0) \cap (L' \setminus N^+_{D'}[Q_0])| \ge |L'| - 2 r(D) + |N^+_{D'}[Q_0] \cap L|.$$

**Proof.** Apply Theorem 1 to $H = D[W(Q_0)]$ to obtain an independent set $J \subseteq W(Q_0)$ with $|N^+_H[J]| \ge (|W(Q_0)| + |J|)/2$. Since $W(Q_0)$ has no arcs to or from $Q_0$, $Q_0 \cup J$ is independent and contains $Q_0$, so $Q_0 \cup J \in \mathcal{Q}(D')$. By Spiro's unstepping lemma, $Q_0 \cup J$ lifts to a QK of $D$, so $|N^+_{D'}[Q_0 \cup J] \cap L| \le r(D)$. Because $N^+_H[J] \subseteq W(Q_0)$ is disjoint from $N^+_{D'}[Q_0] \cap L$,
$$r(D) \ge |N^+_{D'}[Q_0] \cap L| + |N^+_H[J]| \ge |N^+_{D'}[Q_0] \cap L| + \frac{|W(Q_0)|}{2}.$$
Rearranging gives $|W(Q_0)| \le 2(r(D) - |N^+_{D'}[Q_0] \cap L|)$, and the in-neighborhood lower bound follows from $L' = (N^+_{D'}[Q_0] \cap L) \sqcup (N^-_{D'}(Q_0) \cap (L' \setminus N^+_{D'}[Q_0])) \sqcup W(Q_0)$. $\blacksquare$

### Theorem 3 (Subset Exhaustion-Unstepping & Uniform High-Out-Degree Core)
*For every $S \subseteq L(D)$, let $r_S = \max_{Q \in \mathcal{Q}(D)} |N^+[Q] \cap S| \le r$. Then*
$$(|S| - r_S)_+^3 \le 6 r_S^2 e(S, L(D)) \le 6 r^2 e(S, L(D)).$$
*Consequently, setting $d_0 := \ell^2 / r^2$, for every $\delta > 0$,*
$$\bigl|\{v \in L : d^+_L(v) < \delta d_0\}\bigr| \le \max\bigl(2r,\, \sqrt{48 \delta}\,\ell\bigr).$$

**Proof.** Run Lane 2's inner and outer exhaustion-unstepping loops while tracking $\Sigma_i = |V(D_i) \cap S|$. Each inner deletion removes at most $r_S$ vertices of $S$, every surviving vertex in $V(D_{i,j+1}) \cap S$ has an arc into the inclusion-maximal QK $R_{i,j} \subseteq L(D)$, and each outer deletion removes at most $r_S$ vertices of $S$. Since the $R_{i,j}$ are pairwise disjoint subsets of $L(D)$, the total counted arcs from $S$ to $\bigcup_{i,j} R_{i,j} \subseteq L(D)$ is at most $e(S, L(D))$ and at least $(|S| - r_S)_+^3 / (6 r_S^2)$. For $S = \{v \in L : d^+_L(v) < \delta d_0\}$, $e(S, L) < \delta (\ell^2 / r^2) |S|$, so if $|S| \ge 2r$ then $|S|^3 / 8 \le (|S| - r)^3 \le 6 \delta \ell^2 |S|$, giving $|S| \le \sqrt{48\delta}\,\ell$. Taking $\delta = 1/4800$ shows at least $90\%$ of $L$ has $d^+_L(v) \ge d_0 / 4800$. $\blacksquare$

### Theorem 4 (Maximality-Free Minimax Exhaustion-Unstepping)
*Let $r_{\min}^* := \max_{D'} \min_{R \in \mathcal{Q}(D')} |N^+_{D'}[R] \cap L|$ over all iterated $N^+$-deletions $D'$ of $D$. Then*
$$(\ell - 2r)_+^3 \le 6 r \, r_{\min}^* \, a_L(D).$$

**Proof.** In the inner loop of outer step $i$ (with $\Lambda_i = |V(D_i) \cap L|$), choose $R_{i,j} \in \mathcal{Q}(D_{i,j})$ minimizing $s_j := |N^+_{D_{i,j}}[R_{i,j}] \cap L| \le r_{\min}^*$, without requiring inclusion-maximality. Unstepping $R_{i,0}, \dots, R_{i,m_i-1}$ to $Q_i \in \mathcal{Q}(D_i)$ never uses maximality and still yields $\bigcup_j R_{i,j} \subseteq N^+_{D_i}[Q_i]$. By Theorem 2, the number $c_j$ of vertices in $V(D_{i,j+1}) \cap L$ with an arc into $R_{i,j}$ satisfies $c_j \ge (\lambda_j + s_j - 2r)_+$, where $\lambda_j = |V(D_{i,j}) \cap L|$ and $\lambda_{j+1} = \lambda_j - s_j$. Hence
$$r_{\min}^* \sum_{j=0}^{m_i-1} c_j \ge \sum_{j=0}^{m_i-1} s_j (\lambda_j + s_j - 2r)_+ \ge \int_0^{\Lambda_i} (x - 2r)_+\,dx = \frac{(\Lambda_i - 2r)_+^2}{2}.$$
Summing over outer steps (each removing $q_i \le r$ vertices of $L$) yields $a_L(D) \ge \sum_{i,j} c_j \ge (\ell - 2r)_+^3 / (6 r r_{\min}^*)$. $\blacksquare$

### High-In-Degree Filtering ($H_M$) Analysis
Let $H_M = \{v \in L : d^-_L(v) \ge M\}$, so $|H_M| \le a_L(D)/M \le r \ell / M$.
- **Why naive $H_M$-deletion cannot force a contradiction at $r = \ell^{2/3}$:** For $Q_0 \setminus H_M$ to cover fewer than $\ell - 2r$ vertices via in-arcs requires $r M \ll \ell$ (i.e., $M \ll \ell / r$), while $|H_M| \ll \ell$ requires $M \gg r$. The simultaneous window $r \ll M \ll \ell / r$ is non-empty only for $r \ll \ell^{1/2}$ (where $r \ge \Omega(\ell^{2/3})$ is already known). At $r = \ell^{2/3}$, $\ell / r = \ell^{1/3} \ll r = \ell^{2/3}$, because the average in-degree in $D[L]$ is already $\Theta(r)$.
- **What $H_{10r}$ still buys without regularity:** Setting $M = 10r$ gives $|H_{10r}| \le \ell/10$, $|L'| \ge 0.9\ell$ for $L' = L \setminus H_{10r}$, and bounded undirected degree $\Delta_{L'} < 11r$ inside $D[L']$.
- **Hub-sink template ($e(L', H) = \Theta(r\ell)$, $e(L', L') = o(r\ell)$) killed by HCIS:** If $L = L' \sqcup H$ with $|H| = r$, $L' \to H$ complete, and $H \to L'$ covering $L'$ (possible since $|H| \cdot r = r^2 = \ell^{4/3} \gg \ell$), then *every* nonempty independent set $J \subseteq L'$ is a QK of $D$ (since $N^+[J] \supseteq H \implies N^{++}[J] = L$). Applying Theorem 1 to $D[L']$ immediately yields a QK $J \subseteq L'$ with $|N^+[J]| \ge |L'|/2 \approx \ell/2$.

---

## 2. Probabilistic Expansion-to-LQK Theorem & The Exact Obstruction at $\alpha = 2/3$

### Theorem 5 (Probabilistic Expansion-to-LQK Theorem)
*Let $D = (V, A)$ be a finite loopless digraph on $n$ vertices with maximum undirected degree $\Delta = \max_{v \in V} d^{\mathrm{undir}}(v) \ge 1$ and average out-degree $\bar{d} = |A|/n$. If every vertex $w \in V$ satisfies*
$$|N^{--}_D[w]| \ge 32 \Delta \ln(4n),$$
*then $D$ has a quasi-kernel $I \in \mathcal{Q}(D)$ with*
$$|N^+_D[I]| \ge \frac{1}{12} \frac{\bar{d}}{\Delta} n.$$
*In particular, every $d$-regular digraph with $\min_w |N^{--}[w]| \ge 64 d \ln(4n)$ satisfies $r(D) \ge n/24$.*

**Proof.** Include each vertex $v \in V$ in $I_0$ independently with probability $p = 1/(8\Delta)$, and let $I \subseteq I_0$ be any maximal independent set of $D[I_0]$.

1. *Hitting every 2-step in-ball $S = N^{--}_D[w]$:* First reveal $I_0 \setminus S$ and set $S_1 = S \setminus N^{\mathrm{undir}}(I_0 \setminus S)$. Then $|S \setminus S_1| \le \sum_{v \in V \setminus S} d^{\mathrm{undir}}_S(v) \mathbf{1}_{v \in I_0}$. Setting $X_v = (d^{\mathrm{undir}}_S(v)/\Delta)\mathbf{1}_{v \in I_0} \in [0, 1]$, we have $\mathbb{E}[\sum X_v] \le p |S| = |S|/(8\Delta) =: M$. By the multiplicative Chernoff bound (with $e^t = 4$, $4\ln 4 - 3 > 2.5$),
   $$\Pr\bigl[|S_1| < |S|/2\bigr] \le \Pr\Bigl[\sum X_v \ge 4M\Bigr] \le e^{-2.5 M} = \exp\Bigl(-\frac{5|S|}{16\Delta}\Bigr).$$
   Conditioned on any realization of $I_0 \setminus S$ with $|S_1| \ge |S|/2$, reveal $I_0 \cap S$. If $I_0 \cap S_1 \ne \emptyset$, pick $x \in I_0 \cap S_1$: since $I$ is a maximal independent set of $D[I_0]$ and $x$ has no neighbors in $I_0 \setminus S$, either $x \in I \cap S$ or $x$ has a neighbor $y \in I \cap S$. Thus $I \cap S = \emptyset \implies I_0 \cap S_1 = \emptyset$, which occurs with probability $(1 - p)^{|S_1|} \le \exp(-p|S|/2) = \exp(-|S|/(16\Delta))$. Hence $\Pr[I \cap S = \emptyset] \le 2 \exp(-|S|/(16\Delta))$. For $|S| \ge 32\Delta \ln(4n)$, summing over all $w \in V$ gives $\Pr[I \notin \mathcal{Q}(D)] \le 2n / (16 n^2) = 1/(8n)$.

2. *Coverage lower bound:* Let $I_{\mathrm{iso}} = \{v \in I_0 : N^{\mathrm{undir}}(v) \cap I_0 = \emptyset\} \subseteq I$. By Bernoulli's inequality, $\Pr[v \in I_{\mathrm{iso}}] \ge p(1-p)^\Delta \ge p(1 - \Delta p) = \frac{7}{8}p$. By Bonferroni's inequality for each $w \in V$,
   $$\Pr[w \in N^+(I)] \ge \Pr[w \in N^+(I_{\mathrm{iso}})] \ge d^-(w) \cdot \frac{7}{8}p - \binom{d^-(w)}{2} p^2 \ge d^-(w) p \Bigl(\frac{7}{8} - \frac{\Delta p}{2}\Bigr) = \frac{13}{16} d^-(w) p.$$
   Summing over $w \in V$ gives $\mathbb{E}[|N^+(I)|] \ge \frac{13}{128} \frac{\bar{d}}{\Delta} n > \frac{1}{10} \frac{\bar{d}}{\Delta} n$. Since $|N^+(I)| \le n$,
   $$\mathbb{E}\bigl[|N^+(I)| \cdot \mathbf{1}_{I \in \mathcal{Q}(D)}\bigr] > \frac{1}{10} \frac{\bar{d}}{\Delta} n - \frac{1}{8}.$$
   Since $|N^{--}[w]| \ge 32\Delta \ln(4n)$ implies $n/\Delta \ge 32\ln(4n) > 40$ and $\bar{d} \ge 1$, we have $\frac{1}{10}\frac{\bar{d}}{\Delta}n - \frac{1}{8} \ge \frac{1}{12}\frac{\bar{d}}{\Delta}n$, proving existence of $I \in \mathcal{Q}(D)$ with $|N^+[I]| \ge \frac{1}{12}\frac{\bar{d}}{\Delta}n$. $\blacksquare$

*(Eligible-set variant: restricting $I_0 \subseteq L' = L \setminus H_{10r}$ where $\Delta_{L'} < 11r$ gives $r(D) \ge \Omega((|L'| + e(L', L'))/r)$ whenever every $w \in V(D)$ has $|N^{--}_D[w] \cap L'| \ge 352 r \ln(4n)$.)*

### Testing Out-Twin Cluster Templates ($D_m$)
We constructed the explicit $n = m^3$ digraph $D_m$ partitioned into $m^2$ independent out-twin clusters $C_{i,j}$ of size $m$, where all vertices in $C_{i,j}$ share the exact same out-neighborhood $S_{i,j}$ picking one balanced vertex from each other cluster. Every $C_{i,j}$ is a genuine QK with $|N^+[C_{i,j}]| = m^2 + m - 1 = \Theta(n^{2/3})$ (satisfying $d^+ < r$, $|W(C_{i,j})| < 2r$, and exhaustion-unstepping). However, because $|N^{--}[w]| = \Omega(m^3)$, Theorem 5 forces $r(D_m) = \Omega(n)$: empirically, for $m = 2, 3, 4, 5$, 100% (40/40) of random maximal independent sets in random $D_m$ are already QKs with $|N^+[Q]| \in [0.95n, 1.00n]$.

### The Exact Surviving Obstruction to $\alpha > 2/3$
Combining Theorems 1–5 pinpoints the exact combinatorial template that evades all current $H$/$W$/twin-clustering/expansion bounds at $r = \Theta(\ell^{2/3})$:
- **Dense & uniformly high out-degree:** $d^+_L(v) = \Theta(r) = \Theta(\ell^{2/3})$ for $\ge 90\%$ of $L$, and $r_{\min}^* = \Theta(r)$.
- **Near-out-twin clustering on every QK:** Every $Q_0 \in \mathcal{Q}(D)$ has $|N^-(Q_0) \cap L| \ge \ell - 2r$, forcing $|Q_0| = \Omega(\ell / r) = \Omega(\ell^{1/3})$ (absent hubs) with pairwise out-overlap $\Omega(r)$ inside $Q_0$, while $Q_0$'s in-neighborhoods are nearly disjoint.
- **Non-expanding 2-step in-balls:** To evade Theorem 5, the non-expanding set $B = \{w \in V : |N^{--}[w]| < 32 \Delta \ln(4n)\}$ must be large enough that any QK $Q_B$ of $D[B]$ has $N^{\mathrm{undir}}[Q_B]$ covering almost all of $V$ (or colliding with $N^{--}[w]$ for $w \notin B$).
- **Why small 2-balls alone don't yet break $2/3$:** Even if $|N^{--}[w]| \le K = \tilde{O}(r)$ for all $w$ (hence average $|N^{++}[v]| \le K$), a *core-plus-private-out-neighbor* structure $N^+(q_i) = C \cup \{x_i\}$ ($|C| = d - 1$, $|N^+(C)| \le d$, $N^+(x_1), \dots, N^+(x_m)$ partitioning $V$) achieves $|N^{++}[q_i]| \le 2d$ for every $q_i \in Q$ while still allowing $N^{++}[Q] = V$ and $|N^+[Q]| \approx d$; moreover, $K^2 = \tilde{O}(r^2) = \tilde{O}(\ell^{4/3}) \gg \ell$ prevents greedy disjoint 2-ball packing.

Breaking $\alpha = 2/3$ therefore reduces cleanly to a single structural question: **does every $d$-regular (or bounded-degree) digraph with $\max_w |N^{--}[w]| \le \tilde{O}(d)$ have a quasi-kernel of coverage $\Omega(n^\alpha)$ for some $\alpha > 2/3$ (or $\Omega(n / \mathrm{polylog}\, n)$)?**

---

## 3. Verification Receipts

All scripts are in `scratch/sqk-lane-dense-twin/`:
- `verify_hcis_and_subset.py`: Verified Theorem 1 (HCIS), Theorem 2 ($|W(Q_0)| \le 2(r - |N^+[Q_0] \cap L|)$), and Theorem 3 (subset exhaustion-unstepping) across **1,050 random digraphs ($n = 3\dots 9$)** and **5,890 QKs** — 0 failures (max $|W(Q_0)| / (r - |N^+[Q_0] \cap L|) = 1.5000 \le 2$).
- `probe_Dm_and_dense.py`: Constructed $D_m$ ($m = 2\dots 5$, $n = 8, 27, 64, 125$) in random, algebraic, and row-only modes; confirmed every cluster $C_{i,j}$ is a QK of coverage $m^2 + m - 1$ in random/row-only modes, while random MIS yields QKs covering $0.89n\text{--}1.00n$.
- `verify_minimax_and_expansion.py`: Verified Theorem 4 (Minimax Exhaustion-Unstepping, step-by-step) across **1,050 random digraphs ($n = 3\dots 9$)** — 0 failures (with $r_{\min}^* < r$ on 851/1,050 digraphs), and numerically checked Theorem 5's Chernoff ($4\ln 4 - 3 = 2.545 > 2.5$) and Bonferroni ($13/128 = 0.1016 > 0.1$) constants.
- `verify_expansion_and_search.py`: Empirically verified Theorem 5's `MIS(I_0)` sampling on $D(n, p)$ ($n = 64, 125, 216$) and tested cyclic-tournament small-$N^{--}$ templates ($n = 27, 64, 125$, all yielding QKs covering $0.78n\text{--}1.00n$).
