# Eligible-Vertex Structure & Pushing Beyond the $n^{2/3}$ Barrier

## Executive Summary

We investigated the Rutschmann (arXiv:2610.29659) / Spiro (arXiv:2611.22881) eligible-vertex framework ($L(D)$, $r(D) = \max_{Q \in \mathcal{Q}(D)} |N_D^+[Q] \cap L(D)|$) and Ai–Gutin–Liu–Meng (arXiv:2610.23487) Lemma 2.1, combining rigorous analysis with Python verification scripts in `scratch/sqk-lane-eligible-structure/`.

**Key outcomes:**
1. **Sharpened Spiro Lemma 4.1 (proved & verified):** Running both the inner and outer deletion loops to exhaustion (instead of truncating at $k = \lfloor \ell/(4r) \rfloor$) gives the exact, floor-free inequality
   $$(\ell - r)_+^3 \le 6 r^2 a_L(D) \le 6 r^2 (r - 1)\ell \implies r(D) \ge \frac{|L(D)|}{(6|L(D)|)^{1/3} + 1} \sim 0.5503\,|L(D)|^{2/3},$$
   improving Spiro's constant $1/8 = 0.125$ by $4.4\times$ and improving the resulting Theorem 1.4 large-QK constant from $1/64 \approx 0.0156$ to $54^{-1/3} \approx 0.2645$ ($\sim 17\times$). It also gives the density-sensitive form $r^2 \bar{d}_L \ge (\ell - r)_+^3 / (6\ell)$, so any digraph with average degree $\bar{d}_L = o(\ell^{2/3})$ in $D[L]$ automatically beats the $2/3$ exponent.
2. **Exact structural barriers to breaking $2/3$ via nesting or higher-moment counting:**
   - **Level-3 nesting** collapses back to $k^2 \le O(r)$ because $R_{a,i,j} \setminus Q_{a,i} \subseteq N^{++}[\tilde{Q}_a] \setminus N^+[\tilde{Q}_a]$ can be reused $k$ times across outer stages in a 3-layer $B \to A \to S$ structure ($|S| = r$, $A \to S$ complete, no arcs $B \to S$, $\tilde{Q}_a \subseteq B$).
   - **Extending $\tilde{Q}_a$ to maximal $\tilde{Q}_a^*$** only forces $d_L^+(v) \ge k$ for surviving $v$, which is vacuous for $r \ge \ell^{1/2}$.
   - **Co-out-neighbor $t$-star counting** on $R_{i,j}$ yields $r \ge \Omega(\ell^{(t+1)/(2t+1)})$ ($3/5$ for $t=2$, $\to 1/2$ as $t \to \infty$), strictly weaker than $2/3$ because $k = \Theta(\ell/r) \ll d$ whenever $r \gg \ell^{2/3}$.
   - **CL independent-set lifting** proves $r(D) \ge \alpha(D[L(D)])$ (and $\max_Q w(N^+[Q]) \ge \alpha_w(D)$), which with Turán gives $r \ge \sqrt{\ell/2}$.
3. **Where the $r \gg \ell^{2/3}$ bottleneck actually lives (Non-adjacent extension + near-out-twin structure):**
   For any QK $Q_0$ and $W = L \setminus (N^+[Q_0] \cup N^-(Q_0))$, every independent set $J \subseteq W$ satisfies $Q_0 \cup J \in \mathcal{Q}(D)$, so $|N^+[Q_0 \cup J] \cap L| \le r$. In a $d$-regular digraph with $d = c r$, random greedy selection in $W$ proves $|W| < 8r$ for **every** QK $Q_0$ (even minimal ones), forcing $|Q_0| \ge (\ell - 9r)/d$ and dense bipartite overlap (density $\ge c$) between $Q_0$ and $N^+(Q_0)$—i.e., near-out-twin structure resembling a blow-up $H[I_s]$ with $s \approx \ell/r$. Since exact blow-ups strictly decrease the exponent under quotienting ($r(H)/|H|^\alpha = s^{\alpha - 1} r(D)/|D|^\alpha$), breaking $2/3$ in the dense regime $\bar{d}_L \approx r$ reduces to exploiting near-out-twin / quotient compression.
4. **Relationship between $r(D) \ge c|L(D)|$, LQK, and AGL-M Lemma 2.1:**
   - LQK $\implies r(D) \ge |L(D)|/2$ for all $D$ (by AGL-M Lemma 4.1 with $w = \mathbf{1}_{L(D)}$).
   - $r(D) \ge c|L(D)|$ for all $D \implies |N^+[Q]| \ge \Omega(n / \log n)$ for all $D$ (via Spiro's iterative deletion, $t \le O(\log m)$ steps), but does not trivially upgrade to $n/2$ via blow-up alone because blow-ups preserve $L(D)$ and $V(D) \setminus L(D)$ is not directly weighted.
   - AGL-M Lemma 2.1 shrinks $K \cap I$ to $R \subseteq K$ preserving $N^+(K)$, so $|N^+[P]| \le |N^+[K]|$; it is a large-to-small transfer tool and does not directly enlarge $|N^+[Q]|$.
5. **Numerical findings:** Across all random digraphs ($n=3..13$), adversarial local searches ($n=7..11$), circulants ($n=15..19$), lexicographic products, and 3-layer graphs tested, $r(D)/|L(D)| > 1/2$ always held, with regular tournaments $T_{2m+1}$ uniquely achieving the minimum $(m+1)/(2m+1) \to 1/2$. We also verified that $Q \in \mathcal{Q}(D)$ frequently fails to be a QK of $D[L(D)]$ (1150/1811 random digraphs with $L \ne V$), because 2-step reachability can route through $V \setminus L$.

---

## 1. Exhaustion-Unstepping Sharpening of Spiro's Lemma 4.1

**Theorem 1.** *For every finite loopless digraph $D$, with $L = L(D)$, $\ell = |L|$, $r = r(D) = \max_{Q \in \mathcal{Q}(D)} |N_D^+[Q] \cap L|$, and $a_L(D)$ the number of arcs in $D[L]$,*
$$(\ell - r)_+^3 \le 6 r^2 a_L(D) \le 6 r^2 (r - 1)\ell.$$
*In particular, $r(D) \ge \dfrac{\ell}{(6\ell)^{1/3} + 1}$, and with $\bar{d}_L = a_L(D)/\ell$, $r(D)^2 \bar{d}_L \ge \dfrac{(\ell - r(D))_+^3}{6\ell}$.*

**Proof.** If $\ell \le r$, the claim is trivial. Assume $\ell > r$. Construct outer digraphs $D_1 = D$, $D_{i+1} = D_i - N_{D_i}^+[Q_i]$ until $D_{s+1} = \emptyset$, where each $Q_i$ is built by an inner exhaustion loop: set $D_{i,1} = D_i$, repeatedly pick an inclusion-maximal quasi-kernel $R_{i,j}$ of $D_{i,j}$ and set $D_{i,j+1} = D_{i,j} - N_{D_{i,j}}^+[R_{i,j}]$ until $D_{i,t_i+1} = \emptyset$, then unstep $R_{i,1}, \dots, R_{i,t_i}$ (Spiro Corollary 2.2(b)) to a quasi-kernel $Q_i$ of $D_i$ with $\bigcup_{j=1}^{t_i} R_{i,j} \subseteq N_{D_i}^+[Q_i]$.

By Spiro Claim 4.2, every $R_{i,j} \subseteq L$, every $Q_i \subseteq L$, and $|N_{D_i}^+[Q_i] \cap L| \le r$, $|N_{D_{i,j}}^+[R_{i,j}] \cap L| \le r$. Let $\Lambda_i = |L \cap V(D_i)|$, $\ell_{i,j} = |L \cap V(D_{i,j})|$, and $s_{i,j} = \ell_{i,j} - \ell_{i,j+1} \le r$. Since $R_{i,j}$ is a maximal independent set of $D_{i,j}$, every vertex in $L \cap V(D_{i,j+1})$ has an arc to $R_{i,j}$. Because $R_{i,1}, \dots, R_{i,t_i}$ are pairwise disjoint subsets of $A_i := N_{D_i}^+[Q_i] \cap L$, the number of arcs in $D[L \cap V(D_i)]$ with head in $A_i$ is at least
$$\sum_{j=1}^{t_i} \ell_{i,j+1} \ge \frac{1}{r} \sum_{j=1}^{t_i} s_{i,j} \ell_{i,j+1} = \frac{\Lambda_i^2 - \sum_{j=1}^{t_i} s_{i,j}^2}{2r} \ge \frac{\Lambda_i (\Lambda_i - r)_+}{2r}.$$
Since $A_1, \dots, A_s$ are pairwise disjoint, summing over $i = 1, \dots, s$ counts distinct arcs of $D[L]$:
$$a_L(D) \ge \sum_{i=1}^s \frac{\Lambda_i (\Lambda_i - r)_+}{2r}.$$
Since $0 \le \Lambda_i - \Lambda_{i+1} \le r$, setting $x_i = (\Lambda_i - r)_+$ gives $0 \le x_i - x_{i+1} \le r$, hence
$$x_i^3 - x_{i+1}^3 = (x_i - x_{i+1})(x_i^2 + x_i x_{i+1} + x_{i+1}^2) \le 3 r x_i^2 \le 3 r \Lambda_i (\Lambda_i - r)_+.$$
Summing over $i = 1, \dots, s$ gives $(\ell - r)_+^3 \le 3r \sum_{i=1}^s \Lambda_i (\Lambda_i - r)_+ \le 6 r^2 a_L(D)$. Finally, every $v \in L$ lies in some QK $Q$ of $D$, so $d_L^+(v) \le |N_D^+[Q] \cap L| - 1 \le r - 1$, giving $a_L(D) \le (r - 1)\ell < r\ell$. Taking cube roots of $(\ell - r)^3 \le 6 r^3 \ell$ yields $r \ge \ell / ((6\ell)^{1/3} + 1)$. $\square$

**Weighted subset variant:** For any $S \subseteq L(D)$ with average out-degree $d_S = \frac{1}{|S|} \sum_{u \in S} d_L^+(u)$ into $L(D)$, the same proof with $w = \mathbf{1}_S$ yields $(|S| - r_S)_+^3 \le 6 r_S^2 |S| d_S$, where $r_S = \max_{Q \in \mathcal{Q}(D)} |N_D^+[Q] \cap S|$.

**Verification:** `scratch/sqk-lane-eligible-structure/verify_bounds.py` verified every intermediate step (subset containment in $L$, maximality arcs, unstepping coverage, inner quadratic bound, and main cubic inequality) on 1,050 random digraphs ($n = 3..9$) with 0 failures.

---

## 2. Structural Analysis of Barriers Beyond $2/3$

### 2.1 Why Level-3 Nesting Collapses Back to $k^2 \le O(r)$
In a 3-level nesting ($a, i, j \in \{1, \dots, k\}$ with $k = \lfloor \ell/(6r) \rfloor$):
- Inner $R_{a,i,j}$ unsteps to $Q_{a,i}$ ($R_{a,i,j} \subseteq N^+[Q_{a,i}]$);
- Middle $Q_{a,i}$ unsteps to $\tilde{Q}_a$ ($Q_{a,i} \subseteq N^+[\tilde{Q}_a]$);
- Outer stage deletes $N^+[\tilde{Q}_a]$.

Each $R_{a,i,j}$ receives $\ge \ell/2$ arcs from $L$, so $\frac{1}{2} k^3 \ell \le \sum_{v \in L} m_v d_L^-(v)$ where $m_v$ is the number of triples $(a,i,j)$ containing $v$. For fixed $a$, all $R_{a,i,j}$ are disjoint, so $m_v \le k$. If $v \in R_{a,i,j} \setminus Q_{a,i}$, then $v$ has an in-neighbor $u_a \in Q_{a,i} \subseteq N^+[\tilde{Q}_a]$ deleted at the end of stage $a$, giving $m_v \le \min(k, d_L^-(v) + 1)$ and $\sum_v m_v \le k^2 r$.

However, this still allows $\sum_v m_v d_L^-(v) = \Theta(k r \ell)$ (recovering only $k^2 \le O(r)$) in a 3-layer structure $B \to A \to S$ with $|B| \approx \ell/2$, $|A| \approx \ell/2$, $|S| = r$, $A \to S$ complete, no arcs $B \to S$, where $\tilde{Q}_a \subseteq B$ deletes $Q_{a,i} \subseteq A$ while leaving $S$ untouched across all $k$ outer stages. Extending $\tilde{Q}_a$ to a maximal QK $\tilde{Q}_a^*$ only forces each surviving $v \in S$ to send an arc to each $\tilde{Q}_a^*$ ($d_L^+(v) \ge k$), which is already satisfied whenever $k \le r$ (i.e. $r \ge \ell^{1/2}$).

### 2.2 Higher-Moment / $t$-Star Counting and Independent-Set Lifting
- **Co-out-neighbor $t$-stars:** In a $d$-regular digraph on $\ell$ vertices, each $R_{i,j}$ has $|R_{i,j}| \ge \ell/(2d)$ and packs $|R_{i,j}| d \ge \ell/2$ outgoing arcs into $N^+(R_{i,j})$ (size $\le r$). By convexity, each $R_{i,j}$ generates $\ge r \binom{\ell/(2r)}{t}$ $t$-stars into $N^+(R_{i,j})$, which are disjoint across all $k^2$ sets $R_{i,j}$. Comparing with the global maximum $\ell \binom{d}{t}$ gives $\ell^{t+1} \le O(r^{t+1} d^t) \implies r \ge \Omega(\ell^{(t+1)/(2t+1)})$ ($3/5$ for $t=2$, $\to 1/2$ as $t \to \infty$), strictly weaker than $2/3$ because $k = \Theta(\ell/r) \ll d$ when $r \gg \ell^{2/3}$.
- **CL independent-set lifting:** For any independent set $I \subseteq L(D)$, one CL step ($D' = D - N_D^+[I]$, take any $Q' \in \mathcal{Q}(D')$, set $Q = Q' \cup (I \setminus N_D^+(Q'))$) produces $Q \in \mathcal{Q}(D)$ with $I \subseteq N_D^+[Q] \cap L(D)$, proving $r(D) \ge \alpha(D[L(D)])$ (and $\max_Q w(N_D^+[Q]) \ge \alpha_w(D)$). Applying Turán to the underlying graph of $D[L(D)]$ (which has $\le r \ell$ edges) gives $\alpha(D[L(D)]) \ge \ell/(2r+1) \implies r \ge \sqrt{\ell/2}$.

### 2.3 Non-Adjacent Extension Lemma & Near-Out-Twin Structure
Let $Q_0 \in \mathcal{Q}(D)$ and $W = L \setminus (N_D^+[Q_0] \cup N_D^-(Q_0))$. Any independent set $J \subseteq W$ satisfies $Q_0 \cup J \in \mathcal{Q}(D)$, so $|N_D^+[Q_0 \cup J] \cap L| \le r$.

In a $d$-regular digraph with $d = c r$, sequentially picking $v_1, \dots, v_k$ uniformly at random from the remaining non-adjacent vertices of $W$ yields $\mathbb{E}[|N^+(v_s) \setminus U_{s-1}|] \ge d - r d / |A_{s-1}|$. If $|W| \ge 8r$, taking $k = \lceil 2r/d \rceil$ steps contradicts $|N^+[Q_0 \cup J_k]| \le r$. Thus **every** QK $Q_0$ (even inclusion-minimal) must satisfy $|W| < 8r$, forcing:
1. $|Q_0| \ge (\ell - 9r)/d = \Omega(\ell/r)$, and
2. Dense bipartite overlap (density $\ge c$) between $Q_0$ and $N^+(Q_0)$ (every vertex in $Q_0$ puts all $d = cr$ out-neighbors inside $N^+(Q_0)$ of size $\le r$).

This shows that any hypothetical counterexample to $r \gg \ell^{2/3}$ in the dense regime $\bar{d}_L \approx r$ must exhibit massive near-out-twin clustering of scale $s \approx \ell/r$, mimicking a blow-up $H[I_s]$. For an exact blow-up $D = H[I_s]$, quotienting to $H$ strictly lowers the exponent ($r(H) = r(D)/s = s^{\alpha - 1} |H|^\alpha \ll |H|^\alpha$). Thus, **approximate twin-quotient compression** (or regularity-type clustering of out-neighborhoods in $D[L]$) is the sharpest open structural avenue for breaking $2/3$.

---

## 3. Relation Between $r(D) \ge c|L(D)|$, LQK, and AGL-M Lemma 2.1

1. **LQK $\implies r(D) \ge |L(D)|/2$ for all $D$:** By Ai–Gutin–Liu–Meng Lemma 4.1, universal LQK implies $(W_{1/2})$; setting $w = \mathbf{1}_{L(D)}$ gives $r(D) \ge |L(D)|/2$.
2. **$r(D) \ge c|L(D)|$ for all $D \implies |N^+[Q]| \ge \Omega(n / \log n)$ for all $D$:** In Spiro's iterative deletion $D_{i+1} = D_i - N_{D_i}^+[Q_i]$, $\ell_{i+1} \le (1 - c)\ell_i$ forces termination in $t \le 1 + \frac{\ln(m/c)}{\ln(1/(1-c))}$ steps, so $n \le m t \implies m \ge \Omega(n / \log n)$. However, uniform/weighted blow-ups preserve $L(D)$, so $r(D) \ge |L(D)|/2$ alone does not directly control $V(D) \setminus L(D)$ without an additional argument.
3. **AGL-M Lemma 2.1:** Reduces a QK $K$ to $R \subseteq K$ (and $P = R \cup Z \subseteq K$) preserving $N_D^+(K)$, hence $|N_D^+[P]| \le |N_D^+[K]|$. It is strictly a large-to-small transfer mechanism (proving SQK from $(W_{1/2})$) rather than a large-QK generator.

---

## 4. Numerical Probes (`probe_r_over_L.py`, `probe_L_structure.py`, `probe_deep.py`, `verify_bounds.py`)

- **Minimum of $r(D)/|L(D)|$:** Across random digraphs ($n = 3..13$), adversarial local search ($n = 7..11$), circulants ($n = 15..19$), lexicographic products ($T_3[T_5], C_4[T_3], C_5[T_3], T_3[C_4]$), and 3-layer $B \to A \to S \to B$ graphs, $r(D)/|L(D)| > 1/2$ held universally. Regular tournaments $T_{2m+1}$ uniquely attained the minimum $(m+1)/(2m+1)$ (e.g., $T_{19}$: $10/19 = 0.5263$).
- **$Q \in \mathcal{Q}(D)$ vs $D[L(D)]$:** In 1,150 of 1,811 random digraphs ($n = 4..9$) with $L(D) \ne V(D)$, at least one $Q \in \mathcal{Q}(D)$ was **not** a quasi-kernel of $D[L(D)]$, confirming that 2-step reachability in $D$ genuinely routes through ineligible vertices.
- **Exhaustion bound tightness:** On 1,050 random digraphs ($n = 3..9$), Theorem 1 passed 100% of assertions, with $\max (\ell - r)_+^3 / (6 r^2 a_L(D)) = 0.013889$.
