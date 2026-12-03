# Quadratic LQK: Generalizations, Off-Coloring Constructions, and Quadratic Handshaking

All scripts and exact verifiers live in `scratch/sqk-lane-qlqk-general/` (no Lean files edited).

## 1. Proved Theorems

### Theorem 1 (Modular Multipartite-Break Quadratic LQK)
Let $D = (V, A)$ be a finite loopless digraph with $V = S \sqcup T$ where:
- $D[S]$ has no directed cycle of length $\ge 3$ (2-cycles allowed), and
- $D[T]$ is complete $k$-partite with parts $I_1, \dots, I_k$ such that each part $I_a$ is a module (homogeneous independent set) in $D$.

Then for every $f \in \Delta(V)$, $\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$.

**Proof.** Within any part $I_a$ of size $\ge 2$, any two vertices $u, v \in I_a$ are nonadjacent twins ($N^-_D(u) = N^-_D(v)$ and $N^+_D(u) = N^+_D(v)$). Applying Nonadjacent-Domination Weight Transfer (Lane 17 Reduction B) repeatedly merges each $I_a$ into a single representative vertex $v_a$ of weight $f(I_a)$, strictly strengthening the $L^2$ target by $+\sum_{a=1}^k \sum_{u < v \in I_a} f(u)f(v) \ge 0$. The reduced digraph has $D'[S] = D[S]$ (no cycle $\ge 3$) and $D'[T']$ semicomplete, so Lane 17's Generalized Break Digraph Quadratic LQK applies directly; lifting $Q'$ back preserves QK-validity and coverage. $\square$

### Theorem 2 ($\mathrm{Exp}(f)$-Clock / Random Greedy MIS Quadratic Handshaking)
For **every** finite loopless digraph $D = (V, A)$ and **every** $f \in \Delta(V)$, let $I \in \mathcal{I}(D)$ be the $f$-weighted random greedy maximal independent set (equivalently, draw independent clocks $T_v \sim \mathrm{Exp}(f(v))$ and greedily include $v$ if no neighbor in $N^+_D(v) \cup N^-_D(v)$ arrived earlier). Then:
$$\mathbb{E}\big[f(N^+_D[I])\big] \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2 + \frac{1}{2}\sum_{\{u,w\}: u \leftrightarrow w} f(u)f(w) + \frac{1}{2}\sum_{v:\, f(M(v)) > 0} f(v)\frac{\|f|_{M(v)}\|_2^2}{f(M(v))} \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2.$$
In particular, $\max_{I \in \mathcal{I}(D)} f(N^+_D[I]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2$ holds unconditionally for every finite loopless digraph.

**Proof.** Induct on $|V|$. The first vertex $v_1 = v$ is chosen with probability $f(v)$, and by memorylessness of exponential clocks the remaining set $I_v \subseteq M(v) = V \setminus (N^+_D[v] \cup N^-_D(v))$ has the same law on $D[M(v)]$ with $f_v(u) = f(u)/f(M(v))$. Since $N^+_D[v]$ and $N^+_{M(v)}[I_v]$ are disjoint, the induction hypothesis gives
$$\mathbb{E}[f(N^+_D[I]) \mid v_1 = v] \ge f(N^+_D[v]) + \frac{1}{2} f(M(v)) + \frac{\|f|_{M(v)}\|_2^2}{2 f(M(v))}.$$
Averaging over $v \sim f$ and using $2\sum_v f(v) f(N^+_D(v)) + \sum_v f(v) f(M(v)) = (1 - \|f\|_2^2) + \sum_{u \leftrightarrow w} f(u)f(w)$ yields the stated inequality. $\square$

### Lemma 3 (In-Domination-Free KP-Break Lifting & Universal $H_I$-Lifting)
1. **KP-Break Lifting:** If $D$ is in-domination-free with $V = S \sqcup T$, $D[S]$ **arbitrary kernel-perfect**, and $D[T]$ semicomplete, then for every $v \in T$ and every 1-kernel $A_v$ of $D[M(v)] \subseteq S$, $Q_v = \{v\} \cup A_v$ is automatically a quasi-kernel of $D$ (if $x \notin N^{++}_D[Q_v]$ then $x \to v$ and $N^-_D(x) \subseteq N^-_D(v)$, contradiction). Averaging over $v \in T$ reduces KP-Break Quadratic LQK to finding a distribution $p$ on QKs of total mass $a = f(S)$ with $\sum p(Q) f(N^+_D[Q]) \ge \frac{a^2 + \|f|_S\|_2^2}{2} + \sum_{s \in S} f(s) f(N^+_{\mathrm{asym}}(s) \cap T)$.
2. **Universal $H_I$-Lifting:** For any digraph $D$, any $I \in \mathcal{I}(D)$, and any $Q_H \in \mathcal{Q}(D[V \setminus N^+_D[I]])$, the set $L(I, Q_H) = (I \setminus N^+_D(Q_H)) \cup Q_H$ is always a valid quasi-kernel of $D$.

---

## 2. Exact Rational Refutations

1. **1-step $\mathcal{F}_1(D)$ fails Quadratic LQK on an 8-vertex tournament $T_8$:**
   - $T_8$ has all 8 vertices as kings ($|\mathcal{Q}(T_8)| = 8$), but $|\mathcal{F}_1(T_8)| = 7$ (king `0` is not a king of $N^-(v)$ for any $v$).
   - With $f = (3,0,1,0,2,0,1,3)/10$ ($\|f\|_2^2 = 6/25$, $\mathrm{RHS} = 31/50$), $\max_{q \in \mathcal{F}_1(T_8)} f(N^+[q]) = 3/5 < 31/50$ ($\Phi = -1/50$, $\Psi = -1/38$), while missing king `0` achieves $7/10 > 31/50$. A strictly positive perturbation $f > 0$ also fails.
2. **Lex-max $I^*$ repair ($H_{I^*}$-lifting & $V \setminus N^{++}[I^*]$-repair) fails both Quadratic LQK and Weighted LQK ($< 1/2$):**
   - On the 6-vertex, 8-arc oriented digraph $\{(0,5),(1,2),(2,3),(2,5),(3,0),(3,4),(4,5),(5,3)\}$ with $f = (0,0,0,3/5,0,2/5)$ (or strictly positive $f = (1,1,1,57,1,39)/100$), the unique lex-max independent set $I^* = \{0,2,4\}$ covers $1$ ($99/100$), misses source `1`, and its unique $H_{I^*}$-lift $\{0,1,4\}$ covers only $2/5$ ($43/100$) $< 1/2 < 19/25$ ($7387/10000$), while full $\mathcal{Q}(D)$ achieves $1$ ($49/50$) via $\{1,5\}$.
3. **Single-pivot weight-guided $H_v$-lifting fails both Quadratic LQK and Weighted LQK:**
   - Across 3,000 random $(D,f)$ checks ($n=7,8$), picking a single pivot by `max_out`, `max_f`, or `max_diff` and taking the exact best $Q_v \in \mathcal{Q}(D[H_{v^*}])$ failed Quadratic LQK in 460, 23, and 367 cases (and failed $< 1/2$ in 257, 5, and 212 cases), respectively.
4. **Hard-core measure $\mu_\lambda(I) \propto \lambda^{|I|} \prod_{v \in I} f(v)$ on $\mathcal{I}(D)$ fails Quadratic LQK for all $\lambda > 0$:**
   - On the 4-vertex out-star $0 \to \{1,2,3\}$ with $f = (1/2, 1/6, 1/6, 1/6)$ ($\mathrm{RHS} = 2/3$), $\mathbb{E}_{\mu_1} = 53/94 < 2/3$, $\mathbb{E}_{\mu_{10}} = 59/124 < 1/2$, and $\lim_{\lambda \to 0^+} \mathbb{E}_{\mu_\lambda} = 7/12 < 2/3$ (whereas $\mathrm{Exp}(f)$-clock greedy MIS achieves $3/4 > 2/3$).
5. **Kernel-Only Special QKs ($Q \subseteq S$ restricted to 1-kernels of $D[S]$) fail on $n=5$ in-domination-free break digraph:**
   - $S = \{0 \to 1\}$, $T = C_3$ ($2 \to 3 \to 4 \to 2$), $T \to 0$, $1 \to T$, $f = (0, 1/2, 1/6, 1/6, 1/6)$: Kernel-Only Special QKs achieve $\le 1/2 < 2/3 = \mathrm{RHS}$, while non-kernel $Q = \{1\} \subseteq S$ achieves $1$.
6. **Naive Special QKs fail on general Multipartite-Break ($D[S]$ acyclic, $D[T]$ complete 3-partite):**
   - `88/300` random instances had negative $\Psi_{\mathrm{spec}}$ due to partial asymmetric arcs $w \to v_0 \in I_a$ with $w$ nonadjacent to $v_1 \in I_a$, while full $\mathcal{Q}(D)$ had `0/300` violations (`min Psi = 0.000609`).

---

## 3. Surviving Open Candidates & Stress-Test Summary

| Structural Class / QK Family | Tested Regime | Violations | Min $\Psi$ | Status |
|---|---|---:|---:|---|
| **KP-Break Special QKs** ($D[S]$ bipartite KP, $D[T]$ semicomplete, in-dom-free) | 181 bipartite SA ($n_S=6, n_T \le 4$) + 188 $C_4/C_6$ | **0** | `0.000978` | Open (2 lifting gaps when $D[S]$ has no reversible sink) |
| **$S$-Homogeneous Multipartite-Break Special QKs** | 400 random ($n_S=3, T=K_{2,2,2}$) | **0** | `0.005995` | Open (Subcase 3c needs set-in-domination) |
| **1-step $M(v)$-lifting $\mathcal{F}_1^M(D)$** ($\{\{v\} \cup Q_v : Q_v \in \mathcal{Q}(D[M(v)])\} \cap \mathcal{Q}(D)$) | 300 random + 40 SA ($n=6..9$), $C_9(1,4)$, $C_{11}(1,3,4,5)$, all tournaments | **0** | `0.000000` | **Strongest surviving 1-step family** (equals $\mathcal{Q}(T)$ on all tournaments; keeps all 11 optimal pairs on $C_{11}$) |
| **Off-coloring $\mathcal{Q}_{\mathrm{maxBip}}(D)$** (1-kernels of maximal bipartite subsets that are QKs) | 200 random + 20 SA on 4-colorable ($n=8,9$) | **0** | `0.001100` | **Surviving off-coloring 4-colorable candidate** |

## 4. Reproducible Verification
- `python3 scratch/sqk-lane-qlqk-general/verify_all.py` — passes all exact `Fraction` assertions (0 external deps).
- C++17 $\Psi$-SA binaries: `test_task1_task2.cpp`, `sa_kp_f1_istar.cpp`, `test_istar_and_kp.cpp`, `deep_probes.cpp`, `test_f1_and_pivots.cpp`, `probe_f1_tour_and_f1m.cpp`, `test_kp_bipartite_and_4col.cpp`, `test_true_kp_break.cpp`.
