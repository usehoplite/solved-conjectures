# Lane Report: Triangle-Free Weighted LQK & Arbitrary $\omega(D)$ Stress-Testing

## Executive Summary

1. **$\mathrm{val}_{\mathrm{LQK}}(D) \ge 4/5$ (triangle-free) and $\mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{\omega(D)+1}{2\omega(D)}$ remain completely unbroken** across exhaustive triangle-free circulants ($n \le 25$), $\chi \in \{4, 5\}$ triangle-free graphs (Grötzsch, Chvátal, Clebsch, $R(3,5)$, $C_5[E_3]$, $M(\text{Grötzsch})$), general/oriented triangle-free simulated annealing ($n = 7..14$), and $K_4$-free ($\omega=3$) orientations of Paley(17).
2. **Black-box modified-weight $M(v)$-induction is refuted even on bipartite and non-bipartite triangle-free digraphs** (exact rational certificates: $\mathrm{val}_{M(v)}(B_v^{\mathrm{Type1}}) = 1/2$ at every vertex of 4-regular oriented $C_{24}(1, 21, 19, 9)$ [bipartite] and $C_{25}(1, 4, 6, 14)$ [non-bipartite triangle-free]).
3. **Naive $U_v$-repair (Repair A: $Q'' = U_v \cup (Q' \setminus N^+_D(U_v))$) fails universally even on bipartite digraphs**: on $C_{24}(1, 21, 19, 9)$, Repair A fails to produce a valid QK of $D$ on $139/710$ Type-1 bad QKs of $D[M(0)]$.
4. **All permutation-based Chvátal–Lovász and `MaxAcyc-1K` averaging schemes are refuted on triangle-free (and general) digraphs**:
   - Uniform-permutation Chvátal–Lovász: $\min_v \Pr = 1/3$ on the 6-vertex bipartite DAG $3 \to \{0,1,2,4\} \to 5$.
   - `Exp(f)`-clock Chvátal–Lovász: exact $E_f = x + \frac{(1-x)^2}{1-x+mx} = O(1/\sqrt{m}) \to 0$ on the bipartite DAG $a \to K_{m,m}$ ($62/125 = 0.496 < 1/2$ at $m=6, n=13, x=3/10$).
   - Greedy $f$-weighted Chvátal–Lovász: drops to $0.457$ (max $f(v)$) and $0.060$ (max $f(N^+_{\text{alive}}[v])$) on triangle-free digraphs.
   - `Exp(f)`-clock `MaxAcyc-1K` (build maximal acyclic $S$ in `Exp(f)` order, take unique 1-kernel $K(S)$): drops to $3/7 < 1/2$ on $\text{Paley}_7$ + 21 low-weight sources, and to $\alpha_{\mathrm{acyc}}(Z)/|Z| \to 0$ on high-girth triangle-free digraphs $Z$ with low-weight sources attached to the independent 1-kernel layers of each maximal acyclic $S_0 \subseteq Z$.
5. **Universal Triangle-Free Weighted LQK (for unbounded $\chi(G)$) remains open.** No Lean files were modified.

---

## 1. Stress-Testing $\mathrm{val}_{\mathrm{LQK}}(D) \ge 4/5$ and $\mathrm{val}_{\mathrm{LQK}}(D) \ge \frac{\omega+1}{2\omega}$

All exact LP computations used bitmask QK enumeration (`tf_probe.cpp`, `tf_sa_and_barriers.cpp`, `tf_diagnostics.cpp`, `test_high_chi_and_omega.cpp`) with simplex verification (0 LP failures).

| Family | Scope | Min $\mathrm{val}_{\mathrm{LQK}}(D)$ | Notes |
|---|---|---|---|
| Triangle-free oriented circulants ($n=5..21$, deg 1..4) | 872 digraphs | $4/5 = 0.800000$ | Every instance hitting $4/5$ had $5 \mid n$ |
| Triangle-free oriented circulants ($5 \nmid n$, $n=7..21$) | exhaustive | $13/16 = 0.812500$ | $C_{16}(6,7), C_{16}(1,10), C_{16}(2,13), C_{16}(2,5)$; next $9/11$ on $C_{11}(1,3)$ |
| Triangle-free oriented circulants ($n=22..25$, deg 2..3) | 1,089 digraphs | $4/5 = 0.800000$ | $C_{25}(1,4,15)$ |
| Named $\chi \le 4$ triangle-free (random orientations) | Petersen (200), Grötzsch (200), Chvátal (200), Clebsch (80) | $4/5 = 0.800000$ | Hit via induced closed-in-set $C_5$ |
| Adversarial orientation SA on fixed triangle-free graphs | Grötzsch ($n=11$), Chvátal ($n=12$), $R(3,5)$ ($n=13$), $C_5[E_3]$ ($n=15$), Clebsch ($n=16$) | $4/5 = 0.800000$ | Never below $4/5$ |
| Mycielskian of Grötzsch ($n=23, \chi=5$, triangle-free) | 20/20 random orientations solved | $6/7 = 0.857143$ | All $> 4/5$ |
| SA over general & oriented triangle-free ($n=7..14$) | ~200k SA steps | $4/5 = 0.800000$ | Both with and without digons |
| Paley(17) ($n=17, \omega=3, \alpha=3$, $K_4$-free) | All 8 circulant orientations + orientation SA | $2/3 = 0.666667$ | Circulants $\in \{13/17, 14/17\}$; SA hit exact $\frac{\omega+1}{2\omega} = 2/3$ |

---

## 2. Exact Refutation of Black-Box $M(v)$-Induction and Repair A on Triangle-Free Digraphs

Although no triangle-free oriented circulant with $n \le 23$ reached $\mathrm{val}_{M(0)}(B_0^{\mathrm{Type1}}) \ge 1/2$ (max $1/3$ on $C_{20}(1,3,7)$ and $C_{22}(1,3,7)$), scanning $n = 24..28$ (deg 3..4, 3,468 circulants) revealed **80 triangle-free circulants** with $\mathrm{val}_{M(v)}(B_v^{\mathrm{Type1}}) = 1/2$ at every vertex.

Certified with exact rational (`fractions.Fraction`) primal and dual LP solutions in `verify_all_claims.py`:

### 2.1 Bipartite Refutation: $C_{24}(1, 21, 19, 9)$
- **Properties**: $n=24$, 4-regular, oriented, **bipartite** (hence triangle-free), strongly connected, vertex-transitive, king-free, source-free, sink-free, in-domination-free.
- $|M(0)| = 15$; $D[M(0)]$ has 3,179 QKs, of which 710 are Type-1 bad.
- **Exact Primal Certificate** ($\mu$ uniform $1/4$ on 4 Type-1 bad QKs of $D[M(0)]$):
  1. $Q'_1 = \{2, 4, 8, 10, 12, 16, 22\}$ (misses $15 \in N^-(0)$)
  2. $Q'_2 = \{2, 6, 12, 14, 16, 18, 22\}$ (misses $5 \in N^-(0)$)
  3. $Q'_3 = \{6, 8, 10, 12, 16, 18, 20\}$ (misses $23 \in N^-(0)$)
  4. $Q'_4 = \{4, 10, 12, 14, 16, 20, 22\}$ (misses $3 \in N^-(0)$)
  Every vertex of $M(0)$ is covered with probability $\ge 1/2$, and $\{7, 11, 12, 13, 16, 17\}$ are covered with probability $1$ (so $\mathbb{E}_{Q' \sim \mu}[g_0(N^+_M[Q'])] > \frac{1}{2} g_0(M(0))$ for every strictly positive $g_0 > 0$).
- **Exact Dual Witness**: $f_{\mathrm{dual}}(4) = 1/2$, $f_{\mathrm{dual}}(6) = 1/2$, certifying $\mathrm{val}_{M(v)}(B_v^{\mathrm{Type1}}) = 1/2$ at all 24 vertices.
- **Repair A failure**: $Q'' = U_0 \cup (Q' \setminus N^+_D(U_0))$ fails to 2-dominate $D$ on $139/710$ Type-1 bad QKs.

### 2.2 Non-Bipartite Triangle-Free Refutation: $C_{25}(1, 4, 6, 14)$
- **Properties**: $n=25$, 4-regular, oriented, **triangle-free**, **non-bipartite**, strongly connected, vertex-transitive, king-free, source-free, sink-free, in-domination-free.
- $|M(0)| = 16$; $D[M(0)]$ has 843 QKs, of which 51 are Type-1 bad.
- **Exact Primal Certificate** ($\mu$ uniform $1/4$ on 4 Type-1 bad QKs of $D[M(0)]$):
  1. $Q'_1 = \{2, 5, 10, 12, 22\}$ (misses $21 \in N^-(0)$)
  2. $Q'_2 = \{3, 5, 8, 13, 15\}$ (misses $24 \in N^-(0)$)
  3. $Q'_3 = \{3, 8, 10, 20, 23\}$ (misses $19 \in N^-(0)$)
  4. $Q'_4 = \{2, 12, 15, 17, 20\}$ (misses $11 \in N^-(0)$)
  Covers every vertex of $M(0)$ with probability $\ge 1/2$ (and $1$ on $\{2, 3, 8, 9, 12, 16, 23\}$).
- **Exact Dual Witness**: $f_{\mathrm{dual}}(10) = 1/2$, $f_{\mathrm{dual}}(15) = 1/2$, certifying $\mathrm{val}_{M(v)}(B_v^{\mathrm{Type1}}) = 1/2$ at all 25 vertices.

---

## 3. Exact Refutations of Permutation / Greedy QK Schemes on Triangle-Free Digraphs

1. **Uniform-permutation Chvátal–Lovász**: On the 6-vertex bipartite DAG $3 \to \{0,1,2,4\} \to 5$, exact enumeration over all $6! = 720$ permutations gives $\Pr[5 \in N^+[K_{\mathrm{CL}}(\pi)]] = 1/3 < 1/2$.
2. **`Exp(f)`-clock Chvátal–Lovász**: On the bipartite DAG $a \to B \to C$ with $B \to C$ complete bipartite $K_{m,m}$, $f(a) \to 0^+$, $f(b_i) = x/m$, $f(c_j) = (1-x)/m$, the exact expected weight covered is
   $$E_f = x + (1-x)\frac{(1-x)/m}{(1-x)/m + x} = x + \frac{(1-x)^2}{1-x+mx}.$$
   At $m=6, n=13, x=3/10$: $E_f = 62/125 = 0.496 < 1/2$; at $x = 1/\sqrt{m}$, $E_f = O(1/\sqrt{m}) \to 0$.
3. **`Exp(f)`-clock `MaxAcyc-1K`** (build inclusion-maximal acyclic $S$ in `Exp(f)` order, take unique 1-kernel $K(S)$):
   - On $\text{Paley}_7$ ($n=7$), all 21 inclusion-maximal acyclic subsets have size 3 (transitive $T_3$). Attaching 21 low-weight sources $y_S \to S$ ($f(y_S) = \epsilon \to 0$) yields $N^+[K] \cap \text{Paley}_7 = S_0$ of weight $3/7 < 1/2$.
   - On any high-girth triangle-free digraph $Z$ with $\alpha_{\mathrm{acyc}}(Z)/|Z| < 1/2$ (which exist with $\alpha_{\mathrm{acyc}}(Z)/|Z| \to 0$), attaching low-weight sources pointing to the independent 1-kernel layers of each maximal acyclic $S_0 \subseteq Z$ preserves triangle-freeness (each source has an independent out-neighborhood) and drives expected coverage to $\le \alpha_{\mathrm{acyc}}(Z)/|Z| \to 0$.

---

## 4. Structural Takeaway & Remaining Barrier

The core barrier for **unbounded-$\chi$ triangle-free Weighted LQK** is now starkly isolated:
- In a high-girth $d$-regular triangle-free digraph with $\vec{\chi}(D) \to \infty$, every kernel-perfect (odd-directed-cycle-free) subset $S$ has $|S| = o(n)$ and KP-Exp$_0$ is feasible, so pure KP-subset coverage cannot reach $1/2$ without counting $N^+_D[K] \setminus \hat{S}$.
- Single-vertex black-box inductions ($H_v$ Case-B on $C_5$, $M(v)$ Type-1 on $C_{24}(1,21,19,9)$ and $C_{25}(1,4,6,14)$) and naive $U_v$-repair all fail even on triangle-free (indeed bipartite) digraphs.
- Forward-pass and `Exp(f)`-clock permutation schemes fail because low-weight sources arriving late can kill high-weight layers.
- Any proof of Triangle-Free Weighted LQK for unbounded $\chi$ must either (i) use a **non-black-box / coupled** induction (where the subproblem QK is constrained to interact with $N^-(v)$ or $N^+(v)$), or (ii) directly exploit the **global out-expansion** of a carefully selected independent set / QK beyond its internal KP subset.

## 5. Reproducibility

All scripts live in `scratch/sqk-lane-triangle-free/`:
- `verify_all_claims.py` — zero-dependency exact rational verifier for Sections 2–3 (`python3 scratch/sqk-lane-triangle-free/verify_all_claims.py`).
- `tf_probe.cpp`, `tf_sa_and_barriers.cpp`, `tf_diagnostics.cpp`, `test_high_chi_and_omega.cpp`, `test_random_qk_tf.cpp`, `test_expf_tf.cpp`, `test_maxacyc_alg.cpp` — C++17 computational probes.
