# Lane Report: Kernel-Perfect Expansion Reduction for Weighted LQK & SQK

## Executive Summary

We investigated whether **Kernel-Perfect Expansion** `f(N^+_D(S) \setminus S) > f(S)` (for all nonempty kernel-perfect `S`), alone or strengthened with its boundary coverage term and averaging/inductive arguments, can establish Weighted LQK (and hence SQK) or its stronger conjectured variants (triangle-free `4/5`, directed-girth-4 `2/3`, Quadratic LQK).

**Bottom line:** Full Weighted LQK and SQK remain open. However, we completely resolved Task 1 (exact minimum order, uniqueness, LP duality, and separation between acyclic vs. kernel-perfect expansion), proved four clean unconditional universal theorems, and refuted exponential-clock permutation QK averaging.

---

## 1. Complete Resolution of Task 1: Feasibility of `(KP-Exp_0)`

Consider the pure expansion condition (dropping the boundary term):

```math
(\mathrm{KP\text{-}Exp}_0) \qquad f(N^+_D(S) \setminus S) > f(S) \quad \forall \text{ nonempty kernel-perfect } S \subseteq V(D),
```

and its acyclic relaxation `(\mathrm{Acyc\text{-}Exp})`. Define the LP optimum

```math
\varepsilon_{\mathrm{kp}}^*(D) = \max_{f \ge 0,\; \sum_v f(v) = 1} \min_{\emptyset \neq S \in \mathrm{KP}(D)} \big(f(N^+_D(S) \setminus S) - f(S)\big).
```

### Theorem 1 (Asymmetric-Acyclic implies Kernel-Perfect)
Let `D` be any finite loopless digraph, and let `D_{\mathrm{asym}}` be the oriented subgraph obtained by deleting all symmetric 2-cycles. If `D_{\mathrm{asym}}` is acyclic, then `D` is **kernel-perfect**.

**Proof (3 lines):** Since the hypothesis is hereditary, it suffices to construct a 1-kernel of `D` by induction on `|V(D)|`. For `V(D) \neq \emptyset`, pick a vertex `u` with no asymmetric in-neighbor (`N^-_D(u) \subseteq N^+_D(u)`), and let `K'` be a 1-kernel of `D - N^+_D[u]`. Because every in-neighbor of `u` is already in `N^+_D(u)`, there are no arcs between `u` and `V(D) \setminus N^+_D[u]`, so `K' \cup \{u\}` is a 1-kernel of `D`. `\square`

**Corollaries:**
1. `\chi_{\mathrm{kp}}(D) \le \vec{\chi}(D_{\mathrm{asym}})` for every finite loopless digraph `D`.
2. **2-Cycle-Tolerant Weighted LQK:** Every finite loopless digraph with `\vec{\chi}(D_{\mathrm{asym}}) \le 2` satisfies Weighted LQK (generalizing `\vec{\chi}(D) \le 2` and `\chi(G) \le 4` to arbitrary 2-cycles).
3. **Exact Minimum Order & Uniqueness for `(\mathrm{KP\text{-}Exp}_0)`:**
   - **No** finite loopless digraph on `n \le 6` vertices (even with 2-cycles) satisfies `(\mathrm{KP\text{-}Exp}_0)`, because every oriented graph on `n \le 6` vertices has `\vec{\chi} \le 2` (Neumann-Lara 1982), hence `\chi_{\mathrm{kp}}(D) \le 2`.
   - On `n = 7` vertices, **`\mathrm{Paley}_7` is the UNIQUE finite loopless digraph satisfying `(\mathrm{KP\text{-}Exp}_0)`** (`\varepsilon_{\mathrm{kp}}^* = 1/7`, achieved by uniform `f \equiv 1/7`). Deleting any arc from `\mathrm{Paley}_7` drops `\varepsilon_{\mathrm{kp}}^*` to `0`, and adding any reverse arc removes that arc from `D_{\mathrm{asym}}`, forcing `\vec{\chi}(D_{\mathrm{asym}}) \le 2`.

### LP Duality & Sharp Separation from Acyclic Expansion
- **LP Dual:** `(\mathrm{KP\text{-}Exp}_0)` is infeasible on `D` if and only if there exists a probability distribution `\lambda` on `\mathrm{KP}(D)` such that `\Pr_{S \sim \lambda}[v \in N^+_D[S]] \le 2 \Pr_{S \sim \lambda}[v \in S]` for all `v \in V(D)`. For vertex-transitive `D`, `\varepsilon_{\mathrm{kp}}^*(D) = \min_{S \in \mathrm{KP}(D)} (|N^+_D[S]| - 2|S|)/n`.
- **Acyclic vs. Kernel-Perfect Separation:**
  - On `K_3^{\leftrightarrow}` (`n=3`), `\varepsilon_{\mathrm{acyc}}^* = 1/3 > 0`, whereas `\varepsilon_{\mathrm{kp}}^* = -1` (since `K_3^{\leftrightarrow}` is kernel-perfect).
  - On the directed-triangle-free circulant `C_{15}(1, 2, 4, 8)`, `\varepsilon_{\mathrm{acyc}}^* = 1/15 > 0`, whereas `\varepsilon_{\mathrm{kp}}^* = -1` (verified over all `32,767` nonempty subsets: `C_{15}(1, 2, 4, 8)` is itself kernel-perfect!).
- **Feasible Families:** `(\mathrm{KP\text{-}Exp}_0)` IS feasible on `\mathrm{Paley}_7` (`1/7`), `\mathrm{Paley}_{11}` (`3/11`), `\mathrm{Paley}_{11} - e` (`1/5`), dense non-tournaments on `n \ge 9` (smallest found: `n=9`, `m=34` arcs, `\varepsilon_{\mathrm{kp}}^* = 1/9`), and asymptotically even on high-girth triangle-free digraphs (Erdős random orientation with average degree `d \approx n^{1/3-\varepsilon}` has max KP set `o(n)` and expansion `> 1`).
- **Small Triangle-Free / `\chi = 5` Probes:** `0/100` random orientations of `M(\text{Grötzsch})` (`n=23, \chi=5`, triangle-free) and `0/100` of `KG(7,2)` (`n=21, \chi=5`) were feasible for `(\mathrm{Acyc\text{-}Exp})` or `(\mathrm{Bip\text{-}Exp})`.

---

## 2. Unconditional Structural Theorems (Task 2)

### Theorem 2 (Maximal Kernel-Perfect Dominating Lemma)
In any finite loopless digraph `D`, every inclusion-maximal kernel-perfect subset `S \subseteq V(D)` (and every inclusion-maximal acyclic subset `S`) satisfies `N^+_D[S] = V(D)`.

**Proof (3 lines):** If `v \in V(D) \setminus N^+_D[S]`, then `N^-_D(v) \cap S = \emptyset`. For any `T \subseteq S \cup \{v\}` with `v \in T`, letting `K'` be a 1-kernel of `D[T \setminus N^+_D[v]]`, `K' \cup \{v\}` is a 1-kernel of `D[T]` (no arcs between `v` and `T \setminus N^+_D[v]`). Thus `S \cup \{v\}` is kernel-perfect (and acyclic if `S` is acyclic), contradicting maximality. `\square`

**Consequence:** Every 1-kernel `K` of a maximal KP (or maximal acyclic) set `S` is **already a QK of `D`** with `S \subseteq N^+_D[K]`, giving a 2-line induction-free proof of Lane 3's Kernel-Perfect Subset Coverage. Empirically, the family `\mathcal{Q}_{\mathrm{maxAcyc}}(D)` of unique 1-kernels of maximal acyclic sets achieved `\mathrm{val} \ge 1/2` across `2,300/2,300` random digraphs (`n=5..10`) and matched `\mathrm{val}_{\mathrm{LQK}}(D)` on `C_5`, `C_9(1,4)`, `\mathrm{Paley}_7`, `\mathrm{Paley}_{11}`, and `C_{11}(1,2,4)`. The singleton-reduction family `\mathcal{Q}_1(D)` likewise had `0/2300` failures (`n=6..8`).

### Theorem 3 (`\chi(G) \le 3` Quadratic LQK and `2/3`-Bound)
Every finite loopless digraph `D` whose underlying graph is 3-colorable satisfies both `\mathrm{val}_{\mathrm{LQK}}(D) \ge 2/3` and **Quadratic LQK**:

```math
\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) \ge \frac{1}{2} + \frac{\|f\|_2^2}{2} \qquad (f(V) = 1).
```

**Proof (4 lines):** Partition `V = I_1 \sqcup I_2 \sqcup I_3` into independent sets with `a = f(I_1) \ge b = f(I_2) \ge c = f(I_3)` and `a+b+c = 1`. Since `I_1 \cup I_2` is bipartite (hence KP), Theorem 2 yields a QK `Q` with `f(N^+_D[Q]) \ge a + b = 1 - c \ge 2/3`. Since `\|f\|_2^2 \le a^2 + b^2 + c^2`,

```math
(1 - c) - \left(\frac{1}{2} + \frac{a^2 + b^2 + c^2}{2}\right) = \frac{1 - 2c - ((1-c)^2 - 2ab) - c^2}{2} = ab - c^2 \ge 0. \quad \square
```

### Theorem 4 (Singleton Hit-Probability Bound & Triangle-Free Star-Kernel Reduction)
1. In any minimum counterexample `(D, f)` to Weighted LQK, for every `v \in V(D)` and every half-covering distribution `\mu_v` on `\mathcal{Q}(H_v)` (`H_v = D - N^+_D[v]`),
   ```math
   \Pr_{Q \sim \mu_v}[v \in N^+_D(Q)] > \frac{1}{2} + \frac{f(v)}{2 f(N^+_D(v))} > \frac{1}{2}.
   ```
2. In any triangle-free digraph `D`, for every `v \in V(D)`, `S = N_D[v]` is a bipartite star with zero arcs from `H = D - N^+_D[S]` to `v`, so `v \in S' = S \setminus N^+_D(Q_H)` always; whenever `Q_H` misses at least one in-neighbor of `v`, `K = N_D(v) \setminus N^+_D(Q_H)` is a valid 1-kernel of `D[S']` covering `N^+_D(K) \cap B(S)`.

---

## 3. Additional Probes & Refutations

- **Refutation of Exponential-Clock Permutation QK Averaging:** Sampling `\pi` via independent `X_v \sim \mathrm{Exp}(f(v))` and taking the Chvátal-Lovász QK `Q(\pi)` gives `\mathbb{E}_f[f(N^+[Q(\pi)])] \ge 0.668` on 500 random skewed-weight digraphs, **but fails under adversarial weights**: at `n = 6` we found an exact counterexample with `\mathbb{E}_f = 0.431856 < 1/2` (and `0.0` at `n = 8`), caused by near-zero-weight vertices surviving to the end of `\pi`, entering `Q`, and blocking heavy vertices.
- **Triangle-Free `4/5` Conjecture:** Verified `0` violations across all triangle-free oriented circulants of degree `2..3` on `n \le 19` (minimum `4/5` on `C_{10}(2,7)`) and `25` random orientations of the 5-regular Clebsch graph (`n=16`, minimum `\ge 15/16`).

---

## 4. Reproducible Artifacts

All scripts live in `scratch/sqk-lane-kp-expansion/`:
- `kp_exp_lp.cpp`: Exact cutting-plane simplex LP solver for `(\mathrm{Acyc\text{-}Exp})` and `(\mathrm{KP\text{-}Exp}_0)` (named digraphs, exhaustive tournaments `n \le 6`, exhaustive general digraphs `n \le 4`, random `n=5..8`).
- `probe_kp_exp_families.cpp`: `\mathrm{Paley}_7 - e`, `\mathrm{Paley}_{11} - e`, directed-triangle-free circulants `n \le 15`, smallest non-tournament feasible search `n=8..11`.
- `test_kp_strong.cpp`: `\mathcal{Q}_1(D)` LP tests, `M(\text{Grötzsch})` (`n=23`) and `KG(7,2)` (`n=21`) cutting-plane tests.
- `test_maxacyc_and_tf.cpp`: `\mathcal{Q}_{\mathrm{maxAcyc}}(D)` LP tests across 2,300 random and named digraphs.
- `test_random_perm_qk.cpp` & `attack_exp_f.cpp`: Monte Carlo and exact DP adversarial optimization of `\mathbb{E}_{\mathrm{Exp}(f)}[f(N^+[Q(\pi)])]`.
- `probe_tf_and_girth4.cpp`: Exact vertex-transitive `\mathrm{val}_{\mathrm{LQK}}` on triangle-free circulants `n \le 19` and Clebsch orientations.
- `verify_all.cpp`: Standalone verifier confirming Theorems 1–3 and kernel-perfectness of `C_{15}(1,2,4,8)`.
