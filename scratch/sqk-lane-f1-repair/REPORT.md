# Lane Report: Conjecture $\mathcal{F}_1$, $M(v)$-Repair, and Modified-Weight $H_v$-Induction

## Executive Summary

1. **Conjecture $\mathcal{F}_1$ ($\mathrm{val}(\mathcal{F}_1(D)) \ge 1/2$) remains empirically unbroken** across exhaustive circulants $n = 5..14$ (16,368 digraphs), sampled circulants $n = 15..18$ (1,200 digraphs), non-cyclic Cayley digraphs $\mathbb{Z}_a \times \mathbb{Z}_b$ (3,673 digraphs), and $>10^6$ C simulated annealing steps on $n = 7..14$ (including king-free, $C_3$-blocker-seeded, and minimum-vertex-coverage-fraction searches). Zero instances of $\mathcal{F}_1(D) = \emptyset$ or $\mathrm{val}(\mathcal{F}_1(D)) < 1/2$ were found. The Chvátal–Lovász family $\mathcal{F}_{\mathrm{CL}}(D)$ also had zero failures.
2. **Exact Refutation of Black-Box Modified-Weight $H_v$-Induction (Task 2a–b):** We proved by LP duality that black-box induction on $H_v = D - N_D^+[v]$ with arbitrary modified nonnegative weights $g_v$ (single-vertex or averaged over $v$) succeeds on $(D, f)$ iff $\min_{v \in V(D)} \mathrm{val}_{H_v}(\mathcal{B}_v(D, f)) < 1/2$, where $\mathcal{B}_v(D, f) = \{Q \in \mathcal{Q}(H_v) : f(N_D^+[\Phi_v(Q)]) < f(V)/2\}$. **This fails unconditionally even for unweighted ($f \equiv 1$), strongly connected, vertex-transitive, in-domination-free, sink-free oriented graphs.** On $D = C_{11}(\{1, 3, 4, 5\})$ with $f \equiv 1$, at every vertex $v$ the two singleton Case-B QKs $\{v+6\}, \{v+8\} \in \mathcal{B}_v$ cover only $5 < 11/2$ vertices of $D$ yet union to all of $H_v$, certifying $\mathrm{val}_{H_v}(\mathcal{B}_v) = 1/2$.
3. **Positive Lemmas & Sharp Asymmetry with $M(v)$-Induction:**
   - We proved the **CL-Transfer Lemma** (local in-domination $N_{H_v}^-[x_y] \subseteq N_D^-(y)$ lets weight $f(y)$ transfer onto $x_y \in H_v$ while preserving Case A) and the **CL-Averaging Dual Bound** (immediately proving WLQK whenever $D$ has a sink component with $\Delta^- \le 1$, e.g. any sink-cycle $C_k$).
   - For **$M(v)$-averaging repair**, we identified the exact local obstruction: in the 7-vertex $C_3$-blocker on vertex $0$, vertex $0$ lies in **0** quasi-kernels of $D$, so no repair keeping $0$ can succeed, while dropping $0$ for $R \in \mathcal{Q}(D[U_0])$ can lose heavy out-neighbors $N_D^+(0)$.
   - **Crucially**, black-box modified-weight **$M(v)$-induction** ($\min_{v \in V(D)} \mathrm{val}_{M(v)}(\mathcal{B}_v^{M(v)}(D, f)) < 1/2$) had **zero barriers** (in fact $\min_v = 0$ on every single tested instance: all 8,176 circulants $n = 7..13$, 352 king-free source-free digraphs with LP-optimal $f^*$, and 2,000 random weighted digraphs), because deleting $N_D^-(v)$ eliminates the Case-B singleton obstruction that broke $H_v$-induction.

---

## 1. Stress-Testing Conjecture $\mathcal{F}_1$ and $\mathcal{F}_{\mathrm{CL}}$

Recall:

```math
\mathcal{F}_1(D) = \big\{ \{v\} \cup Q' \in \mathcal{Q}(D) : v \in V(D),\; Q' \in \mathcal{Q}(D[M(v)]) \big\},
```

```math
\mathcal{F}_{\mathrm{CL}}(D) = \bigcup_{v \in V(D)} \big\{ \Phi_v(Q) : Q \in \mathcal{Q}(D - N_D^+[v]) \big\},
\quad \Phi_v(Q) = \begin{cases} \{v\} \cup Q & Q \cap N_D^-(v) = \emptyset, \\ Q & Q \cap N_D^-(v) \neq \emptyset. \end{cases}
```

Note that $\mathcal{F}_1(D)$ and $\mathcal{F}_{\mathrm{CL}}(D)$ are incomparable subsets of $\mathcal{Q}(D)$. Computational tests (`test_f1_circulants.py`, `search_f1.c`, `search_f1_deep.c`, `search_f1_kingfree.c`, `search_f1_frac.c`, `test_fcl_and_cayley.c`, `test_exact_lp.py`, `test_f1_blowups.py`):

| Test Suite | Scope | Empty $\mathcal{F}_1$ | $\mathrm{val}(\mathcal{F}_1) \lt 1/2$ | Notes |
| --- | --- | --- | --- | --- |
| All circulants $C_n(S)$ | $n = 5..14$ (16,368 graphs) | 0 | 0 | Exhaustive (oriented & 2-cycles) |
| Sampled circulants $C_n(S)$ | $n = 15..18$ (1,200 graphs) | 0 | 0 | $\min \mathrm{val} = 8/15$ |
| Cayley $\mathbb{Z}_a \times \mathbb{Z}_b$ | $\mathbb{Z}_3\times\mathbb{Z}_3$ (all 255), $\mathbb{Z}_4\times\mathbb{Z}_3$ (1,938), $\mathbb{Z}_3\times\mathbb{Z}_5$ (984), $\mathbb{Z}_6\times\mathbb{Z}_3$ (496) | 0 | 0 | $\min \mathrm{val} = 8/15$ |
| C SA (general & king-free) | $n = 7..14$, min $\mathrm{val}(\mathcal{F}_1)$, min `ext_verts`, min `cov(u)/\|F1\|` | 0 | 0 | Lowest king-free $\mathrm{val} = 4/7$; min `cov_cnt` never reached 0 |
| Exact LP: $\mathcal{F}_1$ vs $\mathcal{F}_{\mathrm{CL}}$ vs $\mathcal{Q}$ | $n = 7..9$ (950 random graphs) | 0 | 0 | Strict $\mathrm{val}(\mathcal{F}_1) \lt \mathrm{val}(\mathcal{Q})$ found at $n=8$ ($2/3 \lt 3/4$) and $n=9$ ($3/4 \lt 4/5$); $\mathrm{val}(\mathcal{F}_{\mathrm{CL}}) = \mathrm{val}(\mathcal{Q})$ on all 950 |
| C SA minimizing $\mathrm{val}(\mathcal{F}_{\mathrm{CL}})$ | $n = 6..12$ | 0 | 0 | Lowest $\mathrm{val}(\mathcal{F}_{\mathrm{CL}}) \approx 1/2$ |

---

## 2. Exact Refutation of Black-Box Modified-Weight $H_v$-Induction

### Theorem 2.1 (Exact LP Criterion for Black-Box $H_v$-Induction)
Fix $(D, f)$ with $f : V(D) \to \mathbb{R}_{\ge 0}$, $f(V) > 0$. For each $v \in V(D)$, let $H_v = D - N_D^+[v]$ and define the failing QK family

```math
\mathcal{B}_v(D, f) := \Big\{ Q \in \mathcal{Q}(H_v) : f\big(N_D^+[\Phi_v(Q)]\big) \lt \frac{1}{2} f(V) \Big\}.
```

There exists $v \in V(D)$ and a modified weight $g_v : V(H_v) \to \mathbb{R}_{\ge 0}$ such that every $g_v$-WLQK-good $Q \in \mathcal{Q}(H_v)$ has $f(N_D^+[\Phi_v(Q)]) \ge \frac{1}{2} f(V)$ **if and only if** $\min_{v \in V(D)} \mathrm{val}_{H_v}(\mathcal{B}_v(D, f)) \lt 1/2$.

**Proof.** By von Neumann minimax / LP duality on $H_v$, $\mathrm{val}_{H_v}(\mathcal{B}_v(D, f)) \ge 1/2$ iff there exists $\mu_v \in \Delta(\mathcal{B}_v(D, f))$ such that $\Pr_{Q \sim \mu_v}[x \in N_{H_v}^+[Q]] \ge 1/2$ for every $x \in V(H_v)$, which holds iff for every $g_v \ge 0$ on $H_v$ there is some $Q \in \mathcal{B}_v(D, f)$ with $g_v(N_{H_v}^+[Q]) \ge \frac{1}{2} g_v(V(H_v))$. $\square$

### Theorem 2.2 (Exact Counterexample on $C_{11}(\{1, 3, 4, 5\})$ with $f \equiv 1$)
Let $D = C_{11}(\{1, 3, 4, 5\})$ (11-vertex, 4-regular, strongly connected, vertex-transitive, in-domination-free, sink-free oriented graph) with uniform weights $f \equiv 1$. For **every** $v \in V(D)$, $\mathrm{val}_{H_v}(\mathcal{B}_v(D, \mathbf{1})) = 1/2$.

**Proof.** By vertex-transitivity, take $v = 0$. Then $N_D^+[0] = \{0, 1, 3, 4, 5\}$, $N_D^-(0) = \{6, 7, 8, 10\}$, and $V(H_0) = \{2, 6, 7, 8, 9, 10\}$. Consider the two singletons $Q_1 = \{6\}$ and $Q_2 = \{8\}$:
- Both are quasi-kernels of $H_0$ (in fact, kings of $H_0$).
- Both lie in $N_D^-(0)$ (Case B), so $\Phi_0(\{6\}) = \{6\}$ and $\Phi_0(\{8\}) = \{8\}$, each covering only $1 + 4 = 5 \lt 11/2$ vertices of $D$. Thus $Q_1, Q_2 \in \mathcal{B}_0(D, \mathbf{1})$.
- Inside $H_0$, $N_{H_0}^+[\{6\}] = \{6, 7, 9, 10\}$ and $N_{H_0}^+[\{8\}] = \{2, 8, 9\}$, whose union is all of $V(H_0) = \{2, 6, 7, 8, 9, 10\}$.

Hence $\mu_0 = \frac{1}{2}\delta_{\{6\}} + \frac{1}{2}\delta_{\{8\}} \in \Delta(\mathcal{B}_0(D, \mathbf{1}))$ covers every vertex of $H_0$ with probability $\ge 1/2$, certifying $\mathrm{val}_{H_0}(\mathcal{B}_0(D, \mathbf{1})) \ge 1/2$ (and exact LP gives $= 1/2$). $\square$

Consequently, **no** black-box induction on $H_v = D - N_D^+[v]$ using any modified nonnegative weights $g_v$ — whether at a single chosen vertex $v$ or averaged over $v \in V(D)$ — can prove Weighted LQK or even unweighted SQK. The same barrier occurs on 10 oriented circulants of order 11 (e.g. $C_{11}(\{1,3,5,9\})$), 48 of order 13, and oriented circulants of orders 15 and 17.

---

## 3. Positive Lemmas for CL-Induction and $M(v)$-Repair Analysis

### Lemma 3.1 (CL-Transfer Lemma)
Let $(D, f)$ be a weighted digraph, $v \in V(D)$, $H_v = D - N_D^+[v]$, and let $Y \subseteq N_D^+(v)$ be the set of $y \in N_D^+(v)$ admitting $x_y \in V(H_v)$ with $N_{H_v}^-[x_y] \subseteq N_D^-(y)$. Defining $g_v(x) = f(x) + \sum_{y \in Y : x_y = x} f(y)$ on $H_v$, any $g_v$-WLQK-good $Q_v \in \mathcal{Q}(H_v)$ satisfies:
- **Case A ($Q_v \cap N_D^-(v) = \emptyset$):** $f(N_D^+[\{v\} \cup Q_v]) \ge \frac{1}{2} f(V) + \frac{1}{2}\big(f(N_D^+[v]) - f(Y)\big) \ge \frac{1}{2} f(V)$.
- **Case B ($Q_v \cap N_D^-(v) \neq \emptyset$):** $f(N_D^+[Q_v]) \ge \frac{1}{2} f(V) + \frac{1}{2} f(v) - \frac{1}{2} f(N_D^+(v) \setminus Y)$.

Hence if $f(N_D^+(v) \setminus Y) \le f(v)$, both cases win.

### Lemma 3.2 (CL-Averaging Dual Bound & Sink-Cycle Elimination)
If each $H_v$ admits a WLQK-optimal distribution $\mu_v \in \Delta(\mathcal{Q}(H_v))$, then $\nu_v = (\Phi_v)_*\mu_v \in \Delta(\mathcal{Q}(D))$ satisfies $\Pr_{\nu_v}[v \in N_D^+[Q]] = 1$ and $\Pr_{\nu_v}[x \in N_D^+[Q]] \ge 1/2$ for all $x \in V(H_v)$. Averaging with $\alpha \in \Delta(V)$ gives

```math
\Pr_{Q \sim \sum_v \alpha_v \nu_v}[x \in N_D^+[Q]] \ge \frac{1}{2} + \frac{1}{2}\Big(\alpha_x - \sum_{v \in N_D^-(x)} \alpha_v\Big).
```

In particular, WLQK holds inductively whenever $D$ contains a sink component $S$ with $\Delta^-(D[S]) \le 1$ (e.g. any sink-cycle $C_k$ with no outgoing arcs).

### $M(v)$-Averaging Repair & Comparison with $M(v)$ Modified-Weight Induction
- **Local repair obstruction:** In the 7-vertex $C_3$-blocker on vertex $0$ ($1,2,3 \to 0$; $4 \to 5 \to 6 \to 4$; $4 \to 1, 5 \to 2, 6 \to 3$), **0 of the 12** QKs of $D$ contain vertex $0$. Attaching a heavy out-neighbor $0 \to y$ with $f(0) = f(y) = 100$ makes $v = 0$ the unique $M(v)$-averaging winner, yet no repair keeping $0$ can be a QK, and dropping $0$ for $R \in \mathcal{Q}(D[U_0])$ loses $y$ (and may also break distance-2 coverage in $M(0)$ if $R$ has arcs into $Q_0$).
- **Key positive contrast:** Unlike $H_v$-induction, black-box modified-weight **$M(v)$-induction** ($\min_{v \in V(D)} \mathrm{val}_{M(v)}(\mathcal{B}_v^{M(v)}(D, f)) \lt 1/2$, where $\mathcal{B}_v^{M(v)}$ consists of QKs $Q'$ of $D[M(v)]$ that either fail to 2-cover $D$ with $v$ or have $f(N_D^+[\{v\} \cup Q']) \lt f(V)/2$) had **0 barriers** — in fact $\min_v = 0$ on every single tested instance across all 8,176 circulants ($n = 7..13$, $f \equiv 1$), 352 king-free source-free digraphs ($n = 8..10$, LP-optimal $f^*$), and 2,000 random weighted digraphs ($n = 8..9$). On $C_{11}(\{1,3,4,5\})$, deleting $N_D^-(0)$ removes $\{6\}$ and $\{8\}$, leaving $M(0) = \{2, 9\}$ with unique QK $\{9\}$ and $|N_D^+[\{0, 9\}]| = 8 \gt 11/2$.

## Verification
Run `python3 scratch/sqk-lane-f1-repair/verify_all_claims.py` to independently re-verify the $C_{11}(\{1,3,4,5\})$ $H_v$-barrier certificate at all 11 vertices, the 7-vertex $C_3$-blocker QK exclusion, and exhaustive $\mathcal{F}_1$ validity on all 2,025 circulants $n = 5..11$.
