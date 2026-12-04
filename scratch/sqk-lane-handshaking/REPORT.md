# Deterministic and Fractional Handshaking Assignments for Quadratic LQK

## 1. Definitions and Implication for Quadratic LQK

Let $D = (V, A)$ be a finite loopless digraph with quasi-kernel family $\mathcal{Q}(D)$.

- **Deterministic Handshaking (DH):** An assignment $x \mapsto Q_x \in \mathcal{Q}(D)$ satisfying:
  - **(H1)** $x \in N^+_D[Q_x]$ for every $x \in V$, and
  - **(H2)** for every $x \neq y \in V$, $y \in N^+_D[Q_x]$ or $x \in N^+_D[Q_y]$.
- **Fractional Handshaking (FH):** An assignment $x \mapsto \mu_x \in \Delta(\mathcal{Q}(D))$ satisfying:
  - **(FH1)** $\Pr_{Q \sim \mu_x}[x \in N^+_D[Q]] = 1$ for every $x \in V$, and
  - **(FH2)** $\Pr_{Q \sim \mu_x}[y \in N^+_D[Q]] + \Pr_{Q \sim \mu_y}[x \in N^+_D[Q]] \ge 1$ for every $x \neq y \in V$.

Every DH assignment is an integral FH assignment ($\mu_x = \delta_{Q_x}$). Every FH assignment implies **Quadratic LQK** simultaneously for **all** $f \in \Delta(V)$:

```math
\max_{Q \in \mathcal{Q}(D)} f(N^+_D[Q]) \ge \sum_{x \in V} f(x) \mathbb{E}_{Q \sim \mu_x}\bigl[f(N^+_D[Q])\bigr]
= \sum_{x \in V} f(x)^2 + \sum_{x < y} f(x) f(y)\Bigl(\Pr_{\mu_x}[y \in N^+_D[Q]] + \Pr_{\mu_y}[x \in N^+_D[Q]]\Bigr)
\ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2.
```

**Exact LP Dual of Fractional Handshaking:** Let $\mathcal{Q}_x := \{Q \in \mathcal{Q}(D) : x \in N^+_D[Q]\}$ (nonempty for every $x$ by Chvátal–Lovász 1-domination). Maximizing the worst-case pairwise coverage $t$ subject to (FH1) and $\Pr_{\mu_x}[y \in N^+_D[Q]] + \Pr_{\mu_y}[x \in N^+_D[Q]] \ge t$ gives by Strong LP Duality:

```math
\mathrm{val}_{\mathrm{FH}}(D) = \min_{\substack{W \ge 0 \text{ symmetric} \\ \sum_{x < y} W_{xy} = 1}} \sum_{x \in V} \max_{Q \in \mathcal{Q}_x} \sum_{y \neq x} W_{xy}\,\mathbf{1}[y \in N^+_D[Q]].
```

Thus $D$ admits FH iff $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$. Restricting $W$ to rank-1 matrices $W_{xy} = f(x) f(y)$ recovers Quadratic LQK.

## 2. Proved Theorems (Unconditional)

### Theorem 1 (Universal Reductions Preserve Both DH and FH)
1. **Source-IS Deletion:** Let $S = \{v \in V : d^-_D(v) = 0\}$ and $D' = D - N^+_D[S]$. Any DH (resp. FH) assignment on $D'$ lifts to $D$ by replacing each $Q' \in \mathcal{Q}(D')$ with $S \cup Q' \in \mathcal{Q}(D)$ and assigning any lifted $Q_x$ (or $S$ if $D'$ is empty) to vertices in $N^+_D[S]$.
   *Proof:* $S$ is independent with no incoming arcs and no arcs to $V(D')$, so $S \cup Q'$ is independent and $N^{++}_D[S \cup Q'] \supseteq N^+_D[S] \cup N^{++}_{D'}[Q'] = V(D)$. Pairs involving $N^+_D[S]$ are covered via $S \subseteq S \cup Q'$.
2. **In-Domination Reduction:** If $w \to v$ and $N^-_D(w) \subseteq N^-_D(v)$, then every $Q \in \mathcal{Q}(D - v)$ belongs to $\mathcal{Q}(D)$ and satisfies $w \in N^+_{D-v}[Q] \implies v \in N^+_D[Q]$. Setting $Q_v := Q_w$ (resp. $\mu_v := \mu_w$) lifts any DH (resp. FH) assignment from $D - v$ to $D$.
3. **Nonadjacent-Domination Reduction:** If $w, v$ are nonadjacent with $N^-_D(w) \subseteq N^-_D(v)$ and $N^+_D(v) \subseteq N^+_D(w)$, then for every $Q \in \mathcal{Q}(D - v)$, define $\tilde{Q} := Q \cup \{v\}$ if $w \in Q$ and $v \notin N^+_D[Q]$, else $\tilde{Q} := Q$.
   *Proof:* When $w \in Q$ and $v \notin N^+_D[Q]$, no $q \in Q$ has $q \to v$ (by $v \notin N^+_D[Q]$) and no $q \in Q$ has $v \to q$ (since $N^+_D(v) \subseteq N^+_D(w)$ and $Q$ is independent). Hence $\tilde{Q} \in \mathcal{Q}(D)$, $N^+_{D-v}[Q] \subseteq N^+_D[\tilde{Q}]$, and $w \in N^+_{D-v}[Q] \implies v \in N^+_D[\tilde{Q}]$. Setting $\tilde{Q}_v := \tilde{Q}_w$ (resp. pushing $\mu_w$ forward along $Q \mapsto \tilde{Q}$) lifts DH and FH from $D - v$ to $D$.

### Theorem 2 (All Semicomplete Digraphs Admit 1-Out-Covered DH)
Every finite semicomplete digraph $T$ (including all tournaments, e.g. $T_{36}$, and arbitrary digons) admits a DH assignment $x \mapsto \{k_x\} \in \mathcal{Q}(T)$ with $N^+_T[x] \subseteq N^+_T[k_x]$ (1-out-covered).
*Proof:* Start at $u_0 = x$. While $N^{++}_T[u_i] \neq V(T)$, pick $u_{i+1} \notin N^{++}_T[u_i]$. Semicompleteness forces $u_{i+1} \to u_i$ and $u_{i+1} \to z$ for every $z \in N^+_T(u_i)$ (else $u_i \to z \to u_{i+1}$), so $N^+_T[u_i] \subsetneq N^+_T[u_{i+1}]$. By finiteness this terminates at a king $k_x$ with $N^+_T[x] \subseteq N^+_T[k_x]$. Since $T$ is semicomplete, every pair $(x, y)$ has $y \in N^+_T[x] \subseteq N^+_T[k_x]$ or $x \in N^+_T[y] \subseteq N^+_T[k_y]$.

### Theorem 3 (All 3-Colorable Digraphs Admit DH)
Every finite loopless digraph $D$ with $\chi(G(D)) \le 3$ admits a Deterministic Handshaking Assignment (and hence Quadratic LQK unconditionally).
*Proof:* By Theorem 1 (Source-IS Deletion), reduce to a source-free 3-colorable digraph $D$ with proper color classes $V = C_0 \sqcup C_1 \sqcup C_2$. For each $i \in \mathbb{Z}_3$, the bipartite induced subdigraph $D[C_i \cup C_{i+1}]$ has no odd directed cycles, so by Richardson's theorem (applied to the arc-reversal) it admits an out-1-kernel $K_{i,i+1}$: an independent set with $C_i \cup C_{i+1} \subseteq N^+_D[K_{i,i+1}]$.
We verify $K_{i,i+1} \in \mathcal{Q}(D)$: take any $z \in C_{i+2}$. Because $D$ is **source-free**, $z$ has an in-neighbor $u \to z$; because $C_{i+2}$ is independent, $u \in C_i \cup C_{i+1} \subseteq N^+_D[K_{i,i+1}]$, so $z \in N^{++}_D[K_{i,i+1}]$. Thus $K_{i,i+1} \in \mathcal{Q}(D)$.
Assign $Q_x := K_{i,i+1}$ for $x \in C_i$. Then (H1) holds ($C_i \subseteq N^+_D[K_{i,i+1}]$), and for any $x \in C_i, y \in C_j$, either $j \in \{i, i+1\}$ (so $y \in N^+_D[Q_x]$) or $i = j+1$ (so $x \in N^+_D[Q_y]$).
*(Note: source-freeness is essential for $K_{i,i+1} \in \mathcal{Q}(D)$; without Step 1, a source in $C_{i+2}$ is not 2-dominated by $K_{i,i+1}$.)*

### Theorem 4 (Universal Pair 1-Domination / 2-Point Quadratic LQK)
For every finite loopless digraph $D$ and every pair $x, y \in V(D)$, there exists $Q \in \mathcal{Q}(D)$ with $\{x, y\} \subseteq N^+_D[Q]$.
*Proof:*
- If $x, y$ are nonadjacent: let $Q' \in \mathcal{Q}(D - N^+_D[\{x, y\}])$ (empty if remainder is empty) and $Q := Q' \cup (\{x, y\} \setminus N^+_D[Q'])$.
- If $x \leftrightarrow y$ is a digon: let $Q' \in \mathcal{Q}(D - N^+_D[\{x, y\}])$; set $Q := Q'$ if $\{x,y\} \subseteq N^+_D[Q']$, $Q' \cup \{y\}$ if only $x \in N^+_D[Q']$, and $Q' \cup \{x\}$ otherwise.
- If $a \to b$ and $b \not\to a$: let $D' = D - N^+_D[b]$ (which contains $a$). By Chvátal–Lovász 1-domination, pick $Q' \in \mathcal{Q}(D')$ with $a \in N^+_{D'}[Q']$, and set $Q := Q'$ if $b \in N^+_D[Q']$, else $Q' \cup \{b\}$.

### Theorem 5 (Unblocked $\alpha(D) \le 2$ Digraphs Admit Fractional Handshaking)
Let $D$ be a finite loopless digraph with $\alpha(D) \le 2$ that is **unblocked**, meaning $N^-_D(x) \subseteq N^{++}_D[x]$ for every $x \in V(D)$. Then $D$ admits a Fractional Handshaking Assignment (and hence Quadratic LQK).
*Proof:* For each $x \in V(D)$, let $M(x) = V(D) \setminus (N^+_D[x] \cup N^-_D(x))$. Since $\alpha(D) \le 2$, $H_x := D[M(x)]$ is semicomplete. If $M(x) = \emptyset$, unblockedness implies $\{x\} \in \mathcal{Q}(D)$ and we set $\mu_x := \delta_{\{x\}}$. Otherwise, the skew-symmetric game on $H_x$ ($A_{uv} = 1$ for one-way $u \to v$, $-1$ for one-way $v \to u$, $0$ for $u = v$ or $u \leftrightarrow v$) has value $0$, giving $p \in \Delta(M(x))$ with $\sum_{u \in M(x)} p_u \mathbf{1}[y \in N^+_{H_x}[u]] \ge \frac{1}{2}$ for all $y \in M(x)$. Projecting any non-king $u \in \mathrm{supp}(p)$ to a king $k_u$ of $H_x$ with $N^+_{H_x}[u] \subsetneq N^+_{H_x}[k_u]$ (Theorem 2) preserves coverage $\ge \frac{1}{2}$ and ensures $\mathrm{supp}(p^{(x)}) \subseteq \mathrm{Kings}(H_x)$.
For every $u \in \mathrm{Kings}(H_x)$, $\{x, u\}$ is independent and 2-dominates $N^+_D[x]$ (via $x$), $M(x)$ (via king $u$), and $N^-_D(x)$ (via unblockedness $N^-_D(x) \subseteq N^{++}_D[x]$), so $\{x, u\} \in \mathcal{Q}(D)$. Setting $\mu_x(\{x, u\}) := p^{(x)}_u$ satisfies (FH1) ($x \in \{x, u\}$), covers every adjacent pair $(x, y)$ with probability $1$ from whichever side has the arc, and covers every nonadjacent pair $(x, y)$ with probability $\ge \frac{1}{2} + \frac{1}{2} = 1$.

### Theorem 6 (Semicomplete Composition Closure of DH and FH)
If $T$ is a semicomplete digraph on $[k]$ and each $H_i$ admits DH (resp. FH), then the lexicographic composition $G = T[H_0, \dots, H_{k-1}]$ admits DH (resp. FH).
*Proof:* Let $i \mapsto \{k_i\}$ be the Theorem 2 assignment on $T$ (with strict chain $|N^+_T[k_i]| > |N^+_T[i]|$ whenever $k_i \neq i$). For any king $j$ of $T$, every $Q \in \mathcal{Q}(H_j)$ embeds as a quasi-kernel of $G$. For $x = (i, u) \in V(H_i)$, assign $Q^{(i)}_u$ if $k_i = i$, else a fixed $Q^{(k_i)}_{u_0}$ (and analogously for FH). Pairs within $H_i$ are covered by $H_i$'s assignment (when $k_i = i$) or by $k_i \to i$ (when $k_i \neq i$). For $i \neq j$ with $i \to j$ in $T$, we have $j \in N^+_T[k_i]$: if $j \neq k_i$ then $k_i \to j$ covers all of $H_j$; if $j = k_i$ then $j \to i$ is a digon in $T$, and strictness of $|N^+_T[k_i]| > |N^+_T[i]|$ prevents $k_j = i$, so either $k_j = j$ or $k_j \to i$, and in both cases $H_i \subseteq N^+_G[Q_{(j, v)}]$.

## 3. Refutation of Stronger Local Sufficient Conditions (`H10`)

The explicit 10-vertex oriented graph `H10` ($0 \to \{1,2,3\}$, $\{4,5,6\} \to 0$, directed 3-cycles on $\{1,2,3\}$, $\{4,5,6\}$, $\{7,8,9\}$, all arcs $\{1,2,3\} \to \{7,8,9\}$, and matching $7 \to 4, 8 \to 5, 9 \to 6$) is **source-free**, **in-domination-free**, and satisfies $\alpha(H_{10}) = 2$, with $|\mathcal{Q}(H_{10})| = 15$.

- **Refuted:** Vertex $0$ is **blocked** ($0 \notin \bigcup \mathcal{Q}(H_{10})$) and fails both **1-out-covered** (no $Q \in \mathcal{Q}(H_{10})$ satisfies $N^+[0] \subseteq N^+[Q]$) and **Bipartisan-Covered**. Thus neither 1-out-coveredness nor Bipartisan-Coveredness holds universally for source-free, in-domination-free $\alpha(D) = 2$ digraphs.
- **NOT a counterexample to DH or FH:** `H10` still admits an explicit DH assignment (verified in `verify_all.py` and `check_h10.py`), and exact rational LP + dual verification gives $\mathrm{val}_{\mathrm{FH}}(H_{10}) = 1$ (tight).

## 4. Exact Rational LP (Primal = Dual Strong Duality) & Computational Evidence

All exact LP results below were computed by `scratch/sqk-lane-handshaking/exact_fh_lp.py` (single-phase exact `Fraction` Simplex) with independent verification of primal feasibility, dual feasibility ($W \ge 0$, $\sum_{x<y} W_{xy} = 1$), and exact equality $\text{primal} = \text{dual}$.

### 4.1 Named Extremal Digraphs

| Digraph | $n$ | Coverage | Exact DH | Exact $\mathrm{val}_{\mathrm{FH}}(D)$ (Primal=Dual) | Notes |
|---|---:|---|---|---|---|
| $C_7(1,2)$ | 7 | Exact | PASS | $5/3$ | $|\mathcal{M}| = 7$, $|\mathrm{supp}(W^*)| = 21$ |
| $\mathrm{Paley}_7$ | 7 | Exact | PASS | $1$ | Tight; also proved by Theorem 2 |
| $C_9(1,4)$ | 9 | Exact | PASS | $5/4$ | $|\mathcal{M}| = 12$, $|\mathrm{supp}(W^*)| = 36$ |
| `H10` ($\alpha=2$, blocked) | 10 | Exact | PASS | $1$ | Tight; refutes 1-out-covered / Bipartisan-Covered |
| $C_{11}(1,3,4,5)$ | 11 | Exact | PASS | $4/3$ | $|\mathcal{M}| = 11$, $|\mathrm{supp}(W^*)| = 6$ |
| $C_{18}(1,3,4,7)$ | 18 | Exact DH | PASS | $\ge 1$ (from DH; MWU $[1.8820, 1.8824]$) | $|\mathcal{M}| = 18$; exact DH certifies FH $\ge 1$ |
| $T_{36}$ (tournament) | 36 | **Proved (Thm 2)** | PASS | $\ge 1$ | Unconditionally covered by Theorem 2 |
| $D_{20}^{\mathrm{SC}}$ (Lane 15) | 20 | **Untested** | — | — | Adjacency list not present in this checkout |

### 4.2 Exhaustive vs. Sampled / SA Searches (C++17 + Exact LP Spot Checks)

All C++ DH checks use exact backtracking on maximal QK neighborhoods; C++ FH bounds use multiplicative weights (MWU, floating point), while exact LP checks in Python use `Fraction` Simplex with dual verification.

- **Exhaustive (0 DH failures, 0 FH failures):**
  - All finite loopless digraphs on $n = 2$ ($4$), $n = 3$ ($64$), $n = 4$ ($4{,}096$) — total $4{,}164$ (`test_handshaking`).
  - All oriented graphs on $n = 5$ ($59{,}049$) (`test_handshaking`).
  - All general circulants (digons allowed) on $n = 6..12$ ($31 + 63 + 127 + 255 + 511 + 1{,}023 + 2{,}047 = 4{,}057$) (`test_deep_families`).
- **Sampled Random & Structured Orientations (0 DH failures, 0 FH failures):**
  - Random general digraphs on $n = 5$: $200{,}000$ samples (`test_deep_families`).
  - Random tournaments $n = 6..11$ ($30{,}000$ samples; also proved by Theorem 2), oriented($0.5$/$0.7$) and general($0.35$) $n = 6..10$ ($45{,}000$ samples) (`test_handshaking`).
  - Random orientations of Petersen ($2{,}000$; also proved by Theorem 3 since $\chi=3$), Grötzsch ($1{,}000$), Chvátal ($500$), $K_{2,2,2,2}$ ($5{,}000$), $K_{2,2,2,2,1}$ ($5{,}000$) (`sa_attack`), plus 5 exact rational LP Primal=Dual checks each on $K_{2,2,2,2}$ (min $4/3$), $K_{2,2,2,2,1}$ (min $1$), and Petersen (min $2$) (`exact_fh_lp.py`).
  - Complement orientations ($\alpha(D) = 2$): $\overline{\text{Petersen}}$ ($3{,}000$), $\overline{C_5[E_2]}$ ($3{,}000$), $\overline{\text{Grötzsch}}$ ($2{,}000$), and $C_5[E_2]$ ($3{,}000$) (`test_deep_families`).
- **Adversarial Simulated Annealing (0 DH failures, 0 FH failures, min MWU upper bound $1.00000$):**
  - Tournaments ($n=8,10,12$), Oriented ($n=7,8,9$), General ($n=7,8$), 4-Colorable ($n=8,9$) (`sa_attack`), and non-tournament SA with $\ge 3$ nonadjacent pairs ($n=7..10$) (`test_deep_families`).

## 5. Open Questions & Limitations

1. **Universal DH / FH:** Neither Deterministic Handshaking nor Fractional Handshaking is proved universally for general digraphs, for $\chi(G) \ge 4$, or for blocked $\alpha(D) = 2$ digraphs (like `H10`, which passes DH/FH but escapes Theorem 5 because vertex $0$ is blocked).
2. **Zero counterexamples found:** Across $67{,}270$ exhaustive digraphs and $300{,}000+$ sampled/SA digraphs, **zero** failures of DH or FH were observed.
3. **Untested named graph:** $D_{20}^{\mathrm{SC}}$ (Lane 15) was not tested because its adjacency list is not in this workspace checkout.
4. **No Lean files edited:** Consistent with scope, no Lean formalization edits were made.

## 6. Reproducible Commands

```bash
# Exact Fraction verification of Theorems 1-6, H10 refutation, and Exact Rational LP Primal=Dual checks
python3 scratch/sqk-lane-handshaking/verify_all.py

# Standalone exact rational LP + dual verifier on named digraphs and sampled K_{2,2,2,2}, K_{2,2,2,2,1}, Petersen
python3 scratch/sqk-lane-handshaking/exact_fh_lp.py

# C++17 exhaustive, named, structured, and SA suites
./scratch/sqk-lane-handshaking/test_handshaking
./scratch/sqk-lane-handshaking/sa_attack
./scratch/sqk-lane-handshaking/test_deep_families
```
