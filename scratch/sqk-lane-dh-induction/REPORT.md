# Universal DH/FH via Reverse-Lifting Induction, Blocked $\alpha(D) \le 2$, and 4-Colorable Digraphs

All scripts and verifiers live in `scratch/sqk-lane-dh-induction/`. No Lean files were modified.

## 1. Proved Results & Exact Refutations (Unconditional)

All items below are verified with exact `fractions.Fraction` arithmetic in `scratch/sqk-lane-dh-induction/verify_all.py`.

### Theorem 1 (Independent-Set Reverse-Lifting DH/FH Criterion & Exact Failure Characterization)
Let $D$ be any finite loopless digraph and $Q^* \subseteq V(D)$ be **any** independent set (not necessarily a quasi-kernel). Set $A := N^+_D[Q^*]$ and $R := V(D) \setminus A$.
For every quasi-kernel $Q_r \in \mathcal{Q}(D[R])$, define its **Reverse-Lift**:
```math
\widetilde{Q}_r := Q_r \cup \bigl(Q^* \setminus N^+_D(Q_r)\bigr).
```
Then unconditionally:
1. $\widetilde{Q}_r \in \mathcal{Q}(D)$ (independent because $R \cap N^+_D[Q^*] = \emptyset$ and $Q^* \setminus N^+_D(Q_r)$ removes all arcs from $Q_r$; 2-dominating because $R \subseteq N^{++}_{D[R]}[Q_r]$, $Q^* \subseteq N^+_D[\widetilde{Q}_r]$, and $A \setminus Q^* = N^+_D(Q^*) \subseteq N^{++}_D[\widetilde{Q}_r]$).
2. **Disjoint Surplus:** $Q^* \subseteq N^+_D[\widetilde{Q}_r]$ and $N^+_{D[R]}[Q_r] \subseteq N^+_D[\widetilde{Q}_r]$.
3. **Exact Failure Characterization:** Given any DH assignment $r \mapsto Q_r$ on $D[R]$ lifted to $\widetilde{Q}_r$ on $D$, a pair $(x, r) \in (A \setminus Q^*) \times R$ fails to be covered by $\widetilde{Q}_r$ **if and only if** $x \notin N^+_D(Q_r)$ **and** $Q^* \cap N^-_D(x) \subseteq N^+_D(Q_r)$.
4. **Special Cases:** If $Q^* \in \mathcal{Q}(D)$ and every $u \in N^-_D(Q^*) \cap R$ satisfies $N^+_D(Q^* \cap N^+_D(u)) \subseteq N^+_D(u)$ (in particular, $N^-_D(Q^*) = \emptyset$, recovering Lane 30's Source-IS Deletion), then setting $Q_x := Q^*$ ($x \in A$) and $Q_r := \widetilde{Q}_r$ ($r \in R$) yields a valid DH assignment on $D$.

### Theorem 2 (Exact Exhaustive Refutation of Universal Single-Vertex Reverse-Lifting DH Induction)
Single-vertex Reverse-Lifting DH induction ($Q^* = \{v\}$, keeping $r \mapsto \widetilde{Q}_r$ fixed on $R = V \setminus N^+_D[v]$ and allowing **arbitrary** $Q_x \in \mathcal{Q}(D)$ on $A = N^+_D[v]$) **fails universally**, even on 3-colorable, 2-regular, vertex-transitive oriented graphs:
- **Counterexample:** $C_9(1,4)$ ($\chi = 3$ via $v \mapsto v \bmod 3$).
- By vertex-transitivity, fix $v = 0$, so $A = \{0, 1, 4\}$ and $R = \{2, 3, 5, 6, 7, 8\}$.
- $D[R]$ has **exact count $= 18$** DH assignments (over all quasi-kernels of $D[R]$).
- For **all 18/18** DH assignments on $D[R]$, lifting $r \mapsto \widetilde{Q}_r$ leaves **0 valid flex-$A$ DH completions** on $A$ (verified exhaustively in both C++17 `deep_checks.cpp` and Python `verify_all.py`).
- By contrast, **QK Reverse-Lifting** on $Q^* = \{0, 3, 6\} \in \mathcal{Q}(C_9(1,4))$ succeeds cleanly.

### Theorem 3 (Blocker Structure & Single-Blocker 1-Out-Coveredness for $\alpha(D) \le 2$)
Define the **blocker set** of $x$ by $B(x) := N^-_D(x) \setminus N^{++}_D[x]$ and write $w \succ x$ for $w \in B(x)$.
1. **Blocker Non-3-Cycle Lemma (all digraphs):** The relation $\succ$ has no 2-cycles and no 3-cycles ($w \succ x \implies w \to x, x \not\to w, N^+(x) \subseteq N^+(w) \cup M(w)$, so $x_3 \succ x_2 \succ x_1 \implies x_1 \not\to x_3$). (Note: 4-cycles exist, e.g., induced $C_4$, which has $\alpha(C_4) = 2$ and every vertex blocked.)
2. **In-Domination-Free Blocker Lemma (all in-domination-free digraphs):** If $w \in B(x)$, then $N^-_D(w) \subseteq N^-_D(x) \cup M(x)$ and $N^-_D(w) \cap M(x) \neq \emptyset$.
3. **Single-Blocker 1-Out-Coveredness ($\alpha(D) \le 2$, in-domination-free):** If $|B(x)| \le 1$, then $x$ belongs to a quasi-kernel $\{x, u\} \in \mathcal{Q}(D)$ (so $N^+_D[x] \subseteq N^+_D[\{x, u\}]$).
   *Proof:* If $B(x) = \emptyset$, take any king $u$ of semicomplete $D[M(x)]$. If $B(x) = \{w\}$, pick $y_0 \in M(x) \cap N^-_D(w)$ (which exists by part 2) and project $y_0$ to a king $u = k_x(y_0)$ of semicomplete $D[M(x)]$ with $N^+_{M(x)}[y_0] \subseteq N^+_{M(x)}[u]$ (Lane 30 Theorem 2). Then $y_0 \in N^+_{M(x)}[u]$ and $y_0 \to w \implies w \in N^{++}_D[u]$, so $N^{++}_D[\{x, u\}] = V(D)$ and $\{x, u\} \in \mathcal{Q}(D)$. $\blacksquare$

### Explicit Co-Bipartite Blocked $\alpha(D) = 2$ Witness (`H10*`)
We constructed a symmetric 10-vertex **co-bipartite** ($\alpha = 2$, $V = S_1 \sqcup S_2$ with both $S_1 = \{0,1,2,3\}$ and $S_2 = \{4,5,6,7,8,9\}$ semicomplete) digraph `H10*` in `test_h10_and_4col12.py` where:
- 7/10 vertices are blocked, 4 vertices $\{0, 7, 8, 9\}$ lie completely outside $\bigcup \mathcal{Q}(D)$, and vertex $0$ has 3 blockers $\{4, 5, 6\}$ and fails 1-out-coveredness;
- Yet `H10*` still admits explicit **DH**, exact rational $\mathrm{val}_{\mathrm{FH}}(H_{10}^*) = 1$, and exact **Theorem 5 Extension** (`val = 1`, keeping Theorem 5's unblocked $\mu_y$ fixed on unblocked vertices $\{1, 2, 3\}$).
- Moreover, across **49/49** random blocked source-free in-domination-free $\alpha(D) \le 2$ digraphs ($n = 6..8$) plus `H10*` (**50/50 total**), keeping Theorem 5's unblocked $\mu_y$ fixed on all unblocked vertices always extended to an exact `Fraction` FH solution with $\mathrm{val} \ge 1$.

## 2. Empirical & Adversarial SA Results

1. **4-Colorable Theorem 3 Color-Class Reverse-Lifting (`probe_4col_rl_sa.cpp`, `probe_hard_alpha2_and_dh.cpp`, `attack_4col_rl_and_alpha2.cpp`, `verify_all.py`):**
   - Deleting $A = N^+_D[C_c]$ for a color class $C_c$, taking Lane 30 Theorem 3's explicit 3-colorable DH assignment on $D[R]$, lifting to $\widetilde{Q}_r \in \mathcal{Q}(D)$, and solving flex-$A$ DH on $A$:
   - **0 failures across 9,600+ adversarial 4-colorable digraphs:**
     - 500 orientations of $K_{2,2,2,2}$ + 80 orientations of $K_{3,3,3,3}$: 580/580 pass.
     - 200 orientations of Grötzsch ($n = 11, \chi = 4$): 200/200 pass (`min_good_colors = 3/4`).
     - 5,414 oriented 4-colorable SA ($n = 8..11$): 0 failures (`min_good_colors = 2/4`).
     - 2,274 4-colorable SA with digons ($n = 8, 10$): 0 failures (`min_good_colors = 3/4`).
     - 1,166 deep smooth-objective 4-colorable SA ($n = 12$): 0 failures (`min_good_colors = 3/4`).
   - In contrast, restricting $A$ solely to the 12 explicit Reverse-Lifted bipartite-pair QKs succeeded on 86/100 random 4-colorable $n = 8$ digraphs, showing that flex-$A$ genuinely uses broader QKs of $D$.
2. **Targeted DH Counterexample SA Search (`sa_dh_attack.cpp`, `deep_checks.cpp`, `sa_dh_no1kernel.cpp`):**
   - **~90,000+ targeted SA digraphs** across $n = 7..13$ (general with digons, oriented, 4-colorable, 5-colorable, triangle-free, $\alpha \le 2$, and **23,362 explicitly 1-kernel-free** oriented graphs on $n = 8..12$ driven down to `min_sols = 1`):
   - **ZERO DH failures (`dh_fail = 0`)!**

## 3. Open Problems Remaining

1. **Universal DH / FH for 4-colorable digraphs:** Why does Theorem 3 Color-Class Reverse-Lifting always have $\ge 2/4$ good color classes across 9,600+ adversarial instances? Proving that at least one color class $C_c$ always extends to $A$ would prove DH (and Quadratic LQK) for all 4-colorable digraphs.
2. **Unconditional FH / DH for blocked $\alpha(D) \le 2$ digraphs with $|B(x)| \ge 2$:** Theorem 5 Extension succeeded 50/50 times (including `H10*`), and Single-Blocker 1-Out-Coveredness closes $|B(x)| \le 1$ for 1-out-coveredness, but an unconditional proof of FH/DH for general blocked $\alpha(D) \le 2$ (including co-bipartite digraphs and $|B(x)| \ge 2$) remains open.
3. **Universal DH / FH for general digraphs:** Still 0 counterexamples across ~457,000+ total digraphs (367k Lane 30 + 90k this lane).
