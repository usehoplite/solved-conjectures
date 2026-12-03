# Lane Report: Symmetric Zero-Sum Games on Independent Sets $\mathcal{I}(D)$ for Weighted LQK / SQK

## Executive Summary

We systematically investigated generalizing the 5-line Bipartisan Set ($\mathrm{BP}(T) \subseteq \mathrm{Kings}(T)$) proof of Weighted LQK for tournaments to all finite loopless digraphs via skew-symmetric zero-sum games $G(I, J) = -G(J, I)$ on independent-set families $\mathcal{I}^*(D)$, $\mathrm{MIS}(D)$, $\mathcal{Q}(D)$, and $\mathrm{MIS\_QK}(D)$.

Our main findings are:

1. **Initial Sweep (18 Games $\times$ 3 Families):** Across 113 structured & random benchmarks (including $C_5$, $C_3 + \text{sinks/sources}$, $C_3 \sqcup C_3$, $6$-vertex digon+$C_3$, $7$-vertex $C_3$-blocker, Paley $T_7$, $C_9(1,4)$, $C_{11}(1,3,4,5)$, $q \to T_7 + \text{digon}$, and random oriented/general digraphs), 14 of 18 candidate games fail immediately on small $n \le 7$ graphs. Four games survived the initial sweep, plus a fifth hybrid game `subset_or_hit` designed from our coverage theorem:
   - `subset_cov`: $G(I, J) = \mathbf{1}_{J \subseteq N^+[I]} - \mathbf{1}_{I \subseteq N^+[J]}$
   - `2cov_lex_subset`: $G(I, J) = 10(\mathbf{1}_{J \subseteq N^{\le 2+}[I]} - \mathbf{1}_{I \subseteq N^{\le 2+}[J]}) + (\mathbf{1}_{J \subseteq N^+[I]} - \mathbf{1}_{I \subseteq N^+[J]})$
   - `hit_frac`: $G(I, J) = \frac{|N^+[I] \cap J|}{|J|} - \frac{|N^+[J] \cap I|}{|I|}$ (refuted on $n=4$ exhaustive sweep, $\mathrm{cov} = 1/3$)
   - `hit_frac_sign`: $G(I, J) = \mathrm{sign}\!\left(\frac{|N^+[I] \cap J|}{|J|} - \frac{|N^+[J] \cap I|}{|I|}\right)$
   - `subset_or_hit`: lexicographic combination of `subset_cov` and `hit_any` ($\mathbf{1}_{N^+[I] \cap J \ne \emptyset} - \mathbf{1}_{N^+[J] \cap I \ne \emptyset}$).

2. **Clean Structural Obstruction on $\mathrm{MIS}(D)$ and $\mathrm{MIS\_QK}(D)$ (Exact Verified $D_{15}$ and $D_9$):**
   Although `subset_cov` survived **all 4,096 labeled $n=4$ digraphs, 1,860 random $n=5..8$ digraphs, and >35,000 simulated-annealing evaluations up to $n=11$** with zero failures of half-coverage, we constructed explicit strictly oriented counterexamples by pure structural analysis:
   - **$D_9$ (9-vertex strictly oriented digraph):** `subset_cov` and `2cov_lex_subset` admit an exact Nash equilibrium $p^*$ on $\mathcal{I}^*(D_9)$, $\mathrm{MIS}(D_9)$, $\mathcal{Q}(D_9)$, and $\mathrm{MIS\_QK}(D_9)$ with $\Pr_{Q \sim p^*}[v \in N^+[Q]] = 2/5 < 1/2$.
   - **$D_{15}$ (15-vertex strictly oriented digraph):** $p^* = \frac{1}{9}\sum_{i=0}^3 \delta_{\{u_i\}} + \frac{1}{9}\sum_{k=0}^4 \delta_{\{a_k, b_k\}}$ is the **exact unique** Nash equilibrium (strictly beating all off-support sets; exact rank 8 on the $9 \times 9$ support) of:
     - `subset_cov` and `2cov_lex_subset` on **all four families** $\mathcal{I}^*(D_{15})$, $\mathrm{MIS}(D_{15})$, $\mathcal{Q}(D_{15})$, and $\mathrm{MIS\_QK}(D_{15})$,
     - `hit_frac_sign` and `subset_or_hit` on $\mathrm{MIS}(D_{15}) = \mathrm{MIS\_QK}(D_{15})$,
     with $\Pr_{Q \sim p^*}[v \in N^+[Q]] = \mathbf{4/9 < 1/2}$.
   - **General Obstruction & Asymptotic Collapse:** Any skew-symmetric payoff $G(I, J)$ on $\mathrm{MIS}(D)$ (or $\mathrm{MIS\_QK}(D)$) bounded by $[-1, 1]$ that equals $+1$ on complete strict domination and satisfies $G(\{a_l, b_l\}, \{v, b_k\}) \ge 0$ when $\{a_l, b_l\}$ has two arcs to $b_k$ and $\{v, b_k\}$ has one arc to $a_l$ inherits $p^*$ as its unique Nash equilibrium on $D_{15}$ with coverage $4/9 < 1/2$. Replacing $C_5(\{1,2\})$ by a regular $m$-tournament with $h = (m+3)/2$ singletons drives the unique-NE coverage to $1/3$ at $\alpha(D) = 2$, and using $r$-tuples drives it to $0$ as $\alpha(D) \to \infty$.

3. **Universal Half-Coverage Theorem vs. Non-QK Support Obstruction on $\mathcal{I}^*(D)$:**
   - **Proved Theorem (MIS-Support Half-Coverage):** For any skew-symmetric game $G$ on $\mathcal{I}^*(D)$ satisfying $G(I, \{v\}) \le \mathbf{1}_{v \in N^+[I]} - \mathbf{1}_{v \notin N^+[I]}$ for all $I \in \mathrm{MIS}(D)$ and $v \in V(D)$ (which holds for `hit_frac_sign`, `subset_or_hit`, and `hit_any`), every Nash equilibrium $p^*$ with $\mathrm{supp}(p^*) \subseteq \mathrm{MIS}(D)$ automatically satisfies $\Pr_{I \sim p^*}[v \in N^+[I]] \ge 1/2$ for all $v \in V(D)$.
   - **Mandatory Non-QK Support ($D_{16}$):** On the 16-vertex strictly oriented digraph $D_{16} = D_{15} + w$ (where $w \to v, a_0,\dots,a_4$ and $u_i, b_k \to w$), both `hit_frac_sign` and `subset_or_hit` on $\mathcal{I}^*(D_{16})$ have a **unique** Nash equilibrium $p_{16}$ (exact denominator 41) that places mandatory mass $1/41$ on the **non-QK** singleton $\{v\}$ (which fails to 2-cover $w$).
   - **Non-Extendable Support ($D_7$):** On a 7-vertex digraph $D_7$, `subset_cov`, `hit_frac_sign`, and `subset_or_hit` all admit an exact Nash equilibrium on $\mathcal{I}^*(D_7)$ putting mass $1/6$ on $\{1,3\} \in \mathrm{MIS}(D_7) \setminus \mathcal{Q}(D_7)$, which is not even extendable to any quasi-kernel. Moreover, `hit_frac_sign` fails even the weaker existential extendability property (`min_nonext = 1/9 > 0`) on a 7-vertex digraph.
   - **One Surviving Open Thread (`subset_or_hit` on $\mathcal{I}^*(D)$ with Extendable Support):** Across >25,000 SA/random/exhaustive digraphs ($n \le 9$) plus $D_{15}, D_{16}, D_{17}$ and three $D_{15}+z$ variants, `subset_or_hit` on $\mathcal{I}^*(D)$ had **zero** failures of `worst_cov >= 1/2` and **zero** failures of `min_nonext = 0` (existence of a Nash equilibrium supported on QK-extendable independent sets $\mathcal{E}(D)$). Because extending any $I \in \mathcal{E}(D)$ to a quasi-kernel $Q \supseteq I$ preserves $N^+[Q] \supseteq N^+[I]$, proving both properties for `subset_or_hit` (or refuting them via a larger construction) remains the sole surviving open question from this family, though `D_7` already shows not all Nash equilibria avoid non-extendable sets and `D_16` shows non-MIS singletons enter the unique NE.

## Exact Structural Diagnosis (Why Bipartisan Set Breaks for $\alpha(D) \ge 2$)

In tournaments/semicomplete digraphs ($\alpha(D) = 1$), $\mathcal{I}^*(T) = V(T)$, so the covering strategies and the target vertices coincide, completeness gives $A(u, v) \le 2\cdot \mathbf{1}_{v \in N^+[u]} - 1$, and strict dominance forces $\mathrm{supp}(p^*) \subseteq \mathcal{Q}(T)$.

For general digraphs ($\alpha(D) \ge 2$), any local skew-symmetric game on independent sets faces a sharp dilemma:
- **Restrict to $\mathrm{MIS}(D)$ or $\mathcal{Q}(D)$ (or use subset-coverage on $\mathcal{I}^*(D)$):** Singletons $\{v\}$ either disappear or cannot beat a size-2 set $\{a_k, b_k\}$ by beating only $a_k$. Then $D_{15}$ forces unique-NE coverage $4/9 < 1/2$ (asymptotically $\to 0$).
- **Allow singletons $\{v\} \in \mathcal{I}^*(D)$ to beat $\{a_k, b_k\}$ via partial hits (`hit_frac_sign`, `subset_or_hit`):** This restores the half-coverage inequality against MIS support, but allows non-QK (and non-MIS) singletons like $\{v\}$ in $D_{16}$ to beat QK mixtures and enter the unique Nash equilibrium with positive mass, breaking (P2).
- **Add a 2-coverage penalty (`2cov_lex_subset`, `2cov_lex_hit`):** Penalizing non-QKs lets $p^*$ beat non-QK singletons $\{v\}$ via the penalty alone, destroying the half-coverage bound (confirmed on $D_{15}$).

## Reproducible Artifacts

- `verify_all_results.py`: Self-contained, zero-dependency exact `Fraction` verifier certifying $D_9$, $D_{15}$ (uniqueness via exact Gaussian-elimination rank 8), $D_{16}$ (unique NE with $p_{16}(\{v\}) = 1/41$, $\{v\} \notin \mathcal{Q}(D_{16})$), and $D_7$ (exact NE with mass $1/6$ on non-extendable $\{1, 3\}$).
- `probe_games.cpp`: Initial 18-game $\times$ 3-family sweep across 113 structured and random digraphs.
- `stress_top4.cpp`: Exhaustive $n=4$ (4,096 digraphs) + 1,860 random $n=5..8$ sweep on the top 4 games.
- `sa_attack_subset_cov.cpp`, `attack_q_subset_cov.cpp`, `attack_hfs_and_sh.cpp`, `attack_ext_and_cov.cpp`, `attack_sh_min_nonext.cpp`: Targeted simulated-annealing attackers on $\mathcal{I}^*(D)$, $\mathrm{MIS}(D)$, $\mathcal{Q}(D)$, and $\mathrm{MIS\_QK}(D)$.
- `verify_d15_unique.py`, `verify_d15_all_games.py`, `test_d16_hfs_sh.py`, `test_d17.py`, `test_d15_plus_z.py`, `check_n7_exact.py`, `solve_file.cpp`: Construction and exact verification scripts for the gadget family.
