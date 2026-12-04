# Lane 42 Report: Two-Sided $\mathcal{C}_x$, $\mathcal{CL}_x^+$, and Co-Bipartite Fractional Handshaking (FH) & Deterministic Handshaking (DH)

All scripts and exact `Fraction` verifiers live in `scratch/sqk-lane-cx-transfer/`. No Lean files were edited.

## Executive Summary

1. **Target 1 — Complete Refutation of Universal $\mathcal{C}_x \neq \emptyset$ (and $\mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x) \ge 1$) Across All Four Classes:**
   Despite surviving 355,000+ SA evaluations (112k in Lane 38 + 243k in Lane 42), $\mathcal{C}_x := \{Q \in \mathcal{Q}(D) : x \in Q \text{ or } Q \cap B(x) \neq \emptyset\}$ **can be empty** across **all four classes** (co-bipartite, $\alpha(D) \le 2$, 4-colorable, and general digraphs)—even for **oriented, source-free, king-free, strong- and weak-in-domination-free** digraphs!
   - `G8_cobip_empty_C0` ($n = 8$, 19 arcs): co-bipartite ($\alpha = 2$), oriented, source-free, $|\mathcal{C}_0| = 0$, exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) = 1$.
   - `G8_4col_empty_C0` ($n = 8$, 16 arcs): 4-colorable, oriented, source-free, king-free, $|\mathcal{C}_0| = 0$, exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) = 1$.
   - `G13_4col_indomfree_empty_C0` ($n = 13$, 33 arcs): 4-colorable, **strong-in-domination-free**, oriented, source-free, king-free, $|\mathcal{C}_0| = 0$, exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) = 1$.
   - `G14_cobip_indomfree_empty_C0` ($n = 14$, 58 arcs): co-bipartite ($\alpha = 2$), **strong- and weak-in-domination-free**, oriented, source-free, **king-free**, $|\mathcal{C}_0| = 0$, exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) = 1$.
   - `G6_empty_C0_min` ($n = 6$, 14 arcs): inclusion-minimal $\mathcal{C}_0^{\mathrm{min}} = \emptyset$ already at $n = 6$ (while $|\mathcal{C}_0| = 1$ via a non-minimal QK).
   - **Exact Positive Boundary (Theorem 1):** $\mathcal{C}_x \neq \emptyset$ holds unconditionally whenever $B(x) = \emptyset$, OR $A(x) := N^-_D(x) \cap N^{++}_D(x) \setminus N^+_D[x] = \emptyset$ (no directed 3-cycle through $x$), OR $\alpha(D) = 1$ (semicomplete).

2. **Target 2 — Co-Bipartite DH Refuted Unconditionally; Uniform Half-Coverage & Half-Covered CL Pushforward Proved:**
   - **Theorem 3 (Co-Bipartite DH Refutation & FH Separation):** $C_3 \sqcup P_{19}$ ($n = 22$, 174 arcs; co-bipartite, $\alpha = 2$, oriented, source-free, strong- and weak-in-domination-free, out-domination-free) has **no Deterministic Handshaking** ($\mathrm{DH} = \text{False}$, proved via exhaustive verification that all $\binom{19}{3} = 969$ triples fail to dominate $P_{19}$, i.e., $\gamma(P_{19}) \ge 4$), whereas **Fractional Handshaking** holds with exact cross-pair sum $68/57 > 1$.
   - **Theorem 2 (Half-Covered Chvátal–Lovász Pushforward Theorem):** In any finite oriented digraph $D$, if every $D_x := D - N^+_D[x]$ has a Weak-LQK distribution $\nu_x \in \Delta(\mathcal{Q}(D_x))$ whose pushforward $\mu_x := (\Phi_x)_* \nu_x$ satisfies $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge 1/2$ for every $y \in N^+_D(x)$ (in particular, whenever $\Pr_{\nu_x}[Q' \cap N^-_D(x) = \emptyset] \ge 1/2$, i.e., **Half-Unblocked**), then $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$ and Quadratic LQK hold unconditionally—strictly generalizing Lane 38 Theorem 2 from Unblocked ($\Pr[y] = 1$) to Half-Covered ($\Pr[y] \ge 1/2$).
   - On `G10_4col_empty_1cov` and `G11_cobip_empty_1cov` (where $|\mathcal{Q}_{\mathrm{1cov}}(0)| = 0$ and $t(0) = 2/3 < 1$), uniform half-coverage at vertex $0$ still holds with $h_{\mathcal{C}}(0) = 2/3 \ge 1/2$, and $\mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x) = 1$.

3. **Target 3 — Refutation of Both Strict and Full Chvátal–Lovász Canonical Subfamilies ($\Phi_x$ and $\mathcal{CL}_x^+$):**
   - **Strict pushforward** $\Phi_x(\mathcal{Q}(D - N^+_D[x]))$ fails FH with exact primal=dual $\mathrm{val}_{\mathrm{FH}} = 2/3 < 1$ on `gen_ori_n6_phi` ($n = 6$, strong-in-domination-free & out-domination-free), `cobip_n8_phi` ($n = 8$, co-bipartite), and `4col_n8_phi` ($n = 8$, 4-colorable).
   - **Full Chvátal–Lovász family** $\mathcal{CL}_x^+ := \{Q \in \mathcal{Q}(D) : x \in Q\} \cup \{Q \in \mathcal{Q}(D - N^+_D[x]) : Q \cap N^-_D(x) \neq \emptyset\}$ (provably nonempty universally) **also fails FH** with exact primal=dual $\mathrm{val}_{\mathrm{FH}}(\mathcal{CL}_x^+) = 6/7 < 1$ on `gen_ori_n6_clp` ($n = 6$, oriented, source-free) and $7/8 < 1$ on `cobip_n8_clp` ($n = 8$, co-bipartite) and `gen_dig_n7_clp` ($n = 7$, digons).
   - **Crucial Survival:** Full **$\mathcal{Q}_1(x)$ Fractional Handshaking ($\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$)** holds with exact $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$ on **100% of all counterexamples above** and across **28,986 co-bipartite SA evaluations** ($n = 8, 9, 10, 12$; 0 failures).

## Proved Theorems

### Theorem 1 (Exact Nonemptiness Boundary of $\mathcal{C}_x$)
For any finite loopless digraph $D$ and vertex $x \in V(D)$, $\mathcal{C}_x \neq \emptyset$ if any of the following holds:
1. **$B(x) = \emptyset$:** Let $H = D - N^{++}_D[x]$. Then $V(H) \subseteq M(x)$, so for any $Q_H \in \mathcal{Q}(H)$, $\{x\} \cup Q_H$ is independent and 2-dominates $N^{++}_D[x] \cup V(H) = V(D)$, giving $\{x\} \cup Q_H \in \mathcal{C}_x$.
2. **$A(x) = N^-_D(x) \cap N^{++}_D(x) \setminus N^+_D[x] = \emptyset$:** Then $N^-_D(x) \setminus N^+_D[x] = B(x)$, so any $Q \in \mathcal{Q}_1(x)$ either has $x \in Q$ or meets $B(x)$ (or meets $N^-(x) \cap N^+(x)$, wait: for oriented digraphs $N^-(x) \cap N^+(x) = \emptyset$, so $\mathcal{C}_x = \mathcal{Q}_1(x) \neq \emptyset$).
3. **$\alpha(D) = 1$ (semicomplete):** If $x$ is not a king, every maximum-out-degree vertex $w$ of $D[B(x)]$ is a king of $D$, since for any $y \in N^+_D(x)$ we have $y \not\to w$ (else $w \in N^{++}_D[x]$), hence $w \to y$, so $w$ 2-dominates all of $N^{++}_D[x]$ and all of $B(x)$.

### Theorem 2 (Half-Covered Chvátal–Lovász Pushforward Theorem for FH & Quadratic LQK)
Let $D$ be a finite oriented digraph such that for every $x \in V(D)$, $D_x := D - N^+_D[x]$ admits a Weak-LQK distribution $\nu_x \in \Delta(\mathcal{Q}(D_x))$ (so $\Pr_{Q' \sim \nu_x}[z \in N^+_{D_x}[Q']] \ge 1/2$ for all $z \in V(D_x)$) whose pushforward $\mu_x := (\Phi_x)_* \nu_x$ via $\Phi_x(Q') = \{x\} \cup Q'$ (if $Q' \cap N^-_D(x) = \emptyset$) else $Q'$ satisfies $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge 1/2$ for every $y \in N^+_D(x)$. Then $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$ and Quadratic LQK hold unconditionally.

*Proof:* For every nonadjacent pair $\{x, z\}$, $z \in V(D_x)$ and $x \in V(D_z)$, so $\Pr_{\mu_x}[z \in N^+_D[Q]] + \Pr_{\mu_z}[x \in N^+_D[Q]] \ge \frac{1}{2} + \frac{1}{2} = 1$. For every arc $x \to y$, since $D$ is oriented, $y \not\to x$, so $x \in V(D_y)$; thus $\Pr_{\mu_y}[x \in N^+_D[Q]] \ge \frac{1}{2}$, and by hypothesis $\Pr_{\mu_x}[y \in N^+_D[Q]] \ge \frac{1}{2}$, giving sum $\ge 1$. $\blacksquare$

### Theorem 3 (Co-Bipartite Deterministic Handshaking Refutation)
Let $D = C_3 \sqcup P_{19}$ be the disjoint union of the directed 3-cycle and the 19-vertex Paley tournament ($n = 22$, co-bipartite, $\alpha = 2$, oriented, source-free, strong- and weak-in-domination-free, out-domination-free). Every vertex of $C_3$ (resp. $P_{19}$) is a king of $C_3$ (resp. $P_{19}$), so $\mathcal{Q}(D) = \{\{a, b\} : a \in C_3,\, b \in P_{19}\}$. Since $\gamma(P_{19}) \ge 4$ (exhaustively verified over all 969 triples), any deterministic choice $Q_a = \{a, b_a\}$ ($a \in C_3$) leaves some $b^* \in P_{19} \setminus \bigcup_{a \in C_3} N^+_{P_{19}}[b_a]$; then $Q_{b^*} = \{a_{b^*}, b^*\}$ misses the unique $a^* \in C_3 \setminus N^+_{C_3}[a_{b^*}]$, so $(a^*, b^*)$ violates DH. Meanwhile, $\mu_a = \delta_a \times \mathrm{Unif}(P_{19})$ and $\mu_b = \mathrm{Unif}(C_3) \times \delta_b$ satisfy FH with cross-pair coverage $10/19 + 2/3 = 68/57 > 1$. $\blacksquare$

## Verification Summary & Files
- `scratch/sqk-lane-cx-transfer/verify_all.py`: exact `Fraction` primal=dual strong-duality verifier for Theorems 1–3 and all 11 refutation witnesses (0 failures).
- `scratch/sqk-lane-cx-transfer/exact_lp_dissect.py`: exact two-phase `Fraction` simplex solver and primal/dual dissector.
- `scratch/sqk-lane-cx-transfer/sa_empty_cx.cpp`: 243,008 SA evals ($n = 6\dots 14$) for empty $\mathcal{C}_0$ (uncovered $n = 6$ empty $\mathcal{C}_0^{\mathrm{min}}$).
- `scratch/sqk-lane-cx-transfer/sa_fh_cobip_4col.cpp`: 28,986 co-bipartite SA evals ($n = 8, 9, 10, 12$) with 0 $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) < 1$ failures.
- `scratch/sqk-lane-cx-transfer/sa_cl_fh.cpp` & `sa_cl_plus_fh.cpp`: 29,940 combined SA evals discovering the exact $\Phi_x$ ($2/3 < 1$) and $\mathcal{CL}_x^+$ ($6/7 < 1, 7/8 < 1$) refutations.
- `scratch/sqk-lane-cx-transfer/test_cobip_bipartisan.py`: diagnostic testing two-stage bipartisan constructions on 120 strong-in-domination-free co-bipartite digraphs.

## Strategic Implication for Closing Full FH / Quadratic LQK
Every strict local canonical subfamily of $\mathcal{Q}_1(x)$ tested so far—$\mathcal{Q}_{\mathrm{1cov}}(x)$, $\mathcal{C}_x^{\mathrm{min}}$, $\mathcal{C}_x$, $\Phi_x(\mathcal{Q}(D - N^+_D[x]))$, and $\mathcal{CL}_x^+$—is now **sharply refuted** (with exact rational witnesses at $n = 6..14$), and Deterministic Handshaking (DH) is refuted even on co-bipartite digraphs ($C_3 \sqcup P_{19}$). Consequently, any unconditional proof of Fractional Handshaking ($\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$) for general blocked co-bipartite / $\alpha(D) \le 2$ or 4-colorable digraphs must use the **full** family $\mathcal{Q}_1(x)$ (including quasi-kernels intersecting $N^+_D(x)$ and $A(x)$) and genuinely **fractional** distributions.
