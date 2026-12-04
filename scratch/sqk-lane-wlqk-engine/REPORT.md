# Plain Weighted Local Quasi-Kernel (WLQK) Engine Report

**Directory:** `scratch/sqk-lane-wlqk-engine/`  
**Verifier:** `python3 scratch/sqk-lane-wlqk-engine/verify_all.py` (100% exact `fractions.Fraction` Primal=Dual Strong Duality checks)

---

## Executive Summary

We attacked **Plain Weighted Local Quasi-Kernel (WLQK)**: for every finite loopless digraph $H = (V, A)$ (digons allowed) and every $w \in \Delta(V)$, does there exist $Q \in \mathcal{Q}(H)$ with $w(N^+_H[Q]) \ge 1/2$ (equivalently $\mathrm{val}_{\mathrm{WLQK}}(H) \ge 1/2$, which is equivalent to Full FSQK on $H^+$)?

1. **Target 2 — Complete Exact Refutation of All Five Skew-Symmetric QK-vs-QK Games (G1–G5):**
   Using exact `Fraction` LP strong duality over the **entire** optimal strategy polytope $\mathrm{Opt}(G_k) = \{\pi \in \Delta(\mathcal{Q}(H)) : \pi^T A_k \ge 0\}$, we proved that **every** canonical skew-symmetric game G1–G5 admits a small source-free, in-domination-free counterexample where **NO** optimal strategy $\pi \in \mathrm{Opt}(G_k)$ achieves $\min_v \Pr_{Q \sim \pi}[v \in N^+_H[Q]] \ge 1/2$:
   - **G1** ($\mathbf{1}[Q_2 \subseteq N^+[Q_1]] - \mathbf{1}[Q_1 \subseteq N^+[Q_2]]$): survives ALL 4,096 $n=4$ digraphs and ALL 59,049 $n=5$ oriented graphs (`0 fails`), yet fails at **$n = 8$** (`alpha = 2, |Q| = 13, sf, indom-free`) with exact $\max_{\pi \in \mathrm{Opt}(G_1)} \min_v = 5/11 < 1/2$ (while $\mathrm{val}_{\mathrm{WLQK}} = 5/8$).
   - **G2** ($|Q_2 \cap N^+[Q_1]| - |Q_1 \cap N^+[Q_2]|$): fails at **$n = 5$** (`sf, indom-free, |Q| = 5`) with exact $1/3 < 1/2$.
   - **G3** ($\frac{|Q_2 \cap N^+[Q_1]|}{|Q_2|} - \frac{|Q_1 \cap N^+[Q_2]|}{|Q_1|}$): fails at **$n = 5$** (`sf, indom-free, |Q| = 6`) with exact $2/5 < 1/2$.
   - **G4** ($|N^+[Q_1]| - |N^+[Q_2]|$): fails at **$n = 5$** (`sf, indom-free, |Q| = 5`) with exact $0 < 1/2$.
   - **G5** ($\mathbf{1}[Q_2 \cap N^+[Q_1] \neq \emptyset] - \mathbf{1}[Q_1 \cap N^+[Q_2] \neq \emptyset]$): fails at **$n = 6$** (`sf, indom-free, |Q| = 7`) with exact $4/9 < 1/2$.

2. **Target 1 & Target 3 — Five Universal Plain WLQK Reductions, Unblocked/All-Lift Local-WLQK Bridge, and Exact Single-Blocker Obstruction:**
   - **Proved unconditionally (digons allowed):**
     1. **5-Line Semicomplete Plain WLQK ($\alpha(H) \le 1$):** $w$-balanced vertex + strict out-domination blocker walk to a king.
     2. **$w$-Balanced Vertex Identity & Strict Average Slack:**
        $\sum_x w(x)(w(N^+_H[x]) + \frac{1}{2} w(M(x))) = \frac{1}{2} + \frac{1}{2}\sum_x w(x)^2 + \frac{1}{2}\sum_{x \leftrightarrow y} w(x)w(y) > \frac{1}{2}$, and $\exists x \in \mathrm{supp}(w)$ with $w(N^+_H(x)) \ge w(N^-_H(x))$.
     3. **In-Domination Elimination & Source-IS Deletion:** $\mathrm{val}_{\mathrm{WLQK}}(H) \ge \mathrm{val}_{\mathrm{WLQK}}(H - v)$ when $u \to v, N^-(u) \subseteq N^-(v)$, and $\mathrm{val}_{\mathrm{WLQK}}(H) \ge \mathrm{val}_{\mathrm{WLQK}}(H - N^+[S])$. Hence any minimal counterexample is source-free and in-domination-free (so every blocker $b \in B(x)$ has an in-neighbor $p_b \in M(x)$).
     4. **Universal Independent-Set Out-Expansion (Reverse Chvátal-Lovász Reduction):** In any minimal counterexample $(H, w)$ to Plain WLQK, for **every** nonempty independent set $I \subseteq V$,
        $$w(N^+_H(I)) > w(I) \quad (\text{equivalently } w(N^+_H[I]) > 2 w(I)).$$
        Immediate corollaries: $w(I) < 1/2$ for all independent sets (2-line proof of Bipartite Plain WLQK), no sink lies in $\mathrm{supp}(w)$, and every $\arg\max_v w(v)$ has $\ge 2$ out-neighbors in $\mathrm{supp}(w)$.
     5. **Semicomplete Composition Closure:** If $T$ is semicomplete and each $H_i$ satisfies Plain WLQK, then $T[H_0, \dots, H_{k-1}]$ satisfies Plain WLQK. This yields sharp non-tournament families $\mathrm{Paley}_p[E_\alpha, 1, \dots, 1]$ with arbitrary $\alpha \ge 2$ and exact $\mathrm{val}_{\mathrm{WLQK}} = \frac{p+1}{2p} \to \frac{1}{2}^+$ (verified exact $4/7$ on $\mathrm{Paley}_7[E_3, 1^6]$).
     6. **All-Lift / Unblocked Local-WLQK Bridge:** If some $w$-balanced vertex $x$ is all-lift (in particular, unblocked: $B(x) = \emptyset$) and $H[M(x)]$ satisfies Plain WLQK, then $\exists Q \in \mathcal{Q}(H)$ with $w(N^+_H[Q]) \ge \frac{1}{2} + \frac{1}{2} w(x) > \frac{1}{2}$. This gives unconditional Plain WLQK for all unblocked Local-2KP / Local-4-Colorable digraphs, all unblocked/king-unblocked $\alpha(H) \le 2$ digraphs, and all unblocked $\alpha(H) \le 3$ digraphs with king-unblocked or 2-KP anti-neighborhoods.
   - **Isolated Exact Obstruction to Single-Vertex Blocked Lifting in $\alpha(H) \le 2$:**
     We constructed an explicit 10-vertex source-free, in-domination-free $\alpha = 2$ oriented graph where vertex $x = 7$ has a **single blocker** $B(7) = \{8\}$ with in-neighbor $p_b = 0 \in M(7)$, yet for $w_M = (0, \frac{2}{9}, \frac{2}{9}, \frac{2}{9}, \frac{1}{9}, \frac{1}{9}, \frac{1}{9})$ on $M(7)$, **every** $Q \in \mathcal{Q}(H)$ containing $7$ covers at most $\frac{4}{9} < \frac{1}{2}$ of $w_M$ inside $M(7)$ (asymptotically $\frac{1}{3}$ for $\mathrm{Paley}_p$ replacing $A \setminus \{p_b\}$). Hence general blocked $\alpha(H) \le 2$ and $\alpha(H) \le 3$ Plain WLQK cannot be closed by lifting a single arbitrary $w$-balanced vertex alone, and require a global (multi-vertex or Chvátal-Lovász) lift.
   - **Promising Universal Engine Identified (Chvátal-Lovász Lifted Expectation):**
     Across **5,011 joint $(H, w)$ SA evaluations** ($n = 6, 7, 8$), both $\max_x \mathbf{E}_{Q' \sim \mu'_x}[w(N^+_H[L_x(Q')])]$ ($\min = 0.62804$) and the $w$-average $\sum_x w(x) \mathbf{E}_{Q' \sim \mu'_x}[w(N^+_H[L_x(Q')])]$ ($\min = 0.58596$) had **0 failures** below $1/2$.

---

## Exact Verification & Large-Scale SA Summary

| Experiment / Target | Scope | Result |
|---|---|---|
| `verify_all.py` (exact `Fraction`) | All theorems, reductions, obstruction, G1–G5 refutations | **ALL PASS** |
| Exhaustive G1 (`attack_g1_and_alpha3.cpp`) | All 4,096 $n=4$ digraphs + all 59,049 $n=5$ oriented | **0 fails** (fails at $n=8$: exact $5/11$) |
| General & $\alpha \le 3$ WLQK SA (`probe_wlqk_engine.cpp`) | 15,743 SA evals ($n=8..10$, oriented + digons) | **0 fails**, $\min_{\text{non-tourn}} = 5/8$ |
| All-blocked sf+indom-free $\alpha \le 2, 3$ (`test_engines_alpha3.cpp`) | 1,085 all-blocked digraphs ($n=7..10$) | **0 fails**, $\min \mathrm{val}_{\mathrm{WLQK}} = 3/4$ |
| Non-4-colorable $\alpha \le 3$ & 5-col (`benchmark_hard_wlqk.py`) | $C_5 \boxtimes K_2$, $\mathrm{Ramsey}_9$, $K_{2,2,2,2,1}$, $\mathrm{Paley}_{13}$ orient | **0 fails**, $\mathrm{val}_{\mathrm{WLQK}} \in [2/3, 1]$ |
| Chvátal-Lovász Lift SA (`probe_wbal_and_cl.cpp`) | 5,011 joint $(H, w)$ SA evals ($n=6..8$) | **0 fails**, $\min \text{avg}_w = 0.58596$, $\min \max_x = 0.62804$ |

## Open Problems Left by This Lane
1. Unconditional Plain WLQK for general **blocked** $\alpha(H) \le 2$ and $\alpha(H) \le 3$ digraphs (the single-vertex local-lifting obstruction shows a global multi-vertex or Chvátal-Lovász argument is needed).
2. Proving or refuting the **Chvátal-Lovász Lifted Expectation** conjecture: $\sum_x w(x) \mathbf{E}_{Q' \sim \mu'_x}[w(N^+_H[L_x(Q')])] \ge 1/2$ (or $\max_x \ge 1/2$) for all $(H, w)$.
